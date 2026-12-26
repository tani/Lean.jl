#!/usr/bin/env bash
# Run source-backed compatibility checks against the pinned Lean toolchain.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
toolchain=$(cat "$root/lean-toolchain")
version=${toolchain##*:v}
if [[ -n ${LEAN_BIN_DIR:-} ]]; then
    export PATH="$LEAN_BIN_DIR:$PATH"
    lean=("$LEAN_BIN_DIR/lean")
    leanexport=("$LEAN_BIN_DIR/leanexport")
else
    elan toolchain install "$toolchain"
    export ELAN_TOOLCHAIN="$toolchain"
    lean=(elan run "$toolchain" lean)
    leanexport=(elan run "$toolchain" leanexport)
fi
actual=$("${lean[@]}" --version)
echo "$actual"
[[ "$actual" == "Lean (version $version,"* ]]
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$root"/test/fixtures/*.lean "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"

check() {
    local module=$1
    shift
    "${lean[@]}" -o "$module.olean" "$module.lean"
    "${leanexport[@]}" "$module" -- "$@" > "$module.ndjson"
    python3 - "$module.ndjson" "$version" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    meta = json.loads(next(f))["meta"]
assert meta["lean"]["version"] == sys.argv[2], meta
assert meta["format"]["version"] == "3.2.0", meta
PY
    julia --startup-file=no --project="$root" "$root/bin/check.jl" "$module.ndjson"
    echo "Accepted current export: $module"
}

check IndexedAlias IsPoint
check ParamTree ParamTree.pick_branch ParamTree.pick_empty
check MutualTree ForestTree.pick_node even_or_odd_checks WithWrappedProof PairTree
check ListRules List.kernelTestMap List.kernelTestFoldr List.kernelTestEmpty List.kernelTestInit \
    List.kernelTestZipShortest List.kernelTestIndex List.kernelTestDefault
check ForwardedMatcher forwardedMatcher forwardedPolymorphic
check IrrelevantArgs Kirr Firr Girr mkBoxed keepTrue applyTo twice
check DeepProjection deepH
# This legacy fixture was accepted by Lean 4.36.0 but its primitive
# projection is rejected by the pinned kernel. Keep the old NDJSON regression
# separate; it is not a current-kernel positive case.
if "${lean[@]}" -o DeepProjectionProof.olean DeepProjectionProof.lean > DeepProjectionProof.log 2>&1; then
    echo 'Unexpected acceptance of the legacy deep projection' >&2
    exit 1
fi
cat DeepProjectionProof.log
grep -F '(kernel) invalid projection' DeepProjectionProof.log
check KernelTransparency unfolds
check KernelRestricted keepProof

# PR #29's 4.34.1 witness relies on large elimination for a fixed-index
# proposition. The pinned kernel rejects that recursor's use into Nat.
if "${lean[@]}" -o LegacyIndexedElimination.olean LegacyIndexedElimination.lean > LegacyIndexedElimination.log 2>&1; then
    echo 'Unexpected acceptance of the legacy indexed eliminator' >&2
    exit 1
fi
cat LegacyIndexedElimination.log
grep -F 'expected to have type' LegacyIndexedElimination.log
grep -F 'Prop' LegacyIndexedElimination.log

# Mutate real format-3.2 exports to claim forbidden capabilities. These
# must be rejected for their rule flags, not because the record is malformed.
reject_flag() {
    local module=$1 family=$2 flag=$3 expected=$4
    python3 - "$module.ndjson" "$family" "$flag" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    rows = [json.loads(line) for line in f]
ids = [r["in"] for r in rows if r.get("str") == {"pre": 0, "str": sys.argv[2]}]
assert len(ids) == 1, ids
families = [t for r in rows for t in r.get("inductive", {}).get("types", []) if t["name"] == ids[0]]
assert len(families) == 1, families
assert families[0][sys.argv[3]] is False, families
families[0][sys.argv[3]] = True
with open("invalid.ndjson", "w") as f:
    for row in rows:
        print(json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=False), file=f)
PY
    local status=0
    julia --startup-file=no --project="$root" "$root/bin/check.jl" invalid.ndjson > invalid.log 2>&1 || status=$?
    cat invalid.log
    [[ "$status" == 1 ]]
    grep -F "$expected" invalid.log
}
reject_flag KernelRestricted FixedIndex hasLargeElim 'invalid large elimination'
reject_flag DeepProjection DeepProjection hasProjections 'invalid projections'
echo 'Current-kernel source and export checks passed.'
