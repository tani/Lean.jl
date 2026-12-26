using Test, Lean

const K = Lean

include("style.jl")
include("ndjson_fixtures.jl")
include("api.jl")

# The `Verdict` thrown while checking `text`, or `nothing` when it is accepted.
function outcome(text)
    try
        K.check(IOBuffer(text))
        return nothing
    catch err
        if !(err isa K.Verdict)
            rethrow()
        end
        return err
    end
end
function verdict(text)
    return (v = outcome(text); v === nothing ? 0 : v.code)
end
function verdict(x::Export; kw...)
    return verdict(exporttext(x; kw...))
end
function message(text)
    return (v = outcome(text); v === nothing ? "" : v.message)
end

function fixturelines(file)
    return readlines(joinpath(@__DIR__, "fixtures", file))
end

@testset "dependent identity" begin
    records = [
        HEADER,
        """{"in":1,"str":{"pre":0,"str":"id"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"bvar":0,"ie":1}""",
        """{"bvar":1,"ie":2}""",
        """{"forallE":{"binderInfo":"default","body":2,"name":0,"type":1},"ie":3}""",
        """{"forallE":{"binderInfo":"default","body":3,"name":0,"type":0},"ie":4}""",
        """{"ie":5,"lam":{"binderInfo":"default","body":1,"name":0,"type":1}}""",
        """{"ie":6,"lam":{"binderInfo":"default","body":5,"name":0,"type":0}}""",
        """{"def":{"name":1,"levelParams":[],"type":4,"value":6,"safety":"safe","all":[1]}}""",
    ]
    valid = join(records, "\n")
    @test verdict(valid) == 0
    @test verdict(replace(valid, "\"value\":6" => "\"value\":5")) == 1
    @test verdict(replace(valid, "\"body\":1,\"name\":0" => "\"body\":2,\"name\":0")) == 1
    @test verdict(replace(valid, "\"body\":5" => "\"body\":30")) == 1
    @test verdict(replace(valid, ":" => " : ")) == 0
    @test verdict(replace(valid, "3.1.0" => "4.0.0")) == 2
end

# The generic body type can be the bound local itself or a Pi over it.
function dependentredexcase(returnslocal; wrong = false)
    x = Export()
    p, f, result = (name!(x, label) for label in ("P", "f", "result"))
    prop, ty = esort!(x, 0), esort!(x, lsucc!(x, 0))
    x₀ = ebvar!(x, 0)
    axiom!(x, p, prop)
    axiom!(x, f, epi!(x, ty, x₀))
    body = returnslocal ? eapp!(x, econst!(x, f), x₀) : elam!(x, x₀, x₀)
    applied = eapp!(x, elam!(x, ty, body), (returnslocal && wrong) ? ty : prop)
    value = returnslocal ? applied : eapp!(x, applied, wrong ? ty : econst!(x, p))
    def!(x, result, prop, value)
    return verdict(x)
end

@testset "checked dependent redexes" begin
    for returnslocal in (false, true)
        @test dependentredexcase(returnslocal) == 0
        @test dependentredexcase(returnslocal; wrong = true) == 1
    end
    # (fun A : Type 1 => (fun x : A => x) Prop) Type would type-check
    # only if A were incorrectly specialized before checking the lambda.
    x = Export()
    result = name!(x, "result")
    one = lsucc!(x, 0)
    prop, ty, ty₁ = esort!(x, 0), esort!(x, one), esort!(x, lsucc!(x, one))
    x₀ = ebvar!(x, 0)
    body = eapp!(x, elam!(x, x₀, x₀), prop)
    def!(x, result, ty, eapp!(x, elam!(x, ty₁, body), ty))
    @test verdict(x) == 1
end

# An export with every record kind of the compact layout: names (string and
# numeric components), levels, sorts, constants with universe arguments, binders,
# bound variables and applications.
function layoutuniverses!(x, A, c, c1, c2, c3, u, v, numeric, one, lu, lv, prop, Pc)
    axiom!(x, A, esort!(x, lu); params = [u, v])
    sort1 = esort!(x, one)
    def!(x, c, sort1, econst!(x, A, [one, 0]))
    def!(x, c1, sort1, econst!(x, A, [one, 0]))
    def!(x, c2, prop, econst!(x, A, [0, one]))
    def!(x, c3, esort!(x, lv), econst!(x, A, [lv, lu]); params = [u, v])
    return axiom!(x, numeric, Pc)
end

function layoutexport()
    x = Export()
    P, f, h, idf, t, A, c = (name!(x, s) for s in ("P", "f", "h", "idf", "t", "A", "c"))
    c1, c2, c3 = name!(x, "c1"), name!(x, "c2"), name!(x, "c3")
    u, v, numeric = name!(x, "u"), name!(x, "v"), name!(x, 12, A)
    one, lu, lv = lsucc!(x, 0), lparam!(x, u), lparam!(x, v)
    prop = esort!(x, 0)
    axiom!(x, P, prop)
    Pc = econst!(x, P)
    arrow = epi!(x, Pc, Pc)
    axiom!(x, f, arrow)
    axiom!(x, h, Pc)
    def!(x, idf, arrow, elam!(x, Pc, ebvar!(x, 0)))
    thm!(x, t, Pc, eapp!(x, econst!(x, idf), eapp!(x, econst!(x, f), econst!(x, h))))
    layoutuniverses!(x, A, c, c1, c2, c3, u, v, numeric, one, lu, lv, prop, Pc)
    return x
end

@testset "record layouts" begin
    x = layoutexport()
    @test verdict(x) == 0
    for style in (SPACED, REVERSED, Style(; pad = " "), Style(; colon = " : ")), eol in ("\n", "\r\n")
        @test verdict(x; style, eol) == 0
    end
    @test verdict(x; final = false) == 0
    @test verdict(x; eol = "\r\n", final = false) == 0
    # Universe arguments keep their order: A.{1,0} : Sort 1 but A.{0,1} : Sort 0.
    bad = replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[0,1]")
    @test verdict(bad) == 1
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[1]")) == 1
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[]")) == 1
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[ 1, 0 ]")) == 0
    @test verdict(replace(exporttext(x), "\"us\":[1,0]" => "\"us\":[ 0, 1 ]")) == 1
end

@testset "packed decimal indices preserve every pair of digits" begin
    for pair in 0:99, position in 0:3
        value = pair * 100^position
        digits = UInt64(div(pair, 10) + 256 * rem(pair, 10)) << (16 * (3 - position))
        @test K.swardigits(digits) == value
    end
    @test K.swardigits(0x0909090909090909) == 99_999_999
    @test K.swardigits(0x0807060504030201) == 12_345_678
end

# Records of a layout other than the canonical one that must not be accepted.
@testset "malformed records" begin
    text = exporttext(layoutexport())
    app = match(r"\{\"app\":\{\"arg\":\d+,\"fn\":\d+\},\"ie\":\d+\}", text).match
    @test verdict(replace(text, app => app * "junk"; count = 1)) == 1
    @test verdict(replace(text, app => app * " true"; count = 1)) == 1
    @test verdict(replace(text, app => app[1:(end - 1)]; count = 1)) == 1
    @test verdict(replace(text, app => replace(app, "\"fn\":" => "\"fn\": "); count = 1)) == 0
    @test verdict(replace(text, app => replace(app, "\"ie\":" => "\"ie\":0"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"fn\":\d+" => "\"fn\":2147483647"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":-1"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":99999999"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":1.0"); count = 1)) == 1
    @test verdict(replace(text, app => replace(app, r"\"arg\":\d+" => "\"arg\":true"); count = 1)) == 1
    @test verdict(replace(text, app => "[]"; count = 1)) == 1
    @test verdict(replace(text, app => "null"; count = 1)) == 1
    @test verdict(replace(text, app => "{}"; count = 1)) == 1
    @test verdict(replace(text, app => "{\"ie\":3,\"ie\":4}"; count = 1)) == 1
    @test verdict(HEADER) == 0
    @test verdict("") == 1
    @test verdict(HEADER * "\n{\"unknown\":{}}") == 2
    @test verdict(replace(text, "\"axiom\":{" => "\"axiom\":{\"isUnsafe\":true,"; count = 1)) == 1
end

@testset "records crossing input blocks" begin
    # A name longer than an input block, with two- and four-byte code points
    # placed at every alignment around the block end.
    function longname(pad, tail)
        x = Export()
        n = name!(x, "a"^pad * tail)
        axiom!(x, n, esort!(x, 0))
        return exporttext(x)
    end
    tail = "αz𝄞y"
    for pad in (2^20 - 50):(2^20 - 20)
        text = longname(pad, tail)
        @test verdict(text) == 0
    end
    mktemp() do path, io
        write(io, longname(2^20 - 33, tail))
        close(io)
        @test check(path) == 1
    end
    # The same component spelled with and without escapes is one name, even
    # when the record straddles blocks, so two such axioms clash.
    for pad in (2^20 - 40, 2^20 - 31, 2^20 - 30, 2^20 - 29)
        function row(id, spelled)
            return """{"in":$id,"str":{"pre":0,"str":"$(repeat("a", pad))$spelled"}}"""
        end
        rows = [
            HEADER,
            row(1, "α𝄞"),
            row(2, "\\u03b1\\ud834\\udd1e"),
            """{"ie":0,"sort":0}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}""",
        ]
        @test occursin("duplicate", message(join(rows, "\n")))
        rows[3] = row(2, "\\u03b1\\ud834\\udd1f")
        @test verdict(join(rows, "\n")) == 0
    end
end

@testset "raw UTF-8 name components" begin
    exportname(spelling) = join(
        [
            HEADER,
            """{"in":1,"str":{"pre":0,"str":"$spelling"}}""",
            """{"ie":0,"sort":0}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        ],
        "\n",
    )
    @test verdict(exportname("prefixα𝄞")) == 0
    @test verdict(exportname("prefixα\\ud834\\udd1e")) == 0
    for bytes in ([0x80], [0xc0, 0xaf], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [0xf0, 0x9d, 0x84])
        @test verdict(exportname("prefixα" * String(bytes))) == 1
    end
    @test verdict(exportname("prefixα\0")) == 1
end

@testset "compact records across input blocks" begin
    x = layoutexport()
    rows = [fixturejson(r) for r in x.rows]
    first = findfirst(startswith("{\"app\""), rows)
    before = sum(ncodeunits, rows[1:(first - 1)]) + first - 1
    function padded(shift)
        pads = copy(rows)
        pads[first - 1] = " "^(2^20 - before - shift) * pads[first - 1]
        return join([HEADER; pads], "\n") * "\n"
    end
    # Each application record is at the block end for some shift.
    for shift in -8:2:130
        @test verdict(padded(shift)) == 0
    end
    mktemp() do path, io
        write(io, padded(40))
        close(io)
        @test check(path) > 0
    end
end

@testset "sparse export IDs" begin
    records = [
        HEADER,
        """{"in":9,"str":{"pre":0,"str":"P"}}""",
        """{"il":8,"succ":0}""",
        """{"il":1,"succ":8}""",
        """{"ie":300000000,"sort":1}""",
        """{"axiom":{"name":9,"type":300000000,"levelParams":[],"isUnsafe":false}}""",
    ]
    text = join(records, "\n")
    @test verdict(text) == 0
    @test verdict(replace(text, "\"type\":300000000" => "\"type\":2")) == 1
    @test verdict(replace(text, "\"il\":1" => "\"il\":8")) == 1
end

# Dependencies can keep sparse IDs even when every record has compact JSON layout.
function sparsebinders()
    x = Export()
    x.names = 9
    u, p, identity = (name!(x, label) for label in ("u", "P", "id"))
    x.levels = 8
    lu = lparam!(x, u)
    x.exprs = 30
    axiom!(x, p, esort!(x, lu); params = [u])
    x.exprs = 48
    pc = econst!(x, p, [lu])
    x.exprs = 34
    body = ebvar!(x, 0)
    x.exprs = 66
    ty = epi!(x, pc, pc; name = u)
    value = elam!(x, pc, body; name = u)
    def!(x, identity, ty, value; params = [u])
    return x
end

@testset "compact sparse binders and constants" begin
    x = sparsebinders()
    text = exporttext(x)
    @test verdict(text) == 0
    @test verdict(x; style = REVERSED) == 0
    @test verdict(x; eol = "\r\n") == 0
    @test verdict(replace(text, "\"us\":[8]" => "\"us\":[7]")) == 1
    @test verdict(replace(text, "\"body\":34" => "\"body\":68")) == 1
    @test verdict(replace(text, "\"name\":9,\"type\":48" => "\"name\":8,\"type\":48")) == 1
    @test verdict(replace(text, "\"ie\":67" => "\"ie\":66")) == 1
end

# Index widths of seven to ten digits in compact application records.
@testset "wide compact indices" begin
    function wide(ids)
        x = Export()
        P, f, h, t = (name!(x, s) for s in ("P", "f", "h", "t"))
        x.exprs = 0
        axiom!(x, P, esort!(x, 0))
        x.exprs = ids[1]
        Pc = econst!(x, P)
        x.exprs = ids[2]
        axiom!(x, f, epi!(x, Pc, Pc))
        axiom!(x, h, Pc)
        x.exprs = ids[3]
        fc = econst!(x, f)
        x.exprs = ids[4]
        hc = econst!(x, h)
        x.exprs = ids[5]
        thm!(x, t, Pc, eapp!(x, fc, hc))
        return x
    end
    @test verdict(wide([12345678, 987654321, 2147483646, 1234567, 123456789])) == 0
    @test verdict(wide([1, 2, 3, 4, 5])) == 0
    @test verdict(wide([12345678, 12345679, 12345680, 12345681, 12345682])) == 0
    @test verdict(wide([99999999, 100000000, 100000001, 999999999, 1000000000])) == 0
    @test verdict(wide([12345678, 987654321, 2147483647, 1234567, 123456789])) == 1
    @test verdict(wide([12345678, 987654321, 12345678, 1234567, 123456789])) == 1
    @test verdict(wide([11, 22, 33, 44, 44])) == 1
    bad = replace(
        exporttext(wide([11, 22, 33, 44, 55])),
        """{"app":{"arg":44,"fn":33},"ie":55}""" => """{"app":{"arg":56,"fn":33},"ie":55}""",
    )
    @test verdict(bad) == 1
end

@testset "dense decimal ID and terminator matching" begin
    function endoffset(id, digits, ending)
        bytes = Vector{UInt8}(codeunits(" $digits$ending" * "\0"^64))
        GC.@preserve bytes K.predictapp(pointer(bytes), 2, id)
    end
    for id in (1_000_000, 9_999_999, 10_000_000, 99_999_999, 100_000_000, 123_456_789, 999_999_999)
        @test endoffset(id, string(id), "}\n") == 4 + ndigits(id)
        @test endoffset(id, string(id + 1), "}\n") == 0
        @test endoffset(id, "0$id", "}\n") == 0
        @test endoffset(id, string(id), "}\r\n") == 0
    end
end

# Check that both sides of the compact parser's parameter limit keep the last universe.
function theoremcase(n; duplicate = false)
    x = Export()
    p, h, t = (name!(x, label) for label in ("P", "h", "t"))
    params = Int[name!(x, "u$i") for i in 1:n]
    domain = esort!(x, isempty(params) ? 0 : lparam!(x, last(params)))
    axiom!(x, p, esort!(x, 0))
    prop = econst!(x, p)
    axiom!(x, h, prop)
    if duplicate
        (params[1] = last(params))
    end
    thm!(x, t, epi!(x, domain, prop), elam!(x, domain, econst!(x, h)); params)
    return x
end

@testset "compact and generic theorem parameters" begin
    for style in (CANONICAL, REVERSED)
        for n in (0, 4, 8, 9)
            @test verdict(theoremcase(n); style) == 0
        end
        for n in (8, 9)
            @test verdict(theoremcase(n; duplicate = true); style) == 1
        end
    end
end

# `axiom X.{u,v} : Sort left` and `def Y.{u,v} : Sort right := X.{u,v}` need
# `Sort left` and `Sort right` to be convertible.
function levelcase(levels)
    x = Export()
    un, vn, X, Y = name!(x, "u"), name!(x, "v"), name!(x, "X"), name!(x, "Y")
    u, v = lparam!(x, un), lparam!(x, vn)
    left, right = levels(x, u, v)
    axiom!(x, X, esort!(x, left); params = [un, vn])
    def!(x, Y, esort!(x, right), econst!(x, X, [u, v]); params = [un, vn])
    return verdict(x)
end

@testset "universe level equality" begin
    @test levelcase((x, u, v) -> (limax!(x, u, u), u)) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, lsucc!(x, v)), lmax!(x, lsucc!(x, v), u))) == 0
    @test levelcase((x, u, v) -> (lmax!(x, u, v), lmax!(x, v, u))) == 0
    @test levelcase((x, u, v) -> (lmax!(x, u, u), u)) == 0
    @test levelcase((x, u, v) -> (lsucc!(x, lmax!(x, u, v)), lmax!(x, lsucc!(x, u), lsucc!(x, v)))) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, 0), 0)) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, v), 0)) == 1
    @test levelcase((x, u, v) -> (limax!(x, 0, u), u)) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, lmax!(x, v, lsucc!(x, u))), lmax!(x, u, lmax!(x, v, lsucc!(x, u))))) == 0
    @test levelcase((x, u, v) -> (limax!(x, u, v), lmax!(x, u, v))) == 1
    @test levelcase((x, u, v) -> (lmax!(x, u, v), u)) == 1
    @test levelcase((x, u, v) -> (lsucc!(x, u), u)) == 1
    @test levelcase((x, u, v) -> (u, v)) == 1
    @test levelcase((x, u, v) -> (limax!(x, u, v), v)) == 1
    @test levelcase((x, u, v) -> (lsucc!(x, lmax!(x, u, v)), lmax!(x, lsucc!(x, u), v))) == 1
end

# Two axioms whose names are spelled `first` and `second` (name record bodies).
function twonames(first, second)
    rows = [HEADER, """{"in":1,$first}""", """{"in":2,$second}""", """{"ie":0,"sort":0}"""]
    for id in 1:2
        push!(rows, """{"axiom":{"isUnsafe":false,"levelParams":[],"name":$id,"type":0}}""")
    end
    return join(rows, "\n")
end

@testset "name decoding" begin
    same(a, b) = occursin("duplicate", message(twonames(a, b)))
    @test same("\"str\":{\"pre\":0,\"str\":\"α\"}", "\"str\":{\"pre\":0,\"str\":\"\\u03b1\"}")
    @test same("\"str\":{\"pre\":0,\"str\":\"\"}", "\"str\":{\"str\":\"\",\"pre\":0}")
    @test same("\"str\":{\"pre\":0,\"str\":\"a\\\"b\"}", "\"str\":{\"pre\":0,\"str\":\"a\\u0022b\"}")
    @test same("\"str\":{\"pre\":0,\"str\":\"\\ud83d\\ude80\"}", "\"str\":{\"pre\":0,\"str\":\"🚀\"}")
    @test same("\"num\":{\"i\":12,\"pre\":0}", "\"num\":{ \"pre\":0, \"i\":12 }")
    @test same("\"num\":{\"i\":3000000000,\"pre\":0}", "\"num\":{\"pre\":0,\"i\":3000000000}")
    @test same("\"str\":{\"pre\":0,\"str\":\"a/b\"}", "\"str\":{\"pre\":0,\"str\":\"a\\/b\"}")
    @test !same("\"str\":{\"pre\":0,\"str\":\"α\"}", "\"str\":{\"pre\":0,\"str\":\"\\u03b2\"}")
    @test !same("\"str\":{\"pre\":0,\"str\":\"12\"}", "\"num\":{\"i\":12,\"pre\":0}")
    @test !same("\"str\":{\"pre\":0,\"str\":\"\"}", "\"str\":{\"pre\":1,\"str\":\"\"}")
    @test !same("\"num\":{\"i\":12,\"pre\":0}", "\"num\":{\"i\":13,\"pre\":0}")
    @test !same("\"num\":{\"i\":3000000000,\"pre\":0}", "\"num\":{\"i\":3000000001,\"pre\":0}")
    @test verdict(twonames("\"str\":{\"pre\":0,\"str\":\"α\"}", "\"str\":{\"pre\":0,\"str\":\"\\u03b2\"}")) == 0
    # The same child of different parents is a different name.
    rows = [
        HEADER,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"B"}}""",
        """{"in":3,"str":{"pre":1,"str":"x"}}""",
        """{"in":4,"str":{"pre":2,"str":"x"}}""",
        """{"ie":0,"sort":0}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}""",
    ]
    @test verdict(join(rows, "\n")) == 0
    rows[5] = """{"in":4,"str":{"pre":1,"str":"x"}}"""
    @test occursin("duplicate", message(join(rows, "\n")))
end

@testset "JSON syntax in NDJSON fallback" begin
    name(body) = HEADER * "\n" * """{"in":1,"str":{"pre":0,"str":$body}}"""
    @test verdict(name("\"a\\tb\\u03b1\\ud83d\\ude80\\\\\\/\\\"\\b\\f\\n\\r\"")) == 0
    @test verdict(" " * name("\"α\"") * " ") == 0
    @test verdict(HEADER * "\n" * """ { "in" : 1 , "num" : { "i" : 7 , "pre" : 0 } } """) == 0
    for invalid in (
            raw""""\ud800" """,
            raw""""\ud800\u0041" """,
            raw""""\udc00" """,
            raw""""\u0xz1" """,
            raw""""\u12" """,
            raw""""\x" """,
            "\"a\nb\"",
            "\"unterminated",
        )
        @test verdict(name(invalid)) == 1
    end
    @test verdict(name(String(UInt8[0x22, 0xff, 0x22]))) == 1
    row(body) = HEADER * "\n" * body
    @test verdict(row("""{"in":01,"str":{"pre":0,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":1e,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":0.0,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":-1.25e+2,"str":"a"}}""")) == 1
    @test verdict(row("""{"in":1,"num":{"i":9223372036854775808,"pre":0}}""")) == 1
    @test verdict(row("""{"in":1,"num":{"i":-1,"pre":0}}""")) == 1
    @test verdict(row("""{"in":1,"in":2,"str":{"pre":0,"str":"a"}}""")) == 1
    @test occursin("duplicate property", message(row(raw"""{"in":1,"\u0069n":2,"str":{"pre":0,"str":"a"}}""")))
    @test verdict(row(raw"""{"\u0069n":1,"str":{"pre":0,"str":"a"},"é":true}""")) == 0
    @test verdict(row("""{"in":1,"str":{"pre":0,"str":"a"}} true""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":0,"str":"a"},}""")) == 1
    @test verdict(row("""{"in":1,"str":""")) == 1
    @test verdict(row("{")) == 1
    @test verdict(row("""{"ie":0,"sort":0,"x":[1,]}""")) == 1
    @test verdict(row("""{"in":1,"str":{"pre":0,"str":"a"},"x":[1,2]}""")) == 0
end

@testset "JSON numeric ranges and exponent syntax" begin
    identifier(i) = HEADER * "\n" * """{ "in":1, "num":{"pre":0,"i":$i} }"""
    @test verdict(identifier(typemax(Int))) == 0
    @test verdict(identifier(widen(typemax(Int)) + 1)) == 1
    for i in ("-0", "-42", string(typemin(Int)), string(widen(typemin(Int)) - 1))
        @test K.readjson(i) == parse(BigInt, i)
    end
    @test isequal(K.readjson("-0.0"), -0.0)
    @test K.readjson("1E+2") === 100.0
    @test K.readjson("-1.5e-2") === -0.015
    for input in ("-01", "1.", "1e-", "--1")
        @test_throws ArgumentError K.readjson(input)
    end
end

@testset "shared declaration type with different universe parameters" begin
    rows = [HEADER]
    for (i, label) in enumerate(("u", "A", "B"))
        push!(rows, fixturejson((; var"in" = i, str = (; pre = 0, str = label))))
    end
    push!(rows, fixturejson((; il = 1, param = 1)), fixturejson((; ie = 0, sort = 1)))
    ax(name, params) = fixturejson((; axiom = (; name, type = 0, levelParams = params, isUnsafe = false)))
    push!(rows, ax(2, [1]))
    @test verdict(join([rows; ax(3, [1])], "\n")) == 0
    @test verdict(join([rows; ax(3, Int[])], "\n")) == 1
end

@testset "proof irrelevance for function-valued fields" begin
    # P : Prop, F : (P → P) → Prop, h : ∀ f, F f
    # theorem t (f g : P → P) : F g := h f
    records = Any[]
    for (i, label) in enumerate(["P", "F", "h", "t"])
        push!(records, (; var"in" = i, str = (; pre = 0, str = label)))
    end
    add(x) = push!(records, x)
    c(i, n) = add((; ie = i, var"const" = (; name = n, us = Int[])))
    bind(i, tag, dom, body) = add(Dict("ie" => i, tag => (; binderInfo = "default", name = 0, type = dom, body)))
    ax(n, t) = add((; axiom = (; name = n, type = t, levelParams = Int[], isUnsafe = false)))
    add((; il = 1, succ = 0))
    add((; ie = 0, sort = 0))
    add((; ie = 1, sort = 1))
    ax(1, 0)
    c(2, 1)
    bind(3, "forallE", 2, 2)
    bind(4, "forallE", 3, 0)
    ax(2, 4)
    c(5, 2)
    add((; ie = 6, bvar = 0))
    add((; ie = 7, bvar = 1))
    add((; ie = 8, app = (; fn = 5, arg = 6)))
    bind(9, "forallE", 3, 8)
    ax(3, 9)
    c(10, 3)
    add((; ie = 11, app = (; fn = 10, arg = 7)))
    bind(12, "forallE", 3, 9)
    bind(13, "lam", 3, 11)
    bind(14, "lam", 3, 13)
    add((; thm = (; name = 4, type = 12, value = 14, levelParams = Int[], all = [4])))
    exporttext() = join([HEADER; fixturejson.(records)], "\n")
    @test verdict(exporttext()) == 0
    records[8] = (; axiom = (; name = 1, type = 1, levelParams = Int[], isUnsafe = false))
    @test verdict(exporttext()) == 1
end

# f : (P → P) → P. Use the outermost bound variable below 4096 lambdas.
function deeplambdabinder(dom, body)
    return (; binderInfo = "default", name = 0, type = dom, body)
end

function deeplambdaprefix(n)
    rows = Any[]
    for (i, label) in enumerate(("P", "f", "example"))
        push!(rows, (; var"in" = i, str = (; pre = 0, str = label)))
    end
    prop = (; ie = 0, sort = 0)
    function ax(name, type)
        return (; axiom = (; name, type, levelParams = Int[], isUnsafe = false))
    end
    push!(rows, prop, ax(1, 0), (; ie = 1, var"const" = (; name = 1, us = Int[])))
    push!(rows, (; ie = 2, forallE = deeplambdabinder(1, 1)), (; ie = 3, forallE = deeplambdabinder(2, 1)))
    push!(rows, ax(2, 3), (; ie = 4, var"const" = (; name = 2, us = Int[])), (; ie = 5, bvar = n - 1))
    return rows
end

function deeplambdarows(bad)
    n = 4096
    rows = deeplambdaprefix(n)
    body = bad ? 0 : 5
    for i in 1:n
        lam = 4 + 2i
        push!(rows, (; ie = lam, lam = deeplambdabinder(1, body)), (; ie = lam + 1, app = (; fn = 4, arg = lam)))
        body = lam + 1
    end
    push!(rows, (; thm = (; name = 3, type = 1, value = body, levelParams = Int[], all = [3])))
    return rows
end

function deeplambdaexport(bad)
    return join([HEADER; fixturejson.(deeplambdarows(bad))], "\n")
end

@testset "deep lambda body obligations" begin
    @test verdict(deeplambdaexport(false)) == 0
    @test verdict(deeplambdaexport(true)) == 1
end

function chainrow!(rows, row)
    return push!(rows, fixturejson(row))
end
function chainaxiom!(rows, name, type)
    return chainrow!(rows, (; axiom = (; name, type, levelParams = Int[], isUnsafe = false)))
end
function chainconstant!(rows, ie, name)
    return chainrow!(rows, (; ie, var"const" = (; name, us = Int[])))
end

@testset "deep application checks its innermost argument" begin
    # P : Prop, f : P → P, h : P. Build f (f (... h)) with 8000 nodes.
    function chainprefix()
        rows = String[HEADER]
        for (i, s) in enumerate(("P", "f", "h", "result"))
            push!(rows, fixturejson((; var"in" = i, str = (; pre = 0, str = s))))
        end
        chainrow!(rows, (; ie = 0, sort = 0))
        chainaxiom!(rows, 1, 0)
        chainconstant!(rows, 1, 1)
        chainrow!(rows, (; ie = 2, forallE = (; binderInfo = "default", name = 0, type = 1, body = 1)))
        chainaxiom!(rows, 2, 2)
        chainconstant!(rows, 3, 2)
        chainaxiom!(rows, 3, 1)
        chainconstant!(rows, 4, 3)
        return rows
    end
    function chain(leaf)
        rows = chainprefix()
        function add(row)
            return push!(rows, fixturejson(row))
        end
        arg = leaf
        for ie in 5:8004
            add((; ie, app = (; fn = 3, arg)))
            arg = ie
        end
        add((; thm = (; name = 4, type = 1, value = arg, levelParams = Int[], all = [4])))
        return join(rows, "\n")
    end
    @test verdict(chain(4)) == 0
    @test verdict(chain(1)) == 1
end

# Even an argument erased from the codomain must be in scope and have the right type.
function checkdeepbound(index)
    x = Export()
    p, q, f, h = (name!(x, label) for label in ("P", "Q", "f", "h"))
    prop = esort!(x, 0)
    axiom!(x, p, prop)
    axiom!(x, q, prop)
    pc, qc = econst!(x, p), econst!(x, q)
    axiom!(x, f, epi!(x, pc, pc))
    ty, value = pc, eapp!(x, econst!(x, f), ebvar!(x, index))
    for depth in 1:70
        dom = depth == 70 ? pc : qc
        ty, value = epi!(x, dom, ty), elam!(x, dom, value)
    end
    thm!(x, h, ty, value)
    return verdict(x)
end

@testset "checked bound application arguments" begin
    @test checkdeepbound(69) == 0
    @test checkdeepbound(0) == 1
    @test checkdeepbound(70) == 1
end

# Names of the checked Init declarations in `nat-add-ble.ndjson`.
function natnames(lines)
    rows = lines[2:end]
    return (;
        nat = nameid(rows, "Nat"),
        zero = nameid(rows, "Nat", "zero"),
        succ = nameid(rows, "Nat", "succ"),
        add = nameid(rows, "Nat", "add"),
        ble = nameid(rows, "Nat", "ble"),
        bool = nameid(rows, "Bool"),
        btrue = nameid(rows, "Bool", "true"),
        bfalse = nameid(rows, "Bool", "false"),
    )
end

# Replace the definition of declaration `id` by one built from `build(export)`,
# which adds the expressions it needs and returns the new definition row.
function replacedef(lines, id, build)
    i = findrow(lines, "{\"def\":{\"all\":[$id]")
    y = Export(lines)
    row = build(y, parse(Int, match(r"\"type\":(\d+)", lines[i])[1]))
    rendered = [r isa AbstractString ? r : fixturejson(r) for r in y.rows[length(lines):end]]
    return [lines[1:(i - 1)]; rendered; fixturejson(row); lines[(i + 1):end]]
end
function fakedef(y, id, type, value)
    return (; def = (; all = [id], hints = "abbrev", levelParams = Int[], name = id, safety = "safe", type, value))
end

const NATLINES = fixturelines("nat-add-ble.ndjson")
const NAT = natnames(NATLINES)

# `fun _ _ => first` and `fun _ _ => Bool.true`, bodies different from the
# structural recursion of `Nat.add` and `Nat.ble`.
function fakeadd(y, type)
    return fakedef(y, NAT.add, type, elam!(y, econst!(y, NAT.nat), elam!(y, econst!(y, NAT.nat), ebvar!(y, 1))))
end
function fakeble(y, type)
    nat = econst!(y, NAT.nat)
    return fakedef(y, NAT.ble, type, elam!(y, nat, elam!(y, nat, econst!(y, NAT.btrue))))
end
const FAKEADD = replacedef(NATLINES, NAT.add, fakeadd)
const FAKEBLE = replacedef(NATLINES, NAT.ble, fakeble)

# Expression builders: functions of the export and the names of the Nat library.
function natlit(n)
    return (x, i) -> enat!(x, n)
end
function plus(a, b)
    return (x, i) -> eapp!(x, econst!(x, i.add), a(x, i), b(x, i))
end
function leq(a, b)
    return (x, i) -> eapp!(x, econst!(x, i.ble), a(x, i), b(x, i))
end
function succ(a)
    return (x, i) -> eapp!(x, econst!(x, i.succ), a(x, i))
end
function zero()
    return (x, i) -> econst!(x, i.zero)
end
function symbol(s)
    return (x, i) -> i[s]
end
function boolean(b)
    return (x, i) -> econst!(x, b ? i.btrue : i.bfalse)
end

# An export extending `lines` with `P : D → Prop`, `h : P left` and
# `thm t : P right := h`, where D is Nat or Bool. It also provides the Nat
# constants x and y. `setup(export, names)` may add more declarations.
function conversion(lines, domain, left, right; setup = (x, i) -> (;))
    x = Export(lines)
    names = merge(natnames(lines), (;))
    nat = econst!(x, names.nat)
    vx, vy = name!(x, "x"), name!(x, "y")
    axiom!(x, vx, nat)
    axiom!(x, vy, nat)
    ids = merge(names, (; x = econst!(x, vx), y = econst!(x, vy)))
    ids = merge(ids, setup(x, ids))
    P, h, t = name!(x, "P"), name!(x, "h"), name!(x, "t")
    dom = domain == :nat ? nat : econst!(x, names.bool)
    axiom!(x, P, epi!(x, dom, esort!(x, 0)))
    Pc = econst!(x, P)
    axiom!(x, h, eapp!(x, Pc, left(x, ids)))
    thm!(x, t, eapp!(x, Pc, right(x, ids)), econst!(x, h))
    return x
end
function equal(lines, a, b; domain = :nat, kw...)
    return verdict(conversion(lines, domain, a, b; kw...))
end

@testset "natural-number arithmetic" begin
    @test verdict(exporttext(Export(NATLINES))) == 0
    @test verdict(exporttext(Export(FAKEADD))) == 1
    @test verdict(exporttext(Export(FAKEBLE))) == 1
    eq(a, b; kw...) = equal(NATLINES, a, b; kw...)
    @test eq(natlit(5), plus(natlit(2), natlit(3))) == 0
    @test eq(natlit(6), plus(natlit(2), natlit(3))) == 1
    @test eq(natlit(0), zero()) == 0
    @test eq(natlit(5), succ(natlit(4))) == 0
    @test eq(succ(natlit(4)), natlit(6)) == 1
    @test eq(natlit(1), succ(zero())) == 0
    # Exact arithmetic at the machine-word boundary.
    word = typemax(UInt64)
    @test eq(natlit(big(2)^64), plus(natlit(word), natlit(1))) == 0
    @test eq(natlit(big(2)^64 - 1), plus(natlit(word), natlit(1))) == 1
    @test eq(natlit(big(2)^65 - 2), plus(natlit(word), natlit(word))) == 0
    @test eq(natlit(big(2)^128), plus(natlit(big(2)^127), natlit(big(2)^127))) == 0
    @test eq(natlit(word), plus(natlit(word - 1), natlit(1))) == 0
    @test eq(boolean(false), leq(natlit(big(2)^64), natlit(word)); domain = :bool) == 0
    @test eq(boolean(true), leq(natlit(word), natlit(big(2)^64)); domain = :bool) == 0
    @test eq(boolean(true), leq(natlit(big(2)^64), natlit(word)); domain = :bool) == 1
    # Comparisons.
    @test eq(boolean(true), leq(natlit(3), natlit(100)); domain = :bool) == 0
    @test eq(boolean(false), leq(natlit(100), natlit(3)); domain = :bool) == 0
    @test eq(boolean(true), leq(natlit(100), natlit(3)); domain = :bool) == 1
    @test eq(boolean(true), leq(natlit(3), natlit(3)); domain = :bool) == 0
    # A deep closed sum is evaluated without recursion limits.
    function chain(n, start = natlit(1))
        return (x, i) -> foldl((acc, _) -> eapp!(x, econst!(x, i.add), acc, enat!(x, 1)), 1:n; init = start(x, i))
    end
    @test eq(natlit(2049), chain(2048)) == 0
    @test eq(natlit(2050), chain(2048)) == 1
    @test eq(natlit(2048 + 7), chain(2048, plus(natlit(3), natlit(4)))) == 0
end

@testset "conversion of left-associated applications" begin
    function sumchain(term, base = symbol(:x))
        return function (x, ids)
            value = base(x, ids)
            head = econst!(x, ids.add)
            for _ in 1:1024
                value = eapp!(x, head, value, term(x, ids))
            end
            return value
        end
    end
    left = sumchain(natlit(1))
    @test equal(NATLINES, left, sumchain(succ(zero()))) == 0
    @test equal(NATLINES, left, sumchain(natlit(2))) == 1
    @test equal(NATLINES, left, sumchain(natlit(1), symbol(:y))) == 1
end

@testset "natural-number offsets over a symbolic base" begin
    eq(a, b; kw...) = equal(NATLINES, a, b; kw...)
    x, y = symbol(:x), symbol(:y)
    @test eq(plus(plus(x, natlit(1)), natlit(2)), plus(x, natlit(3))) == 0
    @test eq(plus(plus(x, natlit(1)), natlit(2)), plus(x, natlit(4))) == 1
    @test eq(plus(x, natlit(1)), plus(y, natlit(1))) == 1
    @test eq(plus(x, natlit(4097)), plus(x, natlit(4097))) == 0
    @test eq(plus(x, natlit(4097)), plus(x, natlit(4098))) == 1
    @test eq(succ(plus(x, natlit(2047))), plus(x, natlit(2048))) == 0
    @test eq(succ(plus(x, natlit(2047))), plus(x, natlit(2049))) == 1
    @test eq(plus(x, natlit(0)), x) == 0
    @test eq(plus(natlit(0), x), x) == 1
    # Successors cancel in comparisons against literals.
    big32 = natlit(2^32)
    cancelled(k) = leq(natlit(2^32 - k), x)
    @test eq(leq(big32, plus(x, natlit(2048))), cancelled(2048); domain = :bool) == 0
    @test eq(leq(plus(x, natlit(2048)), natlit(2048)), leq(x, natlit(0)); domain = :bool) == 0
    @test eq(leq(plus(x, natlit(2048)), natlit(2048)), leq(x, natlit(1)); domain = :bool) == 1
    @test eq(leq(natlit(10), plus(x, natlit(20))), boolean(true); domain = :bool) == 0
    @test eq(leq(natlit(10), plus(x, natlit(20))), boolean(false); domain = :bool) == 1
    # Forward and backward comparison order is kept.
    @test eq(leq(plus(x, natlit(5)), natlit(4096)), leq(x, natlit(4091)); domain = :bool) == 0
    @test eq(leq(natlit(4096), plus(x, natlit(5))), leq(natlit(4091), x); domain = :bool) == 0
    @test eq(leq(natlit(4096), plus(x, natlit(5))), leq(x, natlit(4091)); domain = :bool) == 1
end

@testset "primitive arithmetic needs the checked definition" begin
    # Reserved names must satisfy the equations. Under ordinary names the
    # same functions still compute by unfolding, including on open inputs.
    function ordinary(lines, a, b; domain = :nat)
        text = exporttext(conversion(lines, domain, a, b))
        return verdict(replace(text, "\"add\"" => "\"first\"", "\"ble\"" => "\"alwaysTrue\""))
    end
    @test ordinary(FAKEADD, natlit(1), plus(natlit(1), natlit(2))) == 0
    @test ordinary(FAKEADD, natlit(3), plus(natlit(1), natlit(2))) == 1
    @test ordinary(FAKEADD, symbol(:x), plus(symbol(:x), symbol(:y))) == 0
    @test ordinary(FAKEADD, natlit(0), plus(natlit(0), natlit(5))) == 0
    @test ordinary(FAKEADD, natlit(5), plus(natlit(0), natlit(5))) == 1
    @test ordinary(FAKEBLE, boolean(true), leq(natlit(5), natlit(3)); domain = :bool) == 0
    @test ordinary(FAKEBLE, boolean(false), leq(natlit(5), natlit(3)); domain = :bool) == 1
    @test ordinary(FAKEBLE, boolean(true), leq(symbol(:x), symbol(:y)); domain = :bool) == 0
    @test equal(NATLINES, boolean(false), leq(natlit(5), natlit(3)); domain = :bool) == 0
    # Deep chains through the same definitions.
    chain(n) = (x, i) -> foldl((acc, _) -> eapp!(x, econst!(x, i.add), acc, enat!(x, 1)), 1:n; init = enat!(x, 1))
    @test ordinary(FAKEADD, natlit(1), chain(300)) == 0
    @test ordinary(FAKEADD, natlit(301), chain(300)) == 1
end

# Lambdas over `n` natural numbers returning the one bound at index `k`,
# applied to 1, 2, ..., n.
function selecting(n, k)
    return (x, i) -> begin
        body = ebvar!(x, k)
        nat = econst!(x, i.nat)
        for _ in 1:n
            body = elam!(x, nat, body)
        end
        foldl((f, a) -> eapp!(x, f, enat!(x, a)), 1:n; init = body)
    end
end

@testset "bound variables beyond the capture mask" begin
    for n in (70, 160), k in (0, 1, 62, 63, 64, 65, n - 1)
        @test equal(NATLINES, natlit(n - k), selecting(n, k)) == 0
        @test equal(NATLINES, natlit(n - k + 1), selecting(n, k)) == 1
    end
end

# `g : Nat → ... → Nat` with n arguments; `g 1 ... n` built twice, the second
# time with the argument at `position` replaced by `other`.
function wide(n, position, other)
    function setup(x, i)
        nat, g = i.nat, name!(x, "g")
        type = foldl((body, _) -> epi!(x, econst!(x, nat), body), 1:n; init = econst!(x, nat))
        axiom!(x, g, type)
        return (; g = econst!(x, g))
    end
    function spine(skip)
        return (x, i) -> foldl((f, a) -> eapp!(x, f, enat!(x, a == skip ? other : a)), 1:n; init = i.g)
    end
    return equal(NATLINES, spine(0), spine(position); setup)
end

@testset "wide application spines" begin
    for n in (1, 2, 32, 33, 1024)
        @test wide(n, 0, 0) == 0
        @test wide(n, 1, 7777) == 1
        @test wide(n, n, 7777) == 1
        @test wide(n, (n + 1) ÷ 2, 7777) == 1
    end
end

# The same open lambda is reused under different binders. Its free variable
# must be read from the correct environment on every use.
function capturetheorems!(x, Pc, Rc, h, t, ac, bc, wrong)
    # (λ x => λ y => x) a b and (λ y => λ x => y) b a.
    shared = elam!(x, Pc, ebvar!(x, 1))
    outer = elam!(x, Pc, shared)
    first = eapp!(x, outer, ac, bc)
    second = eapp!(x, outer, bc, ac)
    htype = eapp!(x, Rc, first)
    value = econst!(x, h)
    aux = name!(x, "aux")
    thm!(x, aux, htype, value)
    return thm!(x, t, eapp!(x, Rc, wrong ? second : first), econst!(x, aux))
end

function capturecase(wrong)
    x = Export()
    P, a, b, R, h, t = (name!(x, s) for s in ("P", "a", "b", "R", "h", "t"))
    one = lsucc!(x, 0)
    prop = esort!(x, 0)
    type = esort!(x, one)
    axiom!(x, P, type)
    Pc = econst!(x, P)
    axiom!(x, a, Pc)
    axiom!(x, b, Pc)
    ac, bc = econst!(x, a), econst!(x, b)
    axiom!(x, R, epi!(x, Pc, prop))
    Rc = econst!(x, R)
    axiom!(x, h, eapp!(x, Rc, ac))
    capturetheorems!(x, Pc, Rc, h, t, ac, bc, wrong)
    return x
end

@testset "open expressions under distinct binders" begin
    @test verdict(capturecase(false)) == 0
    @test verdict(capturecase(true)) == 1
end

# A closed Pi is used at two universe substitutions in the same declaration.
function substitutioncase(wrong)
    x = Export()
    u, W, T, a, b = (name!(x, s) for s in ("u", "W", "T", "a", "b"))
    lu, one = lparam!(x, u), lsucc!(x, 0)
    su, s0, s1 = esort!(x, lu), esort!(x, 0), esort!(x, one)
    # W.{u} : Sort (u+1) := (Sort u -> Sort u)
    wtype = esort!(x, lsucc!(x, lu))
    wbody = epi!(x, su, su)
    def!(x, W, wtype, wbody; params = [u])
    # A W instance occurs as both a domain and the type of an identity.
    w0, w1 = econst!(x, W, [0]), econst!(x, W, [one])
    def!(x, a, w0, elam!(x, s0, ebvar!(x, 0)))
    def!(x, b, w1, elam!(x, wrong ? s0 : s1, ebvar!(x, 0)))
    # A further declaration makes the two instances occur together.
    axiom!(x, T, epi!(x, w0, epi!(x, w1, s0)))
    return x
end

@testset "closed Pi under different universe substitutions" begin
    @test verdict(substitutioncase(false)) == 0
    @test verdict(substitutioncase(true)) == 1
end

# Check nested and mutual recursor metadata on real exports. The mutation is
# confined to the first occurrence of `field` within the selected section.
function tamperfield(row, section, field, delta)
    start = findfirst("\"$section\":[", row)
    if start === nothing
        error("missing $section")
    end
    r = findnext(Regex("\\\"$field\\\":(\\d+)"), row, last(start))
    if r === nothing
        error("missing $field")
    end
    old = row[r]
    n = parse(Int, split(old, ':')[2])
    return row[1:(first(r) - 1)] * "\"$field\":$(n + delta)" * row[(last(r) + 1):end]
end

@testset "parameterized nested recursors" begin
    rows = fixturelines("param-tree.ndjson")
    @test verdict(join(rows, "\n")) == 0
    isinductive(r) = startswith(r, "{\"inductive\":") && occursin("\"numNested\":1", r)
    i = only(findall(isinductive, rows))
    rows[i] = tamperfield(rows[i], "recs", "numParams", -1)
    @test verdict(join(rows, "\n")) == 1
end

@testset "inductive index telescope behind a definition" begin
    rows = fixturelines("indexed-alias.ndjson")
    @test verdict(join(rows, "\n")) == 0
    i = only(findall(startswith("{\"inductive\":"), rows))
    rows[i] = tamperfield(rows[i], "types", "numIndices", 1)
    @test verdict(join(rows, "\n")) == 1
end

@testset "mutual recursors with nested containers and indices" begin
    rows = fixturelines("mutual-tree.ndjson")
    @test verdict(join(rows, "\n")) == 0
    ismutual(r) = startswith(r, "{\"inductive\":") && occursin(r"\"types\":\[\{[^}]*\},\{", r)
    groups = findall(ismutual, rows)
    @test length(groups) == 2
    for i in groups
        bad = copy(rows)
        bad[i] = tamperfield(rows[i], "recs", "numMotives", -1)
        @test verdict(join(bad, "\n")) == 1
    end
end

@testset "list definitions and recursors" begin
    lines = fixturelines("list-rules.ndjson")
    @test verdict(join(lines, "\n")) == 0
    # Renaming unrelated checked bodies to primitive-like names must not make
    # them behave differently; no name alone certifies a reduction rule.
    renamed = replace(join(lines, "\n"), "kernelTestEmpty" => "map", "kernelTestInit" => "foldr")
    @test verdict(renamed) == 0
end

function swaprhs(m)
    if m == "\"rhs\":39"
        return "\"rhs\":55"
    end
    return "\"rhs\":39"
end

@testset "recursor type and rule bodies are checked" begin
    rows = fixturelines("list-rules.ndjson")
    islistgroup(r) = occursin("\"recs\":[{\"all\":[1]", r)
    i = only(findall(islistgroup, rows))
    @test verdict(join(rows, "\n")) == 0
    # A recursor type that is not the expected shape is still checked as a value.
    bad = copy(rows)
    bad[i] = replace(rows[i], r"(\"recs\":\[.*?\"type\":)35" => s"\g<1>34"; count = 1)
    @test bad[i] != rows[i]
    @test verdict(join(bad, "\n")) == 1
    # Swapping two rule bodies fails the syntactic shape and the value check.
    swapped = copy(rows)
    swapped[i] = replace(rows[i], r"\"rhs\":(39|55)" => swaprhs)
    @test swapped[i] != rows[i]
    @test verdict(join(swapped, "\n")) == 1
end

# A Lean 4.34.1 proof that needs delta reduction of a theorem.
@testset "legacy theorem body reduction" begin
    text = read(joinpath(@__DIR__, "fixtures", "legacy-indexed-elimination.ndjson"), String)
    @test verdict(text) == 0
    row = "{\"thm\":{\"all\":[56],"
    @test count(row, text) == 1
    @test verdict(replace(text, row => "{\"opaque\":{\"all\":[56],\"isUnsafe\":false,")) == 1
end

@testset "theorem transparency follows the export kernel" begin
    x = Export()
    P, h, t = (name!(x, s) for s in ("P", "h", "t"))
    axiom!(x, P, esort!(x, 0))
    Pc = econst!(x, P)
    axiom!(x, h, Pc)
    thm!(x, t, Pc, econst!(x, h))
    for modern in (false, true)
        text = replace(exporttext(x), "3.1.0" => (modern ? "3.2.0" : "3.1.0"))
        e = K.readexport(K.checkgroup!, IOBuffer(text))
        @test (e.declarations[K.name(e, t)].body == 0) == modern
    end
end

@testset "theorem bodies are verified" begin
    x = Export()
    P, p, a, b = (name!(x, s) for s in ("P", "p", "a", "b"))
    axiom!(x, P, esort!(x, 0))
    Pc = econst!(x, P)
    axiom!(x, p, Pc)
    thm!(x, a, Pc, econst!(x, p))
    thm!(x, b, Pc, econst!(x, a))
    good = exporttext(x)
    bad = replace(good, "\"value\":$(x.exprs - 1)" => "\"value\":$Pc"; count = 1)
    @test good != bad
    @test verdict(good) == 0
    @test verdict(bad) == 1
end

# List indexing must use the checked implementation, including the fallback.
function listindexcase(operation, index, expected)
    lines = fixturelines("list-rules.ndjson")
    names = lines[2:end]
    x = Export(lines)
    Nat = econst!(x, nameid(names, "Nat"))
    nil = eapp!(x, econst!(x, nameid(names, "List", "nil"), [0]), Nat)
    cons = econst!(x, nameid(names, "List", "cons"), [0])
    xs = eapp!(x, cons, Nat, enat!(x, 4), eapp!(x, cons, Nat, enat!(x, 9), nil))
    f = econst!(x, nameid(names, "List", operation), [0])
    result = eapp!(x, f, Nat, enat!(x, 17), xs, enat!(x, index))
    P, h, t = name!(x, "P"), name!(x, "h"), name!(x, "t")
    axiom!(x, P, epi!(x, Nat, esort!(x, 0)))
    Pc = econst!(x, P)
    axiom!(x, h, eapp!(x, Pc, enat!(x, expected)))
    thm!(x, t, eapp!(x, Pc, result), econst!(x, h))
    return verdict(x)
end

@testset "list indexing follows the checked body" begin
    @test listindexcase("kernelTestIndex", 0, 4) == 0
    @test listindexcase("kernelTestIndex", 1, 9) == 0
    @test listindexcase("kernelTestIndex", 3, 17) == 0
    @test listindexcase("kernelTestIndex", 1, 17) == 1
    @test listindexcase("kernelTestDefault", 0, 17) == 0
    @test listindexcase("kernelTestDefault", 0, 4) == 1
end

# Fingerprints cover transitive dependencies, not just their names.
function dependentfingerprint(dependency)
    x = Export()
    A, B = name!(x, "A"), name!(x, "B")
    one = lsucc!(x, 0)
    p, q = esort!(x, 0), esort!(x, one)
    axiom!(x, A, dependency == 0 ? p : q)
    axiom!(x, B, econst!(x, A))
    hashes = String[]
    K.readexport(IOBuffer(exporttext(x))) do e, kind, d
        K.checkdecl!(e, kind, d)
        ids = K.groupnames(e, kind, d)
        hash = K.fingerprint(e, kind, d, ids)
        e.fingerprints[only(ids)] = hash
        return push!(hashes, hash)
    end
    return last(hashes)
end

@testset "arithmetic fingerprints include dependencies" begin
    @test dependentfingerprint(0) != dependentfingerprint(1)
end

# These compact exports encode past soundness failures. Fixtures are not part of the explicit precompile workload.
@testset "proofs, projections, recursors and cache contexts" begin
    good = (
        "104_proofIrrelevance",
        "106_proofIrrelevanceWhnf",
        "107_proofIrrelevanceUnderBinder",
        "098_projRed",
        "discarded-argument-match",
    )
    bad = (
        "105_proofIrrelevanceBad",
        "056_reduceCtorType.mk",
        "proj-of-param-prop",
        "eta-ctor-alias",
        "rec-rule-wrong-arg",
        "open-term-cache-context",
    )
    for name in good
        @test verdict(read(joinpath(@__DIR__, "fixtures", "regression-$name.ndjson"), String)) == 0
    end
    for name in bad
        @test verdict(read(joinpath(@__DIR__, "fixtures", "regression-$name.ndjson"), String)) == 1
    end
end

# Lean 4.36.0: leanexport Init -- Int.add Int.sub Int.neg Int.mul
# This is the dependency-closed export of Lean's Init arithmetic definitions.
# Compare two explicitly constructed values of Int in a dependent type.
function integercase(op, a, b, expected)
    lines = fixturelines("integer-primitives.ndjson")
    names = lines[2:end]
    x = Export(lines)
    int = econst!(x, nameid(names, "Int"))
    function ctor(n)
        return eapp!(x, econst!(x, nameid(names, "Int", n < 0 ? "negSucc" : "ofNat")), enat!(x, n < 0 ? -n - 1 : n))
    end
    fn = econst!(x, nameid(names, "Int", op))
    result = op == "neg" ? eapp!(x, fn, ctor(a)) : eapp!(x, fn, ctor(a), ctor(b))
    P, h, t = name!(x, "integerTestP"), name!(x, "integerTestH"), name!(x, "integerTestT")
    axiom!(x, P, epi!(x, int, esort!(x, 0)))
    pc = econst!(x, P)
    axiom!(x, h, eapp!(x, pc, ctor(expected)))
    thm!(x, t, eapp!(x, pc, result), econst!(x, h))
    return verdict(x)
end

@testset "signed constructor arithmetic" begin
    @test integercase("add", -7, 7, 0) == 0
    @test integercase("sub", 1, 7, -6) == 0
    @test integercase("neg", -7, 0, 7) == 0
    @test integercase("mul", -7, -3, 21) == 0
    @test integercase("mul", -7, 3, -21) == 0
    @test integercase("add", -7, 7, 1) == 1
end

# Compare pairs, or fields projected from pairs, in a dependent proposition.
function pairexport(left, right; projected = false)
    lines = fixturelines("mutual-tree.ndjson")
    names = lines[2:end]
    x = Export(lines)
    nat = econst!(x, nameid(names, "Nat"))
    prodname = nameid(names, "Prod")
    prod = eapp!(x, econst!(x, prodname, [0, 0]), nat, nat)
    mk = econst!(x, nameid(names, "Prod", "mk"), [0, 0])
    function pair(v)
        return eapp!(x, mk, nat, nat, enat!(x, v[1]), enat!(x, v[2]))
    end
    function select(v)
        return projected ? eproj!(x, prodname, pair(v), 0) : pair(v)
    end
    return pairtheorem!(x, projected ? nat : prod, select(left), select(right))
end

# `P right` proved by the axiom `h : P left`, for `P : domain → Prop`.
function pairtheorem!(x, domain, left, right)
    P, h, t = name!(x, "pairTestP"), name!(x, "pairTestH"), name!(x, "pairTestT")
    axiom!(x, P, epi!(x, domain, esort!(x, 0)))
    pc = econst!(x, P)
    axiom!(x, h, eapp!(x, pc, left))
    thm!(x, t, eapp!(x, pc, right), econst!(x, h))
    return x
end
function paircase(left, right; projected = false)
    return verdict(pairexport(left, right; projected))
end

@testset "constructor data fields and projections" begin
    @test paircase((4, 9), (4, 9)) == 0
    @test paircase((4, 9), (5, 9)) == 1
    @test paircase((4, 9), (4, 8)) == 1
    @test paircase((4, 9), (4, 8); projected = true) == 0
    @test paircase((4, 9), (5, 9); projected = true) == 1
end

@testset "projection through a reducible constructor telescope" begin
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 10000
    node(n) = (K.addnode!(e, length(e.nodes), n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm, K.ZERO))
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = node(K.Node(K.SortTerm, one))
    box, ctor, alias = Int32[2, 3, 4]
    boxnode = node(K.Node(K.ConstTerm, box, 1))
    refalias = node(K.Node(K.ConstTerm, alias, 1))
    firstfield = node(K.Node(K.Bound, 0))
    pi(a, b) = node(K.Node(K.Pi, a, b))
    ty = pi(type, pi(firstfield, boxnode))
    e.declarations[box] = K.Declaration(e.paramsid, type, 0)
    e.declarations[alias] = K.Declaration(e.paramsid, type, ty, 1)
    e.declarations[ctor] = K.Declaration(e.paramsid, refalias, 0)
    e.structures[box] = K.StructInfo(ctor, 0, 2, false, false, false, true, true)
    family = K.mkconst(e, box, Int32[])
    major = K.mkvar(e, 0, family)
    @test K.issort(e, K.projtype(e, box, Int32(0), major))
    t = K.projtype(e, box, Int32(1), major)
    @test (K.isproj(e, t) && K.projsource(e, t) == major && K.projindex(e, t) == 0)
end

# Generated from DeepProjection.lean and DeepProjectionProof.lean with
# Lean 4.36.0: leanexport DeepProjectionProof -- deepProjectionTest.
@testset "deep independent proposition projection" begin
    path = joinpath(@__DIR__, "fixtures", "regression-deep-projection.ndjson")
    @test verdict(read(path, String)) == 0
end

@testset "projection past data and deep binders" begin
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 100000
    node(n) = (K.addnode!(e, length(e.nodes), n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm, K.ZERO))
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = node(K.Node(K.SortTerm, one))
    pi(a, b) = node(K.Node(K.Pi, a, b))
    bound(i) = node(K.Node(K.Bound, i))
    box, ctor = Int32[2, 3]
    family = node(K.Node(K.ConstTerm, box, 1))
    deep = bound(66)
    for _ in 1:65
        deep = pi(prop, deep)
    end
    # The proof field reads P but not the preceding data field X.
    body = pi(deep, node(K.Node(K.App, family, bound(2))))
    e.declarations[box] = K.Declaration(e.paramsid, pi(prop, prop), 0)
    e.declarations[ctor] = K.Declaration(e.paramsid, pi(prop, pi(type, body)), 0)
    e.structures[box] = K.StructInfo(ctor, 1, 2, false, false, false, true, true)
    param = K.mkvar(e, 0, K.mksort(e, K.ZERO))
    ty = K.applyval(e, K.mkconst(e, box, K.NOLEVELS), param)
    field = K.projtype(e, box, Int32(1), K.mkvar(e, 1, ty))
    @test (K.isbinder(e, field) && K.valuesort(e, field) == K.ZERO)
    # A proof field that actually depends on X may not be projected past it.
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 100000
    prop = node(K.Node(K.SortTerm, K.ZERO))
    type = node(K.Node(K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO)))
    family = node(K.Node(K.ConstTerm, box, 1))
    predicate = pi(type, prop)
    dependent = node(K.Node(K.App, bound(1), bound(0)))
    body = pi(dependent, node(K.Node(K.App, family, bound(2))))
    e.declarations[box] = K.Declaration(e.paramsid, pi(predicate, prop), 0)
    e.declarations[ctor] = K.Declaration(e.paramsid, pi(predicate, pi(type, body)), 0)
    e.structures[box] = K.StructInfo(ctor, 1, 2, false, false, false, true, true)
    predty = K.evaluate(e, predicate, K.EMPTY, K.IDSUB)
    ty = K.applyval(e, K.mkconst(e, box, K.NOLEVELS), K.mkvar(e, 0, predty))
    @test_throws K.Verdict K.projtype(e, box, Int32(1), K.mkvar(e, 1, ty))
end

@testset "failed argument probes do not taint conversion" begin
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 10000
    node(n) = (K.addnode!(e, length(e.nodes), n); Int32(length(e.nodes)))
    prop = node(K.Node(K.SortTerm, K.ZERO))
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = node(K.Node(K.SortTerm, one))
    arrow = node(K.Node(K.Pi, prop, type))
    # The body reads its argument but reduces to a constant, so arguments differ yet the applications agree.
    ignored = node(K.Node(K.Lam, prop, prop))
    body = node(K.Node(K.Lam, prop, node(K.Node(K.App, ignored, node(K.Node(K.Bound, 0))))))
    id = Int32(2)
    e.declarations[id] = K.Declaration(e.paramsid, arrow, body, 1)
    f = K.mkconst(e, id, Int32[])
    dom = K.mksort(e, K.ZERO)
    a, b = K.mkvar(e, 0, dom), K.mkvar(e, 1, dom)
    left, right = K.applyval(e, f, a), K.applyval(e, f, b)
    @test !K.probeargs(e, left, right)
    @test K.defeq(e, left, right)
    @test K.defeq(e, right, left)
    @test e.probefuel == -1
end

# A proof argument is skipped for its type alone, so every argument its domain reads must be compared too.
function skipenv()
    e = K.ExportEnv()
    K.enterparams!(e, K.NOLEVELS)
    e.fuel = 10000
    return e
end
function addnode!(e, tag, a, b = 0)
    K.addnode!(e, length(e.nodes), K.Node(tag, a, b))
    return Int32(length(e.nodes))
end
include("nat_recursion.jl")
@testset "Pi parameters of nested containers" begin
    e = skipenv()
    nat = addnode!(e, K.ConstTerm, 7, 1)
    tree = addnode!(e, K.ConstTerm, 8, 1)
    family = K.evaluate(e, tree, K.EMPTY, K.IDSUB)
    families, ids = [family], Int32[8]
    accepts(v) = K.containerparameter(e, v, K.Value[], families, ids)
    function arrow(dom, body, env = K.EMPTY)
        return K.evaluate(e, addnode!(e, K.Pi, dom, body), env, K.IDSUB)
    end
    @test accepts(arrow(nat, tree))
    @test !accepts(arrow(tree, nat))
    type = addnode!(e, K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO))
    @test accepts(arrow(type, addnode!(e, K.Bound, 0)))
    localtype = K.mkvar(e, 0, K.evaluate(e, type, K.EMPTY, K.IDSUB))
    captured = arrow(nat, addnode!(e, K.Bound, 1), K.pushenv(e, K.EMPTY, localtype))
    @test !accepts(captured)
    @test K.containerparameter(e, captured, [localtype], families, ids)
end
@testset "widening the caches preserves the store" begin
    e = skipenv()
    id = addnode!(e, K.ConstTerm, 7, 1)
    value() = K.evaluate(e, id, K.EMPTY, K.IDSUB)
    before = value()
    oldopen = K.capacity(e.open)
    @test K.constname(e, before) == 7
    K.widencaches!(e)
    @test K.capacity(e.open) > oldopen
    @test value() == before
    @test K.constname(e, value()) == 7
    K.emptystore!(e)
    @test K.constname(e, value()) == 7
end
@testset "first and repeated instantiations of a dependent Pi" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    type = addnode!(e, K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO))
    x = addnode!(e, K.Bound, 0)
    arrow = addnode!(e, K.Pi, x, addnode!(e, K.Bound, 1))
    ft = addnode!(e, K.Pi, type, arrow)
    pi = K.evaluate(e, ft, K.EMPTY, K.IDSUB)
    p = K.evaluate(e, prop, K.EMPTY, K.IDSUB)
    var = K.mkvar(e, 0, p)
    env = K.pushenv(e, K.EMPTY, var)
    push!(e.exprstack, x)
    push!(e.exprstack, prop)
    run() = K.consumeargs(e, pi, 2, 0, env, K.IDSUB, true)
    @test run() == p
    @test !K.coldpi(e, pi, p)
    @test run() == p
    @test K.ispi(e, K.instpi(e, pi, p))
    @test run() == p
    # A successful first application must never suppress a later domain check.
    bad = K.pushenv(e, K.EMPTY, K.mkvar(e, 1, K.mksort(e, e.nodes[type].a)))
    @test_throws K.Verdict K.consumeargs(e, pi, 2, 0, bad, K.IDSUB, true)
end

@testset "supports beyond the packed field stay exact" begin
    e = K.ExportEnv()
    deep = addnode!(e, K.Bound, 20_000)
    near = addnode!(e, K.Bound, 3)
    fn = addnode!(e, K.App, deep, near)
    app = addnode!(e, K.App, fn, near)
    lam = addnode!(e, K.Lam, near, app)
    @test K.exprfacts(e, deep).support == 20_001
    @test K.exprfacts(e, app).support == 20_001
    @test K.exprfacts(e, lam).support == 20_000
    @test K.exprfacts(e, near).support == 4
    @test K.usecount(e.nodes[fn]) == 1
    @test K.nodesupport(e.nodes[fn]) == K.SUPPORT_SATURATED
end

@testset "shared partial applications keep the suffix in source order" begin
    e = K.ExportEnv()
    head = addnode!(e, K.Bound, 0)
    x = addnode!(e, K.Bound, 1)
    prefix = addnode!(e, K.App, addnode!(e, K.App, head, x), head)
    a = addnode!(e, K.App, prefix, x)
    @test K.usecount(e.nodes[prefix]) == 1
    b = addnode!(e, K.App, prefix, head)
    root = addnode!(e, K.App, a, head)
    @test K.usecount(e.nodes[prefix]) == 2
    @test first(K.collectargs!(e, root)) == prefix
    @test e.exprstack[1] == head
    @test e.exprstack[2] == x
    @test length(e.exprstack) == 2
    @test first(K.collectargs!(e, b)) == prefix
    @test e.exprstack[3] == head
    @test sizeof(K.Node) == 16
end

@testset "a cached prefix never discharges the remaining argument" begin
    e = K.ExportEnv()
    e.fuel = 100_000
    prop = addnode!(e, K.SortTerm, K.ZERO)
    arrow = prop
    for _ in 1:3
        arrow = addnode!(e, K.Pi, prop, arrow)
    end
    sort = K.mksort(e, K.ZERO)
    f = K.mkvar(e, 0, K.evaluate(e, arrow, K.EMPTY, K.IDSUB))
    x = K.mkvar(e, 1, sort)
    env = K.pushenv(e, K.pushenv(e, K.EMPTY, x), f)
    fn, arg = addnode!(e, K.Bound, 0), addnode!(e, K.Bound, 1)
    prefix = addnode!(e, K.App, addnode!(e, K.App, fn, arg), arg)
    good = addnode!(e, K.App, prefix, arg)
    bad = addnode!(e, K.App, prefix, fn)
    @test K.infer(e, good, env, K.IDSUB, true) == sort
    @test K.infer(e, bad, env, K.IDSUB, false) == sort
    @test_throws K.Verdict K.infer(e, bad, env, K.IDSUB, true)
end

@testset "direct-mapped slots keep only the latest key" begin
    t = K.Table{K.ScopeSlot}(8)
    first = UInt64(1)
    second = UInt64(2)
    h = K.scopehash(first) & t.mask
    while (K.scopehash(second) & t.mask) != h
        second += 1
    end
    K.storekey!(t, first, 17)
    K.storekey!(t, second, 19)
    @test K.fetchkey(t, first) == 0
    @test K.fetchkey(t, second) == 19
    K.release!(t)
end

@testset "closed memo belongs to exactly one store generation" begin
    e = K.ExportEnv()
    id = addnode!(e, K.ConstTerm, 7, 1)
    value(env) = K.evaluate(env, id, K.EMPTY, K.IDSUB)
    original = value(e)
    @test K.constname(e, original) == 7
    @test value(e) == original
    K.withscratch(e) do scratch
        v = value(scratch)
        @test v != original
        @test K.constname(scratch, v) == 7
    end
    @test value(e) == original
    K.emptystore!(e)
    @test K.constname(e, value(e)) == 7
end

@testset "short constant spines share the ordinary interner" begin
    e = skipenv()
    f = addnode!(e, K.ConstTerm, 7, 1)
    prop = addnode!(e, K.SortTerm, K.ZERO)
    arg = addnode!(e, K.Bound, 0)
    one = addnode!(e, K.App, f, prop)
    two = addnode!(e, K.App, one, arg)
    head = K.evaluate(e, f, K.EMPTY, K.IDSUB)
    p = K.mksort(e, K.ZERO)
    x = K.mkvar(e, 0, p)
    env = K.pushenv(e, K.EMPTY, x)
    push!(e.stack, p)
    a = K.evaluate(e, one, env, K.IDSUB)
    @test K.apply(e, head, (p,)) == a
    @test !K.isopen(e, a)
    b = K.apply(e, head, (p, x))
    @test K.evaluate(e, two, env, K.IDSUB) == b
    @test K.isopen(e, b)
    @test K.applyval(e, a, x) == b
    @test K.constspine(e, head, (x, p)) != b
    @test K.constspine(e, head, (p, p)) != b
    @test length(e.stack) == 1
    @test e.stack[1] == p
end

@testset "single-argument redex checks the domain and preserves both stacks" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    bound = addnode!(e, K.Bound, 0)
    identity = addnode!(e, K.Lam, prop, bound)
    good = addnode!(e, K.App, identity, bound)
    bad = addnode!(e, K.App, identity, prop)
    p = K.mksort(e, K.ZERO)
    x = K.mkvar(e, 0, p)
    env = K.pushenv(e, K.EMPTY, x)
    push!(e.exprstack, prop)
    @test K.infer(e, good, env, K.IDSUB, true) == p
    @test K.evaluate(e, good, env, K.IDSUB) == x
    @test length(e.exprstack) == 1
    @test e.exprstack[1] == prop
    @test length(e.stack) == 0
    @test_throws K.Verdict K.infer(e, bad, env, K.IDSUB, true)
end

@testset "CRC updates agree across word widths" begin
    for seed in (0x00000000, 0x12345678, 0xffffffff)
        for pair in (0x0000000000000000, 0x0123456789abcdef, 0xffffffffffffffff)
            lo, hi = pair % UInt32, (pair >> 32) % UInt32
            @test K.crcstep(seed, lo) == K.portablecrc(seed, lo)
            @test K.crcstep(seed, pair) == K.portablecrc(seed, pair)
            @test K.crcstep(seed, pair) == K.crcstep(K.crcstep(seed, lo), hi)
        end
    end
end

@testset "argument equality at pair and tail boundaries" begin
    args = Memory{K.Value}(undef, 12)
    for i in 1:6
        args[i] = args[6 + i] = K.Value(i)
    end
    GC.@preserve args begin
        base = pointer(args)
        for n in 0:5, start in 1:2
            p = Ptr{K.Value}(base + 4 * (start - 1))
            q = Ptr{K.Value}(base + 4 * (start + 5))
            @test K.samespan(p, q, n)
            for pos in (start + 6):(start + 5 + n)
                saved = args[pos]
                args[pos] = K.Value(0x80000000)
                @test !K.samespan(p, q, n)
                args[pos] = saved
            end
        end
    end
end

@testset "incremental spine hashes respect prefix boundaries" begin
    args = Memory{K.Value}(undef, 33)
    for i in eachindex(args)
        args[i] = K.Value(i * 8191)
    end
    seed = K.spineseed(K.Value(23))
    GC.@preserve args begin
        ptr = Ptr{K.Value}(pointer(args))
        whole = K.spinehash(seed, ptr, length(args))
        for i in 0:length(args)
            prefix = K.spinehash(seed, ptr, i)
            @test K.spinehash(prefix, Ptr{K.Value}(Ptr{UInt8}(ptr) + 4i), length(args) - i) == whole
        end
    end
end

function applyall(e, head, args...)
    for arg in args
        head = K.applyval(e, head, arg)
    end
    return head
end

@testset "conversion with cached reducts" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = addnode!(e, K.SortTerm, one)
    arrow = addnode!(e, K.Pi, type, type)
    body = addnode!(e, K.Lam, type, addnode!(e, K.Bound, 0))
    f, alias = Int32(2), Int32(3)
    e.declarations[f] = K.Declaration(e.paramsid, arrow, body, 1)
    e.declarations[alias] = K.Declaration(e.paramsid, type, prop, 1)
    head = K.mkconst(e, f, K.NOLEVELS)
    left = K.applyval(e, head, K.mkconst(e, alias, K.NOLEVELS))
    right = K.applyval(e, head, K.mksort(e, K.ZERO))
    other = K.evaluate(e, addnode!(e, K.Pi, prop, prop), K.EMPTY, K.IDSUB)
    bad = K.applyval(e, head, other)
    e.nomemo = true
    # An uncached comparison still falls back to ordinary conversion.
    @test K.defeq(e, left, right)
    e.nomemo = false
    @test K.whnf(e, left) == K.whnf(e, right)
    @test K.whnf(e, bad) != K.whnf(e, left)
    e.nomemo = true
    @test !K.defeq(e, left, bad)
    @test !K.defeq(e, bad, left)
    # Cached equal reducts need no argument probe, but still consume a
    # conversion step and respect the enclosing probe's fuel.
    e.expensive = true
    e.probefuel = 1
    e.fuel = 2
    @test K.defeq(e, left, right)
    @test e.fuel == 1
    @test e.probefuel == 1
    e.fuel = 2
    @test K.defeq(e, right, left)
    e.fuel = 1
    @test_throws K.ProbeExhausted K.defeq(e, left, right)
end

@testset "cached unary reduct congruence" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = addnode!(e, K.SortTerm, one)
    arrow = addnode!(e, K.Pi, type, type)
    body = addnode!(e, K.Lam, type, addnode!(e, K.Bound, 0))
    f, g, alias = Int32(2), Int32(3), Int32(4)
    e.declarations[f] = K.Declaration(e.paramsid, arrow, body, 1)
    e.declarations[g] = K.Declaration(e.paramsid, arrow, 0)
    e.declarations[alias] = K.Declaration(e.paramsid, type, prop, 1)
    F, G, A = (K.mkconst(e, n, K.NOLEVELS) for n in (f, g, alias))
    p = K.mksort(e, K.ZERO)
    other = K.evaluate(e, addnode!(e, K.Pi, prop, prop), K.EMPTY, K.IDSUB)
    x, y, z = (K.applyval(e, F, v) for v in (A, p, other))
    left, right, bad = (K.applyval(e, F, K.applyval(e, G, v)) for v in (x, y, z))
    @test K.whnf(e, x) == K.whnf(e, y)
    @test K.whnf(e, x) != K.whnf(e, z)
    wl, wr, wb = (K.whnf(e, v) for v in (left, right, bad))
    @test wl != wr
    @test wl != wb
    @test K.cachedunary(e, left, right)
    @test !K.cachedunary(e, left, bad)
    e.nomemo = true
    fuel = e.fuel
    @test K.probeargs(e, left, right)
    @test e.fuel == fuel
    @test K.defeq(e, left, right)
    @test K.defeq(e, right, left)
    @test !K.defeq(e, left, bad)
    @test !K.defeq(e, bad, left)
    # An enclosing probe must charge its own comparison rather than reuse
    # the unbounded shortcut.
    e.expensive = true
    e.probefuel = 1
    e.fuel = 1
    @test_throws K.ProbeExhausted K.probeargs(e, left, right)
end

@testset "probe backoff and staged fuel" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = addnode!(e, K.SortTerm, one)
    arrow = addnode!(e, K.Pi, type, type)
    body = addnode!(e, K.Lam, type, addnode!(e, K.Bound, 0))
    f, alias = Int32(2), Int32(3)
    e.declarations[f] = K.Declaration(e.paramsid, arrow, body, 1)
    e.declarations[alias] = K.Declaration(e.paramsid, type, prop, 1)
    head = K.mkconst(e, f, K.NOLEVELS)
    left = K.applyval(e, head, K.mkconst(e, alias, K.NOLEVELS))
    right = K.applyval(e, head, K.mksort(e, K.ZERO))
    K.penalizeprobes!(e, f, UInt32(1))
    @test K.probeargs(e, left, right)

    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    arrow = addnode!(e, K.Pi, prop, prop)
    body = addnode!(e, K.Lam, prop, addnode!(e, K.Bound, 0))
    e.declarations[f] = K.Declaration(e.paramsid, arrow, body, 1)
    head = K.mkconst(e, f, K.NOLEVELS)
    dom = K.mksort(e, K.ZERO)
    left = K.applyval(e, head, K.mkvar(e, 0, dom))
    right = K.applyval(e, head, K.mkvar(e, 1, dom))
    e.fuel = 2
    @test K.probeattempt(e, left, right) == -1
    @test e.fuel == 1
    @test !e.expensive
    @test e.probefuel == -1
    K.tick!(e)
    @test e.expensive
    @test e.fuel == K.DECLARATION_FUEL - K.FIRST_STEPS
end

@testset "binder conversion with renamed captures" begin
    e = skipenv()
    e.fuel = 100000
    prop = addnode!(e, K.SortTerm, K.ZERO)
    bound(i) = addnode!(e, K.Bound, i)
    sort = K.mksort(e, K.ZERO)
    p, q = K.mkvar(e, 10, sort), K.mkvar(e, 11, sort)
    function scope(entries)
        env = K.EMPTY
        for value in reverse(entries)
            env = K.pushenv(e, env, value)
        end
        return env
    end
    # The same two locals occur at slots 0 and 1 on the left, but at
    # slots 65 and 66 on the right. Other slots are deliberately different.
    leftenv = scope([p, q])
    rightentries = [K.mkvar(e, 100 + i, sort) for i in 0:66]
    rightentries[66], rightentries[67] = p, q
    rightenv = scope(rightentries)
    wrongentries = copy(rightentries)
    wrongentries[67] = p
    wrongenv = scope(wrongentries)
    value(id, env) = K.evaluate(e, id, env, K.IDSUB)
    function compare(a, aenv, b, benv, expected)
        av, bv = value(a, aenv), value(b, benv)
        @test K.defeq(e, av, bv) == expected
        @test K.defeq(e, bv, av) == expected
    end
    for tag in (K.Lam, K.Pi)
        function binder(body)
            return addnode!(e, tag, prop, body)
        end
        near, far = binder(bound(1)), binder(bound(66))
        compare(near, leftenv, far, rightenv, true)
        compare(near, leftenv, binder(bound(67)), rightenv, false)
        # The freshly bound slot is not an interchangeable capture.
        compare(binder(bound(0)), leftenv, far, rightenv, false)

        # The codomain is beneath another binder, so its captured index shifts.
        function pair(a, b)
            return addnode!(e, K.Pi, bound(a), bound(b))
        end
        nearpair, farpair = binder(pair(1, 3)), binder(pair(66, 68))
        compare(nearpair, leftenv, farpair, rightenv, true)
        compare(nearpair, leftenv, farpair, wrongenv, false)
        compare(nearpair, leftenv, binder(pair(67, 67)), rightenv, false)

        # A let value is outside its binder; its body is inside it.
        function letnode(index)
            v, body = bound(index), bound(0)
            K.addnode!(e, length(e.nodes), K.Node(K.LetTerm, prop, v, body))
            return Int32(length(e.nodes))
        end
        compare(binder(letnode(1)), leftenv, binder(letnode(66)), rightenv, true)
        compare(binder(letnode(1)), leftenv, binder(letnode(67)), rightenv, false)

        c, d = Int32(2), Int32(3)
        e.declarations[c] = K.Declaration(e.paramsid, prop, 0)
        e.declarations[d] = K.Declaration(e.paramsid, prop, 0)
        cn, dn = addnode!(e, K.ConstTerm, c, 1), addnode!(e, K.ConstTerm, d, 1)
        compare(binder(cn), leftenv, binder(cn), rightenv, true)
        compare(binder(cn), leftenv, binder(dn), rightenv, false)
    end
end

@testset "closure sharing across weakening" begin
    e = skipenv()
    e.fuel = 100000
    prop = addnode!(e, K.SortTerm, K.ZERO)
    type = addnode!(e, K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO))
    bound(i) = addnode!(e, K.Bound, i)
    sort = K.mksort(e, K.ZERO)
    p, q = K.mkvar(e, 10, sort), K.mkvar(e, 11, sort)
    function scope(entries)
        env = K.EMPTY
        for value in reverse(entries)
            env = K.pushenv(e, env, value)
        end
        return env
    end
    nearenv = scope(vcat(fill(K.UNUSED, 18), [p, q]))
    entries = [K.mkvar(e, 100 + i, sort) for i in 0:57]
    entries[57], entries[58] = p, q
    farenv = scope(entries)
    changed = copy(entries)
    changed[57] = q
    changedenv = scope(changed)

    nearbody, farbody, slotbody = bound(19), bound(57), bound(0)
    near = addnode!(e, K.Lam, prop, nearbody)
    far = addnode!(e, K.Lam, prop, farbody)
    wrongslot = addnode!(e, K.Lam, prop, slotbody)
    wrongdomain = addnode!(e, K.Lam, type, farbody)
    value(id, env) = K.evaluate(e, id, env, K.IDSUB)
    a, b = value(near, nearenv), value(far, farenv)
    @test a == b
    @test K.defeq(e, a, b)
    @test K.defeq(e, K.infer(e, near, nearenv, K.IDSUB, false), K.infer(e, far, farenv, K.IDSUB, false))
    @test K.applyval(e, a, q) == p
    @test K.applyval(e, b, q) == p

    different = value(far, changedenv)
    slot = value(wrongslot, farenv)
    domain = value(wrongdomain, farenv)
    @test different != a
    @test K.applyval(e, different, q) == q
    @test !K.defeq(e, a, different)
    @test slot != a
    @test K.applyval(e, slot, q) == q
    @test !K.defeq(e, a, slot)
    @test domain != a
    @test !K.defeq(e, a, domain)
end

@testset "open application sharing across weakening" begin
    e = skipenv()
    e.fuel = 100000
    prop = addnode!(e, K.SortTerm, K.ZERO)
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = addnode!(e, K.SortTerm, one)
    sort, other = K.mksort(e, K.ZERO), K.mksort(e, one)
    arrow1 = addnode!(e, K.Pi, prop, prop)
    arrow2 = addnode!(e, K.Pi, prop, type)
    f = K.mkvar(e, 3000, K.evaluate(e, arrow1, K.EMPTY, K.IDSUB))
    g = K.mkvar(e, 3001, K.evaluate(e, arrow2, K.EMPTY, K.IDSUB))
    arg = K.mkvar(e, 3002, sort)
    badarg = K.mkvar(e, 3003, other)
    function scope(size, fi, ai, fn, argument)
        entries = fill(K.UNUSED, size)
        entries[fi + 1], entries[ai + 1] = fn, argument
        env = K.EMPTY
        for value in reverse(entries)
            env = K.pushenv(e, env, value)
        end
        return env
    end
    nearenv = scope(20, 18, 19, f, arg)
    farenv = scope(57, 55, 56, f, arg)
    changed = scope(57, 55, 56, g, arg)
    badnear = scope(20, 18, 19, f, badarg)
    badfar = scope(57, 55, 56, f, badarg)
    bound(i) = addnode!(e, K.Bound, i)
    near = addnode!(e, K.App, bound(18), bound(19))
    far = addnode!(e, K.App, bound(55), bound(56))

    @test K.evaluate(e, near, nearenv, K.IDSUB) == K.applyval(e, f, arg)
    @test K.evaluate(e, far, farenv, K.IDSUB) == K.applyval(e, f, arg)
    @test K.infer(e, near, nearenv, K.IDSUB, false) == sort
    @test K.infer(e, far, farenv, K.IDSUB, false) == sort
    @test K.infer(e, near, nearenv, K.IDSUB, true) == sort
    @test K.infer(e, far, farenv, K.IDSUB, true) == sort
    @test K.evaluate(e, far, changed, K.IDSUB) == K.applyval(e, g, arg)
    @test K.infer(e, far, changed, K.IDSUB, false) == other
    @test K.infer(e, far, changed, K.IDSUB, true) == other

    # Unchecked inference can determine the result type without validating
    # the argument; the equivalent checked application must still reject it.
    @test K.infer(e, near, badnear, K.IDSUB, false) == sort
    @test_throws K.Verdict K.infer(e, far, badfar, K.IDSUB, true)
end

@testset "shallow application sharing in expensive declarations" begin
    e = skipenv()
    K.enterexpensive!(e)
    prop = addnode!(e, K.SortTerm, K.ZERO)
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = addnode!(e, K.SortTerm, one)
    sort, other = K.mksort(e, K.ZERO), K.mksort(e, one)
    arrow1 = addnode!(e, K.Pi, prop, prop)
    arrow2 = addnode!(e, K.Pi, prop, type)
    f = K.mkvar(e, 3100, K.evaluate(e, arrow1, K.EMPTY, K.IDSUB))
    g = K.mkvar(e, 3101, K.evaluate(e, arrow2, K.EMPTY, K.IDSUB))
    arg = K.mkvar(e, 3102, sort)
    badarg = K.mkvar(e, 3103, other)
    function scope(size, fi, ai, fn, argument)
        entries = fill(K.UNUSED, size)
        entries[fi + 1], entries[ai + 1] = fn, argument
        env = K.EMPTY
        for value in reverse(entries)
            env = K.pushenv(e, env, value)
        end
        return env
    end
    bound(i) = addnode!(e, K.Bound, i)
    # Different free-slot offsets, both within the small-support range.
    nearenv, farenv = scope(4, 1, 2, f, arg), scope(10, 7, 8, f, arg)
    changed = scope(10, 7, 8, g, arg)
    badnear, badfar = scope(4, 1, 2, f, badarg), scope(10, 7, 8, f, badarg)
    near = addnode!(e, K.App, bound(1), bound(2))
    far = addnode!(e, K.App, bound(7), bound(8))

    @test K.evaluate(e, near, nearenv, K.IDSUB) == K.applyval(e, f, arg)
    fuel = e.fuel
    @test K.evaluate(e, far, farenv, K.IDSUB) == K.applyval(e, f, arg)
    @test e.fuel == fuel
    @test K.evaluate(e, far, changed, K.IDSUB) == K.applyval(e, g, arg)
    @test K.infer(e, near, nearenv, K.IDSUB, true) == sort
    fuel = e.fuel
    @test K.infer(e, far, farenv, K.IDSUB, true) == sort
    @test e.fuel == fuel
    @test K.infer(e, far, changed, K.IDSUB, true) == other

    @test_throws K.Verdict K.evaluate(e, far, K.Scope(K.EMPTY, K.IDSUB))

    # Unchecked inference may skip the argument; checked inference must not.
    @test K.infer(e, near, badnear, K.IDSUB, false) == sort
    @test_throws K.Verdict K.infer(e, far, badfar, K.IDSUB, true)
    @test_throws K.Verdict K.infer(e, near, badnear, K.IDSUB, true)
end

@testset "a skipped proof argument keeps the arguments its type reads" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    bound(i) = addnode!(e, K.Bound, i)
    # def f (p : Prop) (h : p) : p := h
    ty = addnode!(e, K.Pi, prop, addnode!(e, K.Pi, bound(0), bound(1)))
    body = addnode!(e, K.Lam, prop, addnode!(e, K.Lam, bound(0), bound(0)))
    e.declarations[Int32(2)] = K.Declaration(e.paramsid, ty, body, 1)
    f = K.mkconst(e, Int32(2), Int32[])
    sort = K.mksort(e, K.ZERO)
    P, Q = K.mkvar(e, 0, sort), K.mkvar(e, 1, sort)
    hP, hP2, hQ = K.mkvar(e, 2, P), K.mkvar(e, 3, P), K.mkvar(e, 4, Q)
    left = applyall(e, f, P, hP)
    @test K.irrelevantargs(e, left) == 0b10
    @test !K.argseq(e, left, applyall(e, f, Q, hQ))
    @test !K.defeq(e, left, applyall(e, f, Q, hQ))
    @test K.argseq(e, left, applyall(e, f, P, hP2))
    @test K.defeq(e, left, applyall(e, f, P, hP2))
end

@testset "unread arguments stay skipped when no skipped proof reads them" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    type = addnode!(e, K.SortTerm, K.universe!(e.universes, K.LSucc, K.ZERO))
    family = Int32(3)
    e.declarations[family] = K.Declaration(e.paramsid, addnode!(e, K.Pi, type, prop), 0)
    # def c (a : Type) (h : T a) (n : Type) : Type := n, where nothing but the unread proof h reads a.
    witness = addnode!(e, K.App, addnode!(e, K.ConstTerm, family, 1), addnode!(e, K.Bound, 0))
    ty = addnode!(e, K.Pi, type, addnode!(e, K.Pi, witness, addnode!(e, K.Pi, type, type)))
    inner = addnode!(e, K.Lam, type, addnode!(e, K.Bound, 0))
    body = addnode!(e, K.Lam, type, addnode!(e, K.Lam, witness, inner))
    e.declarations[Int32(2)] = K.Declaration(e.paramsid, ty, body, 1)
    c = K.mkconst(e, Int32(2), Int32[])
    args = [K.mkvar(e, i, K.mksort(e, K.ZERO)) for i in 0:2]
    @test K.irrelevantargs(e, applyall(e, c, args...)) == 0b011
end

# Generated from ForwardedMatcher.lean with Lean 4.36.0:
# leanexport ForwardedMatcher -- forwardedMatcher forwardedPolymorphic.
# The polymorphic wrapper forwards both fields in reverse order and applies
# an extra trailing argument. Swapping the constructor fields changes the
# theorem's meaning, so a bogus forwarding reduction must not accept it.
@testset "forwarded matcher fields and trailing arguments" begin
    text = read(joinpath(@__DIR__, "fixtures", "regression-forwarded-matcher.ndjson"), String)
    @test verdict(text) == 0
    first = "{\"app\":{\"arg\":142,\"fn\":151},\"ie\":152}"
    second = "{\"app\":{\"arg\":140,\"fn\":152},\"ie\":153}"
    @test (occursin(first, text) && occursin(second, text))
    wrong = replace(
        text,
        first => replace(first, "\"arg\":142" => "\"arg\":140"),
        second => replace(second, "\"arg\":140" => "\"arg\":142"),
    )
    @test verdict(wrong) == 1
end

@testset "canonical leaf values after memo growth and reset" begin
    e = K.ExportEnv()
    numbers = UInt64[0, 1, UInt64(1) << 32, typemax(UInt64), typemax(UInt64) - 1]
    values = K.mknat.(Ref(e), numbers)
    for i in UInt64(2):UInt64(600)
        K.mknat(e, i)
    end
    @test all((K.mknat(e, numbers[i]) == values[i] && K.natval(e, values[i]) == numbers[i]) for i in eachindex(numbers))
    consts = [K.mkconst(e, Int32(i), Int32(mod(i, 31) + 1)) for i in 1:8200]
    @test all(K.mkconst(e, Int32(i), Int32(mod(i, 31) + 1)) == consts[i] for i in 1:8200)
    @test K.mkconst(e, Int32(33), Int32(1)) != K.mkconst(e, Int32(33), Int32(2))
    K.withscratch(e) do scratch
        @test K.natval(scratch, K.mknat(scratch, UInt64(0))) == 0
        @test K.constlevels(scratch, K.mkconst(scratch, Int32(33), Int32(2))) == 2
    end
    @test K.mknat(e, UInt64(0)) == values[1]
    K.emptystore!(e)
    @test K.natval(e, K.mknat(e, UInt64(0))) == 0
end

# Recreate the same environment ordinals with different local value ordinals.
function deepcontext(e, shifted = false)
    ty = K.mksort(e, K.ZERO)
    if shifted
        K.mkvar(e, 0, ty)
    end
    locals = [K.mkvar(e, i, ty) for i in 1:90]
    scope = K.EMPTY
    for value in locals
        scope = K.pushenv(e, scope, value)
    end
    return scope, locals
end

@testset "deep environment lookup across scratch and resets" begin
    e = K.ExportEnv()
    env, locals = deepcontext(e)
    for i in (0, 15, 16, 17, 41, 42, 63, 89)
        @test K.envget(e, env, Int32(i)) == locals[end - i]
    end
    deep = addnode!(e, K.Bound, 90)
    @test_throws K.Verdict K.evaluate(e, Int32(deep), K.Scope(K.EMPTY, K.IDSUB))
    K.withscratch(e) do scratch
        inner, values = deepcontext(scratch, true)
        @test K.envget(scratch, inner, Int32(42)) == values[end - 42]
    end
    @test K.envget(e, env, Int32(42)) == locals[end - 42]
    K.emptystore!(e)
    env, locals = deepcontext(e, true)
    @test K.envget(e, env, Int32(42)) == locals[end - 42]
    K.emptystore!(e)
    env, locals = deepcontext(e)
    @test K.envget(e, env, Int32(42)) == locals[end - 42]
end

@testset "environment agreement skips unread slots" begin
    e = skipenv()
    sort = K.mksort(e, K.ZERO)
    a, b, c, d = (K.mkvar(e, i, sort) for i in 1:4)
    scope(xs...) = foldr((value, tail) -> K.pushenv(e, tail, value), xs; init = K.EMPTY)
    mask = UInt64(0b100)
    @test K.agree(e, scope(a, b, c), scope(b, d, c), mask)
    @test !K.agree(e, scope(a, b, c), scope(b, d, a), mask)
    @test K.agree(e, scope(a), scope(b), mask)
end

@testset "value reads of sparse and dense environments" begin
    e = skipenv()
    sort = K.mksort(e, K.ZERO)
    values = [K.mkvar(e, i, sort) for i in 1:65]
    function scope(vals)
        return foldr((value, tail) -> K.pushenv(e, tail, value), vals; init = K.EMPTY)
    end
    for width in (5, 64), prefix in (0, 1, 2)
        mask = (typemax(UInt64) >> (64 - width)) & ~((UInt64(1) << prefix) - UInt64(1))
        env = scope(values[1:width])
        @test K.agree(e, env, scope(values[1:(width + 1)]), mask)
        @test !K.agree(e, env, scope(values[1:prefix]), mask)
        changed = copy(values[1:width])
        changed[end] = K.mkvar(e, 900, sort)
        @test !K.agree(e, env, scope(changed), mask)
        if width - prefix <= 4
            lo, hi = K.readvalues(e, env, mask)
            got = UInt32[lo % UInt32, (lo >> 32) % UInt32, hi % UInt32, (hi >> 32) % UInt32]
            want = [K.ordinal(values[i]) % UInt32 for i in (prefix + 1):width]
            @test got[1:(width - prefix)] == want
        end
    end
end

@testset "deep environments beyond the captured mask" begin
    e = skipenv()
    prop = addnode!(e, K.SortTerm, K.ZERO)
    one = K.universe!(e.universes, K.LSucc, K.ZERO)
    type = addnode!(e, K.SortTerm, one)
    sort = K.mksort(e, K.ZERO)
    other = K.mksort(e, one)
    values = [K.mkvar(e, i, sort) for i in 0:130]
    function scope(changes = Dict{Int, K.Value}(); count = 131)
        env = K.EMPTY
        for i in (count - 1):-1:0
            env = K.pushenv(e, env, get(changes, i, values[i + 1]))
        end
        return env
    end
    base = scope()
    different(i) = scope(Dict(i => K.mkvar(e, 1000 + i, sort)))
    bound(i) = addnode!(e, K.Bound, i)
    @test K.agree(e, base, different(62), UInt64(0b10101) << 40)
    @test !K.agree(e, base, different(42), UInt64(0b10101) << 40)
    # The body is under one binder: its indices 64, 65, and 129 read
    # the surrounding environment's slots 63, 64, and 128.
    body = addnode!(e, K.App, addnode!(e, K.App, bound(64), bound(65)), bound(129))
    arg = K.mkvar(e, 2003, sort)
    expected = K.applyval(e, K.applyval(e, values[64], values[65]), values[129])
    for env in (base, different(62), different(127))
        @test K.evaluate(e, body, K.pushenv(e, env, arg), K.IDSUB) == expected
    end
    @test K.evaluate(e, body, K.pushenv(e, different(63), arg), K.IDSUB) != expected
    binder = addnode!(e, K.Lam, prop, body)
    @test K.evaluate(e, binder, base, K.IDSUB) != K.evaluate(e, binder, different(63), K.IDSUB)
    # Exercise the open caches with a function at a slot beyond 63.
    arrow1 = addnode!(e, K.Pi, prop, prop)
    arrow2 = addnode!(e, K.Pi, prop, type)
    f = K.mkvar(e, 2000, K.evaluate(e, arrow1, K.EMPTY, K.IDSUB))
    g = K.mkvar(e, 2001, K.evaluate(e, arrow2, K.EMPTY, K.IDSUB))
    first = scope(Dict(128 => f, 0 => arg))
    same = scope(Dict(128 => f, 70 => K.mkvar(e, 2002, sort), 0 => arg))
    changed = scope(Dict(128 => g, 0 => arg))
    app = addnode!(e, K.App, bound(128), bound(0))
    @test K.evaluate(e, app, first, K.IDSUB) == K.applyval(e, f, arg)
    @test K.evaluate(e, app, same, K.IDSUB) == K.applyval(e, f, arg)
    @test K.infer(e, app, first, K.IDSUB, false) == sort
    @test K.infer(e, app, first, K.IDSUB, true) == sort
    @test K.evaluate(e, app, changed, K.IDSUB) == K.applyval(e, g, arg)
    @test K.infer(e, app, changed, K.IDSUB, false) == other
    @test_throws K.Verdict K.evaluate(e, app, K.Scope(K.EMPTY, K.IDSUB))
    @test_throws K.Verdict K.infer(e, app, K.Scope(K.EMPTY, K.IDSUB), false)
end

# Lean 4.36.0: leanexport IrrelevantArgs -- Kirr Firr Girr mkBoxed keepTrue applyTo twice
# Equal heads whose arguments differ only in proofs or in positions the body never reads are equal.
# `build` returns a type and two values of it; the verdict says whether one may stand for the other.
function irrelevantverdict(build)
    lines = fixturelines("irrelevant-args.ndjson")
    names, x = lines[2:end], Export(lines)
    ty, left, right = build(x, names)
    P, h, t = name!(x, "irrelevantP"), name!(x, "irrelevantH"), name!(x, "irrelevantT")
    axiom!(x, P, epi!(x, ty, esort!(x, 0)))
    axiom!(x, h, eapp!(x, econst!(x, P), left))
    thm!(x, t, eapp!(x, econst!(x, P), right), econst!(x, h))
    return verdict(x)
end
function const1(x, names, parts...)
    return econst!(x, nameid(names, parts...))
end
# A constant standing for a proof of `a = b` over Nat.
function proofof!(x, names, label, a, b = a)
    one = lsucc!(x, 0)
    eq = eapp!(x, econst!(x, nameid(names, "Eq"), [one]), const1(x, names, "Nat"), enat!(x, a), enat!(x, b))
    id = name!(x, label)
    axiom!(x, id, eq)
    return econst!(x, id)
end

@testset "equal heads ignore unread arguments and proofs" begin
    kirr(a, b) = (x, names) -> eapp!(x, const1(x, names, "Kirr"), enat!(x, a), enat!(x, b))
    nat(x, names) = const1(x, names, "Nat")
    build(l, r) = (x, names) -> (nat(x, names), l(x, names), r(x, names))
    @test irrelevantverdict(build(kirr(1, 2), kirr(1, 3))) == 0
    @test irrelevantverdict(build(kirr(1, 2), kirr(2, 2))) == 1
    firr(n, q) = (x, names) -> eapp!(x, const1(x, names, "Firr"), enat!(x, n), proofof!(x, names, q, n))
    @test irrelevantverdict(build(firr(1, "irrelevantQ1"), firr(1, "irrelevantQ2"))) == 0
    @test irrelevantverdict(build(firr(1, "irrelevantQ1"), firr(2, "irrelevantQ2"))) == 1
    girr(h, n) =
        (x, names) -> begin
        proof = name!(x, h)
        axiom!(x, proof, const1(x, names, "True"))
        eapp!(x, const1(x, names, "Girr"), const1(x, names, "True"), econst!(x, proof), enat!(x, n))
    end
    @test irrelevantverdict(build(girr("irrelevantH1", 7), girr("irrelevantH2", 7))) == 0
    @test irrelevantverdict(build(girr("irrelevantH1", 7), girr("irrelevantH2", 8))) == 1
end

@testset "constructor and definition proof fields are irrelevant" begin
    boxed(x, names) = eapp!(x, const1(x, names, "Boxed"), enat!(x, 1))
    function boxedvalue(head, m, q)
        return (x, names) -> eapp!(x, head(x, names), enat!(x, 1), enat!(x, m), proofof!(x, names, q, m, 1))
    end
    ctor(m, q) = boxedvalue((x, names) -> const1(x, names, "Boxed", "mk"), m, q)
    defn(m, q) = boxedvalue((x, names) -> const1(x, names, "mkBoxed"), m, q)
    build(l, r) = (x, names) -> (boxed(x, names), l(x, names), r(x, names))
    @test irrelevantverdict(build(ctor(5, "irrelevantQ1"), ctor(5, "irrelevantQ2"))) == 0
    @test irrelevantverdict(build(ctor(5, "irrelevantQ1"), ctor(6, "irrelevantQ2"))) == 1
    @test irrelevantverdict(build(defn(5, "irrelevantQ1"), defn(5, "irrelevantQ2"))) == 0
    @test irrelevantverdict(build(defn(5, "irrelevantQ1"), defn(6, "irrelevantQ2"))) == 1
end

@testset "lambda arguments are checked against the expected function type" begin
    function verdictof(f, head)
        lines = fixturelines("irrelevant-args.ndjson")
        names, x = lines[2:end], Export(lines)
        nat = const1(x, names, "Nat")
        value = eapp!(x, const1(x, names, head), f(x, nat)...)
        def!(x, name!(x, "lambdaArgument"), nat, value)
        return verdict(x)
    end
    identity(x, nat) = (elam!(x, nat, ebvar!(x, 0)), enat!(x, 2))
    wrongdomain(x, nat) = (elam!(x, epi!(x, nat, nat), ebvar!(x, 0)), enat!(x, 2))
    wrongbody(x, nat) = (elam!(x, nat, elam!(x, nat, ebvar!(x, 0))), enat!(x, 2))
    @test verdictof(identity, "applyTo") == 0
    @test verdictof(wrongdomain, "applyTo") == 1
    @test verdictof(wrongbody, "applyTo") == 1
    first2(x, nat) = (elam!(x, nat, elam!(x, nat, ebvar!(x, 1))),)
    short(x, nat) = (elam!(x, nat, ebvar!(x, 0)),)
    @test verdictof(first2, "twice") == 0
    @test verdictof(short, "twice") == 1
end

# `Nat.succ` towers: a closed numeral base reduces to the exact numeral however deep the chain,
# including through a wrapper constant that unfolds to a fresh successor, and an open base stays stuck.
function successorenv()
    e = skipenv()
    e.fuel = 100_000_000
    nat, zero, succ, wrap = Int32(1), Int32(2), Int32(3), Int32(4)
    e.nat = (nat, zero, succ)
    levels = K.levelsid(e, K.NOLEVELS)
    ty = addnode!(e, K.ConstTerm, nat, levels)
    head = addnode!(e, K.ConstTerm, succ, levels)
    value = addnode!(e, K.App, head, addnode!(e, K.Bound, 0))
    body = addnode!(e, K.Lam, ty, value)
    e.declarations[wrap] = K.Declaration(e.paramsid, addnode!(e, K.Pi, ty, ty), body, 1)
    return e,
        K.mkconst(e, nat, levels),
        K.mkconst(e, zero, levels),
        K.mkconst(e, succ, levels),
        K.mkconst(e, wrap, levels)
end
# Keep one intermediate prefix to check that normalizing the whole tower did not overwrite it.
function successortower(e, base, n, succ, wrap, pattern)
    mid = v = base
    for i in 1:n
        v = K.applyval(e, pattern(i) ? wrap : succ, v)
        if i == n ÷ 2
            (mid = v)
        end
    end
    return mid, v
end

@testset "deep successor chains" begin
    n = 30_000
    for (pattern, start) in ((Returns(false), UInt64(0)), (isodd, typemax(UInt64)))
        e, _, zero, succ, wrap = successorenv()
        base = iszero(start) ? zero : K.mknat(e, start)
        mid, top = successortower(e, base, n, succ, wrap, pattern)
        @test K.natval(e, K.whnf(e, top)) == big(start) + n
        @test K.natval(e, K.whnf(e, mid)) == big(start) + n ÷ 2
    end
    e, nat, _, succ, wrap = successorenv()
    x = K.mkvar(e, 0, nat)
    mid, top = successortower(e, x, n, succ, wrap, isodd)
    for v in (top, mid)
        w = K.whnf(e, v)
        @test (K.isapp(e, w) && K.apphead(e, w) == succ && K.nargs(e, w) == 1)
    end
end

include("compact_records.jl")

# Lean 4.36.0: leanexport Init -- ite. The dependency-closed export of Init's `ite`.
const ITE_LINES = fixturelines("ite.ndjson")
const ITE_THEOREMS = count(startswith("{\"thm\""), ITE_LINES)

# Check every theorem of `x` beyond the fixture's own after the adaptive threshold
# of an expensive declaration, as a declaration that ran for millions of steps.
function expensiveverdict(x::Export, theorems = ITE_THEOREMS; probing = true)
    seen = Ref(0)
    try
        K.readexport(IOBuffer(exporttext(x))) do env, kind, decl
            if !(kind == "thm" && (seen[] += 1) > theorems)
                return K.checkgroup!(env, kind, decl)
            end
            K.startdeclaration!(env)
            K.enterexpensive!(env)
            env.itecredit *= probing
            return K.checkconstant!(env, kind, decl)
        end
        return 0
    catch err
        if !(err isa K.Verdict)
            rethrow()
        end
        return err.code
    end
end

# Reducing this unrelated field would require an enormous number of recursor steps.
function costlyprojectionfield!(x, names, nat)
    rec = econst!(x, nameid(names, "Nat", "rec"), [lsucc!(x, 0)])
    succ = econst!(x, nameid(names, "Nat", "succ"))
    motive = elam!(x, nat, nat)
    step = elam!(x, nat, elam!(x, nat, eapp!(x, succ, ebvar!(x, 0))))
    return eapp!(x, rec, motive, enat!(x, 0), step, enat!(x, big(10)^30))
end

function accessorprojectioncase(wrong)
    lines = fixturelines("mutual-tree.ndjson")
    names = lines[2:end]
    x = Export(lines)
    nat = econst!(x, nameid(names, "Nat"))
    prodname = nameid(names, "Prod")
    prod = eapp!(x, econst!(x, prodname, [0, 0]), nat, nat)
    mk = econst!(x, nameid(names, "Prod", "mk"), [0, 0])
    accessor = name!(x, "projectionTestAccessor")
    field = eproj!(x, prodname, ebvar!(x, 0), 0)
    def!(x, accessor, epi!(x, prod, nat), elam!(x, prod, field))

    costly = costlyprojectionfield!(x, names, nat)
    left = eapp!(x, mk, nat, nat, enat!(x, 4), wrong ? costly : enat!(x, 0))
    right = eapp!(x, mk, nat, nat, enat!(x, wrong ? 5 : 4), costly)
    f = econst!(x, accessor)
    pairtheorem!(x, nat, eapp!(x, f, left), eapp!(x, f, right))
    return expensiveverdict(x, count(startswith("{\"thm\""), lines))
end

@testset "accessor projections ignore unrelated fields" begin
    @test accessorprojectioncase(false) == 0
    @test accessorprojectioncase(true) == 1
end

# The accessor `fun s => (fun x => x.1) s` applied to a pair of the axioms `a` and `b`.
function redexprojectioncase(wrong)
    lines = fixturelines("mutual-tree.ndjson")
    names = lines[2:end]
    x = Export(lines)
    nat, prodname = econst!(x, nameid(names, "Nat")), nameid(names, "Prod")
    prod = eapp!(x, econst!(x, prodname, [0, 0]), nat, nat)
    a, b, accessor = (name!(x, "redexTest" * s) for s in ("A", "B", "Accessor"))
    axiom!(x, a, nat)
    axiom!(x, b, nat)
    field = elam!(x, prod, eproj!(x, prodname, ebvar!(x, 0), 0))
    def!(x, accessor, epi!(x, prod, nat), elam!(x, prod, eapp!(x, field, ebvar!(x, 0))))
    pair = eapp!(x, econst!(x, nameid(names, "Prod", "mk"), [0, 0]), nat, nat, econst!(x, a), econst!(x, b))
    pairtheorem!(x, nat, eapp!(x, econst!(x, accessor), pair), econst!(x, wrong ? b : a))
    return expensiveverdict(x, count(startswith("{\"thm\""), lines))
end

@testset "accessor projections under a redex" begin
    @test redexprojectioncase(false) == 0
    @test redexprojectioncase(true) == 1
end

# A selected branch over the bound variable whose 40 levels each use the one below twice.
function sharedbranchcase(wrong)
    lines = fixturelines("mutual-tree.ndjson")
    names = lines[2:end]
    x = Export(lines)
    nat = econst!(x, nameid(names, "Nat"))
    h, f = name!(x, "sharedTestH"), name!(x, "sharedTestF")
    axiom!(x, h, epi!(x, nat, epi!(x, nat, nat)))
    levels(v) = foldl((d, _) -> eapp!(x, econst!(x, h), d, d), 1:40; init = v)
    rec = econst!(x, nameid(names, "Nat", "rec"), [lsucc!(x, 0)])
    step = elam!(x, nat, elam!(x, nat, levels(ebvar!(x, 2))))
    body = eapp!(x, rec, elam!(x, nat, nat), enat!(x, 0), step, enat!(x, 1))
    def!(x, f, epi!(x, nat, nat), elam!(x, nat, body))
    pairtheorem!(x, nat, eapp!(x, econst!(x, f), enat!(x, 3)), levels(enat!(x, wrong ? 4 : 3)))
    return expensiveverdict(x, count(startswith("{\"thm\""), lines))
end

@testset "selection keeps the memos of shared and recursive terms" begin
    @test sharedbranchcase(false) == 0
    @test sharedbranchcase(true) == 1
    @test verdict(read(joinpath(@__DIR__, "fixtures", "regression-function-hypothesis.ndjson"), String)) == 0
end

# Axioms `P : Prop` and `Q : Bool -> Prop`, with `Q` holding at both Booleans; the Boolean type
# and its constructors are the names `bool`, `btrue` and `bfalse`.
function itedecls!(x::Export, bool, btrue, bfalse)
    prop, bool = esort!(x, 0), econst!(x, bool)
    P, Q, qt, qf = (name!(x, s) for s in ("itP", "itQ", "itQT", "itQF"))
    axiom!(x, P, prop)
    axiom!(x, Q, epi!(x, bool, prop))
    for (name, b) in ((qt, btrue), (qf, bfalse))
        axiom!(x, name, eapp!(x, econst!(x, Q), econst!(x, b)))
    end
    return P, Q, qt, qf
end

# `Q (ite Bool P inst true false) := proof` with `inst` deciding `P` as `decided`.
function itecase(x::Export, names, decided::Bool, proves::Bool)
    function c(parts...)
        return econst!(x, nameid(names, parts...))
    end
    ite = econst!(x, nameid(names, "ite"), [lsucc!(x, 0)])
    P, Q, qt, qf = itedecls!(x, (nameid(names, "Bool", s...) for s in ((), ("true",), ("false",)))...)
    prop = econst!(x, P)
    decision = c("Bool", decided ? "true" : "false")
    proof = name!(x, "itReflection")
    axiom!(x, proof, eapp!(x, c("Bool", "Reflects"), decision, prop))
    inst = eapp!(x, c("Decidable", "intro"), prop, decision, econst!(x, proof))
    selected = eapp!(x, ite, c("Bool"), prop, inst, c("Bool", "true"), c("Bool", "false"))
    thm!(x, name!(x, "itT"), eapp!(x, econst!(x, Q), selected), econst!(x, proves ? qt : qf))
    return x
end

# The Init `ite` replaced by one of the same name and type that always returns its first branch.
function fakeite()
    x = Export(ITE_LINES)
    names = ITE_LINES[2:end]
    row = findrow(x.rows, "{\"def\":{\"all\":[67]")
    @test row == length(x.rows)
    pop!(x.rows)
    body = ebvar!(x, 1)
    for (type, name, info) in
        ((10, 61, "default"), (23, 7, "default"), (105, 60, "instImplicit"), (39, 59, "default"), (2, 58, "implicit"))
        body = elam!(x, type, body; name, info)
    end
    def!(x, 67, 175, body; params = [5], hints = (; regular = 3))
    return x, names
end

@testset "registered ite selects the matching branch under expensive fuel" begin
    names = ITE_LINES[2:end]
    for (decided, proves) in ((true, true), (true, false), (false, false), (false, true))
        expected = decided == proves ? 0 : 1
        @test verdict(itecase(Export(ITE_LINES), names, decided, proves)) == expected
        for probing in (true, false)
            @test expensiveverdict(itecase(Export(ITE_LINES), names, decided, proves); probing) == expected
        end
    end
end

# 40 nested levels whose two branches pass different arguments to the level below.
function nesteditecase(proves)
    x, names = Export(ITE_LINES), ITE_LINES[2:end]
    bool, yes = econst!(x, nameid(names, "Bool")), econst!(x, nameid(names, "Bool", "true"))
    P, Q, qt, qf = itedecls!(x, (nameid(names, "Bool", s...) for s in ((), ("true",), ("false",)))...)
    prop, proof, f = econst!(x, P), name!(x, "itReflection"), name!(x, "itF")
    axiom!(x, proof, eapp!(x, econst!(x, nameid(names, "Bool", "Reflects")), yes, prop))
    axiom!(x, f, epi!(x, bool, epi!(x, bool, bool)))
    inst = eapp!(x, econst!(x, nameid(names, "Decidable", "intro")), prop, yes, econst!(x, proof))
    ite = eapp!(x, econst!(x, nameid(names, "ite"), [lsucc!(x, 0)]), bool, prop, inst)
    level = elam!(x, bool, yes)
    for _ in 1:40
        branches = (eapp!(x, level, eapp!(x, econst!(x, f), ebvar!(x, 0), b)) for b in (yes, ebvar!(x, 0)))
        level = elam!(x, bool, eapp!(x, ite, branches...))
    end
    thm!(x, name!(x, "itT"), eapp!(x, econst!(x, Q), eapp!(x, level, yes)), econst!(x, proves ? qt : qf))
    return expensiveverdict(x; probing = false)
end

@testset "nested conditionals are pruned without credit" begin
    @test nesteditecase(true) == 0
    @test nesteditecase(false) == 1
end

@testset "a fake ite with the same name is neither registered nor shortcut" begin
    for (decided, proves) in ((true, true), (true, false), (false, false), (false, true))
        x, names = fakeite()
        # The fake always returns its first branch, even for a false decision.
        expected = proves ? 0 : 1
        @test verdict(itecase(x, names, decided, proves)) == expected
        x, names = fakeite()
        @test expensiveverdict(itecase(x, names, decided, proves)) == expected
    end
end

# Lean 4.34.1: the genuine `Init` export of `ite` and `Bool` over the two-constructor `Decidable`, which
# has no `Decidable.intro`. The instance is added here: `:genuine` applies `Decidable.isTrue` or
# `Decidable.isFalse` to an axiom proof, and `:counterfeit` applies an axiom `Decidable.intro`, whose name
# is exported before `ite`, that only has the 4.36 constructor's shape.
const ITE_LEGACY_LINES = fixturelines("ite-4.34.1.ndjson")
const ITE_LEGACY_THEOREMS = count(startswith("{\"thm\""), ITE_LEGACY_LINES)

function axiomconst!(x::Export, name, type)
    id = name!(x, name)
    axiom!(x, id, type)
    return econst!(x, id)
end

# `intro : (p : Prop) -> (b : Bool) -> Reflects b p -> Decidable p` applied to `decided`.
function counterfeitinstance!(x::Export, names, intro, prop, decided::Bool)
    bool, decidable = nameid(names, "Bool"), nameid(names, "Decidable")
    reflects = name!(x, "Reflects", bool)
    axiom!(x, reflects, epi!(x, econst!(x, bool), epi!(x, esort!(x, 0), esort!(x, 0))))
    reflected = eapp!(x, econst!(x, reflects), ebvar!(x, 0), ebvar!(x, 1))
    result = eapp!(x, econst!(x, decidable), ebvar!(x, 2))
    axiom!(x, intro, epi!(x, esort!(x, 0), epi!(x, econst!(x, bool), epi!(x, reflected, result))))
    decision = econst!(x, nameid(names, "Bool", decided ? "true" : "false"))
    reflection = axiomconst!(x, "itReflection", eapp!(x, econst!(x, reflects), decision, prop))
    return eapp!(x, econst!(x, intro), prop, decision, reflection)
end

function genuineinstance!(x::Export, names, prop, decided::Bool)
    constructor = econst!(x, nameid(names, "Decidable", decided ? "isTrue" : "isFalse"))
    claim = decided ? prop : eapp!(x, econst!(x, nameid(names, "Not")), prop)
    return eapp!(x, constructor, prop, axiomconst!(x, "itWitness", claim))
end

# The export with the name `Decidable.intro` declared before `ite`, as a 4.36 export would, and its ID.
function legacyexport(kind::Symbol)
    x = Export(ITE_LEGACY_LINES)
    if !(kind == :counterfeit)
        return x, 0
    end
    before = findrow(x.rows, "{\"def\":{\"all\":[21]")
    intro = name!(x, "intro", nameid(ITE_LEGACY_LINES[2:end], "Decidable"))
    insert!(x.rows, before, pop!(x.rows))
    return x, intro
end

function legacyitecase(kind::Symbol, decided::Bool, proves::Bool)
    x, intro = legacyexport(kind)
    names = ITE_LEGACY_LINES[2:end]
    bool, btrue, bfalse = (nameid(names, "Bool", s...) for s in ((), ("true",), ("false",)))
    P, Q, qt, qf = itedecls!(x, bool, btrue, bfalse)
    prop = econst!(x, P)
    inst = if kind == :counterfeit
        counterfeitinstance!(x, names, intro, prop, decided)
    else
        genuineinstance!(x, names, prop, decided)
    end
    ite = econst!(x, nameid(names, "ite"), [lsucc!(x, 0)])
    selected = eapp!(x, ite, econst!(x, bool), prop, inst, econst!(x, btrue), econst!(x, bfalse))
    thm!(x, name!(x, "itT"), eapp!(x, econst!(x, Q), selected), econst!(x, proves ? qt : qf))
    return x
end

@testset "Lean 4.34.1 ite selects through its genuine Decidable constructors" begin
    for decided in (true, false), proves in (true, false)
        expected = decided == proves ? 0 : 1
        @test verdict(legacyitecase(:genuine, decided, proves)) == expected
        @test expensiveverdict(legacyitecase(:genuine, decided, proves), ITE_LEGACY_THEOREMS) == expected
    end
end

@testset "a counterfeit Decidable.intro does not decide an instance in Lean 4.34.1" begin
    # The unknown instance leaves `ite` stuck, whichever Boolean it carries and whichever branch is claimed.
    for decided in (true, false), proves in (true, false)
        @test verdict(legacyitecase(:counterfeit, decided, proves)) == 1
        @test expensiveverdict(legacyitecase(:counterfeit, decided, proves), ITE_LEGACY_THEOREMS) == 1
    end
end

# Lean 4.38.0-rc1, leanexport Feature -- Marker, for "inductive Marker : Prop where | here".
@testset "Export format 3.2.0" begin
    marker = read(joinpath(@__DIR__, "fixtures", "Marker.ndjson"), String)
    @test verdict(marker) == 0
    @test verdict(replace(marker, "\"isK\":true" => "\"isK\":false")) == 1
    @test verdict(replace(marker, "\"hasEta\":true" => "\"hasEta\":false")) == 0
    @test verdict(replace(marker, "\"hasProjections\":true" => "\"hasProjections\":false")) == 1
    @test verdict(replace(marker, "\"isImpredicative\":false" => "\"isImpredicative\":true")) == 1
    @test verdict(replace(marker, "\"hasLargeElim\":true" => "\"hasLargeElim\":false")) == 1
    header = first(split(marker, '\n'))
    for (hex, code) in (("", 0), ("00ff", 0), ("0", 1), ("AB", 1), ("zz", 1), ("0x00", 1))
        @test verdict(header * "\n{\"byteArrayVal\":\"$hex\",\"ie\":0}\n") == code
    end
end
include("generations.jl")
include("literal_prelude.jl")

@testset "conversion must not bind a captured local" begin
    e = skipenv()
    captured = K.pushenv(e, K.EMPTY, K.openbinder!(e, K.mksort(e, K.ZERO)))
    dom = addnode!(e, K.SortTerm, K.ZERO)
    lhs = K.evaluate(e, addnode!(e, K.Pi, dom, addnode!(e, K.Bound, 0)), K.EMPTY, K.IDSUB)
    rhs = K.evaluate(e, addnode!(e, K.Pi, dom, addnode!(e, K.Bound, 1)), captured, K.IDSUB)
    @test !K.defeq(e, lhs, rhs)
end
include("arena_verdicts.jl")
