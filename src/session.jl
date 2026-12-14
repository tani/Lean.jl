struct Edit
    handle::NativeHandle
    peak_ns::UInt64
    score::Float64
end

"""
    Lean.Session(env::Lean.Environment; capacity = 4)

An editor session for documents elaborated independently from the same base.
Keep up to `capacity` native command snapshots, favoring expensive, frequently
edited documents. Use `empty!(session)` to discard them.
"""
mutable struct Session
    const base::Environment
    const capacity::Int
    const cache::Dict{String, Edit}
    const lock::ReentrantLock
    revisions::Int
    failed::Int
    warm_starts::Int
    evictions::Int
    elapsed_ns::UInt64
    function Session(base::Environment; capacity::Int = 4)
        if capacity < 1
            throw(ArgumentError("capacity must be positive"))
        end
        return new(base, capacity, Dict{String, Edit}(), ReentrantLock(), 0, 0, 0, 0, 0)
    end
end

function Base.empty!(s::Session)
    lock(s.lock) do
        empty!(s.cache)
    end
    return s
end

"""
    Lean.profile(session)

Return cumulative counts, elapsed frontend time and retained documents.
A warm start offers a previous snapshot to Lean. Lean decides how much of
its parser and elaborator state can be reused.
"""
function profile(s::Session)
    return lock(s.lock) do
        return (;
            s.revisions, s.failed, s.warm_starts, s.evictions, elapsed_ns = Int(s.elapsed_ns),
            retained = sort!(collect(keys(s.cache))),
        )
    end
end

# Discount historical cost on every successful edit. Reuse lowers the current
# latency, so value a repeat by its peak observed cost rather than the warm time.
function remember!(s::Session, key, handle, ns)
    for (name, entry) in s.cache
        s.cache[name] = Edit(entry.handle, entry.peak_ns, entry.score * 0.75)
    end
    old = get(s.cache, key, nothing)
    peak = isnothing(old) ? ns : max(old.peak_ns, ns)
    score = isnothing(old) ? Float64(peak) : old.score + peak
    if isnothing(old) && length(s.cache) == s.capacity
        victim = argmin(name -> s.cache[name].score, keys(s.cache))
        if score < s.cache[victim].score
            return
        end
        delete!(s.cache, victim)
        s.evictions += 1
    end
    s.cache[key] = Edit(handle, peak, score)
    return
end

# Publish only fully elaborated revisions. In particular a failed edit does
# not replace a previous valid document or carry its declarations forward.
function revise!(s::Session, key, source)
    old = get(s.cache, key, nothing)
    previous = isnothing(old) ? nothing : old.handle
    start = time_ns()
    next, output = try
        frontend(s.base, "edit", key, source, previous)
    catch
        s.failed += 1
        rethrow()
    end
    ns = time_ns() - start
    s.revisions += 1
    s.elapsed_ns += ns
    s.warm_starts += !isnothing(old)
    remember!(s, key, next.handle, ns)
    return next, output
end

"""
    Lean.update!(session, filename, source; stdout) -> Lean.Environment

Replace the complete command text of one document and return its new environment.
The filename identifies a document in this session. No file is read or written.
As in the Lean editor, unchanged commands may be reused without repeating effects.
Use `Lean.elaborate(env, source)` to execute all commands again.
"""
function update!(s::Session, filename::AbstractString, source::AbstractString; stdout::IO = Base.stdout)
    next, output = lock(s.lock) do
        revise!(s, String(filename), source)
    end
    write(stdout, output)
    return next
end
