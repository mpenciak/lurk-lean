module

/-!
# Shared Parallel Range Combinators (`Lurk.Util`)

Provides `@[inline, specialize]` parallel range combinators (`parallelChunks`, `parallelChunkAll`,
`parallelMap`, `parallelAll`) built directly on Lean's `Task.spawn` with zero external or Mathlib
dependencies (`D4`) and zero `@[extern]` primitives (`D2`/`D40`).

Each combinator executes sequentially below `minPar` (or when `maxTasks ≤ 1` / `minChunk = 0`) and
otherwise partitions `[0, n)` into contiguous chunks `[lo_t, hi_t)`, spawning `numTasks - 1`
background `Task`s and running the final chunk on the calling thread before combining results.
Observational equivalence to sequential evaluation is proved once in
`proofs/LurkProofs/Util/Parallel.lean` (`docs/proof-modernization-design.md` §5.3, `D87`).
-/

@[expose] public section

namespace Lurk.Util

/-- Evaluate `f` sequentially across `[lo, hi)` into an `Array` of length `hi - lo`. -/
@[inline, specialize] def mapRange {α : Type} (lo hi : Nat) (f : Nat → α) : Array α :=
  Array.ofFn (n := hi - lo) fun j => f (lo + j.val)

/-- Tail-recursive short-circuiting conjunction of `p i` for `i ∈ [i, hi)`. -/
@[inline, specialize] def allRangeLoop (hi : Nat) (p : Nat → Bool) (i : Nat) : Bool :=
  if i < hi then
    if p i then allRangeLoop hi p (i + 1) else false
  else
    true
termination_by hi - i

/-- Check `p i = true` sequentially across `i ∈ [lo, hi)`. -/
@[inline, specialize] def allRange (lo hi : Nat) (p : Nat → Bool) : Bool :=
  allRangeLoop hi p lo

/-- Execute a range-producing function `runChunk : (lo hi : Nat) → Array α` across `[0, n)` in
contiguous chunks, spawning up to `maxTasks - 1` worker tasks via `Task.spawn` (and running the
final chunk on the calling thread) when `n ≥ minPar`. -/
@[inline, specialize] def parallelChunks {α : Type} (n : Nat)
    (minPar : Nat := 512) (maxTasks : Nat := 16) (minChunk : Nat := 256)
    (runChunk : Nat → Nat → Array α) : Array α :=
  if n < minPar || maxTasks ≤ 1 || minChunk == 0 then
    runChunk 0 n
  else
    let numTasks := max 1 (min maxTasks ((n + minChunk - 1) / minChunk))
    if numTasks ≤ 1 then
      runChunk 0 n
    else
      let chunkSize := (n + numTasks - 1) / numTasks
      let tasks : Array (Task (Array α)) := Array.ofFn (n := numTasks - 1) fun t =>
        let lo := min n (t.val * chunkSize)
        let hi := min n ((t.val + 1) * chunkSize)
        if lo < hi then Task.spawn fun _ => runChunk lo hi else Task.pure #[]
      let lastLo := min n ((numTasks - 1) * chunkSize)
      let lastHi := min n (numTasks * chunkSize)
      let lastChunk := if lastLo < lastHi then runChunk lastLo lastHi else #[]
      let prefixOut := tasks.foldl (init := Array.emptyWithCapacity n) fun acc task =>
        acc ++ task.get
      prefixOut ++ lastChunk

/-- Execute a range predicate `checkChunk : (lo hi : Nat) → Bool` across `[0, n)` in contiguous
chunks, spawning up to `maxTasks - 1` worker tasks via `Task.spawn` (and checking the final chunk
on the calling thread) when `n ≥ minPar`, returning the logical conjunction across all chunks. -/
@[inline, specialize] def parallelChunkAll (n : Nat)
    (minPar : Nat := 512) (maxTasks : Nat := 16) (minChunk : Nat := 256)
    (checkChunk : Nat → Nat → Bool) : Bool :=
  if n < minPar || maxTasks ≤ 1 || minChunk == 0 then
    checkChunk 0 n
  else
    let numTasks := max 1 (min maxTasks ((n + minChunk - 1) / minChunk))
    if numTasks ≤ 1 then
      checkChunk 0 n
    else
      let chunkSize := (n + numTasks - 1) / numTasks
      let tasks : Array (Task Bool) := Array.ofFn (n := numTasks - 1) fun t =>
        let lo := min n (t.val * chunkSize)
        let hi := min n ((t.val + 1) * chunkSize)
        if lo < hi then Task.spawn fun _ => checkChunk lo hi else Task.pure true
      let lastLo := min n ((numTasks - 1) * chunkSize)
      let lastHi := min n (numTasks * chunkSize)
      let lastOk := if lastLo < lastHi then checkChunk lastLo lastHi else true
      let prefixOk := tasks.foldl (init := true) fun acc task => acc && task.get
      prefixOk && lastOk

/-- Map `f : Nat → α` across `[0, n)` in parallel chunks via `parallelChunks`. -/
@[inline, specialize] def parallelMap {α : Type} (n : Nat)
    (minPar : Nat := 512) (maxTasks : Nat := 16) (minChunk : Nat := 256)
    (f : Nat → α) : Array α :=
  parallelChunks n minPar maxTasks minChunk (fun lo hi => mapRange lo hi f)

/-- Check `p : Nat → Bool` for all `i ∈ [0, n)` in parallel chunks via `parallelChunkAll`. -/
@[inline, specialize] def parallelAll (n : Nat)
    (minPar : Nat := 512) (maxTasks : Nat := 16) (minChunk : Nat := 256)
    (p : Nat → Bool) : Bool :=
  parallelChunkAll n minPar maxTasks minChunk (fun lo hi => allRange lo hi p)

end Lurk.Util
