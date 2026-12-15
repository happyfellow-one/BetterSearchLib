# SearchLib Array

A Lean 4 search engine that keeps matching results pinned across edits and late updates.
The index, cache, screen, ranker inputs and outputs, queries and name keys are arrays.
The original macOS launcher and C ABI are included.

This is an Apache-2.0 derivative of Kiran Gopinathan's
[SearchLib at bd8e3e4](https://github.com/kiranandcode/searchlib/tree/bd8e3e4df5044d45f6195d30484ee06b6be4b7e1).
The Lean library keeps the SearchLib namespace. Use it in place of the upstream package.

## Build and test

Install elan. The toolchain file selects Lean 4.29.1. No additional Lean packages are needed.

```sh
lake build
lake test
lake build bench
.lake/build/bin/bench 50000 > trace.txt
```

On Apple Silicon with macOS 14 or newer and the Xcode command line tools,
run `app/build.sh` to build the launcher locally.

## Use the engine

```lean
import SearchLib

open SearchLib

def key (s : String) : Array Char := s.foldl Array.push #[]
def matcher := Text.fuzzy key
def ranker : SubRanker (Array Char) String where
  rank _ xs := xs
  subset h := h

def initial := (Engine.empty 2 #[]).setIndex matcher ranker #["notes", "safari", "settings"]
#eval (initial.type matcher ranker (key "s")).screen  -- #["notes", "safari"]
#eval (initial.type matcher ranker (key "sa")).screen -- #["safari"]
```

Normalize names and queries consistently before matching. The built-in text matchers
compare Unicode scalar values and are case-sensitive. The launcher ranks prefixes,
then other contiguous matches, then remaining fuzzy matches. Upstream's
`startsWord` tries every suffix, so a match inside a word counts too.

## Proofs and behavior

[Tests.lean](Tests.lean) checks all 26 upstream theorem names and exercises edits,
late arrivals, Unicode, malformed records, duplicate items and zero capacity.
Array statements use `.size`, `[0]?` and `Prefix`. List views express mathematical
relations inside erased proofs. Search, text scans and the launcher execute on arrays.

* [Results](SearchLib/Results.lean) proves refinement stability and cache reuse.
  [firstMatches_eq](SearchLib/ArrayLemmas.lean) proves that stopping at the kth hit
  gives exactly the full filter followed by take.
* [Step](SearchLib/Step.lean) proves pinned survivors, head stability and the size bound
  for any ranker. The `fill_eq` proof covers skipping ranking on a full screen and
  stopping after enough unpinned candidates have been found.
* [Engine](SearchLib/Engine.lean) proves the invariant and equivalence to the specified
  step for edits, index replacements and reset. A still-matching pinned item can survive
  removal from the index until reset. Duplicate candidates retain their multiplicity.
* [Text](SearchLib/Matchers/Text.lean) proves the indexed scans against subsequence,
  prefix and infix relations. [Launcher.rank_eq](SearchLib/Launcher.lean) verifies
  one-pass grouping against the original three-filter order.

A refinement scans the previous cache. Other edits scan the index. The engine
maintains the entire matching cache even with a full screen. When slots open,
the launcher ranks the full candidate array. Exclusion checks cost up to k
item comparisons per visited candidate, intended for small screens. Substring
matching can take query length times key length in the worst case.

## Native benchmark

Median of five alternating Linux x86-64 runs with Lean 4.29.1 on 50,000 synthetic
items, eight visible slots and five repetitions of a 12-edit sequence.
All returned ID traces were byte-identical. Loading includes parsing and the
initial screen. Edits include resets and ID rendering. Times depend on the host and workload.

| Operation | Upstream | Array port | Speedup |
| --- | ---: | ---: | ---: |
| Load | 55.76 ms | 27.25 ms | 2.05× |
| 60 edits | 636.69 ms | 83.78 ms | 7.60× |

To reproduce from a Git checkout, the first commit contains the unmodified
upstream library and launcher. Run these commands after building the benchmark above.

```sh
base=$(mktemp -d)
git archive "$(git rev-list --max-parents=0 HEAD)" | tar -x -C "$base"
cp Bench.lean "$base/"
printf '\nlean_exe bench where\n  root := `Bench\n' >> "$base/lakefile.lean"
(cd "$base" && lake build bench)
for i in 1 2 3 4 5; do
  "$base/.lake/build/bin/bench" 50000 > "$base/upstream.txt"
  .lake/build/bin/bench 50000 > "$base/array.txt"
  cmp "$base/upstream.txt" "$base/array.txt" || exit 1
done
```
