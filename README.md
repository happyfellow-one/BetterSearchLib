# BetterSearchLib

like search lib but much better

Kiran Gopinathan’s [SearchLib](https://github.com/kiranandcode/searchlib)
proves something every search bar ought to promise. If the result you’re
about to click still matches as you type, it stays on screen.

We kept all 26 theorems. Fortunately, keeping the linked lists was never
one of the guarantees.

BetterSearchLib grew out of about five minutes of prompting ChatGPT.
The original library deserves credit for making the brief so short.
Its Lean 4 proofs spelled out exactly what the rewrite had to preserve.

The index, cache, screen, ranker inputs and outputs, queries and name keys
now use arrays. When every visible item still matches and the screen is
full, the engine politely declines to rank a million candidates for zero
available seats.

This is an Apache-2.0 derivative of Kiran Gopinathan's
[SearchLib at bd8e3e4](https://github.com/kiranandcode/searchlib/tree/bd8e3e4df5044d45f6195d30484ee06b6be4b7e1).
It includes the original macOS launcher and C ABI.
The Lean library keeps the SearchLib namespace. Use it in place of the upstream package.

## Benchmarks

At one million items, SearchLib took 22.66 seconds to process 60 edits.
BetterSearchLib took 4.17 seconds. Both showed exactly the same results,
so we’ve taken the liberty of returning the other 18.49 seconds to the user.

Each row compares the original list implementation with BetterSearchLib on
the same synthetic index. Times are medians in **milliseconds**. The edit
columns cover the entire sequence of 60 query changes. All 30 paired runs
returned identical screen IDs after every edit.

| Items | List load | Array load | Load speedup | List edits | Array edits | Edit speedup |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 1.82 | 0.81 | 2.24× | 7.97 | 1.78 | **4.47×** |
| 10,000 | 12.09 | 6.48 | 1.87× | 67.96 | 17.53 | **3.88×** |
| 50,000 | 54.22 | 28.16 | 1.93× | 694.09 | 82.82 | **8.38×** |
| 100,000 | 108.29 | 56.98 | 1.90× | 1,846.71 | 250.53 | **7.37×** |
| 500,000 | 763.27 | 375.19 | 2.03× | 11,285.28 | 2,294.89 | **4.92×** |
| 1,000,000 | 1,403.68 | 635.19 | 2.21× | 22,656.36 | 4,165.35 | **5.44×** |

[Raw timings in microseconds](benchmarks/results.csv) · [Comparison script](benchmarks/compare.py) · [Workload](Bench.lean)

<details>
<summary>Method and reproduction</summary>

Both native binaries used Lean 4.29.1 on Linux x86-64 (AMD EPYC 9V74).
Each size ran five times per implementation, alternating which ran first.
Speedups divide the upstream median by the array median before rounding.

The index cycles through 12 names with unique numeric suffixes. Loading
includes parsing and filling the first eight slots. Each run resets the
screen five times and replays the same 12 edits after each reset, including
refinements, backspacing, a miss and a Unicode query. Edit timings include
resets and rendering the visible IDs. Corpus generation is outside the timer.
Results depend on hardware, the match distribution and the query sequence.

From a full Git clone with elan, Python 3 and tar installed, run

```sh
python3 benchmarks/compare.py > timings.csv
```

The script builds the same benchmark against the original library in
[the first commit](https://github.com/happyfellow-one/BetterSearchLib/commit/e5c288efb2e8d4c18fbeb0d4da056f7b78a9e92d)
and the current checkout. It stops if any pair returns different screen IDs.

</details>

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
