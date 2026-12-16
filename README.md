# 🌉 BetterSearchLib

**We’re thrilled to announce our $0 seed round, led by a single angel investor who suggested we try arrays.**

A Lean 4 search engine and macOS launcher. On our million-item benchmark,
the first 12 edits took **116 ms**. Upstream took **4.19 seconds**.
That’s **36.21× faster**, which is enough to get us a billboard on the 101
if we can figure out how to monetize a theorem.

Kiran Gopinathan’s [SearchLib](https://github.com/kiranandcode/searchlib)
had a lovely idea. If the result you’re about to click still matches as
you type, it should stay on screen. Then she proved it.

We kept all **26 upstream theorems**, added **five new guarantees about
whole sessions** below, and let the linked lists pursue other opportunities.

## 🧑‍⚖️ Our due diligence was conducted by Lean 4

Take a screen showing `Safari`, `Notes`, `Settings`. Type `S`, then `Sa`,
then backspace to `S`. Safari matched all three queries. Settings missed
one. Even if Settings comes back with a higher score and a warm intro
from a partner at Sequoia, Safari stays first.

| What we put in the pitch deck | What Lean checked |
| --- | --- |
| 🪑 **Founder control** | [`Engine.survivors_first`](SearchLib/Engine.lean) proves that every original row matching **every** edit stays at the front, in order, duplicates included. Backspaces and wholesale rewrites count. |
| 🎯 **Product–market fit** | [`Session.run_inv`](SearchLib/Launcher.lean) proves that from a valid state, any mix of edits, index replacements and reopens leaves only matching rows, within capacity. |
| 🧊 **Cold start, warm start, same demo** | [`Session.cache_independent`](SearchLib/Launcher.lean) proves that two launchers with the same index, capacity, query and screen agree after any future sequence, even with different caches. |
| 🧹 **A clean cap table** | [`Session.reset_forgets`](SearchLib/Launcher.lean) proves that after reopening, the same index and capacity suffice. Even wildly different prior screens produce identical IDs under the same future inputs. |
| 📉 **Growth under control** | [`Session.history_bound`](SearchLib/Launcher.lean) proves that a fresh launcher stores at most **16 transitions**, however long the session runs. Our first metric with a hard ceiling. |

The speedup is a measurement. The five claims above hold for arbitrarily
long finite sequences. We tried putting “for all” on the benchmark slide
and legal made us take it off.

## 🛠️ The founding story

BetterSearchLib grew out of about five minutes of prompting ChatGPT.
The original library deserves credit for making the brief so short.
Its Lean proofs spelled out exactly what the rewrite had to preserve.

The index, cache, screen, ranker inputs and outputs, queries and name keys
now use arrays. When all eight rows still match, the launcher skips ranking.
A million applicants, zero open roles. At least we took the job posting down.

This is an Apache-2.0 derivative of Kiran Gopinathan's
[SearchLib at bd8e3e4](https://github.com/kiranandcode/searchlib/tree/bd8e3e4df5044d45f6195d30484ee06b6be4b7e1).
It includes the original macOS launcher and C ABI.
The Lean library keeps the SearchLib namespace. Use it in place of the upstream package.

## 🚀 Benchmarks

On a million items, the first 12 edits took **116 ms** with the new
launcher, 798 ms with our previous array version and 4.19 seconds
with SearchLib. That’s **6.91× faster than our previous version** and
**36.21× faster than upstream** on the first pass.

The original library promises your result won’t disappear while you type.
We’ve extended that courtesy to your afternoon.

### First 12 edits

Each process starts with an empty search history. These numbers include a
miss, backspacing, a Unicode search and a reset. All times are median
**milliseconds** for the whole sequence, lower is better.

| Items | SearchLib | Previous array | Current | vs. previous | vs. SearchLib |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 0.96 | 0.31 | 0.13 | 2.44× | 7.54× |
| 10,000 | 10.05 | 2.74 | 0.75 | 3.64× | 13.37× |
| 50,000 | 140.67 | 25.19 | 4.42 | 5.71× | 31.86× |
| 100,000 | 356.15 | 57.85 | 10.20 | 5.67× | 34.93× |
| 500,000 | 2,072.62 | 377.80 | 55.32 | 6.83× | 37.47× |
| 1,000,000 | 4,186.86 | 798.42 | 115.61 | 6.91× | 36.21× |

### 60 edits with repeats

This is the original benchmark workload. It repeats the sequence five times
with a reset before each pass. The new launcher remembers the last 16
distinct transitions, so the four replays benefit from cache hits. Use the
first table to judge a fresh session.

| Items | SearchLib | Previous array | Current | vs. previous | vs. SearchLib |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 | 4.94 | 1.66 | 0.20 | 8.30× | **24.68×** |
| 10,000 | 51.64 | 15.50 | 0.96 | 16.20× | **53.96×** |
| 50,000 | 793.38 | 96.51 | 5.96 | 16.19× | **133.07×** |
| 100,000 | 2,147.54 | 282.52 | 18.85 | 14.99× | **113.93×** |
| 500,000 | 11,132.45 | 1,935.66 | 112.72 | 17.17× | **98.76×** |
| 1,000,000 | 21,635.23 | 3,967.84 | 237.91 | 16.68× | **90.94×** |

[Raw timings in microseconds](benchmarks/results.csv) · [Comparison script](benchmarks/compare.py) · [Workload](Bench.lean)

<details>
<summary>Load times, method and reproduction</summary>

Loading includes parsing and filling the first eight slots. Times are in milliseconds.

| Items | SearchLib | Previous array | Current |
| ---: | ---: | ---: | ---: |
| 1,000 | 0.97 | 0.59 | 0.57 |
| 10,000 | 8.27 | 4.96 | 3.84 |
| 50,000 | 50.41 | 29.70 | 26.03 |
| 100,000 | 119.52 | 58.75 | 54.77 |
| 500,000 | 869.21 | 322.52 | 299.63 |
| 1,000,000 | 1,483.31 | 662.36 | 465.66 |

All three native binaries used Lean 4.29.1 on Linux x86-64 (AMD EPYC 9V74).
Each size ran three times per implementation, rotating the order so each ran
first once. Speedups divide the baseline median by the current median before
rounding. All three implementations returned byte-identical screen IDs after
every edit in all 18 comparisons.

The synthetic index cycles through 12 names with unique numeric suffixes.
That distribution puts many prefix matches near the front. Results will vary
with index order, query history and hardware. Edit timings include resets and
rendering the visible IDs. Corpus generation and loading are outside the edit timer.

From a full Git clone with elan, Python 3 and tar installed, run

```sh
python3 benchmarks/compare.py > timings.csv
```

The script builds the same benchmark against the [original library](https://github.com/happyfellow-one/BetterSearchLib/commit/e5c288efb2e8d4c18fbeb0d4da056f7b78a9e92d),
the [previous array version](https://github.com/happyfellow-one/BetterSearchLib/commit/8372f1de237d7ccdc233772647ab6e3ad1b021b3)
and your checkout. It stops if the screens differ.

</details>

## ⚡ How the launcher saves work

SearchLib gives every item in the index a fair hearing. Admirable public
policy. A little generous for an eight-row dropdown.

* **Keep the survivors.** If they fill the screen, the index gets the day off.
* **Check the first 256 items for prefixes.** Prefix matches outrank every
  other new candidate. Once they fill the vacancies, nothing later can
  change the answer. Lean proves this in `quickStep_eq`.
* **Fall back when necessary.** If the window comes up short, search all
  candidates. A refinement can reuse the last complete match set.
* **Remember the previous screen as well as the query.** The same text can
  produce different results depending on which items were pinned. Each cached
  transition carries a proof of its answer. Lean erases the proof at runtime.
  Replacing the index discards the history and the previous candidate pool.

Our first array port also ranked the entire field whenever a seat opened.
Apparently a linked list can be removed in one commit and its work ethic
can survive for several more.

## 🏗️ Build and test

Run `nix develop` for a shell with Elan and Python. If you use direnv with
its shell hook enabled, run `direnv allow` once instead. The checked-in
[`.envrc`](.envrc) loads the flake whenever you enter the repo.

Elan fetches Lean 4.29.1 on first use, as pinned in [lean-toolchain](lean-toolchain).
Already have Elan? You can run these commands directly.

```sh
lake build
lake test
lake build bench
.lake/build/bin/bench 50000 > trace.txt
```

On Apple Silicon with macOS 14 or newer and the Xcode command line tools,
run `app/build.sh` to build the launcher locally.

## Use the fast launcher

```lean
import SearchLib.Launcher

open SearchLib.Launcher

def bar := setIndex (new 2) "1\tnotes\n2\tsafari\n3\tsettings"
#eval screen (type bar "sa") -- "2"
```

## Use the generic engine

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

## 🔬 Proofs and behavior

[testis.lean](testis.lean) checks all 26 upstream theorem names and the five session
guarantees above. It exercises edits,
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
* [Launcher](SearchLib/Launcher.lean) proves that typing, replacing the index
  and resetting have the same effect as the generic engine via `type_correct`,
  `setIndex_correct` and `reset_correct`.

The fast path is specific to the launcher's ranking policy. Arbitrary rankers
still use the generic engine and its eager cache. Lean callers can use
`Launcher.State.model` to obtain that engine from the new launcher state.
Reading `state.cache` explicitly rebuilds the full match array. The C interface
is unchanged.

A fresh query with few prefix hits may still scan the whole index and pay
for the window check. Exclusion checks cost up to k item comparisons per
visited candidate. Substring matching can take query length times key length
in the worst case.
