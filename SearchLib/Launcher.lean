-- Modified from kiranandcode/searchlib bd8e3e4 for the array-based port.
import SearchLib.Engine
import SearchLib.Matchers.Text

/-!
# The launcher instance

The app in `app/` runs this: fuzzy matching on a lowercased name, a ranker
that prefers prefix and substring matches, and a C interface. Items cross
the boundary as lines `id<TAB>name`; the screen comes back as ids.
-/

namespace SearchLib.Launcher

structure Item where
  id : Nat
  name : Array Char
  deriving DecidableEq

abbrev matcher : Matcher (Array Char) Item := Text.fuzzy Item.name

/-- Upstream tries every suffix, including those inside words. -/
def startsWord := Text.isInfix

private structure Groups where
  prefixes : Array Item := #[]
  infixes : Array Item := #[]
  rest : Array Item := #[]

private def add (q : Array Char) (g : Groups) (x : Item) : Groups :=
  if q.isPrefixOf x.name then { g with prefixes := g.prefixes.push x }
  else if startsWord q x.name then { g with infixes := g.infixes.push x }
  else { g with rest := g.rest.push x }

private def flatten (g : Groups) := g.prefixes ++ g.infixes ++ g.rest

private theorem groups_eq (q : Array Char) (xs : Array Item) :
    xs.foldl (add q) {} = {
      prefixes := xs.filter (fun x => q.isPrefixOf x.name)
      infixes := xs.filter (fun x => !q.isPrefixOf x.name && startsWord q x.name)
      rest := xs.filter (fun x => !q.isPrefixOf x.name && !startsWord q x.name)
    } := by
  by_cases h : xs.size = 0
  · rw [Array.eq_empty_of_size_eq_zero h]; rfl
  obtain ⟨ys, y, rfl⟩ := Array.eq_push_of_size_ne_zero h
  rw [Array.foldl_push, groups_eq q ys]
  cases hp : q.isPrefixOf y.name <;> cases hw : startsWord q y.name <;>
    simp [add, hp, hw]
termination_by xs.size
decreasing_by grind

/-- Classify each candidate once, preserving index order within each group. -/
def ranker : SubRanker (Array Char) Item where
  rank q xs := flatten (xs.foldl (add q) {})
  subset := by
    intro q xs x hx
    simp only [groups_eq, flatten, Array.mem_append, Array.mem_filter] at hx
    rcases hx with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h

/-- The one-pass ranker has the same order and multiplicities as three filters. -/
theorem rank_eq (q : Array Char) (xs : Array Item) :
    ranker.rank q xs =
      xs.filter (fun x => q.isPrefixOf x.name) ++
      xs.filter (fun x => !q.isPrefixOf x.name && startsWord q x.name) ++
      xs.filter (fun x => !q.isPrefixOf x.name && !startsWord q x.name) := by
  simp only [ranker, groups_eq, flatten]

/-- Examine a small window for high-priority matches before paying for a full scan. -/
private def front (xs keep : Array Item) (q : Array Char) :=
  keep ++ (xs.take 256).filter (fun x => q.isPrefixOf x.name && x ∉ keep)

/-- No candidate outside the window can precede one of its prefix matches. -/
private theorem front_prefix (xs keep : Array Item) (q : Array Char) :
    Prefix (front xs keep q)
      (keep ++ (ranker.rank q (xs.filter (matcher.hits q))).filter (fun x => x ∉ keep)) := by
  have skip : (xs.take 256).filter (fun x => q.isPrefixOf x.name && x ∉ keep) =
      (((xs.take 256).filter (matcher.hits q)).filter
        (fun x => q.isPrefixOf x.name)).filter (fun x => x ∉ keep) := by
    rw [Array.filter_filter, Array.filter_filter]
    congr 1
    funext x
    by_cases hp : q.isPrefixOf x.name = true
    · have hit : matcher.hits q x = true :=
        (Text.subsequence_iff q x.name).mpr ((Text.prefix_iff _ _).mp hp).sublist
      simp [hp, hit]
    · simp [hp]
  rw [rank_eq, front, skip]
  simp only [Prefix, Array.toList_append, Array.toList_filter, take_list,
    List.filter_append]
  have h := (List.take_prefix 256 xs.toList).filter (matcher.hits q)
  have h' := (h.filter (fun x => q.isPrefixOf x.name)).filter (fun x => decide (x ∉ keep))
  obtain ⟨t, ht⟩ := h'
  rw [← ht]
  simp only [List.append_assoc]
  exact ⟨_, List.append_assoc _ _ _⟩

/-- Retain one complete candidate set from a fallback scan. Even after a
different edit, this is a valid starting point for any refinement of its query. -/
structure Pool (xs : Array Item) where
  q : Array Char
  items : Array Item
  valid : items = xs.filter (matcher.hits q)

private def candidates (xs : Array Item) (pool : Option (Pool xs)) (q : Array Char) :
    Pool xs :=
  match pool with
  | some prev =>
    if h : matcher.refines? prev.q q then
      ⟨q, prev.items.filter (matcher.hits q), by
        rw [prev.valid]; exact incremental matcher xs (matcher.refines?_sound h)⟩
    else ⟨q, xs.filter (matcher.hits q), rfl⟩
  | none => ⟨q, xs.filter (matcher.hits q), rfl⟩

private theorem candidates_eq (xs : Array Item) (pool : Option (Pool xs)) (q : Array Char) :
    (candidates xs pool q).items = xs.filter (matcher.hits q) := by
  rw [(candidates xs pool q).valid]
  have h : (candidates xs pool q).q = q := by
    cases pool <;> simp only [candidates]
    split <;> rfl
  rw [h]

def quickStep (xs : Array Item) (k : Nat) (old : Array Item) (q : Array Char)
    (pool : Option (Pool xs)) : Array Item × Option (Pool xs) :=
  let keep := old.filter (matcher.hits q)
  if k ≤ keep.size then (keep.take k, pool)
  else
    let probe := front xs keep q
    if k ≤ probe.size then (probe.take k, pool)
    else
      let full := candidates xs pool q
      (fill keep k fun _ => ranker.rank q full.items, some full)

private theorem take_eq_of_prefix {a b : Array Item} {k : Nat} (h : Prefix a b)
    (hk : k ≤ a.size) : a.take k = b.take k := by
  obtain ⟨t, ht⟩ := h
  apply Array.toList_inj.mp
  rw [take_list, take_list, ← ht, List.take_append_of_le_length (by simpa using hk)]

theorem quickStep_eq (xs : Array Item) (k : Nat) (old : Array Item) (q : Array Char) :
    ∀ pool, (quickStep xs k old q pool).1 = step matcher ranker.rank xs k old q := by
  intro pool
  simp only [quickStep, step, fill_eq, candidates_eq]
  split
  · exact take_eq_of_prefix (by simp [Prefix]) (by assumption)
  split
  · exact take_eq_of_prefix (front_prefix _ _ _) (by assumption)
  · rfl

/-- An exact transition, scoped to one immutable index and capacity. Two identical
queries may have different answers because the previous screen pins survivors. -/
structure Transition (index : Array Item) (k : Nat) where
  old : Array Item
  q : Array Char
  result : Array Item
  valid : result = step matcher ranker.rank index k old q

structure State where
  index : Array Item
  k : Nat
  query : Array Char
  screen : Array Item
  pool : Option (Pool index) := none
  recent : Array (Transition index k) := #[]

/-- The original eager engine as a specification. The launcher never needs to
materialize this full cache at runtime. -/
def State.model (s : State) : Engine (Array Char) Item :=
  ⟨s.index, s.k, s.query, s.index.filter (matcher.hits s.query), s.screen⟩

/-- For callers that explicitly need the full eager cache. This scans the index. -/
def State.cache (s : State) := s.model.cache

abbrev State.Inv (m : Matcher (Array Char) Item) (s : State) := s.model.Inv m

instance : Coe State (Engine (Array Char) Item) := ⟨State.model⟩
instance : Nonempty State := ⟨⟨#[], 8, #[], #[], none, #[]⟩⟩

/-- A bounded FIFO of transitions. A proof carried by each entry is erased. -/
def edit (s : State) (q : Array Char) : State :=
  let hit := s.recent.find? (fun t => t.q == q && t.old == s.screen)
  match hit with
  | some t => { s with query := q, screen := t.result }
  | none =>
    let next := quickStep s.index s.k s.screen q s.pool
    let t : Transition s.index s.k := ⟨s.screen, q, next.1, quickStep_eq _ _ _ _ _⟩
    let recent := if s.recent.size < 16 then s.recent else s.recent.extract 1 s.recent.size
    { s with query := q, screen := next.1, pool := next.2, recent := recent.push t }

theorem edit_correct (s : State) (q : Array Char) :
    (edit s q).model = s.model.type matcher ranker q := by
  have hc : (if matcher.refines? s.query q then
      (s.index.filter (matcher.hits s.query)).filter (matcher.hits q)
      else s.index.filter (matcher.hits q)) = s.index.filter (matcher.hits q) := by
    split
    · exact incremental matcher _ (matcher.refines?_sound (by assumption))
    · rfl
  simp only [edit]
  split
  · rename_i t ht
    have he := Array.find?_some ht
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    have hv := t.valid
    rw [he.1, he.2] at hv
    simp only [State.model, Engine.type, hc, hv]
    rfl
  · simp only [State.model, Engine.type, hc, quickStep_eq]
    rfl

def parseItems (s : String) : Array Item := Id.run do
  let mut items := #[]
  for line in s.split '\n' do
    let parts := (line.split '\t').toArray
    if h : parts.size = 2 then
      if let some id := parts[0].toNat? then
        items := items.push { id, name := parts[1].foldl Array.push #[] }
  return items

def renderIds (xs : Array Item) : String := Id.run do
  let mut out := ""
  for x in xs do
    if !out.isEmpty then out := out.push '\n'
    out := out ++ toString x.id
  return out

/-! The C interface. Each function consumes its arguments; the caller owns
the returned state. -/

@[export searchlib_new] def new (k : UInt32) : State := ⟨#[], k.toNat, #[], #[], none, #[]⟩
@[export searchlib_set_index] def setIndex (s : State) (packed : String) : State :=
  let xs := parseItems packed
  let next := quickStep xs s.k s.screen s.query none
  ⟨xs, s.k, s.query, next.1, next.2, #[]⟩
@[export searchlib_type] def type (s : State) (q : String) : State :=
  edit s (q.foldl Array.push #[])
@[export searchlib_reset] def reset (s : State) : State :=
  { s with query := #[], screen := s.index.take s.k }
@[export searchlib_screen] def screen (s : State) : String := renderIds s.screen

theorem new_inv (k : UInt32) : (new k).Inv matcher :=
  Engine.empty_inv matcher k.toNat #[]

theorem type_correct (s : State) (q : String) :
    (type s q).model = s.model.type matcher ranker (q.foldl Array.push #[]) :=
  edit_correct _ _

theorem setIndex_correct (s : State) (packed : String) :
    (setIndex s packed).model = s.model.setIndex matcher ranker (parseItems packed) := by
  simp only [setIndex, State.model, quickStep_eq]
  rfl

theorem reset_correct (s : State) : (reset s).model = s.model.reset matcher := by
  simp only [State.model, reset, Engine.reset]
  have h : matcher.hits #[] = fun _ => true := matcher.hits_top_eq
  rw [h, filter_true_id]
  rfl

namespace Session

/-- The three operations on an open launcher, in chronological order. -/
inductive Event where
  | query (text : String)
  | replace (packed : String)
  | reopen

def applyEvent (s : State) : Event → State
  | .query q => type s q
  | .replace xs => setIndex s xs
  | .reopen => reset s

def run (s : State) (events : List Event) := events.foldl applyEvent s

/-- Every reachable screen fits its capacity and contains only matches. -/
theorem run_inv (s : State) (hs : s.Inv matcher) (events : List Event) :
    (run s events).Inv matcher := by
  induction events generalizing s with
  | nil => exact hs
  | cons e es ih =>
    apply ih (applyEvent s e)
    change (applyEvent s e).model.Inv matcher
    cases e with
    | query q =>
      rw [applyEvent, type_correct]
      exact (Engine.type_correct matcher ranker _ hs _).2
    | replace xs =>
      rw [applyEvent, setIndex_correct]
      exact (Engine.setIndex_correct matcher ranker _ _).2
    | reopen =>
      rw [applyEvent, reset_correct]
      exact (Engine.reset_correct matcher _).2

/-- Neither the candidate pool nor the FIFO can influence any future screen. -/
theorem cache_independent (a b : State) (h : a.model = b.model) (events : List Event) :
    (run a events).model = (run b events).model := by
  induction events generalizing a b with
  | nil => exact h
  | cons e es ih =>
    apply ih (applyEvent a e) (applyEvent b e)
    cases e <;> simp only [applyEvent, type_correct, setIndex_correct, reset_correct, h]

/-- Reopening erases the visible effect of all prior edits, even on later queries. -/
theorem reset_forgets (a b : State) (hi : a.index = b.index) (hk : a.k = b.k)
    (events : List Event) :
    screen (run (reset a) events) = screen (run (reset b) events) := by
  have hm : (reset a).model = (reset b).model := by
    simp only [reset, State.model, hi, hk]
  exact congrArg (fun e => renderIds e.screen)
    (cache_independent _ _ hm events)

private theorem edit_bound (s : State) (q : Array Char) (h : s.recent.size ≤ 16) :
    (edit s q).recent.size ≤ 16 := by
  simp only [edit]
  split
  · exact h
  · simp only [Array.size_push]
    split <;> simp <;> omega

/-- A session of any length uses at most sixteen transition slots. -/
theorem history_bound (k : UInt32) (events : List Event) :
    (run (new k) events).recent.size ≤ 16 := by
  suffices ∀ s : State, s.recent.size ≤ 16 → (run s events).recent.size ≤ 16 from
    this (new k) (Nat.zero_le _)
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro s h
    apply ih (applyEvent s e)
    cases e with
    | query q => exact edit_bound s _ h
    | replace xs => exact Nat.zero_le _
    | reopen => exact h

end Session
end SearchLib.Launcher
