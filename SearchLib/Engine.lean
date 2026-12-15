-- Modified from kiranandcode/searchlib bd8e3e4 for the array-based port.
import SearchLib.Step

/-!
# The engine

A search bar runs `Engine.type` on every keystroke, `Engine.setIndex` when
results arrive and `Engine.reset` when it opens. The theorems below say the
engine computes exactly `step`, takes a proved shortcut when the query was
refined, and keeps an invariant from which every `step_*` guarantee follows.
-/

namespace SearchLib

variable {Q α : Type} [DecidableEq α]

/-- A ranker that only reorders and drops candidates. The engine needs this
    to know that everything it shows still matches. -/
structure SubRanker (Q α : Type) where
  rank : Ranker Q α
  subset : ∀ {q xs x}, x ∈ rank q xs → x ∈ xs

structure Engine (Q α : Type) where
  index : Array α
  k : Nat
  query : Q
  /-- the matches of `query`, kept so a refinement can re-filter them -/
  cache : Array α
  screen : Array α

namespace Engine

variable (m : Matcher Q α) (r : SubRanker Q α)

/-- `step` with its candidate array passed in. -/
def stepWith (k : Nat) (screen : Array α) (q' : Q) (cands : Array α) : Array α :=
  let keep := screen.filter (m.hits q')
  fill keep k fun _ => r.rank q' cands

/-- What the engine keeps true. -/
def Inv (e : Engine Q α) : Prop :=
  e.cache = e.index.filter (m.hits e.query) ∧ e.screen.size ≤ e.k ∧
    ∀ x ∈ e.screen, m.hits e.query x = true

/-- A fresh engine with nothing indexed. -/
def empty (k : Nat) (q : Q) : Engine Q α := ⟨#[], k, q, #[], #[]⟩

/-- A keystroke, or any edit to the query. -/
def type (e : Engine Q α) (q' : Q) : Engine Q α :=
  let cands := if m.refines? e.query q' then e.cache.filter (m.hits q')
               else e.index.filter (m.hits q')
  { e with query := q', cache := cands, screen := stepWith m r e.k e.screen q' cands }

/-- New or late results; the query is unchanged. -/
def setIndex (e : Engine Q α) (index : Array α) : Engine Q α :=
  let cands := index.filter (m.hits e.query)
  { e with index, cache := cands, screen := stepWith m r e.k e.screen e.query cands }

/-- Opening the bar: the stateless screen for the top query. -/
def reset [m.HasTop] (e : Engine Q α) : Engine Q α :=
  { e with query := (Matcher.HasTop.top m), cache := e.index, screen := e.index.take e.k }

omit [DecidableEq α] in
theorem filter_hits_mem {l : Array α} {q : Q} : ∀ y ∈ l.filter (m.hits q), m.hits q y = true :=
  fun _ hy => (Array.mem_filter.mp hy).2

theorem stepWith_hits (k : Nat) (screen : Array α) (q' : Q) (cands : Array α)
    (hc : ∀ y ∈ cands, m.hits q' y = true) :
    ∀ x ∈ stepWith m r k screen q' cands, m.hits q' x = true := by
  intro x hx
  simp only [stepWith, fill_eq] at hx
  have hx' := mem_take hx
  simp only [Array.mem_append, Array.mem_filter] at hx'
  rcases hx' with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact hc x (r.subset h)

omit [DecidableEq α] in
theorem empty_inv (k : Nat) (q : Q) : (empty k q : Engine Q α).Inv m :=
  ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩

/-- **The engine runs `step`**, cache and all, and keeps its invariant. -/
theorem type_correct (e : Engine Q α) (he : e.Inv m) (q' : Q) :
    (e.type m r q').screen = step m r.rank e.index e.k e.screen q' ∧ (e.type m r q').Inv m := by
  obtain ⟨hc, -, -⟩ := he
  have hcands : (if m.refines? e.query q' then e.cache.filter (m.hits q')
               else e.index.filter (m.hits q')) = e.index.filter (m.hits q') := by
    split
    · rename_i h; rw [hc]; exact incremental m e.index (m.refines?_sound h)
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [type, hcands]; rfl
  · simp only [type, hcands]
  · simp only [type, stepWith, fill_eq]; exact take_le _ _
  · simp only [type, hcands]; exact stepWith_hits m r _ _ _ _ (filter_hits_mem m)

/-- Late results run `step` with the same query and keep the invariant. -/
theorem setIndex_correct (e : Engine Q α) (index : Array α) :
    (e.setIndex m r index).screen = step m r.rank index e.k e.screen e.query ∧
      (e.setIndex m r index).Inv m :=
  ⟨rfl, rfl, (by simp only [setIndex, stepWith, fill_eq]; exact take_le _ _), stepWith_hits m r _ _ _ _ (filter_hits_mem m)⟩

omit [DecidableEq α] in
/-- Opening shows the stateless screen (the recents) and sets up the invariant. -/
theorem reset_correct [m.HasTop] (e : Engine Q α) :
    (e.reset m).screen = results m e.index e.k (Matcher.HasTop.top m) ∧ (e.reset m).Inv m := by
  refine ⟨(default_is_recents m e.index e.k).symm, ?_, ?_, ?_⟩
  · simp only [reset]
    have := m.hits_top_eq
    rw [this, filter_true_id]
  · exact take_le _ _
  · intro x _; exact Matcher.HasTop.hits_top (m := m) x

/-! The user-facing guarantees, for the engine. -/

theorem no_vanishing (e : Engine Q α) (he : e.Inv m) (q' : Q) {x : α}
    (hx : x ∈ e.screen) (hm : m.hits q' x = true) : x ∈ (e.type m r q').screen := by
  rw [(type_correct m r e he q').1]
  exact step_no_vanishing m r.rank e.index e.k e.screen q' he.2.1 hx hm

theorem head_stays (e : Engine Q α) (he : e.Inv m) (q' : Q) {x : α}
    (hs : e.screen[0]? = some x) (hm : m.hits q' x = true) :
    (e.type m r q').screen[0]? = some x := by
  rw [(type_correct m r e he q').1]
  exact step_head m r.rank e.index e.k e.screen q' he.2.1 hs hm

theorem late_results (e : Engine Q α) (he : e.Inv m) (index : Array α) :
    Prefix e.screen (e.setIndex m r index).screen := by
  rw [(setIndex_correct m r e index).1]
  exact step_late_results m r.rank index e.k e.screen e.query he.2.1 he.2.2

/-- Across any sequence of edits, the original rows matching every query
    still lead the screen, in order and with their original multiplicities. -/
theorem survivors_first (e : Engine Q α) (he : e.Inv m) (qs : List Q) :
    Prefix (e.screen.filter fun x => qs.all fun q => m.hits q x)
      (qs.foldl (fun s q => s.type m r q) e).screen := by
  induction qs generalizing e with
  | nil => simp [Prefix, filter_true_id]
  | cons q qs ih =>
    obtain ⟨hs, hi⟩ := type_correct m r e he q
    have hp := step_stable m r.rank e.index e.k e.screen q he.2.1
    rw [← hs] at hp
    obtain ⟨tail, ht⟩ := hp
    apply List.IsPrefix.trans _ (ih _ hi)
    refine ⟨tail.filter (fun x => qs.all fun p => m.hits p x), ?_⟩
    simp only [Array.toList_filter, ← ht, List.filter_append, List.filter_filter,
      List.all_cons, Bool.and_comm]

end Engine
end SearchLib
