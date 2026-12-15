-- Modified from kiranandcode/searchlib bd8e3e4 for the array-based port.
import SearchLib.Results

/-!
# The screen as state

A real search bar re-ranks with every keystroke, and its results arrive late.
`step` keeps the current screen as state: items on screen that still match
stay first, in order, and the rest of the screen is filled by *any* ranker.
Every theorem here holds for every ranker.
-/

namespace SearchLib

variable {Q α : Type} [DecidableEq α] (m : Matcher Q α)

/-- A ranker: orders the candidate matches for a query. Anything goes. -/
abbrev Ranker (Q α : Type) := Q → Array α → Array α

/-- One update of the screen: after an edit, or when new results arrive. -/
def step (rank : Ranker Q α) (index : Array α) (k : Nat) (screen : Array α) (q' : Q) : Array α :=
  let keep := screen.filter (m.hits q')
  fill keep k fun _ => rank q' (index.filter (m.hits q'))

variable (rank : Ranker Q α) (index : Array α) (k : Nat) (screen : Array α) (q' : Q)

/-- **Pinned survivors.** The items on screen that still match are a prefix
    of the next screen. No assumption on the edit, the ranker or the index. -/
theorem step_stable (hk : screen.size ≤ k) :
    Prefix (screen.filter (m.hits q')) (step m rank index k screen q') := by
  simp only [step, fill_eq]
  exact prefix_take_append _ _ (Nat.le_trans Array.size_filter_le hk)

/-- A visible item that still matches stays visible. -/
theorem step_no_vanishing (hk : screen.size ≤ k) {x : α} (hx : x ∈ screen)
    (hm : m.hits q' x = true) : x ∈ step m rank index k screen q' :=
  (step_stable m rank index k screen q' hk).subset (Array.mem_filter.mpr ⟨hx, hm⟩)

/-- **Enter is safe early.** The top item stays the top item while it matches. -/
theorem step_head (hk : screen.size ≤ k) {x : α}
    (hs : screen[0]? = some x) (hm : m.hits q' x = true) :
    (step m rank index k screen q')[0]? = some x := by
  obtain ⟨t, ht⟩ := step_stable m rank index k screen q' hk
  rw [← Array.getElem?_toList] at hs ⊢
  rw [← ht, Array.toList_filter]
  cases h : screen.toList with
  | nil => simp [h] at hs
  | cons y ys => simp [h] at hs; simp [hs, hm]

/-- **Late results.** When everything on screen matches the query, an update
    with the same query (a bigger index, a slow source) leaves the screen as
    a prefix of the new one. -/
theorem step_late_results (hk : screen.size ≤ k) (hall : ∀ x ∈ screen, m.hits q' x = true) :
    Prefix screen (step m rank index k screen q') := by
  have h := step_stable m rank index k screen q' hk
  rwa [Array.filter_eq_self.mpr hall] at h

/-- The screen never grows past k. -/
theorem step_length : (step m rank index k screen q').size ≤ k := by
  simp only [step, fill_eq]; exact take_le _ _

/-- Starting from the stateless screen, `step` never loses what `results`
    would keep. -/
theorem step_from_results [m.HasTop] :
    Prefix ((results m index k (Matcher.HasTop.top m)).filter (m.hits q'))
      (step m rank index k (results m index k (Matcher.HasTop.top m)) q') :=
  step_stable m rank index k _ q' (by rw [default_is_recents]; exact take_le _ _)

end SearchLib
