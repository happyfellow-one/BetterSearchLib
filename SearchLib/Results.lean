-- Modified from kiranandcode/searchlib bd8e3e4 for the array-based port.
import SearchLib.Matcher
import SearchLib.ArrayLemmas

/-!
# Stateless results

The simplest search bar: keep the items in one fixed order (frecency, say),
show the first k that match. Its guarantees need nothing but antitonicity.
-/

namespace SearchLib

variable {Q α : Type} (m : Matcher Q α)

/-- The first k matches, in the index's order. -/
def results (index : Array α) (k : Nat) (q : Q) : Array α :=
  firstMatches index (m.hits q) k

/-- Matches of a refined query are matches of the old one, filtered again.
    A search bar can re-filter its last match array instead of the index. -/
theorem incremental (index : Array α) {q q' : Q} (h : m.Refines q q') :
    (index.filter (m.hits q)).filter (m.hits q') = index.filter (m.hits q') := by
  rw [Array.filter_filter]
  congr 1
  funext x
  cases hq' : m.hits q' x
  · simp
  · simp [m.antitone h hq']

/-- **Stability.** After a refinement, old results that still match are a
    prefix of the new results, in the same order. -/
theorem stable_refine (index : Array α) (k : Nat) {q q' : Q} (h : m.Refines q q') :
    Prefix ((results m index k q).filter (m.hits q')) (results m index k q') := by
  have := filter_take_prefix (m.hits q') (index.filter (m.hits q)) k
  simpa [results, firstMatches_eq, incremental m index h] using this

/-- A visible item that still matches is still visible. -/
theorem no_vanishing (index : Array α) (k : Nat) {q q' : Q} (h : m.Refines q q') {x : α}
    (hx : x ∈ results m index k q) (hm : m.hits q' x = true) :
    x ∈ results m index k q' :=
  (stable_refine m index k h).subset (Array.mem_filter.mpr ⟨hx, hm⟩)

/-- Before anything is typed, the screen is the head of the index: the
    recents, if the index is in frecency order. -/
theorem default_is_recents [m.HasTop] (index : Array α) (k : Nat) :
    results m index k (Matcher.HasTop.top m) = index.take k := by
  have := m.hits_top_eq
  rw [results, firstMatches_eq, this, filter_true_id]

end SearchLib
