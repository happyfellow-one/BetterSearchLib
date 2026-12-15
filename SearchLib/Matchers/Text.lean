-- Modified from kiranandcode/searchlib bd8e3e4 for the array-based port.
import SearchLib.Matcher

/-!
# Text matchers

Queries are character arrays; each item has a `key : α → Array Char`, the
text it is matched on (a lowercased name, a path, a title). Three tests, each
antitone for its own notion of typing more:

| matcher       | hits q x when q is a … of key x | typing more means |
|---------------|-------------------------------|-------------------|
| `fuzzy`       | subsequence                   | inserting letters anywhere |
| `prefixOf`    | prefix                        | appending letters |
| `substring`   | contiguous infix              | adding letters at either end |
-/

namespace SearchLib.Text

variable {α : Type} (key : α → Array Char)

/-- Greedy subsequence scan, or an anchored comparison when gaps are disabled. -/
def scan (gaps : Bool) (q s : Array Char) (i j : Nat) : Bool :=
  if hi : i < q.size then
    if hj : j < s.size then
      if q[i] == s[j] then scan gaps q s (i+1) (j+1)
      else if gaps then scan gaps q s i (j+1)
      else false
    else false
  else true
termination_by s.size - j

theorem scan_spec (gaps : Bool) (q s : Array Char) (i j : Nat) :
    scan gaps q s i j =
      if gaps then (q.toList.drop i).isSublist (s.toList.drop j)
      else (q.toList.drop i).isPrefixOf (s.toList.drop j) := by
  rw [scan]
  split
  · rename_i hi
    rw [List.drop_eq_getElem_cons (by simpa using hi : i < q.toList.length), Array.getElem_toList]
    split
    · rename_i hj
      rw [List.drop_eq_getElem_cons (by simpa using hj : j < s.toList.length), Array.getElem_toList]
      by_cases h : q[i] == s[j]
      · rw [if_pos h, scan_spec gaps q s (i+1) (j+1)]
        cases gaps <;> simp only [List.isSublist, List.isPrefixOf, h, if_true, Bool.true_and,
          Bool.false_eq_true, if_false]
      · rw [if_neg h, scan_spec gaps q s i (j+1),
          List.drop_eq_getElem_cons (by simpa using hi : i < q.toList.length), Array.getElem_toList]
        cases gaps <;> simp [List.isSublist, List.isPrefixOf, h]
    · rename_i hj
      rw [List.drop_eq_nil_of_le (as := s.toList) (by simpa using Nat.le_of_not_gt hj)]
      cases gaps <;> simp [List.isSublist, List.isPrefixOf]
  · rename_i hi
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)]
    cases gaps <;> simp
termination_by s.size - j

def subsequence (q s : Array Char) := scan true q s 0 0

theorem subsequence_iff (q s : Array Char) :
    subsequence q s = true ↔ List.Sublist q.toList s.toList := by
  simp [subsequence, scan_spec, List.isSublist_iff_sublist]

theorem prefix_iff (q s : Array Char) :
    q.isPrefixOf s = true ↔ q.toList <+: s.toList := by
  rw [← Array.isPrefixOf_toList, List.isPrefixOf_iff_prefix]

/-- Fuzzy matching: the query's letters appear in the key, in order. -/
def fuzzy : Matcher (Array Char) α where
  hits q x := subsequence q (key x)
  Refines q q' := List.Sublist q.toList q'.toList
  refines? q q' := subsequence q q'
  refines?_sound h := (subsequence_iff _ _).mp h
  antitone h hx := by
    simp only [subsequence_iff] at hx ⊢
    exact h.trans hx

/-- Prefix matching: the key starts with the query. -/
def prefixOf : Matcher (Array Char) α where
  hits q x := q.isPrefixOf (key x)
  Refines q q' := q.toList <+: q'.toList
  refines? q q' := q.isPrefixOf q'
  refines?_sound h := (prefix_iff _ _).mp h
  antitone h hx := by
    simp only [prefix_iff] at hx ⊢
    exact h.trans hx

private def infixAt (q s : Array Char) (j : Nat) : Bool :=
  if j < s.size then scan false q s 0 j || infixAt q s (j+1)
  else q.isEmpty
termination_by s.size - j

private theorem infixAt_iff (q s : Array Char) (j : Nat) :
    infixAt q s j = true ↔ q.toList <:+: s.toList.drop j := by
  rw [infixAt]
  split
  · rename_i hj
    rw [Bool.or_eq_true, infixAt_iff q s (j+1), scan_spec,
      List.drop_eq_getElem_cons (by simpa using hj : j < s.toList.length)]
    simp [List.infix_cons_iff]
  · rename_i hj
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hj)]
    simp [List.infix_nil, Array.isEmpty]
termination_by s.size - j

def isInfix (q s : Array Char) := infixAt q s 0

theorem isInfix_iff (q l : Array Char) : isInfix q l = true ↔ q.toList <:+: l.toList := by
  simpa [isInfix] using infixAt_iff q l 0

/-- Substring matching: the query occurs contiguously in the key. -/
def substring : Matcher (Array Char) α where
  hits q x := isInfix q (key x)
  Refines q q' := q.toList <:+: q'.toList
  refines? := isInfix
  refines?_sound h := (isInfix_iff _ _).mp h
  antitone h hx := (isInfix_iff _ _).mpr (h.trans ((isInfix_iff _ _).mp hx))

instance : (fuzzy key).HasTop where
  top := #[]
  hits_top _ := by simp [fuzzy, subsequence_iff]

instance : (prefixOf key).HasTop where
  top := #[]
  hits_top _ := by simp [prefixOf, prefix_iff]

instance : (substring key).HasTop where
  top := #[]
  hits_top _ := by simp [substring, isInfix_iff]

end SearchLib.Text
