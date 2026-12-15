-- Modified from kiranandcode/searchlib bd8e3e4 for the array-based port.
import SearchLib.ListLemmas

namespace SearchLib
variable {α : Type}

/-- Prefix is a proposition. The list view is erased at compile time. -/
def Prefix (a b : Array α) := a.toList <+: b.toList

theorem Prefix.subset {a b : Array α} (h : Prefix a b) {x : α} (hx : x ∈ a) : x ∈ b :=
  Array.mem_def.mpr (List.IsPrefix.subset h (Array.mem_def.mp hx))

@[simp] theorem take_list (a : Array α) (k : Nat) :
    (a.take k).toList = a.toList.take k := by simp [Array.take, List.extract]

theorem take_prefix_succ (a : Array α) (k : Nat) : Prefix (a.take k) (a.take (k+1)) := by
  simpa only [Prefix, take_list] using Reference.take_prefix_succ a.toList k

theorem filter_take_prefix (p : α → Bool) (a : Array α) (k : Nat) :
    Prefix ((a.take k).filter p) ((a.filter p).take k) := by
  simpa only [Prefix, take_list, Array.toList_filter] using Reference.filter_take_prefix p a.toList k

theorem prefix_take_append (a b : Array α) {k : Nat} (h : a.size ≤ k) :
    Prefix a ((a ++ b).take k) := by
  simpa only [Prefix, take_list, Array.toList_append] using
    Reference.prefix_take_append a.toList b.toList (k := k) (by simpa)

theorem filter_true_id (a : Array α) : a.filter (fun _ => true) = a :=
  Array.filter_eq_self.mpr fun _ _ => rfl

theorem take_le (a : Array α) (k : Nat) : (a.take k).size ≤ k := by
  simp [Array.take]; omega

theorem mem_take {a : Array α} {k : Nat} {x : α} (h : x ∈ a.take k) : x ∈ a := by
  rw [Array.mem_def, take_list] at h
  exact Array.mem_def.mpr (List.mem_of_mem_take h)

private def collect (a : Array α) (p : α → Bool) (i n : Nat) (out : Array α) : Array α :=
  if n = 0 then out
  else if h : i < a.size then
    let x := a[i]
    if p x then collect a p (i+1) (n-1) (out.push x)
    else collect a p (i+1) n out
  else out
termination_by a.size - i

private theorem collect_spec (a : Array α) (p : α → Bool) (i n : Nat) (out : Array α) :
    (collect a p i n out).toList =
      out.toList ++ (((a.toList.drop i).filter p).take n) := by
  rw [collect]
  split
  · subst n; simp
  split
  · rename_i hi
    rw [List.drop_eq_getElem_cons (by simpa using hi : i < a.toList.length), Array.getElem_toList]
    cases n with
    | zero => contradiction
    | succ n =>
      by_cases hp : p a[i] = true
      · simp only [hp, if_true, collect_spec a p (i+1)]
        simp [hp]
      · simp [hp]; exact collect_spec a p (i+1) (n+1) out
  · rename_i hi
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)]
    simp
termination_by a.size - i

/-- Stop at the kth hit, even if the rest of the index is huge. -/
def firstMatches (a : Array α) (p : α → Bool) (k : Nat) := collect a p 0 k #[]

theorem firstMatches_eq (a : Array α) (p : α → Bool) (k : Nat) :
    firstMatches a p k = (a.filter p).take k := by
  apply Array.toList_inj.mp
  simp only [firstMatches, collect_spec, List.drop_zero, List.nil_append,
    take_list, Array.toList_filter]

/-- Delay ranking until a slot actually opens. Only pinned items are excluded. -/
def fill [DecidableEq α] (keep : Array α) (k : Nat) (ranked : Unit → Array α) :=
  if keep.size ≥ k then keep.take k
  else keep ++ firstMatches (ranked ()) (fun x => x ∉ keep) (k - keep.size)

theorem fill_eq [DecidableEq α] (keep : Array α) (k : Nat) (ranked : Unit → Array α) :
    fill keep k ranked = (keep ++ (ranked ()).filter (fun x => x ∉ keep)).take k := by
  apply Array.toList_inj.mp
  unfold fill
  split
  · rename_i h
    rw [take_list, take_list, Array.toList_append, List.take_append_of_le_length (by simpa using h)]
  · rename_i h
    rw [firstMatches_eq, Array.toList_append, take_list, take_list, Array.toList_append,
      List.take_append, List.take_of_length_le (l := keep.toList) (by simpa using Nat.le_of_lt (Nat.lt_of_not_ge h)),
      Array.length_toList]

end SearchLib
