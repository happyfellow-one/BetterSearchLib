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

abbrev State := Engine (Array Char) Item

instance : Nonempty State := ⟨Engine.empty 8 #[]⟩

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

@[export searchlib_new] def new (k : UInt32) : State := Engine.empty k.toNat #[]
@[export searchlib_set_index] def setIndex (s : State) (packed : String) : State :=
  s.setIndex matcher ranker (parseItems packed)
@[export searchlib_type] def type (s : State) (q : String) : State := s.type matcher ranker (q.foldl Array.push #[])
@[export searchlib_reset] def reset (s : State) : State := s.reset matcher
@[export searchlib_screen] def screen (s : State) : String := renderIds s.screen

/-- The state the app starts in satisfies the engine invariant, so every
    guarantee in `SearchLib.Engine` holds from the first keystroke. -/
theorem new_inv (k : UInt32) : (new k).Inv matcher := Engine.empty_inv matcher _ _

end SearchLib.Launcher
