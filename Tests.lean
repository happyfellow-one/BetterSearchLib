import SearchLib
import SearchLib.Launcher

open SearchLib SearchLib.Launcher

-- Compile-time inventory of all 26 upstream named theorems.
#check take_prefix_succ
#check filter_take_prefix
#check prefix_take_append
#check filter_true_id
#check Matcher.hits_top_eq
#check Text.isInfix_iff
#check incremental
#check stable_refine
#check no_vanishing
#check default_is_recents
#check step_stable
#check step_no_vanishing
#check step_head
#check step_late_results
#check step_length
#check step_from_results
#check Engine.filter_hits_mem
#check Engine.stepWith_hits
#check Engine.empty_inv
#check Engine.type_correct
#check Engine.setIndex_correct
#check Engine.reset_correct
#check Engine.no_vanishing
#check Engine.head_stays
#check Engine.late_results
#check Launcher.new_inv

private def checkScreen (s : State) (want : String) : IO Unit := do
  unless screen s == want do
    throw <| IO.userError s!"expected {repr want}, got {repr (screen s)}"

def main : IO Unit := do
  let data := "1\txaxb\n2\tcab\n3\tabc\n4\tabc\n5\t📁文件\ninvalid\nx\tbad\n9\ta\tb"
  let initial := setIndex (new 3) data
  checkScreen initial "1\n2\n3"
  checkScreen (type initial "ab") "1\n2\n3"
  let blank := type initial "impossible"
  checkScreen blank ""
  let ranked := type blank "ab"
  checkScreen ranked "3\n4\n2"
  checkScreen (setIndex ranked "6\tab") "3\n4\n2"
  checkScreen (reset ranked) "1\n2\n3"
  let unicode := type initial "📁件"
  checkScreen unicode "5"
  checkScreen (setIndex unicode "7\t📁件") "5\n7"
  checkScreen (type (setIndex (new 0) data) "a") ""
  let dup := setIndex (new 4) "1\ta\n1\ta\n2\tab"
  checkScreen dup "1\n1\n2"
  checkScreen (setIndex dup "1\ta\n3\ta") "1\n1\n2\n3"
  let words := #["", "aa", "ab", "abc", "b", "ba", "αβ", "📁", "a📁b"].map
    (fun s => s.foldl Array.push #[])
  for q in words do
    for s in words do
      unless (Text.fuzzy id).hits q s == q.toList.isSublist s.toList &&
          (Text.prefixOf id).hits q s == q.toList.isPrefixOf s.toList &&
          (Text.substring id).hits q s == (String.ofList s.toList).contains (String.ofList q.toList) do
        throw <| IO.userError s!"matcher mismatch for {q} and {s}"
    for k in [:words.size+2] do
      let m := Text.fuzzy id
      unless results m words k q == (words.filter (m.hits q)).take k do
        throw <| IO.userError "bounded filter mismatch"
  IO.println "All search tests passed."
