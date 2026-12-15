import SearchLib.Launcher
open SearchLib.Launcher

-- The same file builds against upstream and this port.
def corpus (n : Nat) : String := Id.run do
  let names := #["safari", "system settings", "calculator", "spotify", "terminal",
    "xcode", "notes", "activity monitor", "discord", "music", "Σίσυφος", "文件📁"]
  let mut data := ""
  for i in [:n] do
    data := data ++ toString i ++ "\t" ++ names[i % names.size]! ++ " " ++ toString i ++ "\n"
  return data

def main (args : List String) : IO Unit := do
  let input ← IO.mkRef <| corpus ((args[0]?.bind String.toNat?).getD 50000)
  let start ← IO.monoNanosNow
  let initial ← IO.mkRef <| setIndex (new 8) (← input.get)
  let loaded ← IO.monoNanosNow
  let mut st ← initial.get
  let mut trace := ""
  let mut first := 0
  for round in [:5] do
    st := reset st
    for q in #["s", "sa", "saf", "sf", "s", "", "t", "tm", "ter", "xyz", "📁", ""] do
      st := type st q
      trace := trace ++ "[" ++ screen st ++ "]"
    if round == 0 then
      -- Force the first pass before reading the clock, including its final screen.
      let checkpoint ← IO.mkRef (st, trace)
      first := (← IO.monoNanosNow) - loaded
      let saved ← checkpoint.get
      st := saved.1
      trace := saved.2
  let output ← IO.mkRef trace
  let stop ← IO.monoNanosNow
  IO.eprintln s!"load {(loaded-start)/1000} µs, first 12 {first/1000} µs, 60 edits {(stop-loaded)/1000} µs"
  IO.println (← output.get)
