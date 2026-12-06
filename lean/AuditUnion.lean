import SlabHeat3D

/-! Fast additional check across the entire published list.
Run from the Lean package directory. This shares Lean's visited set across
roots. Audit.lean remains the source of per-declaration reports. -/
open Lean

run_cmd do
  let env ← getEnv
  let src ← IO.FS.readFile "Audit.lean"
  let mut roots : NameSet := {}
  let mut count := 0
  let mut state : CollectAxioms.State := {}
  for raw in src.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line == "import SlabHeat3D" || line.startsWith "--" then
      continue
    let ["#print", "axioms", decl] := line.splitOn " "
      | throwError "Unexpected audit line {line}"
    let n := decl.toName
    unless (env.checked.get.find? n).isSome do
      throwError "Unknown audit declaration {n}"
    if roots.contains n then
      throwError "Repeated audit declaration {n}"
    roots := roots.insert n
    count := count + 1
    state := ((CollectAxioms.collect n).run env |>.run state).2
  if count == 0 then
    throwError "Empty audit"
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {count} declarations together. Axiom union {state.axioms}"
