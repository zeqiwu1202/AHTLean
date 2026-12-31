import AHT
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-! Transitive axiom dependencies of the AHT declarations,
including private lemmas and compiler-generated constants. -/
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".lake/aht-declarations.jsonl" .write
  let mut project : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    unless (`AHT).isPrefixOf env.header.moduleNames[i]! do continue
    for c in env.header.moduleData[i]!.constants do
      project := project.insert c.name
  let mut count := 0
  let mut modules := 0
  -- Keep the domains of the outer binders separate from the conclusion.
  -- In particular, the implication (0 < η → CaiLow) is one parameter.
  let rec signature (e : Expr) (params : NameSet) (arity : Nat) : NameSet × NameSet × Nat :=
    match e with
    | .forallE _ d b _ => signature b (d.foldConsts params fun n s => s.insert n) (arity + 1)
    | .mdata _ b => signature b params arity
    | _ => (params, e.foldConsts {} fun n s => s.insert n, arity)
  let projectNames (s : NameSet) := (s.toList.filter project.contains).map (·.toString)
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`AHT).isPrefixOf mod do continue
    modules := modules + 1
    for c in env.header.moduleData[i]!.constants do
      let deps ← collectAxioms c.name
      for dep in deps do
        unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "{c.name} in {mod} uses disallowed axiom {dep}"
      if c.isTheorem then count := count + 1
      let uses := projectNames c.getUsedConstantsAsSet
      let (params, conclusion, arity) := signature c.type {} 0
      let bodyUses := match c.value? (allowOpaque := true) with
        | none => []
        | some v => projectNames v.getUsedConstantsAsSet
      let loc ← findDeclarationRanges? c.name
      let lines := loc.map fun r => (r.selectionRange.pos.line, r.range.endPos.line)
      out.putStrLn (Json.compress (Json.mkObj [
        ("declaration", toJson c.name.toString), ("module", toJson mod.toString),
        ("lines", toJson lines), ("theorem", toJson c.isTheorem), ("uses", toJson uses),
        ("parameterUses", toJson (projectNames params)), ("arity", toJson arity),
        ("conclusionUses", toJson (projectNames conclusion)), ("bodyUses", toJson bodyUses)]))
  out.flush
  if modules < 2 || count == 0 then throwError "No project declarations found"
  logInfo m!"Audited {modules} modules including the root ({count} theorem declarations including generated helpers)."
