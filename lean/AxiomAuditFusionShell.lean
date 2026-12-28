import SixBirdsBH.FusionShell.Geometry
import SixBirdsBH.FusionShell.Normalization
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let namespacePrefix := "SixBirdsBH.Thermodynamics.FusionShell."
  let roots := env.constants.toList.filterMap fun (name, _) =>
    let text := name.toString
    if text.startsWith namespacePrefix || text.startsWith "_private.SixBirdsBH.FusionShell." then
      some name
    else
      none
  if roots.isEmpty then throwError "No Dyck shell declarations found"
  let traversal : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (traversal.run env).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := state.axioms.filter (fun axiomName => !allowed.contains axiomName)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms: {unexpected}"
  let result := Json.mkObj [
    ("status", toJson "PASS"),
    ("declaration_count", toJson roots.length),
    ("owned_declaration_count", toJson roots.length),
    ("imported_declaration_count", toJson (0 : Nat)),
    ("declarations", toJson (roots.map Name.toString)),
    ("axioms", toJson (state.axioms.toList.map Name.toString))]
  logInfo m!"BH_AXIOM_AUDIT:{result.compress}"
