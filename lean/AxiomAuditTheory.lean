import SixBirdsBH.Theory
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut roots : Array Name := #[]
  let mut owned : Nat := 0
  let mut imported : Nat := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "SixBirdsBH." ||
        name.toString.startsWith "_private.SixBirdsBH." ||
        name.toString.startsWith "P2OriginalPauliCoset." ||
        name.toString.startsWith "P2OriginalFiberCard." ||
        name.toString.startsWith "P2OriginalCompletedRecovery." ||
        name.toString.startsWith "P2OriginalCommonGram." ||
        name.toString.startsWith "P2OriginalGoodAdjoint." ||
        name.toString.startsWith "P2OriginalTripleProduct." ||
        name.toString.startsWith "P2OriginalTracelessAdjoint." ||
        name.toString.startsWith "P2OriginalCanonicalMetric." ||
        name.toString.startsWith "P2OriginalCanonicalSchur." ||
        name.toString.startsWith "P2OriginalTracelessSchurJoin." ||
        name.toString.startsWith "P2OriginalSupportedPetz." ||
        name.toString.startsWith "P2OriginalSupportedPetzReferenceAnchor." ||
        name.toString.startsWith "P2OriginalCanonicalAffineRecovery." ||
        name.toString.startsWith "P2OriginalGenericNoBadQ." ||
        name.toString.startsWith "P2OriginalNamedFullReturn." ||
        name.toString.startsWith "P2OriginalUniformComplexReferenceProposal." then
      roots := roots.push name
      owned := owned + 1
    else if name.toString.startsWith "SixBirdsQGGR." ||
        name.toString.startsWith "_private.SixBirdsQGGR." ||
        name.toString.startsWith "SixBirdsNeedles." ||
        name.toString.startsWith "_private.SixBirdsNeedles." ||
        name.toString.startsWith "Sbtq." ||
        name.toString.startsWith "_private.Sbtq." ||
        name.toString.startsWith "SelfCarried." ||
        name.toString.startsWith "_private.SelfCarried." ||
        name.toString.startsWith "EffectiveReceipts." ||
        name.toString.startsWith "_private.EffectiveReceipts." ||
        name.toString.startsWith "MemoryMonoid." ||
        name.toString.startsWith "_private.MemoryMonoid." ||
        name.toString.startsWith "HolonomyMemory." ||
        name.toString.startsWith "_private.HolonomyMemory." ||
        name.toString.startsWith "SixBirds." ||
        name.toString.startsWith "_private.SixBirds." ||
        name.toString.startsWith "AuditSurvival." ||
        name.toString.startsWith "_private.AuditSurvival." ||
        name.toString.startsWith "BeforeBirds." ||
        name.toString.startsWith "_private.BeforeBirds." ||
        name.toString.startsWith "InterfacePrice." ||
        name.toString.startsWith "_private.InterfacePrice." ||
        name.toString.startsWith "LessMore." ||
        name.toString.startsWith "_private.LessMore." ||
        name.toString.startsWith "SixBirdsIII." ||
        name.toString.startsWith "_private.SixBirdsIII." ||
        name.toString.startsWith "SixBirdsMetaMath." ||
        name.toString.startsWith "_private.SixBirdsMetaMath." ||
        name.toString.startsWith "B3." ||
        name.toString.startsWith "_private.B3." ||
        name.toString.startsWith "MetaSBTLean." ||
        name.toString.startsWith "_private.MetaSBTLean." then
      roots := roots.push name
      imported := imported + 1
  let traversal : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (traversal.run env).run {}
  let bad := state.axioms.filter (fun ax => !allowed.contains ax)
  unless bad.isEmpty do
    throwError "Unexpected axioms: {bad}"
  if roots.isEmpty then throwError "No owned declarations found"
  let result := Json.mkObj [("status", toJson "PASS"),
    ("declaration_count", toJson roots.size),
    ("owned_declaration_count", toJson owned),
    ("imported_declaration_count", toJson imported),
    ("declarations", toJson (roots.toList.map Name.toString)),
    ("axioms", toJson (state.axioms.toList.map Name.toString)),
    ("kernel_dependencies_visited", toJson state.visited.size)]
  logInfo m!"BH_AXIOM_AUDIT:{result.compress}"
