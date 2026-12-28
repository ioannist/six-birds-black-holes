/-!
# SixBirdsBH.Interior.AccessAtlas.Basic

Phase-0 namespace anchor and frozen project orientation.
-/

namespace SixBirdsBH.Interior.AccessAtlas

/-- The Atlas reads the relation from a finer interface toward a coarser one. -/
structure ProjectOrientation where
  fineToCoarse : Bool := true

/-- Broad carrier kinds used to block ill-typed quotient comparisons. -/
inductive CarrierKind where
  | state
  | history
  | trajectory
  | distribution
  | algebraElement
  | event
  | subset
  | theoryPackage
  deriving DecidableEq, Repr

end SixBirdsBH.Interior.AccessAtlas
