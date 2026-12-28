import SixBirdsBH.Adequacy.RecoveryBridge

noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open scoped BigOperators Matrix InnerProductSpace
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsNeedles.XiCore
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Fixed complete HS target coordinates, chosen independently of a successful
repair. These are all logical traceless Hermitian directions. -/
def logicalCoordinates : HS.TracelessSpace (Basis D) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (HS.TracelessSpace (Basis D)))) :=
  (stdOrthonormalBasis ℝ (HS.TracelessSpace (Basis D))).repr

def coordinateDiaryProbe (S : LegalSchedule order) (c : EvaporationClock n) :
    EncodedDirections S c →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (HS.TracelessSpace (Basis D)))) :=
  (logicalCoordinates (D:=D)).toContinuousLinearMap ∘L diaryProbe S c

def physicalHiddenRank (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : ℕ :=
  MinimumRepair.hiddenRank (accessProbe S c J).toLinearMap (coordinateDiaryProbe S c).toLinearMap

/-- A rank-sized selection of original target-coordinate residual rows repairs
the actual physical partial-trace probe. This is scalar linear-measurement
currency, not a minimum number of interior qubits or circuit gates. -/
theorem physical_minimum_repair (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ∃ idx : Fin (physicalHiddenRank S c J) ↪ Fin (Module.finrank ℝ (HS.TracelessSpace (Basis D))),
      LinearIndependent ℝ (MinimumRepair.coordinateRows
        (MinimumRepair.residualCoordinates (accessProbe S c J) (coordinateDiaryProbe S c)) ∘ idx) ∧
      xi (coordinateDiaryProbe S c)
        (joint (accessProbe S c J) (MinimumRepair.addedMeasurement (accessProbe S c J) (coordinateDiaryProbe S c) idx))=0 :=
  MinimumRepair.exists_minimum_repair (accessProbe S c J) (coordinateDiaryProbe S c)

/-- No arbitrary supplement with fewer real scalar outputs can give exact
adequacy for these actual source/probe/target maps. -/
theorem physical_repair_lower_bound (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) {m : ℕ}
    (M : EncodedDirections S c →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hz : xi (coordinateDiaryProbe S c) (joint (accessProbe S c J) M)=0) : physicalHiddenRank S c J ≤ m :=
  MinimumRepair.any_exact_repair_lower_bound _ _ M hz

theorem coordinate_repair_returns_diary (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) {m : ℕ}
    (M : EncodedDirections S c →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hz : xi (coordinateDiaryProbe S c) (joint (accessProbe S c J) M)=0) :
    xi (diaryProbe S c) (joint (accessProbe S c J) M)=0 := by
  have h := exact_adequacy (coordinateDiaryProbe S c) (joint (accessProbe S c J) M)
  have hk := (h.1.trans (h.2.1.trans h.2.2)).mp hz
  have h' := exact_adequacy (diaryProbe S c) (joint (accessProbe S c J) M)
  apply (h'.1.trans (h'.2.1.trans h'.2.2)).mpr
  intro v hv
  have hh := hk hv
  change logicalCoordinates ((diaryProbe S c) v)=0 at hh
  exact (logicalCoordinates (D:=D)).injective (hh.trans (logicalCoordinates (D:=D)).map_zero.symm)

/-- Singular Schur conditioning instantiated on the concrete physical image;
no invertibility of the added-probe residual is assumed. -/
theorem physical_singular_chain (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) {m : ℕ}
    (M : EncodedDirections S c →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    xi (diaryProbe S c) (joint (accessProbe S c J) M)=physicalXi S c J-
      conditionalCross (diaryProbe S c) M (accessProbe S c J) ∘L pinv (xi M (accessProbe S c J)) ∘L
        (conditionalCross (diaryProbe S c) M (accessProbe S c J)).adjoint :=
  chain_rule (diaryProbe S c) (accessProbe S c J) M

end SixBirdsBH.Adequacy
