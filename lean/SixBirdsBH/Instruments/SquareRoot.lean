import SixBirdsBH.Instruments.PositiveMatched
import Mathlib.Analysis.Matrix.Order

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

def squareRootInstrument (M : FinitePOVM I Ω) : Instrument I I Ω Unit where
  op t _ := CFC.sqrt (M.effect t)
  complete := by
    simp only [Fintype.sum_unique]
    have he (t : Ω) : (CFC.sqrt (M.effect t))ᴴ*CFC.sqrt (M.effect t)=M.effect t := by
      have hp : (CFC.sqrt (M.effect t)).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M.effect t))
      rw [hp.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (M.positive t))
    simp_rw [he]
    exact M.complete

theorem square_root_positive (M : FinitePOVM I Ω) (t : Ω) :
    ((squareRootInstrument M).op t ()).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M.effect t))

theorem square_root_square (M : FinitePOVM I Ω) (t : Ω) :
    (squareRootInstrument M).op t ()*(squareRootInstrument M).op t ()=M.effect t :=
  CFC.sqrt_mul_sqrt_self _ (M.positive t).nonneg

theorem square_root_probability (M : FinitePOVM I Ω) (t : Ω) (ρ : Density I) :
    (squareRootInstrument M).probability t ρ=outcomeProbability M t ρ := by
  unfold Instrument.probability Instrument.branch krausMap
  simp only [Fintype.sum_unique]
  rw [Matrix.trace_mul_cycle,(square_root_positive M t).isHermitian.eq,square_root_square]
  rfl

end SixBirdsBH.Instruments
