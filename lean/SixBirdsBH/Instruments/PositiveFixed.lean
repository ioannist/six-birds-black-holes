import SixBirdsBH.Instruments.MatchedRecords
noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem positive_square_fixed (K X : CMatrix I I) (hK : K.PosSemidef)
    (hx : (K*K)*X=X) : K*X=X := by
  have hp : (K+1).PosDef := Matrix.PosDef.posSemidef_add hK Matrix.PosDef.one
  have hz : (K+1)*(K*X-X)=0 := by
    calc
      _=(K*K)*X-X := by noncomm_ring
      _=0 := by rw [hx]; exact sub_self _
  have he : K*X-X=0 := hp.isUnit.mul_left_cancel (by simpa only [Matrix.mul_zero] using hz)
  exact sub_eq_zero.mp he
end SixBirdsBH.Instruments
