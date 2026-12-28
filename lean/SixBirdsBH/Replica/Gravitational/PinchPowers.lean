import SixBirdsBH.Replica.Gravitational.PinchKernel
import SixBirdsBH.Replica.Gravitational.PinchFoldPair
import SixBirdsBH.Replica.Gravitational.PinchTwoPoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open Set AddCircle BohrThermalEmissionContinuumReturn
open SourceLimit hiding X
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable {l : ℝ} (h : 0 < l)

open Polynomial
variable {u v f g p y : ℝ[X]} {n m : ℕ}

include h in
theorem heat_ok : canonicalHeatQ l ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,(Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)).le⟩

theorem powers (n m : ℕ) :
    form (canonicalHeatQ l) (Sym B) (X^n) (X^m) = T l (nativeK h) (X^n) (X^m) := by
  let r := (canonicalHeatQ l)^2
  have hr : r < 1 := pow_lt_one₀ (heat_ok h).1
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)) (by decide)
  have hc : Continuous (fun p : Cell l × Cell l =>
      nativeK h p * p.1.val^n * p.2.val^m) :=
    ((nativeK h).continuous.mul ((continuous_subtype_val.comp continuous_fst).pow n)).mul
      ((continuous_subtype_val.comp continuous_snd).pow m)
  simp only [T,eval_pow,eval_X]
  rw [← fold_pair h hc,scan_pair]
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,←Complex.ofRealHom_eq_coe,bank_cast]
  simp only [Complex.ofRealHom_eq_coe]
  rw [canonical_q_bank_two_point_spectral (T := 2*Real.pi) l r h (sq_nonneg _) hr n m]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  rw [kernel h]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,wgt_cast h,coord_cast]
  change _ = _ * (_ * ((bohrMehlerKernel _ _ _ : ℂ) * _ * _))
  ring

#print axioms heat_ok
#print axioms powers
end SixBirdsBH.Replica.Gravitational.Pinch
