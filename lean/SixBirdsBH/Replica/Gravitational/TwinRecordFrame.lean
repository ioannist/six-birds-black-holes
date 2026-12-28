import SixBirdsBH.Replica.Gravitational.HardRecordComparison

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

/-- The two comparison clocks and edits share this single input. -/
structure Frame (d : ℕ) where
  E : ListOf d
  B : Coupling d
  ξ : ℝ
  bad : Finset (Fin d)

def Legal (q Φ M : ℝ) (x : Frame D) : Prop :=
  x.ξ ∈ Icc 1 2 ∧ (∀ i, 0 ≤ x.E i) ∧ ‖selectedBohrCoupling q x.B‖ ≤ M ∧
  (2 ≤ D →
    (∀ i ∉ x.bad, 2 ≤ i.val → 0 < x.E i) ∧
    (∀ i ∉ x.bad, ∀ j, x.E j = x.E i → j = i) ∧
    Function.Injective (plusBohrEnergy x.E Φ x.ξ))

def Near (h : 0 < l) (C K S : ℝ) (x : Frame D) : Prop :=
  (x.bad.card:ℝ) ≤ K * (D:ℝ)^(1/12:ℝ) ∧
  ∃ y : ListOf D, x.E = hardBohrEnergy (bohrRawRadius l) C y ∧
    ∀ i, |y i - classicalLocation h i| ≤ S*(D:ℝ)^(-5/8:ℝ)

/-- Only used to fill finitely many indices of a comparison sequence. -/
theorem fill (q : ℝ) (hΦ : 0 < Φ) (hM : 0 ≤ M) (d : ℕ) :
    ∃ x : Frame d, Legal q Φ M x := by
  let x : Frame d := ⟨0,0,1,Finset.univ⟩
  refine ⟨x,⟨by norm_num [x],by norm_num [x]⟩,fun i => le_rfl,?_,?_⟩
  · simpa [x,selectedBohrCoupling] using hM
  · intro hd
    refine ⟨by simp [x],by simp [x],?_⟩
    intro i j hij
    have hu : 0 < (d:ℝ) := by exact_mod_cast Nat.zero_lt_two.trans_le hd
    have he : 0 < plusBohrEpsilon d := by unfold plusBohrEpsilon; positivity
    simp [plusBohrEnergy,darkBohrEnergy,x,hΦ.ne',he.ne'] at hij
    apply Fin.ext
    exact_mod_cast (div_left_inj' hu.ne').mp hij

theorem bad_fraction (h : 0 < l) {x : ∀ d, Frame d}
    (hn : ∀ᶠ d in atTop, Near h C K S (x d)) :
    Tendsto (fun d => ((x d).bad.card:ℝ)/(d:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => K*(d:ℝ)^(-(11/12:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 11/12)).comp
        tendsto_natCast_atTop_atTop).const_mul K
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hn,eventually_gt_atTop 0] with d hd hD
  have hp : 0 < (d:ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right hd.1 hp.le).trans_eq ?_
  rw [mul_div_assoc,show (-(11/12:ℝ)) = 1/12-1 by norm_num,Real.rpow_sub hp,Real.rpow_one]

#print axioms fill
#print axioms bad_fraction
end SixBirdsBH.Replica.Gravitational.TwinRecord
