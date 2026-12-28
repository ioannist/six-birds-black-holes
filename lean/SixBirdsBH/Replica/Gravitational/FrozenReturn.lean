import SixBirdsBH.Replica.Gravitational.FrozenCost

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : 0 < l} {R : ∀ d, Reference d} {n : ℕ → ℕ} {A : Actions l E}

def referenceCost (h : 0 < l) (R : Reference D) (u : SquareTest l) (v : SingleTest l) :=
  ‖Cquant h R - removed l R‖ * (limitPrice l + offPrice l) * ‖u‖ +
    offPrice l ^ 2 * gridGap h u (oldLevel l R.r) +
    gridGap h (atStart v) (oldLevel l R.r)

theorem reweight (h : 0 < l) (R : Reference D) (u : SquareTest l) (v : SingleTest l)
    (i : Fin D) :
    |residual h u v (Cquant h R) (quant h D) i -
      residual h u v (removed l R) (oldLevel l R.r) i| ≤ referenceCost h R u v := by
  let x := oldLevel l R.r
  let y := quant h D
  have ht := weight_change (Cquant h R) (removed l R) (fun j => squareGrid h u y (i,j))
    (fun j => squareGrid h u x (i,j)) i (M := ‖u‖) (L := gridGap h u x)
    (fun _ => u.norm_coe_le_norm _) (fun j => by
      rw [abs_sub_comm]
      exact gap_slot h u x i j)
  unfold residual referenceCost
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add (ht.trans (add_le_add ?_ ?_)) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (reference_le h R) (off_le _ _ _)) (norm_nonneg _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg (removed l R)) (off_le l R.e R.W) 2)
      (norm_nonneg _)
  · rw [abs_sub_comm]
    exact gap_slot h (atStart v) x i i

theorem ref_limit (hn : Tendsto n atTop atTop) (hs : OrderedLaw h n (oldGrid l R))
    (u : SquareTest l) (v : SingleTest l) :
    Tendsto (fun j => referenceCost h (R (n j)) u v) atTop (𝓝 0) := by
  have he (f : SquareTest l) := restrict_grid h hn _ hs (fun _ x => gridGap h f x) (grid_limit h f)
  have ht := ((((quantile_off h R hn hs).mul_const (limitPrice l + offPrice l)).mul_const ‖u‖).add
    ((he u).const_mul (offPrice l ^ 2))).add (he (atStart v))
  simpa only [zero_mul,mul_zero,add_zero] using ht

theorem Native.rows (H : Native h A) (hn : Tendsto n atTop atTop)
    (hs : ∀ j, Monotone (oldGrid l R (n j))) (hw : SourceWords h R n A.mass) :
    DeterministicRows h R n := by
  intro u v hv
  have hv' : v = averageK h u := ContinuousMap.ext hv
  subst v
  have ht := ((H.off hw u).const_mul 2).add
    (((ref_limit hn (H.ordered hw hs) u (averageK h u)).pow 2).const_mul 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at ht
  exact squeeze_zero (fun _ => by unfold detSq squaredAverage; positivity)
    (fun j => avg_le _ _ (reweight h (R (n j)) u (averageK h u))) ht

include h in
theorem Native.rate (H : Native h A) (hn : Tendsto n atTop atTop)
    (hs : ∀ j, Monotone (oldGrid l R (n j))) (hw : SourceWords h R n A.mass)
    (bey : BeyTheorem24) (ha : 0 < a) (g Φ : ℝ) (hΩ : 0 < Ω) :
    ∃ Lq, IsNative l g Φ Ω Lq ∧ ∀ f : SingleTest l,
      (∀ d, 2 ≤ d → Integrable (discrepancy h ha g Φ Ω Lq f (R d)) (law h ha d)) ∧
      Tendsto (fun j => ∫ w, discrepancy h ha g Φ Ω Lq f (R (n j)) w ∂law h ha (n j))
        atTop (𝓝 0) := by
  obtain ⟨Lq,hL⟩ := native_exists h g Φ hΩ
  exact ⟨Lq,hL,rate_limit h ha g Φ hΩ bey R hn (H.rows hn hs hw) hL⟩

#print axioms reweight
#print axioms ref_limit
#print axioms Native.rows
#print axioms Native.rate
end SixBirdsBH.Replica.Gravitational.SourceLimit
