import SixBirdsBH.Replica.Gravitational.WallWindFreeze

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {x x' y y' A B U L r m : ℝ} {Y : Fin D → ℝ}
  {F G : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ}

variable (h : Kink b A F) (k : Kink b B G)
  (hX : ∀ i, |X i| ≤ b) (hY : ∀ i, |Y i| ≤ b) (hR : ∀ i, |X i-Y i| ≤ r)

variable (hg : Row b C g) (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

variable {P : ℕ → ℝ} (t : WindControl lam b R P)
  {Z : (Fin D → ℝ) → (Fin D → ℝ)}

include h k hl hm hj t

theorem frozen_signed (hD : 2 ≤ D) (hy : ∀ i, |Y i| ≤ b) :
    |∫ X, weighed lam R F G g (fun _ => Y) X ∂law lam D| ≤
      A*((D:ℝ)⁻¹*(latentBill hl D*windPrice lam P))*B/m := by
  have hd : 0 < D := by omega
  rw [frozen_equality hl t F G g hD hy,observed]
  refine divide_bound ?_ hm (sample_cap hd hy hj)
  refine sample_price hd fun i => price_mul ?_ (k.observed hd hy (hy i))
  refine sample_price hd fun j => price_mul (h.size _ (hy i) _ (hy j)) ?_
  exact t.mean hl (hy i) (hy j) hD

variable {S : ℝ}

include hg

theorem paired_signed (hD : 2 ≤ D) (hy : ∀ i, |Y i| ≤ b)
    (hz : Measurable Z) (hu : ∀ᵐ X ∂law lam D, ∀ i, |Z X i| ≤ b)
    (hr : ∀ᵐ X ∂law lam D, ∀ i, |Z X i - Y i| ≤ S * √(fee hl X)) :
    |∫ X, weighed lam R F G g Z X ∂law lam D| ≤
      A*((D:ℝ)⁻¹*(latentBill hl D*windPrice lam P))*B/m +
      capMove (2*A) B C m * (grain D (windPrice lam P)^2 +
        S^2 * ∫ X, fee hl X ∂law lam D) := by
  haveI := probability hl hD
  have hd : 0 < D := by omega
  have hC : 0 ≤ capMove (2*A) B C m := by
    have := h.nn
    have := k.nn
    have := hg.nn
    unfold capMove; positivity
  have h₁ := weighed_int hl h k hg hm hj t hD hz hu
  have h₂ := weighed_int hl h k hg hm hj t hD measurable_const (ae_of_all _ fun _ => hy)
  have he := frozen_signed hl h k hm hj t hD hy
  have tri := abs_sub_le (∫ X, weighed lam R F G g Z X ∂law lam D)
    (∫ X, weighed lam R F G g (fun _ => Y) X ∂law lam D) 0
  rw [sub_zero,sub_zero,add_comm] at tri
  refine tri.trans ?_
  refine add_le_add he ?_
  rw [←integral_sub h₁ h₂,←Real.norm_eq_abs]
  have hb := ((integrable_const (grain D (windPrice lam P)^2)).add
    ((fee_int hl hD).const_mul (S^2))).const_mul (capMove (2*A) B C m)
  refine (norm_integral_le_of_norm_le hb ?_).trans_eq ?_
  · filter_upwards [hu,hr] with X hx hr'
    rw [Real.norm_eq_abs]
    refine (weighted_move hd h.pair_lip k.pair_lip hx hy hr' hg hm hj
      (t.spatial hl X)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    change grain D (windPrice lam P) * (S*√(fee hl X)) ≤
      grain D (windPrice lam P)^2 + S^2 * fee hl X
    have ht : (S*√(fee hl X))^2 = S^2 * fee hl X := by
      rw [mul_pow,Real.sq_sqrt (fee_nn hl _)]
    nlinarith [sq_nonneg (grain D (windPrice lam P) - S*√(fee hl X)),
      sq_nonneg (S*√(fee hl X)),sq_nonneg (grain D (windPrice lam P))]
  · simp only [Pi.add_apply,integral_const_mul,
      integral_add (integrable_const _) ((fee_int hl hD).const_mul (S^2)),
      integral_const,probReal_univ,one_smul]

#print axioms frozen_signed
#print axioms paired_signed
end SixBirdsBH.Replica.Gravitational.WallInverse
