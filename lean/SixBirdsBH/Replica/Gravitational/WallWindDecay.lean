import SixBirdsBH.Replica.Gravitational.WallWindSigned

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

variable {b₀ : ℝ} (hb₀ : 0 < b₀)
  {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD) (hw : wall lam < b)

include bey in
theorem attached_decay (A B C m S U : ℝ) :
    Tendsto (fun d : ℕ => (d:ℝ) * (A*((d:ℝ)⁻¹*(latentBill hl d*U))*B/m +
      capMove (2*A) B C m * (grain d U^2 + S^2*meanFee hl d))) atTop (𝓝 0) := by
  have he := ((clip_budget hl bey).const_mul (A*U*B/m)).add
    (((grain_square U).add ((fee_decay hl bey).const_mul (S^2))).const_mul (capMove (2*A) B C m))
  simp only [mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  unfold latentBill
  field_simp

def windLaw (R : ℕ → ℝ → ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (chart : ∀ d : ℕ, (Fin d → ℝ) → (Fin d → ℝ)) :=
  Tendsto (fun d : ℕ => (d:ℝ) *
    ∫ X, weighed lam R F G g (chart d) X ∂law lam d) atTop (𝓝 0)

include hl h k hg hm hj t bey hb₀ hv hw in
theorem weighted_decay :
    windLaw (lam := lam) R F G g (displaced lam b₀ vD) := by
  obtain ⟨S,hS⟩ := spatial_exists hl hb₀
  unfold windLaw
  refine squeeze_zero_norm' ?_ (attached_decay hl bey A B C m (2*S+1) (windPrice lam P))
  filter_upwards [eventually_ge_atTop (2:ℕ),grain_fits S hw,hv,
    displaced_fits hl hb₀ hv hw] with d hD hu hvd hZ
  have hd : 0 < d := by omega
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  have hy : ∀ i : Fin d, |classicalLocation hl i| ≤ b := by
    intro i
    exact (raw_locations hl i).1.trans ((band_inside hl).trans hw).le
  exact paired_signed hl h k hg hm hj t hD hy (displaced_measurable hl b₀ hvd.1)
    hZ ((inside lam d).mono fun _ hx => shift_close hl hd hS hvd.2 hu.1 hx)

#print axioms attached_decay
#print axioms windLaw
#print axioms weighted_decay
end SixBirdsBH.Replica.Gravitational.WallInverse
