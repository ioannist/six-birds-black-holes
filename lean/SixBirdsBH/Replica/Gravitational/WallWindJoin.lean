import SixBirdsBH.Replica.Gravitational.WallWindGrids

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

variable {F' G' : ℝ → ℝ → ℝ}
  (hF : matchOn b F F') (hG : matchOn b G G')

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)

variable {chart : ∀ d : ℕ, (Fin d → ℝ) → (Fin d → ℝ)}

def GridLimit (lam : ℝ) (H : ∀ d : ℕ, (Fin d → ℝ) → ℝ) (a : ℝ) :=
  Tendsto (fun d : ℕ => (d:ℝ) * ((∫ X, H d X ∂law lam d) - a)) atTop (𝓝 0) ∧
  ∀ᶠ d : ℕ in atTop, Integrable (H d) (law lam d)

variable {H H' : ∀ d : ℕ, (Fin d → ℝ) → ℝ}

theorem GridLimit.attach (h : GridLimit lam H a)
    (k : SignedGrid (lam := lam) R F G g chart) :
    GridLimit lam (fun d X => H d X + 2 * weighed lam R F G g (chart d) X) a := by
  refine ⟨?_,?_⟩
  · have hh := h.1.add (k.1.const_mul 2)
    rw [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [h.2,k.2] with d hd hD
    rw [integral_add hd (hD.const_mul 2),integral_const_mul]
    ring
  · exact (h.2.and k.2).mono fun d hd => hd.1.add (hd.2.const_mul _)

theorem GridLimit.same (h : GridLimit lam H a)
    (he : ∀ d : ℕ, 0 < d → ∀ X, H' d X = H d X) : GridLimit lam H' a := by
  have hh : ∀ᶠ d : ℕ in atTop, H d = H' d := (eventually_gt_atTop 0).mono
    fun d hd => funext (fun X => (he d hd X).symm)
  exact ⟨h.1.congr' (hh.mono fun d hd => by rw [hd]),(h.2.and hh).mono
    fun d hd => hd.2 ▸ hd.1⟩

include hl bey hb₀ hv hw hF hG in
theorem plain_limit (h : Projected hl F) (k : Projected hl G)
    (hg : ContDiff ℝ 2 g) (ht : ∀ x, 0 < g x) :
    GridLimit lam (fun d X => observed (displaced lam b₀ vD d X) F' G' g)
      (population hl F' G' g) :=
  ⟨warped_congr hl hb₀ hv hF hG hw (h.warped hl bey hb₀ hv k hg ht),
    plain_grid hl hb₀ hv hw h k hg ht hF hG⟩

#print axioms GridLimit
#print axioms GridLimit.attach
#print axioms GridLimit.same
#print axioms plain_limit
end SixBirdsBH.Replica.Gravitational.WallInverse
