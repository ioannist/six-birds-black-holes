import SixBirdsBH.Replica.Gravitational.WallWindReturn
import SixBirdsBH.Replica.Gravitational.BohrWindingNorm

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

def imageBudget (lam p : ℝ) (n : ℕ) :=
  p*(n+1:ℝ)*exp (-(3*lam/2)*(n+1:ℝ))

include hl in
theorem wind_envelope (p : ℝ) (hm : ∀ n, Measurable (Function.uncurry (R n)))
    (hr : ∀ n, PairLip b (imageBudget lam p n) (R n)) :
    WindControl lam b R (imageBudget lam p) := by
  obtain ⟨_,_,_,CL,_,_,_,hc,hL,_⟩ := bohr_ward_native_envelopes hl
  have he := bohr_winding_mode_price_summable (bohrWardModeClipPrice lam) (imageBudget lam p)
    (fun n => (hL n).1) (fun n => (hr n).nn) p CL (lam/2) lam hc hl
    (by linarith) (fun n => (hL n).2.trans (le_add_of_nonneg_left zero_le_one))
    (fun _ => le_rfl)
  refine ⟨hm,hr,?_⟩
  convert he using 1
  funext n
  exact mul_comm _ _

include bey hb₀ hw hΦ hΩ h₁ h₂ in
theorem torus_winding {profile : ℝ → ℝ} (hL : Measurable profile)
    (hK : 0 ≤ K) (hp : ∀ L, 0 ≤ L → |profile L| ≤ B * exp (K*L))
    (hb : b ≤ window lam) (M : ℝ) (hme : ∀ n, Measurable (Function.uncurry (R n)))
    (hr : ∀ n, PairLip b (imageBudget lam M n) (R n)) :
    affineLimits hl p R (torusSpectrum hl b₀ profile) ∧
    ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d, StrictMono (torusSpectrum hl b₀ profile d X) := by
  have he := coeff_growth hl hb₀ hL hK hp
  exact ⟨affine_limits hl p hΦ hΩ h₁ h₂ bey hb₀ (drift_small hl he) hw hb
    (wind_envelope hl M hme hr),displaced_ordered hl hb₀ he⟩

#print axioms imageBudget
#print axioms wind_envelope
#print axioms torus_winding
end SixBirdsBH.Replica.Gravitational.WallInverse
