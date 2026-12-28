import SixBirdsBH.Replica.Gravitational.WallWindJoin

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

def affineLimits (R : ℕ → ℝ → ℝ → ℝ) (chart : ∀ d : ℕ, (Fin d → ℝ) → (Fin d → ℝ)) :=
  GridLimit lam (fun d X => affineFirst p lam R X (chart d X)) (leadingOne hl p) ∧
  GridLimit lam (fun d X => affineSecond p lam R X (chart d X)) (leadingTwo hl p)

/-- The retained linear winding terms on the once- and twice-weighted
grids on the actual displaced law, evaluated with the same cap. -/
theorem affine_limits (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (bey : BeyTheorem24) (hb₀ : 0 < b₀) (hv : driftSmall lam vD)
    (hw : wall lam < b) (hb : b ≤ window lam) (t : WindControl lam b R P) :
    affineLimits hl p R (displaced lam b₀ vD) := by
  have hi : Smooth (fun _ _ => 1) := contDiff_const
  have h := (pre_smooth hl p hΩ h₁).falling hl
  have k := (post_smooth hl p hΩ h₂).rising hl
  have eg := thermal_reg p lam
  have et := thermal_pos p lam
  have hf : matchOn b (downward (pre p lam)) (incoming p lam) :=
    fun x hx y hy => pre_matches hl p hΦ hΩ x (hx.trans hb) y (hy.trans hb)
  have hk : matchOn b (upward (post p lam)) (outgoing p lam) :=
    fun x hx y hy => post_matches hl p hΦ hΩ x (hx.trans hb) y (hy.trans hb)
  have hconst : matchOn b (fun _ _ => 1) (fun _ _ => 1) := fun _ _ _ _ => rfl
  have a := plain_limit hl bey hb₀ hv hw hf hconst h (hi.project hl) eg et
  have q := plain_limit hl bey hb₀ hv hw hf hk h k eg et
  rw [one_population] at a
  rw [two_population] at q
  have t₁ := transfer_wind hl bey t.flip hb₀ hv hw hf hconst h (hi.project hl) eg et
  have t₂ := transfer_wind hl bey t.flip hb₀ hv hw hf hk h k eg et
  have t₃ := transfer_wind hl bey t hb₀ hv hw hk hf k h eg et
  exact ⟨(a.attach t₁).same (fun _ hd X => affine_first hd p X),
    ((q.attach t₂).attach t₃).same (fun _ hd X => affine_second hd p X)⟩

#print axioms affineLimits
#print axioms affine_limits
end SixBirdsBH.Replica.Gravitational.WallInverse
