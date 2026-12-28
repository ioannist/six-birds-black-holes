import SixBirdsBH.Replica.Gravitational.WallMehlerBath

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

variable {q d R u x y L : ℝ} {z : Plane}

variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
  {χ : ℝ → ℝ}

def pre (lam y x : ℝ) := thermal p lam x * extendedTag p lam p.χ₁ x y
def post (lam : ℝ) := extendedTag p lam p.χ₂

include hl hΩ

include h₁ in
theorem pre_smooth : Smooth (pre p lam) := by
  have hc := (extended_smooth hl p hΩ h₁).flip
  exact ((thermal_reg p lam).comp contDiff_snd).mul hc

include h₂ in
theorem post_smooth : Smooth (post p lam) := extended_smooth hl p hΩ h₂

def matchOn (b : ℝ) (F G : ℝ → ℝ → ℝ) :=
  ∀ x, |x| ≤ b → ∀ y, |y| ≤ b → F x y = G x y

include hΦ

theorem pre_matches :
    matchOn (window lam) (downward (pre p lam)) (incoming p lam) := by
  intro y hy x hx
  unfold downward pre incoming
  rw [mul_assoc,show fall y x = rise x y by rfl,tag_matches hl p hΦ hΩ hx hy]

theorem post_matches :
    matchOn (window lam) (upward (post p lam)) (outgoing p lam) :=
  fun _ hx _ hy => tag_matches hl p hΦ hΩ hx hy

#print axioms pre
#print axioms post
#print axioms pre_smooth
#print axioms post_smooth
#print axioms matchOn
#print axioms pre_matches
#print axioms post_matches
end SixBirdsBH.Replica.Gravitational.WallInverse
