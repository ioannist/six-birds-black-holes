import SixBirdsBH.Closure.Smoothness.RetimedRadialPulse

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Plateau
open MeasureTheory Real
open scoped ContDiff
variable {δ x : ℝ}

/-- The pre-pulse scalar, inverse radial coefficient and wave
operator of the coordinate radius at the actual event. -/
structure Geometry where
  R : ℝ
  rr : ℝ
  wave : ℝ

variable (b : Geometry)
def Geometry.valid := |b.R| ≤ 1/100 ∧ |b.rr-1| ≤ 1/250 ∧ |b.wave| ≤ 10

def Geometry.jets (δ : ℝ) : Jets :=
  let v := deriv (pulse δ) (1/4)
  ⟨b.R,pulse δ (1/4),
    b.rr * deriv (deriv (pulse δ)) (1/4) + b.wave*v,b.rr * v^2⟩

theorem primitive_small (h : b.valid) (hδ : 0 < δ) (hw : δ ≤ 1/10000) :
    (b.jets δ).small := by
  obtain ⟨hr,hm,hq⟩ := h
  have ha : |b.rr| ≤ 2 := by rw [abs_le]; rw [abs_le] at hm; constructor <;> linarith
  have hv : |slope δ (1/4)| ≤ 1/5000 := by linarith [slope_bound hδ (1/4)]
  have he : |b.wave * slope δ (1/4)| ≤ 10*(1/5000) := by
    rw [abs_mul]
    exact mul_le_mul hq hv (abs_nonneg _) (by norm_num)
  simp only [Jets.small,Geometry.jets,(curvature hδ).deriv,
    (pulse_derivative δ (1/4)).deriv,mul_one]
  refine ⟨hr,by linarith [pulse_bound hδ],?_,?_⟩
  · rw [abs_le] at hm he ⊢
    constructor <;> linarith
  · rw [abs_mul,abs_pow]
    exact (mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hv 2)
      (sq_nonneg _) (by norm_num)).trans (by norm_num)

def Geometry.attains (δ t : ℝ) :=
  t ∈ Icc (1/12:ℝ) (1/4) ∧ (b.jets δ).value t = 1 ∧
  0 < (b.jets δ).factor t ∧ 0 < (1/4)/(b.jets δ).factor t

theorem true_event (h : b.valid) (hδ : 0 < δ) (hw : δ ≤ 1/10000) :
    ∃! t, b.attains δ t :=
  calibrate _ (primitive_small b h hδ hw)

theorem same_scale (geo : ℝ → Geometry) (hδ : 0 < δ) (hw : δ ≤ 1/10000)
    (Q : ℝ → ℝ → Prop)
    (hg : ∀ᶠ M in atTop, (geo M).valid)
    (hq : ∀ᶠ M in atTop, ∀ t ∈ Icc (1/12:ℝ) (1/4), Q M t) :
    ∀ᶠ M in atTop, ∃! t, (geo M).attains δ t ∧ Q M t := by
  filter_upwards [hg,hq] with M hm h
  obtain ⟨t,ht,hu⟩ := true_event _ hm hδ hw
  exact ⟨t,⟨ht,h _ ht.1⟩,fun _ ha => hu _ ha.1⟩
end Plateau

#print axioms Plateau.primitive_small
#print axioms Plateau.true_event
#print axioms Plateau.same_scale
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
