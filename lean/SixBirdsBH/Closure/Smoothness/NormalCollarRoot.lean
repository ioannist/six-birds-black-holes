import SixBirdsBH.Closure.Smoothness.NormalCollarShapes

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

def radius (δ y : ℝ) := 1+δ*y
def profile (δ r : ℝ) := 1-3*((r-1)/δ)
def place := Icc (1:ℝ) (5/4)

structure Annulus (α β : ℝ → ℝ) (K : ℝ) : Prop where
  bound : ∀ r ∈ place, 1/2 ≤ α r ∧ α r ≤ 1 ∧ 1 ≤ β r ∧ β r ≤ 2
  lapse : ∀ r ∈ place, HasDerivAt α (deriv α r) r
  metric : ∀ r ∈ place, HasDerivAt β (deriv β r) r
  gradient : ∀ r ∈ place, |deriv α r| ≤ K ∧ |deriv β r| ≤ K

variable {α β : ℝ → ℝ} {K : ℝ}

theorem inside (h : 0 < δ) (hu : δ ≤ 1/2) (y : ℝ) (hy : y ∈ Icc (1/6:ℝ) (13/40)) :
    radius δ y ∈ place := by
  unfold radius
  constructor <;> nlinarith [hy.1,hy.2]

theorem fixed (h : 0 < δ) (y : ℝ) : (radius δ y-1)/δ = y := by
  rw [radius,add_sub_cancel_left,mul_div_cancel_left₀ _ h.ne']

theorem crossing (a : Annulus α β K) (h : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ r ∈ place, (r-1)/δ ∈ Icc (1/6:ℝ) (13/40) ∧
      4 * β r * r * profile δ r = α r := by
  let I := Icc (1/6:ℝ) (13/40)
  let f (y : ℝ) := α (radius δ y) - 4*β (radius δ y)*radius δ y*(1-3*y)
  have hc : ContinuousOn f I := by
    intro y hy
    have hr : ContinuousAt (radius δ) y := by unfold radius; fun_prop
    have ha := (a.lapse _ (inside h hu y hy)).continuousAt.comp hr
    have hb := (a.metric _ (inside h hu y hy)).continuousAt.comp hr
    exact (ha.sub (((continuousAt_const.mul hb).mul hr).mul
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))).continuousWithinAt
  have hp : (1/6:ℝ) ∈ I := by constructor <;> norm_num
  have hq : (13/40:ℝ) ∈ I := by constructor <;> norm_num
  have hl : f (1/6) ≤ 0 := by
    have hh := inside h hu _ hp
    obtain ⟨_,ha,hb,_⟩ := a.bound _ hh
    unfold f
    nlinarith [hh.1]
  have hr : 0 ≤ f (13/40) := by
    have hh := inside h hu _ hq
    obtain ⟨ha,_,hb,hc⟩ := a.bound _ hh
    unfold f
    nlinarith [hh.1,hh.2]
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (by norm_num : (1/6:ℝ) ≤ 13/40)
    hc (show 0 ∈ Icc (f (1/6)) (f (13/40)) from ⟨hl,hr⟩)
  refine ⟨radius δ y,inside h hu y hy,by rwa [fixed h],?_⟩
  rw [profile,fixed h]
  exact (sub_eq_zero.mp he).symm

#print axioms inside
#print axioms fixed
#print axioms crossing
end SixBirdsBH.Closure.Smoothness.NormalCollar
