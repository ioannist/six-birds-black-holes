import SixBirdsBH.Closure.Smoothness.NormalCollarArea

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

variable (δ r : ℝ)
theorem acceleration :
    HasDerivAt (fun t => vT δ t r)
      (80*(profile δ r)^2 - 4*profile δ r/δ) 0 ∧
    HasDerivAt (fun t => vR δ t r) (12/δ) 0 := by
  have hs : HasDerivAt (fun t => slope (localB δ t r))
      (20/9 * Btime δ 0 r) 0 := by
    have hh := slope_rate
    rw [← center δ r] at hh
    exact hh.comp 0 (time_jet _ _ _)
  have he : HasDerivAt (fun t => Btime δ t r) (-(6*1/δ)*profile δ r) 0 :=
    ((((hasDerivAt_id' 0).const_mul 6).div_const δ).const_sub (-6)).mul_const _
  have hf := (base_rate δ 0).mul_const (-3/δ)
  constructor
  · convert hs.mul he using 1
    rw [center,slope,Btime]
    ring
  · convert (hs.mul hf).add_const (1/r) using 1
    rw [center,slope,base]
    ring

variable (α β : ℝ → ℝ)

def timeRate := (80 * (profile δ r)^2 - 4 * profile δ r / δ) / α r + (12/δ) / β r

def spaceRate :=
  (12/δ) / α r + 4*profile δ r * deriv α r / (α r)^2 -
    1 / (β r * r^2) - deriv β r / ((β r)^2*r)

theorem jets (hr : 0 < r) (ha : 0 < α r) (hb : 0 < β r)
    (hα : HasDerivAt α (deriv α r) r) (hβ : HasDerivAt β (deriv β r) r) :
    HasDerivAt (fun t => plus δ α β t r) (timeRate δ r α β) 0 ∧
    HasDerivAt (plus δ α β 0) (spaceRate δ r α β) r := by
  obtain ⟨ht,hs⟩ := acceleration δ r
  refine ⟨(ht.div_const _).add (hs.div_const _),?_⟩
  have hh : plus δ α β 0 = (fun x => -4*profile δ x/α x + (1/x)/β x) := by
    ext x; simp [plus]
  rw [hh]
  have h₁ := ((radial_rate δ r).const_mul (-4)).div hα ha.ne'
  have h₂ := ((hasDerivAt_id' r).inv hr.ne').div hβ hb.ne'
  have h₃ := h₁.add h₂
  simp only [one_div,Pi.inv_apply] at *
  convert h₃ using 1
  unfold spaceRate
  field_simp
  ring

#print axioms acceleration
#print axioms jets
end SixBirdsBH.Closure.Smoothness.NormalCollar
