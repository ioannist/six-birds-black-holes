import SixBirdsBH.Singularity.FormationPadSlope

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
def density (e : Held f μ) (a d t r : ℝ) :=
  deriv ((e.plant a).M d t) r / r^2
def lapseSlope (e : Held f μ) (t r : ℝ) :=
  deriv (fun z => Real.log (e.B (t,z))) r
def cJet (e : Held f μ) (a d t r : ℝ) :=
  deriv (fun z => (e.plant a).C d (t,z)) r

theorem slope (e : Held f μ) (t r : ℝ) :
    lapseSlope e t r = e.ζ*μ*(r*f.s.shape r) := by
  have hp : 0 < e.B (t,r) := Real.exp_pos _
  rw [lapseSlope,((e.derivative_B t r).log hp.ne').deriv]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem lapse_jet (e : Held f μ) (t r : ℝ) :
    deriv (lapseSlope e t) r =
      e.ζ*μ*(f.s.shape r+r*deriv f.s.shape r) := by
  have hx := (f.s.jet r).differentiableAt.hasDerivAt
  have he := (((hasDerivAt_id' r).mul hx).const_mul (e.ζ*μ))
  rw [show lapseSlope e t = _ from funext (slope e t)]
  exact he.deriv.trans (by rw [one_mul])

include m
theorem c_jet (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    0 ≤ cJet e a d t r := by
  have hp : 0 < r := by linarith [hr.1]
  obtain ⟨z,hz,hz'⟩ := m.full_slope hs ht hr
  have he : HasDerivAt (fun x => (e.plant a).C d (t,x)) _ r :=
    (hz'.mul (hasDerivAt_id' r)).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hp] with x hx
      exact (div_mul_cancel₀ _ hx.ne').symm)
  rw [cJet,he.deriv]
  have hc : 0 < (e.plant a).C d (t,r) := by linarith [(m.axis ht hr).2.1]
  have hu : 0 < z := by linarith
  positivity

theorem density_jet (hs : 3*f.s.L*a ≤ 1) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    deriv (density e a d t) r = e.remain t*(μ*deriv f.s.shape r) := by
  let b := blend (p:=e.plant a) rfl
  let J := 3/10*Ball.moment b.B
  let g := fun x => (e.plant a).removed d + hold e a d t x +
    weight e a d t*(7/10+J*x^3)
  have he : (e.plant a).M d t =ᶠ[𝓝 r] g := by
    filter_upwards [m.true_mass hs ht hr,b.collar hr] with x h₁ h₂
    exact h₁.trans (by rw [h₂])
  have hp : 0 < r := by linarith [hr.1]
  have hf : density e a d t =ᶠ[𝓝 r] fun x =>
      e.remain t*(μ*f.s.shape x)+weight e a d t*(J*3) := by
    filter_upwards [lt_mem_nhds hp,he.eventuallyEq_nhds] with x hx hh
    have hl := (((f.s.dm x).const_mul μ).sub_const ((e.plant a).removed d)).const_mul (e.remain t)
    have hg : HasDerivAt g _ x :=
      (hl.const_add _).add ((((hasDerivAt_pow 3 x).const_mul J).const_add _).const_mul _)
    rw [density,hh.deriv_eq,hg.deriv]
    norm_num
    field_simp
    <;> ring
  exact hf.deriv_eq.trans
    (((((f.s.jet r).differentiableAt.hasDerivAt.const_mul μ).const_mul (e.remain t)).add_const
      (weight e a d t*(J*3))).deriv)
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.slope
#print axioms Plant.Source.Mean.lapse_jet
#print axioms Plant.Source.Mean.c_jet
#print axioms Plant.Source.Mean.density_jet
end SixBirdsBH.Singularity.Formation
