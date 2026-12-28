import SixBirdsBH.Closure.Approximate.ReceiverStationA
import SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry

def incoming (M h v : ℝ) := horizon M * exp ((v-h)/(4*M))
def adv (M h V : ℝ) := h+4*M*log (V/horizon M)
def radius (M s V : ℝ) := 2*M*(1+root (label M s V))

def dr (M s V x a b : ℝ) :=
  -(a*V+s*b)/(8*M*((1+x)*exp x))

theorem inverse (hm : 0 < M) (h v : ℝ) :
    0 < incoming M h v ∧ adv M h (incoming M h v) = v := by
  have hh : 0 < horizon M := by linarith [(width hm).1]
  refine ⟨by unfold incoming; positivity,?_⟩
  rw [adv,incoming,mul_div_cancel_left₀ _ hh.ne',log_exp,mul_div_cancel₀ _ (by positivity)]
  ring

theorem velocity {f g : ℝ → ℝ} {a b : ℝ} (hm : 0 < M) (h : ℝ)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (hv : 0 < g t) (hx : -1 < x) (he : radial x = label M (f t) (g t)) :
    HasDerivAt (fun z => adv M h (g z)) (4*M*b/g t) t ∧
    HasDerivAt (fun z => radius M (f z) (g z)) (dr M (f t) (g t) x a b) t := by
  have hp : 0 < horizon M := by linarith [(width hm).1]
  have hu : 0 < 1+x := by linarith
  constructor
  · have hl := (hg.div_const (horizon M)).log (ne_of_gt (div_pos hv hp))
    convert (hl.const_mul (4*M)).const_add h using 1
    field_simp
  have hr := local_root hx
  rw [he] at hr
  have ht := hr.comp t ((hf.mul hg).neg.div_const (16*M^2))
  convert (ht.const_add 1).const_mul (2*M) using 1
  unfold dr
  field_simp
  ring

/-- Pull back the physical EF metric, including the radial term.
Both null directions are retained. -/
theorem metric (hm : 0 < M) (hv : 0 < V) (hx : -1 < x)
    (he : radial x = label M s V) (a b : ℝ) :
    let tangent := (4*M*b/V,dr M s V x a b)
    efMetric11 M (radius M s V) tangent tangent = -(lapse x)^2 * a * b := by
  have hp : 0 < 1+x := by linarith
  have hr : root (label M s V) = x := he ▸ at_root hx
  have hz : s*V = -(16*M^2*x*exp x) := by
    unfold radial label at he
    linear_combination (eq_div_iff (by positivity : 16*M^2 ≠ 0)).mp he
  dsimp only [efMetric11,radius,dr,lapse]
  rw [hr,sq_sqrt (by positivity),exp_neg]
  field_simp
  linear_combination -8*b^2*hz

#print axioms inverse
#print axioms velocity
#print axioms metric
end SixBirdsBH.Closure.Approximate.ReceiverClock
