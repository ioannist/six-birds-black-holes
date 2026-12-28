import SixBirdsBH.Closure.Approximate.ReceiverGeodesicGap
import SixBirdsBH.Closure.Approximate.ReceiverWorldlines

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {h : ℝ}

def startV (M T : ℝ) := horizon M + T
def endV (M h t : ℝ) := incoming M h (geov M h t)
def index (M h t : ℝ) := geor M h t / (2*M) - 1

theorem hits (hm : 0 < M) (h t : ℝ) :
    radial (index M h t) = label M (efOutgoingNull M h t) (endV M h t) := by
  let v := geov M h t
  let r := geor M h t
  let q := (h-8*M-v)/(4*M)+r/(2*M)-1
  have he : exp q * (exp 2 * exp ((v-h)/(4*M))) = exp (index M h t) := by
    rw [← exp_add,← exp_add]
    congr 1
    change q + _ = r/(2*M)-1
    unfold q
    field_simp
    ring
  change index M h t * exp (index M h t) =
    -(2*(2*M-r)*exp q * (4*M*exp 2*exp ((v-h)/(4*M))))/(16*M^2)
  rw [← he]
  change (r/(2*M)-1) * _ = _
  field_simp
  ring

def Ray (M h T t : ℝ) :=
  startV M T < endV M h t ∧
  adv M h (endV M h t) = geov M h t ∧
  radius M T (endV M h t) = geor M h t ∧
  ∀ V ∈ Icc (startV M T) (endV M h t),
    let a := 4*M/V
    let b := dr M T V (root (label M T V)) 0 1
    HasDerivAt (adv M h) a V ∧ HasDerivAt (radius M T) b V ∧
    0 < a ∧ 0 < radius M T V ∧ efMetric11 M (radius M T V) (a,b) (a,b) = 0

/-- All intermediate points are on the regular physical branch,
with strictly increasing advanced time along this outgoing ray. -/
theorem ray (hm : 0 < M) (ht : 0 < T) (he : efOutgoingNull M h t = T)
    (hu : startV M T < endV M h t) (hr : 0 < geor M h t) : Ray M h T t := by
  have hx : -1 < index M h t := by unfold index; linarith [div_pos hr (show 0 < 2*M by positivity)]
  have heq := hits hm h t
  rw [he] at heq
  have hz : root (label M T (endV M h t)) = index M h t := heq ▸ at_root hx
  refine ⟨hu,(inverse hm h _).2,?_,?_⟩
  · rw [radius,hz,index]
    field_simp
    ring
  intro V hv a b
  have hvp : 0 < V := by
    have hh := hv.1
    unfold startV at hh
    linarith [(width hm).1]
  have hl : radial (index M h t) ≤ label M T V := by
    rw [heq]
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hv.2 ht.le)) (by positivity)
  have hs : label M T V < radial 0 := by
    rw [radial,zero_mul]
    exact div_neg_of_neg_of_pos (by exact neg_lt_zero.mpr (mul_pos ht hvp)) (by positivity)
  let c := (index M h t-1)/2
  have hc' : -1 < c := by unfold c; linarith
  have hd : c < index M h t := by unfold c; linarith
  have h₁ := (strict hc' hx hd).trans_le hl
  have h₂ : c < 0 := lt_of_not_ge (fun h₀ =>
    (strict.monotoneOn (by norm_num : (0:ℝ) ∈ Ioi (-1)) hc' h₀).not_gt (h₁.trans hs))
  obtain ⟨hh,hz'⟩ := bracket hc' h₂ ⟨h₁,hs⟩
  have hmin := hc'.trans hh.1
  obtain ⟨hd₁,hd₂⟩ := velocity hm h (hasDerivAt_const V T) (hasDerivAt_id' V) hvp hmin hz'
  rw [mul_one] at hd₁
  refine ⟨hd₁,hd₂,div_pos (by positivity) hvp,mul_pos (by positivity) (by linarith),?_⟩
  simpa only [mul_zero,mul_one] using metric hm hvp hmin hz' 0 1

#print axioms hits
#print axioms ray
end SixBirdsBH.Closure.Approximate.ReceiverClock
