import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

def radial (x : ℝ) := x*exp x

theorem differential (x : ℝ) : HasDerivAt radial ((1+x)*exp x) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_exp x) using 1
  ring

theorem strict : StrictMonoOn radial (Ioi (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x _ => (differential x).continuousAt.continuousWithinAt)
  intro x hx
  have hh : -1 < x := interior_subset hx
  rw [(differential x).deriv]
  exact mul_pos (by linarith) (exp_pos x)

open Classical in
def root (y : ℝ) :=
  if h : ∃ x ∈ Ioi (-1), radial x = y then h.choose else 0

theorem at_root (hx : -1 < x) : root (radial x) = x := by
  have h : ∃ z ∈ Ioi (-1), radial z = radial x := ⟨x,hx,rfl⟩
  rw [root,dif_pos h]
  exact strict.injOn h.choose_spec.1 hx h.choose_spec.2

theorem bracket {a b : ℝ} (ha : -1 < a) (hab : a < b)
    (hy : y ∈ Ioo (radial a) (radial b)) :
    root y ∈ Ioo a b ∧ radial (root y) = y := by
  have hc : ContinuousOn radial (Icc a b) := fun x _ =>
    (differential x).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hab.le hc (show y ∈ Icc _ _ from Ioo_subset_Icc_self hy)
  have he' : root y = z := he ▸ at_root (lt_of_lt_of_le ha hz.1)
  rw [he']
  refine ⟨⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,he⟩
  · intro h
    exact hy.1.ne (h ▸ he)
  · intro h
    exact hy.2.ne (h ▸ he.symm)

theorem local_root (hx : -1 < x) :
    HasDerivAt root ((1+x)*exp x)⁻¹ (radial x) := by
  have hs (a b : ℝ) (ha : -1 < a) (hax : a < x) (hxb : x < b) :
      ∀ᶠ z in 𝓝 (radial x), root z ∈ Ioo a b ∧ radial (root z) = z := by
    have hu := strict (show a ∈ Ioi (-1) from ha) hx hax
    have hv := strict hx (show b ∈ Ioi (-1) from hx.trans hxb) hxb
    filter_upwards [Ioo_mem_nhds hu hv] with _ hz
    exact bracket ha (hax.trans hxb) hz
  have hc : ContinuousAt root (radial x) := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let a := max ((x-1)/2) (x-ε)
    have ha : -1 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hb : a < x := max_lt (by linarith) (by linarith)
    obtain ⟨δ,hd,hu⟩ := Metric.eventually_nhds_iff.mp (hs a (x+ε) ha hb (by linarith))
    refine ⟨δ,hd,?_⟩
    intro z hz
    obtain ⟨⟨h₁,h₂⟩,_⟩ := hu hz
    rw [at_root hx,Real.dist_eq,abs_lt]
    have h₃ : x-ε ≤ a := le_max_right _ _
    constructor <;> linarith
  have hh := hs ((x-1)/2) (x+1) (by linarith) (by linarith) (by linarith)
  exact HasDerivAt.of_local_left_inverse hc (by rw [at_root hx]; exact differential x)
    (mul_pos (by linarith) (exp_pos x)).ne' (hh.mono fun _ h => h.2)

#print axioms differential
#print axioms strict
#print axioms at_root
#print axioms bracket
#print axioms local_root
end SixBirdsBH.Closure.Approximate.ReceiverClock
