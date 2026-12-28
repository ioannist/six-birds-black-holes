import SixBirdsBH.Closure.Smoothness.RetimedTail
import SixBirdsBH.Closure.Smoothness.RetimedSmooth
import SixBirdsBH.Singularity.RetirementTubeStock

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

variable {p : Frozen} {b a r R : ℝ} (tube : Tube p b)
include tube
/-- Fixed actual mass on the whole open matching interval and the
same radial formula on the far region before the temporal release. -/
theorem law {w : Clock} (ha : 0 < a) {u : ℝ} (hu : u ≤ w.u₁) (hr : b ≤ r)
    (hR : 0 < R) (whereOn : 2*R ≤ r ∨ w.u₀ ≤ u) :
    mass (p.mass r) (ζ R r) (ready w u) (1-w.lam u) = Readout.enclosed p b a w u r := by
  rw [Readout.early_mass tube ha hu hr]
  unfold mass mix
  rcases whereOn with h|h
  · rw [high_radius hR h]; ring
  rw [(temporal w u).2.2.2.2 h]; ring

theorem overlap {w : Clock} (hw : w.Fits) (ha : 0 < a) (hk : a < p.k)
    {A B : ℝ} (hab : A ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Icc A B, ∀ r ≥ b, ∃ J : ℝ, c ≤ J ∧
      HasDerivAt (fun v => Readout.enclosed p b a w v r) (-J) u := by
  obtain ⟨d,hd,hm⟩ := no_zero w hw hab
  refine ⟨p.mass b*d, mul_pos tube.stocked hd,?_⟩
  intro u hu r _
  obtain ⟨J,h,hj⟩ := tail tube w hw ha.le hk r u
  exact ⟨J,(mul_le_mul_of_nonneg_left (hm _ hu) tube.stocked.le).trans hj,h⟩

omit tube in
theorem reserve {c U rel L σ : ℝ} (profile : Profile R) (hR : 0 < R)
    (hc : 0 < c) (h : ∀ r ∈ Icc R (2*R), c ≤ profile.original (r,0))
    (hu : 0 < U) (hl : 0 < L) (hs : 0 < σ) (hu' : -8*rel ≤ U) (ht : rel+3 ≤ U) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ he : 0 < ε,
      let w : Clock := ⟨rel,ε,U,L,σ,he,hu,hl,hs⟩
      w.Fits ∧ (∀ r ∈ Icc R (2*R), ∀ u, c/2 ≤ profile.actual (1-w.lam u) (r,ready w u)) ∧
      (∀ u ≤ w.early, 1-w.lam u = ε/(-u)) ∧
      (∀ u ≤ w.u₁, 0 < w.price u ∧ HasDerivAt (fun x => 1-w.lam x) (w.price u) u) := by
  obtain ⟨D,hD,hp⟩ := profile.allowance hR hc h
  filter_upwards [pick hu hl hs hu' ht hD.1] with ε he
  obtain ⟨he,hf,hd,ht⟩ := he
  let w : Clock := ⟨rel,ε,U,L,σ,he,hu,hl,hs⟩
  refine ⟨he,hf,fun r hr u => hp r hr _ (temporal w u).1 _
      ⟨(hd u).1.le,(hd u).2⟩,fun u hu => ?_,ht⟩
  exact (congrArg (fun x => 1-x) (w.exact_past hf hu)).trans (sub_sub_cancel _ _)

end Shield

#print axioms Shield.law
#print axioms Shield.overlap
#print axioms Shield.reserve
end SixBirdsBH.Closure.Smoothness.NarrowStation
