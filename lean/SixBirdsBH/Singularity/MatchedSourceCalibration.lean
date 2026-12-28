import SixBirdsBH.Singularity.MatchedSourceBand
import SixBirdsBH.Singularity.MatchedSourceBracket

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Replay
namespace Band
variable (B : Band)
variable {φ φ' v v₁ v₂ : ℝ → ℝ}

theorem tested
    (hv : ∀ x ∈ Icc B.a B.b, HasDerivAt v (v₁ x) x)
    (hv' : ∀ x ∈ Icc B.a B.b, HasDerivAt v₁ (v₂ x) x)
    (cv : ContinuousOn v₂ (Icc B.a B.b))
    (hφ : ∀ x ∈ Icc B.a B.b, HasDerivAt φ (φ' x) x)
    (ht : ContinuousOn φ' (Icc B.a B.b)) :
    weakRow B.a B.b (wave v B.u) (one v v₁ B.u B.u₁) φ φ' ∧
    weakRow B.a B.b (fun y => -one v v₁ B.u B.u₁ y)
      (fun y => -two v v₁ v₂ B.u B.u₁ B.u₂ y) φ φ' := by
  obtain ⟨hl,ha,hb⟩ := B.endpoints
  obtain ⟨hq,hr⟩ := affine hl.le (.inr ha) (.inl hb)
    (fun x hx => (B.jets x hx).1) (fun x hx => (B.jets x hx).2.1)
    B.jet_cont hv hv' cv hφ ht
  refine ⟨hq,?_⟩
  unfold weakRow at hr ⊢
  simp only [neg_mul,intervalIntegral.integral_neg,hr]

def paired (w π π' φ φ' : ℝ → ℝ) :=
  weakRow B.a B.b w (fun x => -π x) φ φ' ∧ weakRow B.a B.b π π' φ φ'
def z (x : ℝ) := (B.u x + B.c/B.l)*scale
def z₁ (x : ℝ) := B.u₁ x*scale
def z₂ (x : ℝ) := B.u₂ x*scale

theorem calibrated (hraw : (∫ x in (-1:ℝ)..1, cubic x ^ 2) = 151/630)
    (hφ : ∀ x ∈ Icc B.a B.b, HasDerivAt φ (φ' x) x)
    (ht : ContinuousOn φ' (Icc B.a B.b)) :
    let k := B.c/B.l
    let π := momentumQ B.u B.u₁
    let ρ := momentumR B.u B.u₁ k
    (∀ y, B.z y = B.P y/B.l * scale) ∧
    B.paired (q B.u) π
      (fun y => -two (fun _ => scale) (fun _ => 0) (fun _ => 0) B.u B.u₁ B.u₂ y) φ φ' ∧
    B.paired (r B.u k) ρ
      (fun y => -two B.z B.z₁ B.z₂ B.u B.u₁ B.u₂ y) φ φ' ∧
    (∫ y in B.a..B.b, q B.u y * ρ y - r B.u k y * π y) = 1 := by
  intro k π ρ
  have x := B.tested (v:=fun _ => scale) (v₁:=fun _ => 0) (v₂:=fun _ => 0)
    (fun s _ => hasDerivAt_const s _) (fun s _ => hasDerivAt_const s _) continuousOn_const hφ ht
  have y := B.tested (v:=B.z) (v₁:=B.z₁) (v₂:=B.z₂)
    (fun s h => (((B.jets s h).1).add_const k).mul_const _)
    (fun s h => ((B.jets s h).2.1).mul_const _) (B.jet_cont.mul continuousOn_const) hφ ht
  obtain ⟨hl,ha,hb⟩ := B.endpoints
  refine ⟨fun w => ?_,?_,?_,oriented hraw hl.le ha hb
    (fun s h => (B.jets s h).1)
    (fun s h => (B.jets s h).2.1.continuousAt.continuousWithinAt) k⟩
  · rw [z,u,← add_div,sub_add_cancel]
  · simpa only [paired,π,momentumQ,q,neg_neg] using x
  · simpa only [paired,ρ,momentumR,r,neg_neg] using y

end Band
end Replay

#print axioms Replay.Band.tested
#print axioms Replay.Band.calibrated
end SixBirdsBH.Singularity.MatchedSource
