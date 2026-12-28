import SixBirdsBH.Replica.Gravitational.PacketSpreadLimit
import SixBirdsBH.Replica.Gravitational.SourceEightPackets
import SixBirdsBH.Replica.Gravitational.EulerRayJets

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

open CanonicalPacketFrame CanonicalPacketTilt SourceEightPackets EulerRayJets

def packet (w : Spectrum) := weights (N := 8) 1 w
def full (d : Gas) (x : Fin d.M → ℝ) := packet ⟨d.M, physicalEnergy d.q ∘ x⟩

theorem full_eq (d : Gas) (x : Fin d.M → ℝ) (i : Row) : full d x i = d.X i x := by
  have he (E : ℝ) : amplitude i E = amplitude i (max 0 E) := by
    rcases le_total 0 E with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,physical_amplitude,physical_amplitude,inside i (by
      intro hx; linarith [hx.1]),inside i (by norm_num)]
  simp only [full,packet,weights, inv_one,one_mul,Gas.X,observed,test,Function.comp_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (he _)

/-- Fixed-intensity convergence of *one joint law*, before conditioning.
The finite experiment uses the full walls. No unbounded test is assumed. -/
def NativeLimit (κ : ℝ) (μ : Measure Spectrum) : Prop :=
  ∃ d : ℕ → Gas,
    Tendsto (fun n => (d n).q) atTop (𝓝 1) ∧
    Tendsto (fun n => (d n).M) atTop atTop ∧
    Tendsto (fun n => nativeIntensity (d n).q (d n).M) atTop (𝓝 κ) ∧
    ∀ F : R → ℝ, Continuous F → (∃ B : ℝ, ∀ y, |F y| ≤ B) →
      Tendsto (fun n => ∫ x, F (full (d n) x) ∂(d n).law) atTop
        (𝓝 (∫ w, F (packet w) ∂μ))

variable {κ : ℝ} {μ : Measure Spectrum}

theorem NativeLimit.rows (h : NativeLimit κ μ) :
    ∃ d : ℕ → Gas, ∀ j, Weak d j μ (fun w => packet w j) := by
  obtain ⟨d,_,_,_,hd⟩ := h
  have hn (w : Spectrum) (j : Fin 8) : 0 ≤ packet w j := by
    simp only [packet,weights,inv_one,one_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨d,fun j => ⟨weights_measurable 1 j, (hn · j),?_⟩⟩
  rintro F hc ⟨B,hB⟩
  have ht := hd (fun v => F (max 0 (v j))) (by fun_prop)
    ⟨B,fun _ => hB _ (le_max_left _ _)⟩
  simp only [full_eq,max_eq_right (hn _ _),max_eq_right (Gas.nonneg_X _ _ _)] at ht
  exact ht

theorem packet_scale (hk : 0 < κ) (w : Spectrum) (i : Row) :
    packet w i = κ * weights κ w i := by
  simp [packet,weights,hk.ne']

theorem packet_down (κ : ℝ) (w : Spectrum) (i : Row) :
    weights κ w i = κ⁻¹ * packet w i := by simp [packet,weights]

#print axioms full_eq
#print axioms NativeLimit.rows
#print axioms packet_scale
#print axioms packet_down
end SixBirdsBH.Replica.Gravitational.PacketSpread
