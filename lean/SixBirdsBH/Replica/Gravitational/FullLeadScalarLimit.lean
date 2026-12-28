import SixBirdsBH.Replica.Gravitational.FullLeadKernelError

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)

theorem to_scalar (h : p.Field) (i j : Atom) (a : Option Bool) {s T : ℝ}
    (hs : 0 ≤ s) (hT : s ≤ T) :
    Tendsto (fun r => p.amp i j a s r T - survival (pole d j) (T-s)*p.amp i j a s r s)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine integrated (K := ∫ u in Ioi 0, ‖d.correlation u‖*20)
    (pole_nonneg d j) hT (p.amp i j a s)
    (fun r hr => (p.amp_cont i j a s hr).continuousOn)
    (fun r hr t ht => (p.evolution h i j a hs hr ht.1).differentiableAt)
    (fun r hr t ht => ?_) (fun t ht => p.vanish h i j a hs ht.1)
  rw [p.defect h i j a hs hr ht.1]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (p.remain_mem i j a s hr t).norm (d.correlation_mem.norm.mul_const _)
    (p.majorant i j a s r t))

theorem diagonal (h : p.Field) (i : Atom) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun r => p.bra i (p.V r T 0 (p.vac i)))
      (𝓝[>] (0:ℝ)) (𝓝 (survival (pole d i) T)) := by
  have he := p.to_scalar h i i none le_rfl hT
  simp only [p.initial,p.plain,sub_zero,mul_one] at he
  simpa only [zero_add,sub_add_cancel] using he.add (tendsto_const_nhds (x := survival (pole d i) T))

def timeProfile (d : Gap) (T s : ℝ) :=
  survival d.ground (T-s) * survival d.excited s

theorem inserted (h : p.Field) (b : Bool) {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
    Tendsto (fun r => p.amp (some b) none (some b) s r T)
      (𝓝[>] (0:ℝ)) (𝓝 (timeProfile d T s)) := by
  have he := p.to_scalar h (some b) none (some b) hs hT
  simp only [p.lowering,p.plain,pole] at he
  simpa only [zero_add,sub_add_cancel,pole,timeProfile] using
    he.add ((p.diagonal h (some b) hs).const_mul (survival d.ground (T-s)))
end Flow

#print axioms Flow.to_scalar
#print axioms Flow.diagonal
#print axioms Flow.inserted
end SixBirdsBH.Replica.Gravitational.FullLead
