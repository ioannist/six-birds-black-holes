import SixBirdsBH.Replica.Gravitational.FullLeadShortPair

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

/-- none is no insertion. At some b we demodulate that spin's
lowering entry at its own insertion date. -/
def visit (r s : ℝ) (a : Option Bool) (x : E) :=
  match a with
  | none => x
  | some b => phase (-d.val) (s/r^2) • p.spin r s b x

theorem visit_bound (r s : ℝ) (a : Option Bool) (x : E) :
    ‖p.visit r s a x‖ ≤ 2*‖x‖ := by
  cases a with
  | none => exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  | some b =>
    rw [visit,norm_smul,phase_norm,one_mul]
    exact p.spin_bound _ _ _ _

def line (i : Atom) (a : Option Bool) (s r t : ℝ) :=
  p.V r t s (p.visit r s a (p.V r s 0 (p.vac i)))

def amp (i j : Atom) (a : Option Bool) (s r t : ℝ) :=
  p.bra j (p.line i a s r t)

theorem line_bound (i : Atom) (a : Option Bool) (s r t : ℝ) :
    ‖p.line i a s r t‖ ≤ 2 := by
  rw [line,LinearIsometryEquiv.norm_map]
  refine (p.visit_bound _ _ _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,p.vac_norm,mul_one]

theorem amp_bound (i j : Atom) (a : Option Bool) (s r t : ℝ) :
    ‖p.amp i j a s r t‖ ≤ 2 :=
  (p.bra_bound j _).trans (p.line_bound _ _ _ _ _)

theorem amp_cont (i j : Atom) (a : Option Bool) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (p.amp i j a s r) := by
  unfold amp bra line
  exact continuous_const.inner (p.strong r hr |>.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)))

theorem plain (i : Atom) (r t : ℝ) :
    p.amp i i none 0 r t = p.bra i (p.V r t 0 (p.vac i)) := by
  rw [amp,line,visit,p.start]

theorem initial (i : Atom) (r : ℝ) : p.amp i i none 0 r 0 = 1 := by
  rw [p.plain,p.start,bra,inner_self_eq_norm_sq_to_K,p.vac_norm]
  simp

theorem lowering (b : Bool) (s r : ℝ) :
    p.amp (some b) none (some b) s r s = p.amp (some b) (some b) none 0 r s := by
  rw [p.plain,amp,line,p.start,visit,bra,inner_smul_right]
  change _ * p.bra none (p.spin r s b _) = _
  rw [p.vacuum_row]
  have h : phase (-d.val) (s/r^2) * phase d.val (s/r^2) = 1 := by
    simp only [phase,neg_neg,neg_mul,Complex.ofReal_neg,← Complex.exp_add]
    rw [add_neg_cancel,Complex.exp_zero]
  simp [← mul_assoc,h]
end Flow

#print axioms Flow.visit_bound
#print axioms Flow.line_bound
#print axioms Flow.amp_bound
#print axioms Flow.amp_cont
#print axioms Flow.plain
#print axioms Flow.initial
#print axioms Flow.lowering
end SixBirdsBH.Replica.Gravitational.FullLead
