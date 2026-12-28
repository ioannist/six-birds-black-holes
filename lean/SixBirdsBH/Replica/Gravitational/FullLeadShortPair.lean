import SixBirdsBH.Replica.Gravitational.FullLeadSpinPhase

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

theorem short_spin (h : p.Schrödinger) {r : ℝ} (hr : 0 < r)
    {t v : ℝ} (hv : v ≤ t) (b : Bool) (j : Atom) (x : E) :
    ‖p.bra j (p.spin r t b (p.V r t v x)) - p.bra j (p.spin r t b x)‖ ≤
      speed d / r * (t-v) * ‖x‖ := by
  rw [vacuum_row,vacuum_row]
  cases j with
  | none =>
    simp only [reduceCtorEq,if_false,mul_zero,add_zero,← mul_sub,
      norm_mul,phase_norm,one_mul]
    exact p.short h hr hv _ _
  | some a =>
    by_cases hab : a = b
    · subst a
      simp only [if_pos rfl,reduceCtorEq,if_false,mul_zero,zero_add,← mul_sub,
        norm_mul,phase_norm,one_mul]
      exact p.short h hr hv _ _
    · simp [hab]
      have := sub_nonneg.mpr hv
      unfold speed
      positivity

def term (r t v : ℝ) (b : Bool) (j : Atom) (x : E) :=
    p.bra j (p.spin r t b (p.V r t v (p.spin r v b x)))

def both (r t v : ℝ) (j : Atom) (x : E) :=
    p.term r t v true j x + p.term r t v false j x

theorem short_sum (h : p.Schrödinger) {r : ℝ} (hr : 0 < r)
    (t u : ℝ) (hu : 0 ≤ u) (j : Atom) (x : E) (hx : ‖x‖ ≤ 2) :
    let v := t - r^2*u
    ‖p.both r t v j x - symbol d u j * p.bra j (p.V r t v x)‖ ≤
      12 * speed d * r * u := by
  intro v
  have hv : v ≤ t := sub_le_self _ (by positivity)
  have hc : 0 ≤ speed d / r * (t-v) := by
    have := sub_nonneg.mpr hv
    unfold speed
    positivity
  have e (b : Bool) :
      ‖p.term r t v b j x - p.bra j (p.pair r t v b x)‖ ≤ speed d / r * (t-v) * 4 := by
    refine (p.short_spin h hr hv b j _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact (p.spin_bound _ _ _ _).trans (by linarith)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (symbol d u j * p.bra j x) _).trans ?_
  have hd : ‖p.both r t v j x - symbol d u j * p.bra j x‖ ≤
      speed d / r * (t-v) * 4 + speed d / r * (t-v) * 4 := by
    rw [both,← p.twice hr,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (e true) (e false))
  rw [← mul_sub,norm_mul,norm_sub_rev (p.bra j x)]
  refine (add_le_add hd (mul_le_mul (symbol_bound d _ _) (p.short h hr hv j x)
    (norm_nonneg _) (by norm_num))).trans ?_
  have hm := mul_le_mul_of_nonneg_left hx hc
  have he : speed d / r * (t-v) = speed d * r * u := by unfold v; field_simp; ring
  rw [he] at hm ⊢
  linarith
end Flow

#print axioms Flow.short_spin
#print axioms Flow.short_sum
end SixBirdsBH.Replica.Gravitational.FullLead
