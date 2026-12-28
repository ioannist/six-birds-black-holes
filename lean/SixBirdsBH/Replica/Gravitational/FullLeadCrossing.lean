import SixBirdsBH.Replica.Gravitational.FullLeadInsertion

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

/-- For an earlier contraction which crosses s the order is
V(t,s) A V(s,v) S(v) V(v,0), never V(t,v) S(v) V(v,s) A V(s,0). -/
def across (i j : Atom) (a : Option Bool) (s r t v : ℝ) (b : Bool) :=
  p.bra j (p.spin r t b (p.V r t s (p.visit r s a
    (p.V r s v (p.spin r v b (p.V r v 0 (p.vac i)))))))

def ordered (i j : Atom) (a : Option Bool) (s r t v : ℝ) :=
  if s ≤ v then p.both r t v j (p.line i a s r v)
  else p.across i j a s r t v true + p.across i j a s r t v false

def delay (i j : Atom) (a : Option Bool) (s r t u : ℝ) :=
  (Ioi (0:ℝ)).indicator (p.ordered i j a s r t) (t-r^2*u)

theorem term_bound (r t v : ℝ) (b : Bool) (j : Atom) (x : E) (hx : ‖x‖ ≤ 2) :
    ‖p.term r t v b j x‖ ≤ 8 := by
  refine (p.bra_bound j _).trans ((p.spin_bound _ _ _ _).trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  linarith [p.spin_bound r v b x]

theorem across_bound (i j : Atom) (a : Option Bool) (s r t v : ℝ) (b : Bool) :
    ‖p.across i j a s r t v b‖ ≤ 8 := by
  refine (p.bra_bound j _).trans ((p.spin_bound _ _ _ _).trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  have hx : ‖p.spin r v b (p.V r v 0 (p.vac i))‖ ≤ 2 := by
    refine (p.spin_bound _ _ _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,p.vac_norm,mul_one]
  have hy := p.visit_bound r s a (p.V r s v (p.spin r v b (p.V r v 0 (p.vac i))))
  rw [LinearIsometryEquiv.norm_map] at hy
  linarith

theorem delay_bound (i j : Atom) (a : Option Bool) (s r t u : ℝ) :
    ‖p.delay i j a s r t u‖ ≤ 16 := by
  unfold delay
  rw [Set.indicator]
  split
  · unfold ordered
    split
    · exact (norm_add_le _ _).trans ((add_le_add
        (p.term_bound _ _ _ _ _ _ (p.line_bound _ _ _ _ _))
        (p.term_bound _ _ _ _ _ _ (p.line_bound _ _ _ _ _))).trans (by norm_num))
    · exact (norm_add_le _ _).trans ((add_le_add
        (p.across_bound _ _ _ _ _ _ _ _) (p.across_bound _ _ _ _ _ _ _ _)).trans (by norm_num))
  · norm_num

theorem collision (h : p.Schrödinger) (i j : Atom) (a : Option Bool)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun r => symbol d u j * p.amp i j a s r t - p.delay i j a s r t u)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh : Tendsto (fun r : ℝ => t-r^2*u) (𝓝[>] 0) (𝓝 t) := by
    simpa using (show Continuous (fun r : ℝ => t-r^2*u) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have hh' : Tendsto (fun r : ℝ => 12 * speed d * r * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 12 * speed d * r * u) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  refine squeeze_zero_norm' ?_ hh'
  filter_upwards [self_mem_nhdsWithin,hh.eventually (lt_mem_nhds ht)] with r hr hv
  change s < t-r^2*u at hv
  rw [delay,Set.indicator_of_mem (show t-r^2*u ∈ Ioi (0:ℝ) from hs.trans_lt hv),
    ordered,if_pos hv.le,norm_sub_rev]
  have hh'' := p.short_sum h hr t u hu j (p.line i a s r (t-r^2*u))
    (p.line_bound _ _ _ _ _)
  dsimp only [line] at hh''
  rw [p.compose] at hh''
  exact hh''
end Flow

#print axioms Flow.term_bound
#print axioms Flow.across_bound
#print axioms Flow.delay_bound
#print axioms Flow.collision
end SixBirdsBH.Replica.Gravitational.FullLead
