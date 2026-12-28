import SixBirdsBH.Replica.Gravitational.FullLeadWaveReturn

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
variable (o : p.Sector)

def wanted (T r : ℝ) : Atom → E
  | none => survival d.ground T • p.vac none
  | some b => survival d.excited T • p.vac (some b) + p.send o b r (packet d T)

def exactColumn (T r : ℝ) (i : Atom) := p.V r T 0 (p.vac i)

theorem exact_norm (T r : ℝ) (i : Atom) : ‖p.exactColumn T r i‖ = 1 := by
  rw [exactColumn,LinearIsometryEquiv.norm_map,p.vac_norm]

theorem send_empty (i : Atom) (b : Bool) (r : ℝ) (z : Wave) :
    ⟪p.vac i,p.send o b r z⟫_ℂ = 0 := by
  rw [vac,send]
  split
  · cases i with
    | none => rw [LinearIsometry.inner_map_map,o.empty]
    | some a => exact p.sep _ _ (by simp) _ _
  · exact inner_zero_right _

theorem separate (T r : ℝ) (i j : Atom) (h : i ≠ j) :
    ⟪p.wanted o T r i,p.wanted o T r j⟫_ℂ = 0 := by
  have ha (a : Bool) (k : Atom) :
      ⟪p.send o a r (packet d T),p.vac k⟫_ℂ = 0 := by
    rw [← inner_conj_symm,p.send_empty,map_zero]
  have hx : ⟪p.vac i,p.vac j⟫_ℂ = 0 := p.sep _ _ h _ _
  cases i <;> cases j
  · exact False.elim (h rfl)
  · simp [wanted,hx,p.send_empty]
  · simp [wanted,hx,ha]
  · rename_i b c
    have hc : b ≠ c := fun he => h (congrArg some he)
    simp only [wanted,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      hx,ha,p.send_empty,mul_zero,zero_add]
    rw [send,send]
    split
    · rw [LinearIsometry.inner_map_map,o.disjoint b c hc]
    · rw [inner_zero_left]

theorem wanted_norm {T : ℝ} (hT : 0 ≤ T) (r : ℝ) (i : Atom) :
    ‖p.wanted o T r i‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  cases i with
  | none =>
    rw [wanted,norm_smul,p.vac_norm,mul_one,(exhausted d T hT).1,one_pow]
  | some b =>
    rw [wanted,norm_add_sq (𝕜 := ℂ),inner_smul_left,p.send_empty,mul_zero,
      norm_smul,p.vac_norm,mul_one,one_pow]
    have hh : ‖p.send o b r (packet d T)‖ ≤ ‖packet d T‖ := by
      rw [send]
      split
      · rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
        exact lift_small _ _ _
      · rw [norm_zero]
        exact norm_nonneg _
    have hl := pow_le_pow_left₀ (norm_nonneg _) hh 2
    simp only [RCLike.zero_re,mul_zero,add_zero]
    linarith [(exhausted d T hT).2]
end Flow

#print axioms Flow.exact_norm
#print axioms Flow.send_empty
#print axioms Flow.separate
#print axioms Flow.wanted_norm
end SixBirdsBH.Replica.Gravitational.FullLead
