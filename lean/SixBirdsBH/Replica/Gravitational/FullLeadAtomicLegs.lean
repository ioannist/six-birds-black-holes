import SixBirdsBH.Replica.Gravitational.FullLeadVolterra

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

/-- Fock coordinates for the *exact*, interaction picture evolution.
Neither the vacuum compression nor any asymptotic property is input. -/
structure Flow (d : Gap) (E G : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  leg : Atom → G →ₗᵢ[ℂ] E
  sep : ∀ i j, i ≠ j → ∀ x y, ⟪leg i x,leg j y⟫_ℂ = 0
  Ω : G
  unit : ‖Ω‖ = 1
  V : ℝ → ℝ → ℝ → E ≃ₗᵢ[ℂ] E
  start : ∀ r t x, V r t t x = x
  compose : ∀ r t v s x, V r t v (V r v s x) = V r t s x
  strong : ∀ r, 0 < r → Continuous (fun z : ℝ × ℝ × E => V r z.1 z.2.1 z.2.2)
  create : Bool → ℝ → G
  gram : ∀ b t u, ⟪create b t,create b u⟫_ℂ = d.correlation (t-u)

namespace Flow
variable {d : Gap} (p : Flow d E G)
open ContinuousLinearMap (adjoint)

def vac (j : Atom) := p.leg j p.Ω
def bra (j : Atom) (x : E) := ⟪p.vac j,x⟫_ℂ
def part (j : Atom) := adjoint (p.leg j).toContinuousLinearMap

theorem vac_norm (j : Atom) : ‖p.vac j‖ = 1 := by rw [vac,LinearIsometry.norm_map,p.unit]

theorem bra_bound (j : Atom) (x : E) : ‖p.bra j x‖ ≤ ‖x‖ := by
  simpa only [p.vac_norm,one_mul] using norm_inner_le_norm (𝕜 := ℂ) (p.vac j) x

theorem part_bound (j : Atom) (x : E) : ‖p.part j x‖ ≤ ‖x‖ := by
  haveI : Nontrivial G := ⟨p.Ω,0,fun h => by
    have := p.unit
    rw [h,norm_zero] at this
    exact zero_ne_one this⟩
  apply ((p.part j).le_opNorm x).trans
  rw [part,LinearIsometryEquiv.norm_map,LinearIsometry.norm_toContinuousLinearMap,one_mul]

theorem bra_leg (i j k : Atom) (x : E) :
    p.bra i (p.leg j (p.part k x)) = if i = j then p.bra k x else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,bra,vac,LinearIsometry.inner_map_map,part,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  · rw [if_neg h,bra,vac,p.sep _ _ h]

/-- e^{i K t/r²} S_b e^{-i K t/r²} on the whole atom-field
tensor product. Both raising and lowering are kept. -/
def spin (r t : ℝ) (b : Bool) (x : E) :=
    phase d.val (t/r^2) • p.leg none (p.part (some b) x) +
    phase (-d.val) (t/r^2) • p.leg (some b) (p.part none x)

theorem spin_bound (r t : ℝ) (b : Bool) (x : E) : ‖p.spin r t b x‖ ≤ 2*‖x‖ := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,phase_norm,LinearIsometry.norm_map,one_mul,two_mul]
  exact add_le_add (p.part_bound _ _) (p.part_bound _ _)

theorem vacuum_row (r t : ℝ) (b : Bool) (j : Atom) (x : E) :
    p.bra j (p.spin r t b x) =
    phase d.val (t/r^2) * (if j = none then p.bra (some b) x else 0) +
    phase (-d.val) (t/r^2) * (if j = some b then p.bra none x else 0) := by
  unfold spin
  rw [bra,inner_add_right,inner_smul_right,inner_smul_right]
  exact congrArg₂ (· + ·) (congrArg (_ * ·) (p.bra_leg _ _ _ _))
    (congrArg (_ * ·) (p.bra_leg _ _ _ _))

theorem creation_norm (b : Bool) (t : ℝ) :
    ‖p.create b t‖ = √(d.correlation 0).re := by
  rw [← sub_self t,← p.gram b,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]
end Flow

#print axioms Flow
#print axioms Flow.vac_norm
#print axioms Flow.bra_bound
#print axioms Flow.part_bound
#print axioms Flow.bra_leg
#print axioms Flow.spin_bound
#print axioms Flow.vacuum_row
#print axioms Flow.creation_norm
end SixBirdsBH.Replica.Gravitational.FullLead
