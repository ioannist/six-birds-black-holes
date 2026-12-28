import SixBirdsBH.Access.Partner.OriginalLudersG0History
import SixBirdsBH.Access.MonogamyMarginals

/-! Canonical Quantum shared-B marginal compatibility. Actual selective bare-Luders CQ/AB and coherent BC ports refer to one physical B. No complete joint output returns both target ports. Ordinary disjoint local output compatibility and circuit costs are separate.
Source author /root/control_memory_return; elaboration checked/repaired by Root. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3SharedBCompatibility
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P3OriginalLudersG0History

abbrev SharedOutput := (Bool × Qubit) × (Qubit × Qubit)
abbrev CQAB := Bool × (Qubit × Qubit)

/-- ((tag,A),(B,C)) -> ((tag,(A,B)),C): C alone is discarded. -/
def cqABChart : SharedOutput ≃ (CQAB × Qubit) where
  toFun p := ((p.1.1,(p.1.2,p.2.1)),p.2.2)
  invFun p := ((p.1.1,p.1.2.1),(p.1.2.2,p.2))
  left_inv _ := rfl
  right_inv _ := rfl

def cqABPort (ω : Density SharedOutput) : Density CQAB :=
  (ω.reindex cqABChart).marginalRight

/-- Trace tag/A, retain the SAME B together with C. -/
def bcPort (ω : Density SharedOutput) : Density (Qubit × Qubit) :=
  (ω.reindex (Equiv.prodComm (Bool × Qubit) (Qubit × Qubit))).marginalRight

/-- Source-level compatibility of two specified physical marginal outputs.
No success, incompatibility or desired no-joint conclusion is a field. -/
def SharedCompatible (σ : Density CQAB) (τ : Density (Qubit × Qubit)) : Prop :=
  ∃ ω : Density SharedOutput,cqABPort ω=σ ∧ bcPort ω=τ

def bareCQAB : Density CQAB := bare.recorded.apply (maximallyMixed BellOutcome)

/-- The YES poststate is derived from the actual complete bare instrument,
including its UNNORMALIZED actual weight 1/4; no branch division occurs. -/
theorem bare_yes_block :
    bare.branch true (maximallyMixed BellOutcome).matrix=
      (1/4:ℂ) • binaryBellPOVM.effect true := by
  have hm : (maximallyMixed BellOutcome).matrix=
      (1/4:ℂ) • (1 : CMatrix BellOutcome BellOutcome) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [maximallyMixed,Matrix.diagonal_apply,Matrix.one_apply,
        Matrix.smul_apply,BellOutcome,Qubit]
  rw [bare,luders_branch,hm]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,binary_bell_projective]

theorem bare_yes_entry :
    bareCQAB.matrix (true,((0,0):BellOutcome)) (true,((1,1):BellOutcome))=(1/8:ℂ) := by
  unfold bareCQAB
  rw [Instrument.recorded_entry,if_pos rfl,bare_yes_block]
  norm_num [Matrix.smul_apply,binaryBellPOVM,bell_zero_effect,bell_density_entry,Qubit]

private theorem product_cross_entry (σ : Density (Bool × Qubit)) :
    (cqABPort (σ.tensor (bellDensity Qubit))).matrix
      (true,((0,0):BellOutcome)) (true,((1,1):BellOutcome))=0 := by
  change (∑ c : Qubit,σ.matrix (true,0) (true,1)*
    (bellDensity Qubit).matrix (0,c) (1,c))=0
  norm_num [bell_density_entry,Fin.sum_univ_succ,Qubit]

/-- Exact shared-B incompatibility of the ACTUAL selective binary instrument
and the pure coherent BC target, already at one original declared source. -/
theorem no_shared_bare_bell : ¬SharedCompatible bareCQAB (bellDensity Qubit) := by
  rintro ⟨ω,hAB,hBC⟩
  have hp : ω=ω.marginalRight.tensor (bellDensity Qubit) :=
    bell_marginal_product ω hBC
  have hz : (cqABPort ω).matrix
      (true,((0,0):BellOutcome)) (true,((1,1):BellOutcome))=0 := by
    rw [hp]
    exact product_cross_entry _
  have he := congrArg (fun ρ : Density CQAB=>
    ρ.matrix (true,((0,0):BellOutcome)) (true,((1,1):BellOutcome))) hAB
  dsimp only at he
  rw [hz,bare_yes_entry] at he
  norm_num at he

/-- Every complete actual quantum channel inherits the incompatibility;
there is no hidden input, native-code or set-factor premise in this result. -/
theorem no_shared_channel_returns {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (M : KrausFamily I SharedOutput K) (ρ : Density I) :
    ¬(cqABPort (M.apply ρ)=bareCQAB ∧ bcPort (M.apply ρ)=bellDensity Qubit) := by
  intro h
  exact no_shared_bare_bell ⟨M.apply ρ,h⟩

/-- An extra external reference/purifier cannot repair a conflicting pair
of shared physical ports. Only its partial trace is taken; no operation on it. -/
theorem no_shared_external_extension {R : Type*} [Fintype R] [DecidableEq R]
    (ω : Density (R × SharedOutput)) :
    let physical := (ω.reindex (Equiv.prodComm R SharedOutput)).marginalRight
    ¬(cqABPort physical=bareCQAB ∧ bcPort physical=bellDensity Qubit) := by
  dsimp only
  intro h
  exact no_shared_bare_bell ⟨_,h⟩

/-- Each requested port separately has a positive trace-one extension. This
is a nonvacuity control, not a joint target or a native preparation bill. -/
theorem individual_ports_extend :
    (∃ ω : Density SharedOutput,cqABPort ω=bareCQAB) ∧
      (∃ ω : Density SharedOutput,bcPort ω=bellDensity Qubit) := by
  constructor
  · refine ⟨(bareCQAB.tensor (basisState (0:Qubit))).reindex cqABChart.symm,?_⟩
    unfold cqABPort
    have he : ((bareCQAB.tensor (basisState (0:Qubit))).reindex
        cqABChart.symm).reindex cqABChart=bareCQAB.tensor (basisState (0:Qubit)) := by
      simpa only [Equiv.symm_symm] using
        density_reindex_symm (bareCQAB.tensor (basisState (0:Qubit))) cqABChart.symm
    rw [he]
    exact density_tensor_marginal _ _
  · refine ⟨(basisState ((false,0):Bool × Qubit)).tensor (bellDensity Qubit),?_⟩
    apply density_ext
    ext ⟨b,c⟩ ⟨e,f⟩
    simp [bcPort,Density.reindex,Density.marginalRight,partialTraceRight,
      Density.tensor,Matrix.kronecker_apply,basisState,Density.pure,Matrix.vecMulVec,
      Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Qubit]

/- Author self-review: the cqAB and BC equations constrain actual partial
traces of ONE state with ONE B. The contradiction is 0=1/8 at a concrete
selective YES entry. Both child ports are independently feasible, and the
quantum channel/ref-purifier corollaries use complete output densities.
This does not obstruct the known disjoint classical PVM or positive reduced
local-output compatibility. No arbitrary quantum factor is called free, no
gate-depth lower bound is inferred, and no original uniform phase/source or
E_F product return is assumed. Named supplies the original decoder/source
adapter and its G2/M0/native2 bill. Tightness supplies positive all-reference
local-port compatibility; Root owns elaboration and milestone acceptance. -/
end SixBirdsBH.P3SharedBCompatibility
