import SixBirdsBH.Access.MonogamyBound
import SixBirdsBH.Access.BellMarginal
import SixBirdsBH.Decoding.QuantumOneSource

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem left_effect_trace (E : CMatrix I I) (ρ : Density (I × J)) :
    Matrix.trace ((E ⊗ₖ (1 : CMatrix J J))*ρ.matrix)=Matrix.trace (E*ρ.marginalRight.matrix) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,Density.marginalRight,partialTraceRight]
  simp only [mul_ite,ite_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_comm

theorem right_effect_trace (E : CMatrix J J) (ρ : Density (I × J)) :
    Matrix.trace (((1 : CMatrix I I) ⊗ₖ E)*ρ.matrix)=
      Matrix.trace (E*(ρ.reindex (Equiv.prodComm I J)).marginalRight.matrix) := by
  have h := left_effect_trace E (ρ.reindex (Equiv.prodComm I J))
  rw [← h]
  have he : relocate (Equiv.prodComm I J) (((1 : CMatrix I I) ⊗ₖ E)*ρ.matrix)=
      (E ⊗ₖ (1 : CMatrix I I))*(ρ.reindex (Equiv.prodComm I J)).matrix := by
    rw [relocate_mul]
    congr 1
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [relocate,Matrix.kronecker_apply,mul_comm]
  rw [← he]
  exact (SixBirdsBH.Decoding.trace_relocate _ _).symm

def infallView (ρ : Density ThreeQubits) : Density (Qubit × Qubit) := referenceAccess ρ
def exteriorView (ρ : Density ThreeQubits) : Density (Qubit × Qubit) :=
  (ρ.reindex (Equiv.prodComm Qubit (Qubit × Qubit))).marginalRight

def bellOverlap (ρ : Density (Qubit × Qubit)) : ℝ :=
  (Matrix.trace ((bellDensity Qubit).matrix*ρ.matrix)).re

theorem infall_fidelity_marginal (ρ : Density ThreeQubits) :
    infallFidelity (ρ.reindex tripleIndex)=bellOverlap (infallView ρ) := by
  let e := Equiv.prodAssoc Qubit Qubit Qubit
  have hc : ρ.matrix=relocate e (ρ.reindex e.symm).matrix := by
    exact congrArg Density.matrix (density_reindex_symm ρ e.symm).symm
  unfold infallFidelity infallProjector bellOverlap infallView referenceAccess
  change (Matrix.trace (relocate (e.trans tripleIndex) ((bellDensity Qubit).matrix ⊗ₖ 1)*
    relocate tripleIndex ρ.matrix)).re=_
  rw [hc,← relocate_trans,← relocate_mul,SixBirdsBH.Decoding.trace_relocate,
    ← relocate_mul,SixBirdsBH.Decoding.trace_relocate,left_effect_trace]

theorem exterior_fidelity_marginal (ρ : Density ThreeQubits) :
    exteriorFidelity (ρ.reindex tripleIndex)=bellOverlap (exteriorView ρ) := by
  unfold exteriorFidelity exteriorProjector bellOverlap exteriorView
  change (Matrix.trace (relocate tripleIndex (1 ⊗ₖ (bellDensity Qubit).matrix)*
    relocate tripleIndex ρ.matrix)).re=_
  rw [← relocate_mul,SixBirdsBH.Decoding.trace_relocate,right_effect_trace]

theorem marginal_monogamy (ρ : Density ThreeQubits) :
    bellOverlap (infallView ρ)+bellOverlap (exteriorView ρ)≤3/2 := by
  simpa only [infall_fidelity_marginal,exterior_fidelity_marginal] using all_density_monogamy (ρ.reindex tripleIndex)

theorem exact_exterior_product (ρ : Density ThreeQubits) (h : bellOverlap (exteriorView ρ)=1) :
    ρ=ρ.marginalRight.tensor (bellDensity Qubit) :=
  bell_marginal_product ρ (bell_overlap_one _ h)

theorem product_opposite_quarter (σ : Density Qubit) :
    bellOverlap (infallView (σ.tensor (bellDensity Qubit)))=1/4 := by
  have ht := σ.trace_one
  norm_num [Matrix.trace,Fin.sum_univ_succ,Qubit] at ht
  unfold bellOverlap infallView referenceAccess
  norm_num [Density.tensor,Matrix.kronecker_apply,Density.reindex,Density.marginalRight,partialTraceRight,
    Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,bell_density_entry,Qubit]
  have hr := congrArg Complex.re ht
  simp only [Complex.add_re,Complex.one_re] at hr
  linarith

theorem exact_exterior_opposite_quarter (ρ : Density ThreeQubits)
    (h : bellOverlap (exteriorView ρ)=1) : bellOverlap (infallView ρ)=1/4 := by
  have he := exact_exterior_product ρ h
  conv_lhs => rw [he]
  exact product_opposite_quarter _

/-- Any actual joint quantum output channel is subject to monogamy. The
reference is untouched and neither output is replaced by a set-theoretic map. -/
theorem joint_channel_monogamy {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (M : KrausFamily I (Qubit × Qubit) K) (ρ : Density (Qubit × I)) :
    let ω := ((M.withReference Qubit).apply ρ).reindex (accessFirst (R:=Qubit) (A:=Qubit) (C:=Qubit))
    bellOverlap (infallView ω)+bellOverlap (exteriorView ω)≤3/2 := by
  exact marginal_monogamy _

end SixBirdsBH.Access
