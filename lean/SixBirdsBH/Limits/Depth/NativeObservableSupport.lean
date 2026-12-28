import SixBirdsBH.Limits.Depth.NativeCausalCone
import SixBirdsBH.Decoding.LayerSerialization
import SixBirdsBH.Recovery.LogicalEncoding
import Mathlib.Data.Matrix.Basis

/-!
Actual observable locality for the native coherent gate language.  Support is
initially a commutant test against arbitrary finite products of one-qubit
matrices on the complementary wires.  `supported_iff_split` earns its exact
meaning: the actual selected-register matrix tensored with the identity.
Single gates are generic in OneGate, so T and Tdg are included.  The CX
decomposition is derived from its actual coordinate matrix.

This companion supplies Heisenberg locality and equality of expectations for
inputs with the same cone marginal.  Fresh-zero preparation and the conversion
of that marginal statement to a physical-input decoder channel must still be
composed with the native preparation/output channels by its caller.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.Depth.NativeObservableSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Decoding.ControlledPauli
open SixBirdsBH.Limits.Depth.NativeCausalCone

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The observable commutes with every product matrix on the complement.
The factors are arbitrary complex matrices, not just Clifford operators. -/
def SupportedOn (S : Finset W) (M : CMatrix (Basis W) (Basis W)) : Prop :=
  ∀ A : W → CMatrix Qubit Qubit, (∀ w∈S, A w=1) →
    Commute M (FiniteTensor.matrix A)

theorem supported_mono {S T : Finset W} {M : CMatrix (Basis W) (Basis W)}
    (h : S⊆T) (hM : SupportedOn S M) : SupportedOn T M := by
  intro A hA
  exact hM A (fun w hw => hA w (h hw))

theorem supported_one (S : Finset W) : SupportedOn S (1 : CMatrix (Basis W) _) := by
  intro A hA
  exact Commute.one_left _

theorem supported_add {S : Finset W} {M N : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M) (hN : SupportedOn S N) : SupportedOn S (M+N) := by
  intro A hA
  change (M+N)*_= _*(M+N)
  rw [Matrix.add_mul,Matrix.mul_add,(hM A hA).eq,(hN A hA).eq]

theorem supported_mul {S : Finset W} {M N : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M) (hN : SupportedOn S N) : SupportedOn S (M*N) := by
  intro A hA
  change (M*N)*_= _*(M*N)
  rw [Matrix.mul_assoc,(hN A hA).eq,←Matrix.mul_assoc,(hM A hA).eq,
    Matrix.mul_assoc]

theorem supported_adjoint {S : Finset W} {M : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M) : SupportedOn S Mᴴ := by
  intro A hA
  have hh := congrArg Matrix.conjTranspose
    (hM (fun w => (A w)ᴴ) (by
      intro w hw
      change (A w)ᴴ=1
      rw [hA w hw,Matrix.conjTranspose_one])).eq
  simpa only [Matrix.conjTranspose_mul,←FiniteTensor.matrix_conjTranspose,
    Matrix.conjTranspose_conjTranspose] using hh.symm

theorem tensor_supported (S : Finset W) (A : W → CMatrix Qubit Qubit)
    (hA : ∀ w, w∉S → A w=1) : SupportedOn S (FiniteTensor.matrix A) := by
  intro B hB
  change FiniteTensor.matrix A*FiniteTensor.matrix B=
    FiniteTensor.matrix B*FiniteTensor.matrix A
  rw [←FiniteTensor.matrix_mul,←FiniteTensor.matrix_mul]
  congr 1
  funext w
  by_cases hw : w∈S
  · rw [hB w hw,Matrix.mul_one,Matrix.one_mul]
  · rw [hA w hw,Matrix.mul_one,Matrix.one_mul]

/-- The finite tensor really respects the actual selected-wire chart. -/
theorem tensor_selection_chart (S : Finset W) (A : W → CMatrix Qubit Qubit) :
    relocate (physicalSelectionChart S) (FiniteTensor.matrix A)=
      FiniteTensor.matrix (fun w : Selected S => A w.val) ⊗ₖ
        FiniteTensor.matrix (fun w : Unselected S => A w.val) := by
  ext ⟨a,c⟩ ⟨b,d⟩
  simp only [relocate,Matrix.submatrix_apply,FiniteTensor.matrix_apply,
    Matrix.kronecker_apply]
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun w : W => w∈S)]
  congr 1
  · refine Finset.prod_congr (by ext w; simp) ?_
    intro w _
    simp [physicalSelectionChart,w.property]
  · refine Finset.prod_congr (by ext w; simp) ?_
    intro w _
    simp [physicalSelectionChart,w.property]

private theorem tensor_matrix_units {V : Type*} [Fintype V] [DecidableEq V]
    (i j : Basis V) :
    FiniteTensor.matrix (fun w => Matrix.single (i w) (j w) (1 : ℂ))=
      Matrix.single i j 1 := by
  ext a b
  by_cases h : i=a ∧ j=b
  · rcases h with ⟨rfl,rfl⟩
    simp [FiniteTensor.matrix_apply,Matrix.single_apply]
  · rw [Matrix.single_apply,if_neg h]
    obtain ⟨w,hw⟩ : ∃ w, ¬(i w=a w ∧ j w=b w) := by
      by_contra! hn
      exact h ⟨funext (fun w => (hn w).1),funext (fun w => (hn w).2)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [Matrix.single_apply,hw])

private def complementFactors (S : Finset W)
    (i j : Basis (Unselected S)) (w : W) : CMatrix Qubit Qubit :=
  if hw : w∈S then 1 else Matrix.single (i ⟨w,hw⟩) (j ⟨w,hw⟩) 1

private theorem complementFactors_chart (S : Finset W)
    (i j : Basis (Unselected S)) :
    relocate (physicalSelectionChart S) (FiniteTensor.matrix (complementFactors S i j))=
      (1 : CMatrix (Basis (Selected S)) _) ⊗ₖ Matrix.single i j 1 := by
  rw [tensor_selection_chart]
  have hleft : (fun w : Selected S => complementFactors S i j w.val)=fun _ => 1 := by
    funext w
    simp [complementFactors,w.property]
  have hright : (fun w : Unselected S => complementFactors S i j w.val)=
      fun w => Matrix.single (i w) (j w) 1 := by
    funext w
    simp [complementFactors,w.property]
  rw [hleft,hright,FiniteTensor.matrix_one,tensor_matrix_units]

/-- The commutant test is equivalent to literal identity on the complement.
No tensor-factorization law is supplied as a hypothesis. -/
theorem supported_iff_split (S : Finset W) (M : CMatrix (Basis W) (Basis W)) :
    SupportedOn S M ↔ ∃ B : CMatrix (Basis (Selected S)) (Basis (Selected S)),
      relocate (physicalSelectionChart S) M=B ⊗ₖ (1 : CMatrix (Basis (Unselected S)) _) := by
  constructor
  · intro hM
    let K := relocate (physicalSelectionChart S) M
    have hc (i j : Basis (Unselected S)) :
        Commute ((1 : CMatrix (Basis (Selected S)) _) ⊗ₖ Matrix.single i j 1) K := by
      have hh := congrArg (relocate (physicalSelectionChart S))
        (hM (complementFactors S i j) (by
          intro w hw; simp [complementFactors,hw])).eq
      rw [relocate_mul,relocate_mul,complementFactors_chart] at hh
      exact hh.symm
    have hb (a b : Basis (Selected S)) :
        ∃ z : ℂ, Matrix.scalar (Basis (Unselected S)) z=
          (fun c d => K (a,c) (b,d)) := by
      apply Matrix.mem_range_scalar_iff_commute_single'.mpr
      intro i j
      unfold Commute SemiconjBy
      ext c d
      have hh := congrArg (fun N => N (a,c) (b,d)) (hc i j).eq
      simpa only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
        Matrix.one_apply,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,
        Finset.sum_ite_irrel,Finset.sum_const_zero,
        Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hh
    choose B hB using hb
    refine ⟨B,?_⟩
    ext ⟨a,c⟩ ⟨b,d⟩
    have hh := congrArg (fun N : CMatrix (Basis (Unselected S)) _ => N c d) (hB a b)
    by_cases hcd : c=d <;>
      simpa [K,Matrix.scalar_apply,Matrix.kronecker_apply,Matrix.one_apply,hcd] using hh.symm
  · rintro ⟨B,hB⟩ A hA
    apply relocate_injective (physicalSelectionChart S)
    rw [relocate_mul,relocate_mul,hB,tensor_selection_chart]
    have hleft : (fun w : Selected S => A w.val)=fun _ => 1 :=
      funext (fun w => hA w.val w.property)
    rw [hleft,FiniteTensor.matrix_one,←Matrix.mul_kronecker_mul,
      ←Matrix.mul_kronecker_mul]
    simp

/-- Coordinate return of the earned split: only selected indices remain free. -/
theorem supported_iff_entries (S : Finset W) (M : CMatrix (Basis W) (Basis W)) :
    SupportedOn S M ↔ ∃ B : CMatrix (Basis (Selected S)) (Basis (Selected S)),
      ∀ a b, M a b=B (fun w => a w.val) (fun w => b w.val)*
        (if (fun w : Unselected S => a w.val)=(fun w => b w.val) then 1 else 0) := by
  rw [supported_iff_split]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    intro a b
    have hh := congrArg (fun N => N (physicalSelectionChart S a) (physicalSelectionChart S b)) hB
    simpa [relocate,Matrix.kronecker_apply,Matrix.one_apply,physicalSelectionChart] using hh
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    ext a b
    obtain ⟨a,rfl⟩ := (physicalSelectionChart S).surjective a
    obtain ⟨b,rfl⟩ := (physicalSelectionChart S).surjective b
    simpa [relocate,Matrix.kronecker_apply,Matrix.one_apply,physicalSelectionChart] using hB a b

private def controlProjector (q : Qubit) : CMatrix Qubit Qubit :=
  fun i j => if i=q ∧ j=q then 1 else 0

private def pairFactors (c t : W) (M N : CMatrix Qubit Qubit)
    (w : W) : CMatrix Qubit Qubit :=
  if w=c then M else if w=t then N else 1

private theorem pair_tensor_entry (c t : W) (hct : c≠t)
    (M N : CMatrix Qubit Qubit) (a b : Basis W) :
    FiniteTensor.matrix (pairFactors c t M N) a b=
      M (a c) (b c)*N (a t) (b t)*
        if (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=
          (fun w => b w.val) then 1 else 0 := by
  classical
  let f : W → ℂ := fun w => pairFactors c t M N w (a w) (b w)
  have hc : (∏ w, f w)=f c*∏ w∈Finset.univ.erase c, f w :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c)).symm
  have ht : (∏ w∈Finset.univ.erase c, f w)=
      f t*∏ w∈(Finset.univ.erase c).erase t, f w :=
    (Finset.mul_prod_erase (Finset.univ.erase c) f (by simp [hct.symm])).symm
  have hr : (∏ w∈(Finset.univ.erase c).erase t, f w)=
      if (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=(fun w => b w.val)
        then 1 else 0 := by
    by_cases hab : (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=(fun w => b w.val)
    · rw [if_pos hab]
      apply Finset.prod_eq_one
      intro w hw
      have hwt := (Finset.mem_erase.mp hw).1
      have hwc := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      have he : a w=b w := congrFun hab ⟨w,hwc,hwt⟩
      simp [f,pairFactors,hwc,hwt,Matrix.one_apply,he]
    · rw [if_neg hab]
      obtain ⟨w,hw⟩ : ∃ w : {w : W // w≠c ∧ w≠t}, a w.val≠b w.val := by
        by_contra! hn
        exact hab (funext hn)
      apply Finset.prod_eq_zero (show w.val∈(Finset.univ.erase c).erase t by
        simp [w.property.1,w.property.2])
      simp [f,pairFactors,w.property.1,w.property.2,Matrix.one_apply,hw]
  change (∏ w,f w)=_
  rw [hc,ht,hr]
  simp [f,pairFactors,hct,hct.symm,mul_assoc]

private theorem single_tensor_factor (g : OneGate) (q : W) :
    (PlacedGate.single g q).matrix=
      FiniteTensor.matrix (fun w => if w=q then g.matrix else 1) := by
  change (PlacedGate.single g q).matrix=tensorSingle q g.matrix
  ext a b
  rw [tensorSingle_apply]
  simp [PlacedGate.matrix,embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

private theorem cx_local_expansion (ac aTarget bc bt : Qubit) :
    cxMatrix (ac,aTarget) (bc,bt)=∑ q : Qubit,controlProjector q ac bc*
      (if q=0 then (1 : CMatrix Qubit Qubit) else xMatrix) aTarget bt := by
  fin_cases ac <;> fin_cases aTarget <;> fin_cases bc <;> fin_cases bt <;>
    norm_num [cxMatrix,controlProjector,xMatrix,Fin.sum_univ_succ,Matrix.one_apply]

private theorem cx_tensor_factor (p : {p : W×W // p.1≠p.2}) :
    (PlacedGate.cx p).matrix=∑ q : Qubit,FiniteTensor.matrix
      (pairFactors p.val.1 p.val.2 (controlProjector q) (if q=0 then 1 else xMatrix)) := by
  ext a b
  change (CliffordGate.cx p.val.1 p.val.2 p.property).matrix a b=_
  rw [cxGate_matrix_apply]
  have happ (A : Qubit → CMatrix (Basis W) (Basis W)) :
      (∑ q : Qubit,A q) a b=∑ q : Qubit,A q a b := by
    simp only [Fin.sum_univ_two]
    all_goals rfl
  rw [happ]
  simp_rw [pair_tensor_entry _ _ p.property]
  rw [←Finset.sum_mul,cx_local_expansion]

private def GatePart : PlacedGate W → Type
  | .single _ _ => Unit
  | .cx _ => Qubit

private instance gatePartFintype (g : PlacedGate W) : Fintype (GatePart g) := by
  cases g <;> dsimp only [GatePart] <;> infer_instance

private def gateFactors : (g : PlacedGate W) → GatePart g → W → CMatrix Qubit Qubit
  | .single op q,_ => fun w => if w=q then op.matrix else 1
  | .cx p,b => pairFactors p.val.1 p.val.2 (controlProjector (show Qubit from b))
      (if (show Qubit from b)=0 then 1 else xMatrix)

private theorem gate_tensor_sum (g : PlacedGate W) :
    g.matrix=∑ a : GatePart g,FiniteTensor.matrix (gateFactors g a) := by
  cases g with
  | single op q =>
      simpa only [GatePart,gateFactors,Fintype.sum_unique] using single_tensor_factor op q
  | cx p => simpa only [GatePart,gateFactors] using cx_tensor_factor p

private theorem factor_idle (g : PlacedGate W) (a : GatePart g) (w : W)
    (hw : w∉g.support) : gateFactors g a w=1 := by
  cases g with
  | single op q =>
      have hq : w≠q := by simpa [PlacedGate.support] using hw
      simp only [gateFactors,if_neg hq]
  | cx p =>
      have hc : w≠p.val.1 := fun h => hw (by simp [PlacedGate.support,h])
      have ht : w≠p.val.2 := fun h => hw (by simp [PlacedGate.support,h])
      simp only [gateFactors,pairFactors,if_neg hc,if_neg ht]

/-- Actual native gate support, obtained from its actual tensor expansion. -/
theorem placedGate_supported (g : PlacedGate W) : SupportedOn g.support g.matrix := by
  intro A hA
  change g.matrix*FiniteTensor.matrix A=FiniteTensor.matrix A*g.matrix
  rw [gate_tensor_sum,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact (tensor_supported g.support (gateFactors g a) (factor_idle g a) A hA).eq

/-- An arbitrary supported observable commutes with every disjoint native gate.
This uses the actual single/CX matrix decomposition, including T and Tdg. -/
theorem supported_commute_gate {S : Finset W} {M : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M) (g : PlacedGate W) (hd : Disjoint g.support S) :
    Commute M g.matrix := by
  rw [gate_tensor_sum]
  change M*(∑ a : GatePart g,_)= (∑ a : GatePart g,_)*M
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact (hM (gateFactors g a) (by
    intro w hw
    apply factor_idle
    intro hg
    exact Finset.disjoint_left.mp hd hg hw)).eq

/-- A gate disjoint from the observable cancels exactly in Heisenberg picture. -/
theorem gate_heisenberg_of_disjoint {S : Finset W} {M : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M) (g : PlacedGate W) (hd : Disjoint g.support S) :
    g.matrixᴴ*M*g.matrix=M := by
  rw [Matrix.mul_assoc,(supported_commute_gate hM g hd).eq,
    ←Matrix.mul_assoc,g.isometry,Matrix.one_mul]

theorem gate_heisenberg_union {S : Finset W} {M : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M) (g : PlacedGate W) :
    SupportedOn (g.support∪S) (g.matrixᴴ*M*g.matrix) := by
  have hg : SupportedOn (g.support∪S) g.matrix :=
    supported_mono Finset.subset_union_left (placedGate_supported g)
  exact supported_mul (supported_mul (supported_adjoint hg)
    (supported_mono Finset.subset_union_right hM)) hg

/-- Closed support sets propagate through an actual chronological native word.
The closure premise is a finite support condition, not channel factorization. -/
theorem word_heisenberg_closed (w : List (PlacedGate W)) (T : Finset W)
    (hc : ∀ g∈w,g.support⊆T ∨ Disjoint g.support T)
    {M : CMatrix (Basis W) (Basis W)} (hM : SupportedOn T M) :
    SupportedOn T ((placedWordMatrix w)ᴴ*M*placedWordMatrix w) := by
  induction w generalizing M with
  | nil => simpa [placedWordMatrix] using hM
  | cons g w ih =>
      have ht := ih (fun k hk => hc k (by simp [hk])) hM
      have he : (placedWordMatrix (g::w))ᴴ*M*placedWordMatrix (g::w)=
          g.matrixᴴ*((placedWordMatrix w)ᴴ*M*placedWordMatrix w)*g.matrix := by
        simp only [placedWordMatrix,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [he]
      rcases hc g (by simp) with hg | hg
      · have hgate := supported_mono hg (placedGate_supported g)
        exact supported_mul (supported_mul (supported_adjoint hgate) ht) hgate
      · rw [gate_heisenberg_of_disjoint ht g hg]
        exact ht

/-- The syntax cone is closed under each gate of the actual parallel layer. -/
theorem layerCone_gate_closed (L : GateLayer W) (S : Finset W)
    (g : PlacedGate W) (hg : g∈L.val) :
    g.support⊆layerCone L S ∨ Disjoint g.support (layerCone L S) := by
  by_cases hi : ∃ q∈S,q∈g.support
  · obtain ⟨q,hq,hqg⟩ := hi
    exact Or.inl (support_subset_layerCone L S g hg q hq hqg)
  · right
    apply Finset.disjoint_left.mpr
    intro p hpg hpc
    rcases (mem_layerCone L S p).mp hpc with hp | ⟨k,hk,hpk,q,hq,hqk⟩
    · exact hi ⟨p,hp,hpg⟩
    · have he := unique_gate_at_wire L k g hk hg p hpk hpg
      subst k
      exact hi ⟨q,hq,hqk⟩

/-- One literal native layer expands observable support by its syntax cone. -/
theorem layer_heisenberg (L : GateLayer W) (S : Finset W)
    {M : CMatrix (Basis W) (Basis W)} (hM : SupportedOn S M) :
    SupportedOn (layerCone L S) ((gateLayerMatrix L)ᴴ*M*gateLayerMatrix L) := by
  apply word_heisenberg_closed (gateLayerWord L) (layerCone L S)
  · intro g hg
    exact layerCone_gate_closed L S g ((Finset.mem_sort gateLE).mp hg)
  · exact supported_mono (subset_layerCone L S) hM

/-- Actual gate matrices, actual layer chronology, and the exact syntax cone. -/
theorem circuit_heisenberg (w : List (GateLayer W)) (S : Finset W)
    {M : CMatrix (Basis W) (Basis W)} (hM : SupportedOn S M) :
    SupportedOn (backwardCone w S) ((layerWordMatrix w)ᴴ*M*layerWordMatrix w) := by
  induction w with
  | nil => simpa [layerWordMatrix,backwardCone] using hM
  | cons L w ih =>
      have he : (layerWordMatrix (L::w))ᴴ*M*layerWordMatrix (L::w)=
          (gateLayerMatrix L)ᴴ*((layerWordMatrix w)ᴴ*M*layerWordMatrix w)*gateLayerMatrix L := by
        simp only [layerWordMatrix,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [he]
      exact layer_heisenberg L (backwardCone w S) ih

/-- Selected-cone reduction on actual product-basis matrix entries. -/
def coneMarginal (S : Finset W) (P : CMatrix (Basis W) (Basis W)) :
    CMatrix (Basis (Selected S)) (Basis (Selected S)) :=
  partialTraceRight (relocate (physicalSelectionChart S) P)

private theorem left_trace_contract {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : CMatrix I I) (P : CMatrix (I×J) (I×J)) :
    Matrix.trace ((B ⊗ₖ (1 : CMatrix J J))*P)=
      Matrix.trace (B*partialTraceRight P) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,partialTraceRight]
  simp only [mul_ite,ite_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_comm

/-- The earned local matrix gives exactly the actual marginal expectation.
This is complex-linear and applies to arbitrary matrices, hence to density
matrices and all effects without a positivity side condition. -/
theorem supported_expectation (S : Finset W)
    {M : CMatrix (Basis W) (Basis W)} (hM : SupportedOn S M) :
    ∃ B : CMatrix (Basis (Selected S)) (Basis (Selected S)),
      ∀ P : CMatrix (Basis W) (Basis W),
        Matrix.trace (M*P)=Matrix.trace (B*coneMarginal S P) := by
  obtain ⟨B,hB⟩ := (supported_iff_split S M).mp hM
  refine ⟨B,?_⟩
  intro P
  calc
    _=Matrix.trace (relocate (physicalSelectionChart S) (M*P)) :=
      (relocate_trace _ _).symm
    _=Matrix.trace ((B ⊗ₖ (1 : CMatrix (Basis (Unselected S)) _))*
        relocate (physicalSelectionChart S) P) := by rw [relocate_mul,hB]
    _=_ := left_trace_contract B _

/-- No full-input information beyond the actual cone marginal is observable. -/
theorem expectation_eq_of_marginal_eq (S : Finset W)
    {M P Q : CMatrix (Basis W) (Basis W)} (hM : SupportedOn S M)
    (hPQ : coneMarginal S P=coneMarginal S Q) :
    Matrix.trace (M*P)=Matrix.trace (M*Q) := by
  obtain ⟨B,hB⟩ := supported_expectation S hM
  rw [hB P,hB Q,hPQ]

private theorem trace_heisenberg (U M P : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (M*(U*P*Uᴴ))=Matrix.trace ((Uᴴ*M*U)*P) := by
  calc
    _=Matrix.trace ((M*U*P)*Uᴴ) := by simp only [Matrix.mul_assoc]
    _=Matrix.trace (Uᴴ*(M*U*P)) := Matrix.trace_mul_comm _ _
    _=_ := by simp only [Matrix.mul_assoc]

/-- Actual native circuit output expectations factor through the actual input
cone marginal.  This is a denotational theorem, not a syntax-only promise. -/
theorem circuit_expectation_eq_of_cone_marginal_eq (w : List (GateLayer W))
    (S : Finset W) {M P Q : CMatrix (Basis W) (Basis W)}
    (hM : SupportedOn S M)
    (hPQ : coneMarginal (backwardCone w S) P=coneMarginal (backwardCone w S) Q) :
    Matrix.trace (M*(layerWordMatrix w*P*(layerWordMatrix w)ᴴ))=
      Matrix.trace (M*(layerWordMatrix w*Q*(layerWordMatrix w)ᴴ)) := by
  rw [trace_heisenberg,trace_heisenberg]
  exact expectation_eq_of_marginal_eq (backwardCone w S) (circuit_heisenberg w S hM) hPQ

end SixBirdsBH.Limits.Depth.NativeObservableSupport

#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.supported_mono
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.tensor_selection_chart
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.supported_iff_split
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.supported_iff_entries
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.placedGate_supported
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.supported_commute_gate
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.gate_heisenberg_of_disjoint
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.gate_heisenberg_union
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.word_heisenberg_closed
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.layer_heisenberg
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.circuit_heisenberg
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.coneMarginal
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.supported_expectation
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.expectation_eq_of_marginal_eq
#print axioms SixBirdsBH.Limits.Depth.NativeObservableSupport.circuit_expectation_eq_of_cone_marginal_eq
