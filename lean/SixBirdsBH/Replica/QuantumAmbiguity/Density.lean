import SixBirdsBH.Replica.QuantumAmbiguity.Preparation

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace SixBirdsBH.Replica.QuantumAmbiguity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier SixBirdsBH.Recovery
open SixBirdsBH.Prediction.EntropyAmbiguity.Source

/-- This chart only enumerates the original one-qubit Ref; it adds no wire. -/
def refBasis : Basis OriginalD ≃ Qubit where
  toFun r := r 0
  invFun := singleWord
  left_inv r := by funext q; fin_cases q; rfl
  right_inv _ := rfl

theorem singleWord_eq (d : Qubit) (r : Basis OriginalD) :
    singleWord d=r ↔ d=r 0 := by
  constructor
  · intro h; exact congrFun h 0
  · intro h; funext q; fin_cases q; exact h

theorem quantum_df_entry (d f e g : Qubit) (r s : Basis OriginalD) :
    (quantumDFInput4 f0).matrix ((d,f),r) ((e,g),s) =
      if d=r 0 ∧ e=s 0 ∧ f=0 ∧ g=0 then (1/2 : ℂ) else 0 := by
  change (bellDensity (Basis OriginalD)).matrix (singleWord d,r) (singleWord e,s) *
    (basisState (flagWord f0)).matrix (singleWord f) (singleWord g) = _
  rw [bell_density_entry]
  simp only [singleWord_eq]
  have hf : flagWord f0=singleWord 0 := rfl
  rw [hf]
  simp only [basisState,Density.pure,Matrix.vecMulVec_apply,Pi.star_apply]
  have heq (a b : Qubit) : singleWord a=singleWord b ↔ a=b := by
    rw [singleWord_eq];rfl
  simp only [heq]
  norm_num [Basis,Qubit]
  split_ifs <;> simp_all

private theorem local_pair_nil : localPairMatrix []=(1 : CMatrix PairSpace PairSpace) := by
  simp [localPairMatrix,cliffordCircuitMatrix,relocate_one]

private theorem local_pair_swap : localPairMatrix localSwap =
    fun a b => if a.1=b.2 ∧ a.2=b.1 then 1 else 0 := local_swap_matrix

private theorem local_pair_bell (a b : Qubit) :
    localPairMatrix bellWord (a,b) (0,0) =
      if a=b then hadamardCoefficient else 0 := by
  exact local_bell_column (twoBasisEquiv.symm (a,b))

private theorem boundary_empty (U L : CMatrix PairSpace PairSpace) :
    boundaryKernel4 U L 1=leftKernel4 U L := by
  ext p d
  rcases p with ⟨p0,p1,p2,p3⟩
  fin_cases p2 <;> fin_cases p3 <;>
    simp [boundaryKernel4,leftKernel4,Matrix.one_apply,Prod.mk.injEq,ite_and,
      mul_ite,ite_mul,Finset.sum_mul,Finset.mul_sum]

/-- Graph-column return from the actual root and left local matrices.  The
right vertex is empty, and the original zero-blank inclusion is retained. -/
theorem graph_branch_column (v : Variant) (t : ℕ) (ht : t≠0)
    (d : Qubit) (p : Basis (Fin 4)) :
    frontierKernel4 (rootWord v) (leftWord v) [] t p (d,0)=branchKet v d p := by
  have hp : p= ![p 0,p 1,p 2,p 3] := by funext q; fin_cases q <;> rfl
  conv_rhs => rw [hp]
  change frontierProduct4 (rootWord v) (leftWord v) [] t
    (p 0,p 1,p 2,p 3) (d,0)=_
  unfold frontierProduct4
  rw [if_neg ht]
  split_ifs
  all_goals try simp only [local_pair_nil,boundary_empty]
  all_goals cases v
  all_goals simp only [rootWord,leftWord,local_pair_nil,local_pair_swap]
  all_goals
    simp only [leftKernel4,Fin.sum_univ_succ,Fin.sum_univ_zero,
      local_pair_bell,Matrix.one_apply,Prod.mk.injEq]
  all_goals
    generalize h0 : p 0=a
    generalize h1 : p 1=b
    generalize h2 : p 2=c
    generalize h3 : p 3=e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> fin_cases d <;>
      norm_num [branchKet,diaryWire,catKet,bellPoint,singlePoint,
        funext_iff,Fin.forall_fin_succ,Fin.succ,local_pair_bell,zeroWord] <;>
      norm_num only [Fin.ext_iff] <;> decide

/-- An arbitrary graph isometry acts only on the original physical pair;
this identity retains the untouched original Ref in both matrix indices. -/
theorem frontier_joint_entry (v : Variant) (t : ℕ)
    (p q : Basis (Fin 4)) (r s : Basis OriginalD) :
    (frontierDensity4 (rootWord v) (leftWord v) [] t (quantumDFInput4 f0)).matrix
      (p,r) (q,s) =
      (1/2 : ℂ) * frontierKernel4 (rootWord v) (leftWord v) [] t p (r 0,0) *
        star (frontierKernel4 (rootWord v) (leftWord v) [] t q (s 0,0)) := by
  simp only [frontierDensity4,Density.encode,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,map_mul,apply_ite,map_one,map_zero]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [quantum_df_entry]
  simp [ite_and,ite_mul,mul_ite,Finset.mul_sum,Finset.sum_mul,
    mul_comm,mul_left_comm,mul_assoc]

/-- FULL actual joint state, including off-diagonal original Ref entries. -/
theorem actual_joint_entry (v : Variant) (t : ℕ) (ht : t≠0)
    (p q : Basis (Fin 4)) (r s : Basis OriginalD) :
    (((schedule v).state source t).reindex (originalNumericChart4 OriginalD)).matrix
      (p,r) (q,s) = (1/2 : ℂ)*branchKet v (r 0) p*star (branchKet v (s 0) q) := by
  rw [← actual_quantum_frontier,frontier_joint_entry,
    graph_branch_column v t ht,graph_branch_column v t ht]

/-- Explicit physical reduced matrix after tracing the actual original Ref. -/
def physicalMatrix (v : Variant) : CMatrix (Basis (Fin 4)) (Basis (Fin 4)) :=
  match v with
  | .D => (1/4 : ℂ) • ∑ d : Qubit,
      (cross (bellPoint d 0) (bellPoint d 0)+cross (bellPoint d 0) (bellPoint d 1)+
       cross (bellPoint d 1) (bellPoint d 0)+cross (bellPoint d 1) (bellPoint d 1))
  | _ => (1/2 : ℂ) • ∑ d : Qubit,
      cross (singlePoint (diaryWire v) d) (singlePoint (diaryWire v) d)

private theorem branch_outer (d : Qubit) :
    (fun p q => branchKet .D d p*star (branchKet .D d q)) =
      (1/2 : ℂ) •
        (cross (bellPoint d 0) (bellPoint d 0)+cross (bellPoint d 0) (bellPoint d 1)+
         cross (bellPoint d 1) (bellPoint d 0)+cross (bellPoint d 1) (bellPoint d 1)) := by
  have h : bellPoint d 0≠bellPoint d 1 := by
    intro he; have hh:=congrFun he 0; norm_num [bellPoint] at hh
  exact catDensity_matrix (bellPoint d 0) (bellPoint d 1) h

theorem actual_physical_matrix (v : Variant) (t : ℕ) (ht : t≠0) :
    ((((schedule v).state source t).reindex (originalNumericChart4 OriginalD)).marginalRight).matrix =
      physicalMatrix v := by
  ext p q
  change (∑ r : Basis OriginalD,
    (((schedule v).state source t).reindex (originalNumericChart4 OriginalD)).matrix (p,r) (q,r))=_
  simp_rw [actual_joint_entry v t ht]
  have hs := refBasis.sum_comp (fun d : Qubit =>
    (1/2 : ℂ)*branchKet v d p*star (branchKet v d q))
  change (∑ r : Basis OriginalD,
    (1/2 : ℂ)*branchKet v (refBasis r) p*star (branchKet v (refBasis r) q))=_
  rw [hs]
  cases v with
  | A => simp [physicalMatrix,branchKet,cross,← Finset.mul_sum,mul_assoc] <;> split_ifs <;> simp_all <;> norm_num
  | B => simp [physicalMatrix,branchKet,cross,← Finset.mul_sum,mul_assoc] <;> split_ifs <;> simp_all <;> norm_num
  | C => simp [physicalMatrix,branchKet,cross,← Finset.mul_sum,mul_assoc] <;> split_ifs <;> simp_all <;> norm_num
  | D =>
    simp only [physicalMatrix,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
    have ho (d : Qubit) := congrArg (fun M : CMatrix (Basis (Fin 4)) _ => M p q) (branch_outer d)
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply] at ho
    simp_rw [mul_assoc,ho]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Matrix.add_apply]
    ring

/-- At clock zero no local word has acted: this is proved from the same
source/graph kernel, rather than replacing the input by a classical source. -/
theorem initial_physical_matrix :
    ((((schedule .B).state source 0).reindex (originalNumericChart4 OriginalD)).marginalRight).matrix =
      physicalMatrix .B := by
  have h : frontierKernel4 [] [] [] 0 = frontierKernel4 [] [] [] 1 := by
    ext p d
    simp [frontierKernel4,frontierProduct4,local_pair_nil,leftKernel4,zeroBlank4,
      Matrix.one_apply,Prod.mk.injEq,ite_and,mul_ite,ite_mul]
    split_ifs <;> simp_all [Prod.ext_iff]
  have he : frontierDensity4 [] [] [] 0 (quantumDFInput4 f0)=
      frontierDensity4 [] [] [] 1 (quantumDFInput4 f0) := by
    apply density_ext
    simp only [frontierDensity4,Density.encode,h]
  rw [← actual_quantum_frontier,show rootWord .B=[] from rfl,show leftWord .B=[] from rfl,he]
  have hb := actual_physical_matrix .B 1 (by decide)
  rw [← actual_quantum_frontier] at hb
  simpa only [rootWord,leftWord] using hb

/-- The original physical chart followed by the actual radiation cut. -/
theorem actual_radiation_return (v : Variant) (t : ℕ) :
    ((schedule v).atCut source t).marginalRight =
      (((((schedule v).state source t).reindex
        (originalNumericChart4 OriginalD)).marginalRight).reindex
          (numericOriginalCut4 t)).marginalRight := by
  unfold originalNumericChart4
  rw [density_marginal_reindex_prod]
  rw [density_reindex_trans]
  have hc : (wireBasisEquiv originalOrder4).trans (numericOriginalCut4 t)=
      cutBasisEquiv (physicalCut originalOrder4 t) := by
    apply Equiv.ext
    intro x
    simp [numericOriginalCut4]
  rw [hc]
  exact (SixBirdsBH.Architecture.radiation_of_joint originalOrder4 t
    ((schedule v).state source t)).symm

def radiationMatrix (v : Variant) (t : ℕ) :
    CMatrix (Basis (Radiation originalOrder4 t)) (Basis (Radiation originalOrder4 t)) :=
  partialTraceRight (relocate (numericOriginalCut4 t) (physicalMatrix v))

/-- Actual radiation density at every clock.  Zero is the untouched source;
later clocks use precisely the frozen graph columns. -/
theorem actual_radiation_matrix (v : Variant) (t : ℕ) :
    (((schedule v).atCut source t).marginalRight).matrix =
      radiationMatrix (if t=0 then .B else v) t := by
  rw [actual_radiation_return]
  by_cases ht : t=0
  · subst t
    have hstate : (schedule v).state source 0=(schedule .B).state source 0 := rfl
    rw [hstate]
    change partialTraceRight (relocate (numericOriginalCut4 0)
      ((((schedule .B).state source 0).reindex (originalNumericChart4 OriginalD)).marginalRight).matrix)=_
    rw [initial_physical_matrix]
    rfl
  · change partialTraceRight (relocate (numericOriginalCut4 t)
      ((((schedule v).state source t).reindex (originalNumericChart4 OriginalD)).marginalRight).matrix)=_
    rw [actual_physical_matrix v t ht]
    simp only [radiationMatrix,if_neg ht]

#print axioms singleWord_eq
#print axioms quantum_df_entry
#print axioms graph_branch_column
#print axioms frontier_joint_entry
#print axioms actual_joint_entry
#print axioms actual_physical_matrix
#print axioms initial_physical_matrix
#print axioms actual_radiation_return
#print axioms actual_radiation_matrix
end SixBirdsBH.Replica.QuantumAmbiguity
