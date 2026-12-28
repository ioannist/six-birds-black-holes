import SixBirdsBH.Replica.QuantumAmbiguity.Density

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace SixBirdsBH.Replica.QuantumAmbiguity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Prediction.EntropyAmbiguity.Source

/-- These forecasts are proved from the actual radiation matrices below. -/
def entropyBit : Variant → ℕ → Bool
  | .A,t => decide (3≤t)
  | .B,t => decide (1≤t)
  | .C,t => decide (2≤t)
  | .D,t => decide (t=1 ∨ 3≤t)

def radSingle (t : ℕ) (i : Fin 4) (d : Qubit) :=
  (numericOriginalCut4 t (singlePoint i d)).1

def radBell (t : ℕ) (d b : Qubit) :=
  (numericOriginalCut4 t (bellPoint d b)).1

def holeBell (t : ℕ) (d b : Qubit) :=
  (numericOriginalCut4 t (bellPoint d b)).2

private theorem holeBell_projection (t : ℕ) (d b : Qubit) :
    (numericOriginalCut4 t (bellPoint d b)).2 = holeBell t d b := rfl

theorem rad_single_eq (t : ℕ) (i : Fin 4) (a b : Qubit) :
    radSingle t i a=radSingle t i b ↔ (a=b) ∨ (t ≤ i.val) := by
  constructor
  · intro h
    by_cases he : a=b
    · exact Or.inl he
    · right
      by_contra hn
      have hi : i.val<t := by omega
      let r : Radiation originalOrder4 t := ⟨originalOrder4.symm i,by simpa using hi⟩
      have hh:=congrFun h r
      change singlePoint i a (originalOrder4 (originalOrder4.symm i))=
        singlePoint i b (originalOrder4 (originalOrder4.symm i)) at hh
      simp [singlePoint] at hh
      exact he hh
  · rintro (rfl|hi)
    · rfl
    · funext r
      have hq:=r.property
      have hn : originalOrder4 r.val≠i := by
        intro he;have hh:=congrArg Fin.val he;omega
      simp [radSingle,numeric_original_cut4_apply,singlePoint,hn]

theorem rad_bell_eq (t : ℕ) (d b e c : Qubit) :
    radBell t d b=radBell t e c ↔ (t=0 ∨ b=c) ∧ (t≤2 ∨ d=e) := by
  constructor
  · intro h
    constructor
    · by_cases ht : t=0
      · exact Or.inl ht
      · right
        let r : Radiation originalOrder4 t := ⟨originalOrder4.symm 0,by change (0 : Fin 4).val<t;omega⟩
        exact congrFun h r
    · by_cases ht : t≤2
      · exact Or.inl ht
      · right
        let r : Radiation originalOrder4 t := ⟨originalOrder4.symm 2,by change (2 : Fin 4).val<t;omega⟩
        exact congrFun h r
  · intro h
    funext r
    change bellPoint d b (originalOrder4 r.val)=bellPoint e c (originalOrder4 r.val)
    have hr:=r.property
    generalize he : originalOrder4 r.val=q at *
    fin_cases q
    · change (0 : ℕ)<t at hr
      rcases h.1 with hz|hb
      · omega
      · exact hb
    · change (1 : ℕ)<t at hr
      rcases h.1 with hz|hb
      · omega
      · exact hb
    · change (2 : ℕ)<t at hr
      rcases h.2 with hz|hd
      · omega
      · exact hd
    · rfl

theorem hole_bell_eq (t : ℕ) (d b e c : Qubit) :
    holeBell t d b=holeBell t e c ↔ (2≤t ∨ b=c) ∧ (3≤t ∨ d=e) := by
  constructor
  · intro h
    constructor
    · by_cases ht : 2≤t
      · exact Or.inl ht
      · right
        let r : Hole originalOrder4 t := ⟨originalOrder4.symm 1,by change t≤(1 : Fin 4).val;omega⟩
        exact congrFun h r
    · by_cases ht : 3≤t
      · exact Or.inl ht
      · right
        let r : Hole originalOrder4 t := ⟨originalOrder4.symm 2,by change t≤(2 : Fin 4).val;omega⟩
        exact congrFun h r
  · intro h
    funext r
    change bellPoint d b (originalOrder4 r.val)=bellPoint e c (originalOrder4 r.val)
    have hr:=r.property
    generalize he : originalOrder4 r.val=q at *
    fin_cases q
    · change t≤(0 : ℕ) at hr
      rcases h.1 with hz|hb
      · omega
      · exact hb
    · change t≤(1 : ℕ) at hr
      rcases h.1 with hz|hb
      · omega
      · exact hb
    · change t≤(2 : ℕ) at hr
      rcases h.2 with hz|hd
      · omega
      · exact hd
    · rfl

private theorem relocate_add {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A B : CMatrix I I) :
    relocate e (A+B) = relocate e A + relocate e B := rfl

private theorem relocate_cross {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I≃J) (a b : I) :
    relocate e (cross a b)=cross (e a) (e b) := by
  ext i j
  simp [relocate,cross,Equiv.symm_apply_eq]

private theorem trace_cut_cross (t : ℕ) (a b : Basis (Fin 4)) :
    partialTraceRight (relocate (numericOriginalCut4 t) (cross a b)) =
      if (numericOriginalCut4 t a).2=(numericOriginalCut4 t b).2 then
        cross (numericOriginalCut4 t a).1 (numericOriginalCut4 t b).1 else 0 := by
  rw [relocate_cross]
  exact trace_cross_product _ _ _ _

/-- This explicit marginal contains every off-diagonal Bell term that survives
tracing the actual hole.  It is an evaluation of radiationMatrix, not its input. -/
theorem radiation_matrix_evaluation (v : Variant) (t : ℕ) :
    radiationMatrix v t = match v with
    | .D => (1/4 : ℂ) • ∑ d : Qubit,
        (cross (radBell t d 0) (radBell t d 0)+
         (if 2≤t then cross (radBell t d 0) (radBell t d 1) else 0)+
         (if 2≤t then cross (radBell t d 1) (radBell t d 0) else 0)+
         cross (radBell t d 1) (radBell t d 1))
    | _ => (1/2 : ℂ) • ∑ d : Qubit,
        cross (radSingle t (diaryWire v) d) (radSingle t (diaryWire v) d) := by
  cases v
  all_goals
    simp only [radiationMatrix,physicalMatrix,Fin.sum_univ_succ,Fin.sum_univ_zero,
      add_zero,relocate_smul,relocate_add,partial_trace_smul,partial_trace_add,
      trace_cut_cross,ite_true]
  case D =>
    simp only [holeBell_projection,hole_bell_eq]
    by_cases ht : 2≤t <;> simp [ht,radBell,smul_add,add_assoc]
  all_goals rfl

/-- Purity is evaluated algebraically from cross multiplication and trace.
Only a two-branch Ref mixture and a two-branch local Bell ket are expanded. -/
theorem radiation_trace_square (v : Variant) (t : ℕ) :
    Matrix.trace (radiationMatrix v t * radiationMatrix v t) =
      if entropyBit v t then (1/2 : ℂ) else 1 := by
  rw [radiation_matrix_evaluation]
  by_cases ht : 3≤t
  · have h1 : 1≤t := by omega
    have h2 : 2≤t := by omega
    have h0 : t≠0 := by omega
    have hn : ¬t≤2 := by omega
    have hn1 : ¬t≤1 := by omega
    cases v <;>
      norm_num [entropyBit,diaryWire,Fin.sum_univ_succ,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
        Matrix.trace_smul,Matrix.trace_add,apply_ite,cross_mul,trace_cross,
        rad_single_eq,rad_bell_eq,ht,h1,h2,h0,hn,hn1,smul_smul,smul_eq_mul]
  · have hbound : t≤2 := by omega
    interval_cases t <;> cases v <;>
      norm_num [entropyBit,diaryWire,Fin.sum_univ_succ,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
        Matrix.trace_smul,Matrix.trace_add,apply_ite,cross_mul,trace_cross,
        rad_single_eq,rad_bell_eq,smul_smul,smul_eq_mul]

theorem actual_radiation_purity (v : Variant) (t : ℕ) :
    purity (((schedule v).atCut source t).marginalRight) =
      if entropyBit v t then 1/2 else 1 := by
  unfold purity
  rw [actual_radiation_matrix,radiation_trace_square]
  by_cases ht : t=0
  · subst t; cases v <;> norm_num [entropyBit]
  · simp only [if_neg ht]
    split_ifs <;> norm_num

theorem actual_radiation_entropy (v : Variant) (t : ℕ) :
    renyiTwoBits (((schedule v).atCut source t).marginalRight) =
      if entropyBit v t then 1 else 0 := by
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity (((schedule v).atCut source t).marginalRight))/Real.log 2=_
  rw [actual_radiation_purity]
  split_ifs
  · rw [show (1/2 : ℝ)=(2 : ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg]
    exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  · simp

private theorem entropyBit_absorbing (v : Variant) (t : ℕ) :
    entropyBit v (min t 4)=entropyBit v t := by
  by_cases ht : t≤4
  · rw [Nat.min_eq_left ht]
  · have h4 : 4≤t := by omega
    have h3 : 3≤t := by omega
    have h2 : 2≤t := by omega
    have h1 : 1≤t := by omega
    rw [Nat.min_eq_right h4]
    cases v <;> simp [entropyBit,h1,h2,h3]

/-- Arbitrary-clock entropy of the actual original conditioned quantum source.
The full-emission value is one bit, as required by its mixed physical source. -/
theorem original_entropy (v : Variant) (t : ℕ) :
    (schedule v).entropy source t=if entropyBit v t then 1 else 0 := by
  unfold LegalSchedule.entropy
  rw [actual_radiation_entropy,entropyBit_absorbing]

theorem original_A_entropy (t : ℕ) : qA.entropy source t=if 3≤t then 1 else 0 := by
  simpa [schedule,rootWord,leftWord,qA,entropyBit] using original_entropy .A t

theorem original_B_entropy (t : ℕ) : qB.entropy source t=if 1≤t then 1 else 0 := by
  simpa [schedule,rootWord,leftWord,qB,entropyBit] using original_entropy .B t

theorem original_C_entropy (t : ℕ) : qC.entropy source t=if 2≤t then 1 else 0 := by
  simpa [schedule,rootWord,leftWord,qC,entropyBit] using original_entropy .C t

theorem original_D_entropy (t : ℕ) : qD.entropy source t=if t=1 ∨ 3≤t then 1 else 0 := by
  simpa [schedule,rootWord,leftWord,qD,entropyBit] using original_entropy .D t

def bitIndex (b : Bool) : EntropyGrid 4 := ⟨if b then 1 else 0,by cases b <;> decide⟩

def actualIndex (v : Variant) (t : EvaporationClock 4) : EntropyGrid 4 :=
  EntropyConditional.sourceIndex (schedule v) source t

/-- Exact original EntropyGrid readout return, with no rounded replacement. -/
theorem original_source_index (v : Variant) (t : EvaporationClock 4) :
    actualIndex v t=bitIndex (entropyBit v t.val) := by
  unfold actualIndex EntropyConditional.sourceIndex
  rw [original_entropy]
  cases h : entropyBit v t.val <;>
    apply Fin.ext <;> norm_num [entropyIndex,bitIndex]

theorem source_index_exact (v : Variant) (t : EvaporationClock 4) :
    ((actualIndex v t).val : ℝ)=(schedule v).entropy source t.val :=
  EntropyConditional.prepared_source_index_exact _ _ source_prepared t

#print axioms rad_single_eq
#print axioms rad_bell_eq
#print axioms hole_bell_eq
#print axioms radiation_matrix_evaluation
#print axioms radiation_trace_square
#print axioms actual_radiation_purity
#print axioms actual_radiation_entropy
#print axioms original_entropy
#print axioms original_A_entropy
#print axioms original_B_entropy
#print axioms original_C_entropy
#print axioms original_D_entropy
#print axioms original_source_index
#print axioms source_index_exact
end SixBirdsBH.Replica.QuantumAmbiguity
