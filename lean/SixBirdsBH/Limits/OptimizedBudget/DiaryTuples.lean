import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion
import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import SixBirdsBH.Limits.RecoveryFailure.Prefix
import SixBirdsBH.Recovery.InputKernel.CosetOptimization

/-! Actual corrected diary tuples on the original source. Reading the diary
coordinates earns independence; the actual blank-Z constructor earns the
unchanged Gram matrix. All rows share ONE interior support union. Exact
budget events return through the original attained support minima, not through
an assumed tuple, orbit, concentration, successful decoder or probability law. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.DiaryTuples
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.CosetOptimization SixBirdsBH.Recovery.InputKernel.Witnesses
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.RecoveryFailure SixBirdsBH.Limits.EarlyClassical
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Actual physical diary coordinate; formation and blanks are not read. -/
def diaryReadout (a : Bool × D) : BinaryLabel (ClassicalWires D F Z) →ₗ[ZMod 2] ZMod 2 where
  toFun v := if a.1 then v.2 (.inl a.2) else v.1 (.inl a.2)
  map_add' v w := by rcases a with ⟨axis,d⟩; cases axis <;> rfl
  map_smul' c v := by rcases a with ⟨axis,d⟩; cases axis <;> rfl

private theorem diaryReadout_corrected (axis : Bool) (d : D) (eta : Z → ZMod 2) (j : Bool × D) :
    diaryReadout (F:=F) (Z:=Z) j (diaryAxis axis d+blankCorrection eta) =
      if j=(axis,d) then 1 else 0 := by
  rcases j with ⟨b,e⟩
  cases axis <;> cases b <;>
    simp [diaryReadout,diaryAxis,blankCorrection,xLabel,zLabel,Pi.single_apply,Prod.mk.injEq,eq_comm]

private theorem corrected_rows_independent {A : Type*} [Fintype A] [DecidableEq A]
    (index : A ↪ Bool × D) (eta : A → Z → ZMod 2) :
    LinearIndependent (ZMod 2) (fun i =>
      diaryAxis (F:=F) (Z:=Z) (index i).1 (index i).2+blankCorrection (eta i)) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hc i
  have hd (j : A) : diaryReadout (F:=F) (Z:=Z) (index i)
      (diaryAxis (index j).1 (index j).2+blankCorrection (eta j)) =
        if i=j then (1 : ZMod 2) else 0 := by
    rw [diaryReadout_corrected]
    simp only [Prod.eta,index.injective.eq_iff]
  have he := congrArg (fun v : BinaryLabel (ClassicalWires D F Z) =>
    diaryReadout (index i) v) hc
  have he' : (∑ j,coeff j*(if i=j then (1 : ZMod 2) else 0))=0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,RingHom.id_apply,hd,map_zero] using he
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] using he'

private def classicalIndex {m : ℕ} (e : D ≃ Fin m) : Fin m ↪ Bool × D where
  toFun i := (true,e.symm i)
  inj' i j h := e.symm.injective (congrArg Prod.snd h)

private def coherentIndex {m : ℕ} (e : D ≃ Fin m) : Fin (2*m) ↪ Bool × D where
  toFun i := ((hyperbolicIndex m i).1,e.symm (hyperbolicIndex m i).2)
  inj' i j h := by
    apply (hyperbolicIndex m).injective
    exact Prod.ext (congrArg (fun p : Bool×D=>p.1) h)
      (e.symm.injective (congrArg (fun p : Bool×D=>p.2) h))

/-- ALL classical diary Z axes, with only actual blank-Z corrections. -/
def classicalTuple {m : ℕ} (e : D ≃ Fin m) (eta : Fin m → Z → ZMod 2) :
    GramTuple (ClassicalWires D F Z) m (isotropicGram m) :=
  ⟨fun i => diaryAxis true (e.symm i)+blankCorrection (eta i),by
    constructor
    · exact corrected_rows_independent (classicalIndex e) eta
    · intro i j
      rw [corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal true (e.symm i))
        (diaryAxis_blank_orthogonal true (e.symm j)) (blankCorrection_mem _) (blankCorrection_mem _)]
      simp [isotropicGram,diaryAxis,zLabel,labelPairing_apply,dotProduct]⟩

/-- ALL X/Z diary axes in the actual hyperbolicIndex order, sharing one tuple. -/
def coherentTuple {m : ℕ} (e : D ≃ Fin m) (eta : Fin (2*m) → Z → ZMod 2) :
    GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m) :=
  ⟨fun i => diaryAxis (hyperbolicIndex m i).1 (e.symm (hyperbolicIndex m i).2)+blankCorrection (eta i),by
    constructor
    · exact corrected_rows_independent (coherentIndex e) eta
    · intro i j
      rw [corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal _ _)
        (diaryAxis_blank_orthogonal _ _) (blankCorrection_mem _) (blankCorrection_mem _)]
      change labelPairing
        (axisLabel ((hyperbolicIndex m i).1,Sum.inl (e.symm (hyperbolicIndex m i).2)))
        (axisLabel ((hyperbolicIndex m j).1,Sum.inl (e.symm (hyperbolicIndex m j).2))) =
          axisGram (hyperbolicIndex m i) (hyperbolicIndex m j)
      rw [inputAxis_pairing]
      simp only [axisGram,Sum.inl.injEq,e.symm.injective.eq_iff]⟩

def classicalCorrections {m : ℕ} (e : D ≃ Fin m) (eta : Fin m → Z → ZMod 2) :
    D → Z → ZMod 2 := fun d => eta (e d)

def coherentCorrections {m : ℕ} (e : D ≃ Fin m) (eta : Fin (2*m) → Z → ZMod 2) :
    Bool → D → Z → ZMod 2 := fun axis d => eta ((hyperbolicIndex m).symm (axis,e d))

variable {n m : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Literal compiled-prefix support equals the original ONE optimized union. -/
theorem classical_word_union (S : LegalSchedule order) (c : EvaporationClock n)
    (e : D ≃ Fin m) (eta : Fin m → Z → ZMod 2) :
    TupleSupport.unionSupport m (interiorSet (order:=order) c)
      (fun i => wordBinary (S.compiled c.val) ((classicalTuple (F:=F) e eta).val i)) =
        classicalUnion S c (classicalCorrections e eta) := by
  ext w
  rw [TupleSupport.mem_unionSupport]
  simp only [classicalUnion,Finset.mem_biUnion,Finset.mem_univ,true_and,
    axisInteriorSupport,Finset.mem_filter]
  constructor
  · rintro ⟨hw,i,hn⟩
    refine ⟨e.symm i,hw,?_⟩
    simpa only [classicalTuple,classicalCorrections,e.apply_symm_apply] using hn
  · rintro ⟨d,hw,hn⟩
    refine ⟨hw,e d,?_⟩
    simpa only [classicalTuple,classicalCorrections,e.symm_apply_apply] using hn

theorem coherent_word_union (S : LegalSchedule order) (c : EvaporationClock n)
    (e : D ≃ Fin m) (eta : Fin (2*m) → Z → ZMod 2) :
    TupleSupport.unionSupport (2*m) (interiorSet (order:=order) c)
      (fun i => wordBinary (S.compiled c.val) ((coherentTuple (F:=F) e eta).val i)) =
        coherentUnion S c (coherentCorrections e eta) := by
  ext w
  rw [TupleSupport.mem_unionSupport]
  simp only [coherentUnion,Finset.mem_biUnion,Finset.mem_univ,true_and,
    axisInteriorSupport,Finset.mem_filter]
  constructor
  · rintro ⟨hw,i,hn⟩
    refine ⟨((hyperbolicIndex m i).1,e.symm (hyperbolicIndex m i).2),hw,?_⟩
    simpa only [coherentTuple,coherentCorrections,e.apply_symm_apply,Prod.eta,
      Equiv.symm_apply_apply] using hn
  · rintro ⟨⟨axis,d⟩,hw,hn⟩
    refine ⟨hw,(hyperbolicIndex m).symm (axis,e d),?_⟩
    simpa only [coherentTuple,coherentCorrections,Equiv.apply_symm_apply,e.symm_apply_apply] using hn

/-- Exact original classical budget event, optimizing all diary rows jointly. -/
theorem classical_budget_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (e : D ≃ Fin m) (b : ℕ) :
    descriptiveBudget S c≤b ↔ ∃ eta : Fin m → Z → ZMod 2,
      (TupleSupport.unionSupport m (interiorSet (order:=order) c)
        (fun i => wordBinary (S.compiled c.val) ((classicalTuple (F:=F) e eta).val i))).card≤b := by
  rw [(original_classical_budgets S c).1]
  constructor
  · intro hb
    obtain ⟨eta,hmin⟩ := classical_minimum_attained S c
    let etaFin : Fin m → Z → ZMod 2 := fun i => eta (e.symm i)
    have he : classicalCorrections e etaFin=eta := by
      funext d
      simp only [classicalCorrections,etaFin,e.symm_apply_apply]
    refine ⟨etaFin,?_⟩
    rw [classical_word_union,he,hmin]
    exact hb
  · rintro ⟨eta,he⟩
    rw [classical_word_union] at he
    exact (classical_minimum_le S c (classicalCorrections e eta)).trans he

theorem operational_budget_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (e : D ≃ Fin m) (b : ℕ) :
    operationalBudget S c≤b ↔ ∃ eta : Fin m → Z → ZMod 2,
      (TupleSupport.unionSupport m (interiorSet (order:=order) c)
        (fun i => wordBinary (S.compiled c.val) ((classicalTuple (F:=F) e eta).val i))).card≤b := by
  rw [←classical_budgets_equal S c]
  exact classical_budget_iff S c e b

/-- Exact original coherent event: every X/Z logical shares ONE support union. -/
theorem coherent_budget_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (e : D ≃ Fin m) (b : ℕ) :
    coherentBudget S c≤b ↔ ∃ eta : Fin (2*m) → Z → ZMod 2,
      (TupleSupport.unionSupport (2*m) (interiorSet (order:=order) c)
        (fun i => wordBinary (S.compiled c.val) ((coherentTuple (F:=F) e eta).val i))).card≤b := by
  rw [original_coherent_budget S c]
  constructor
  · intro hb
    obtain ⟨eta,hmin⟩ := coherent_minimum_attained S c
    let etaFin : Fin (2*m) → Z → ZMod 2 := fun i =>
      eta (hyperbolicIndex m i).1 (e.symm (hyperbolicIndex m i).2)
    have he : coherentCorrections e etaFin=eta := by
      funext axis d
      simp only [coherentCorrections,etaFin,Equiv.apply_symm_apply,e.symm_apply_apply]
    refine ⟨etaFin,?_⟩
    rw [coherent_word_union,he,hmin]
    exact hb
  · rintro ⟨eta,he⟩
    rw [coherent_word_union] at he
    exact (coherent_minimum_le S c (coherentCorrections e eta)).trans he

/-- Empty diary: all three actual optimized acquisition budgets vanish. -/
theorem empty_diary_budgets [IsEmpty D] (S : LegalSchedule order) (c : EvaporationClock n) :
    descriptiveBudget S c=0 ∧ operationalBudget S c=0 ∧ coherentBudget S c=0 := by
  have hc : classicalMinimum S c=0 := by
    apply Nat.eq_zero_of_le_zero
    simpa [classicalUnion] using classical_minimum_le S c (fun _ _ => 0)
  have hq : coherentMinimum S c=0 := by
    apply Nat.eq_zero_of_le_zero
    simpa [coherentUnion] using coherent_minimum_le S c (fun _ _ _ => 0)
  exact ⟨((original_classical_budgets S c).1).trans hc,
    ((original_classical_budgets S c).2).trans hc,(original_coherent_budget S c).trans hq⟩

section ActualPrefix
variable {q : ℕ} {physicalOrder : ClassicalWires D F Z ≃ Fin (q+1)}

theorem classical_prefix_union (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels physicalOrder) (c : EvaporationClock (q+1))
    (e : D ≃ Fin m) (eta : Fin m → Z → ZMod 2) :
    TupleSupport.unionSupport m (interiorSet (order:=physicalOrder) c)
      (gramTupleAction (prefixChannel C tail c) (classicalTuple (F:=F) e eta)).val =
        classicalUnion (sampledSchedule C tail) c (classicalCorrections e eta) := by
  change TupleSupport.unionSupport m (interiorSet (order:=physicalOrder) c)
    (fun i => labelImage (prefixChannel C tail c) ((classicalTuple (F:=F) e eta).val i)) = _
  simp_rw [prefix_label_image]
  exact classical_word_union _ c e eta

theorem coherent_prefix_union (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels physicalOrder) (c : EvaporationClock (q+1))
    (e : D ≃ Fin m) (eta : Fin (2*m) → Z → ZMod 2) :
    TupleSupport.unionSupport (2*m) (interiorSet (order:=physicalOrder) c)
      (gramTupleAction (prefixChannel C tail c) (coherentTuple (F:=F) e eta)).val =
        coherentUnion (sampledSchedule C tail) c (coherentCorrections e eta) := by
  change TupleSupport.unionSupport (2*m) (interiorSet (order:=physicalOrder) c)
    (fun i => labelImage (prefixChannel C tail c) ((coherentTuple (F:=F) e eta).val i)) = _
  simp_rw [prefix_label_image]
  exact coherent_word_union _ c e eta

end ActualPrefix

end SixBirdsBH.Limits.OptimizedBudget.DiaryTuples
