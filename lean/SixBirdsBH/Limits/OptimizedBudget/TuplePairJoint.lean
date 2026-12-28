import SixBirdsBH.Limits.OptimizedBudget.TupleCorrectionKernels
import SixBirdsBH.Limits.OptimizedBudget.MixedGramTuple
import SixBirdsBH.Limits.OptimizedBudget.DiaryTuples
import SixBirdsBH.Limits.OptimizedBudget.TupleWalsh

/-! SAME-channel joint events for two actual blank-corrected diary tuples.
The coefficient kernel fixes both the projection and the reconstruction
matrix. Quotient-basis sections recover every radical from the two tuples;
therefore the finite orbit event injects into actual target pairs. No
independent-image law, orbit, energy or probability bound is an input. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.TuplePairJoint
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.InputKernel.Witnesses
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Limits.EarlyClassical
open TupleCorrectionKernels TupleSupport TupleWalsh
universe u
variable {W : Type u} [Fintype W] [DecidableEq W] {ell : ℕ}

private theorem label_add_self (v : BinaryLabel W) : v+v=0 := by
  apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _

private theorem sum_blocks {M : Type*} [AddCommMonoid M] {a b : ℕ}
    (f : Fin (a+b)→M) : (∑i,f i)=(∑i : Fin a,f (i.castAdd b))+
      ∑j : Fin b,f (Fin.natAdd a j) := by
  simpa only [Fintype.sum_sum_type,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
    using ((finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).sum_comp f).symm

/-- Coordinates of the quotient map, proved for every coefficient vector. -/
private theorem coefficient_sum (K : Submodule (ZMod 2) (Coeff ell))
    (c : Coeff ell) (a : Fin (quotientRank K)) :
    (∑i,c i * coefficients K a i)=(quotientBasis K).repr (K.mkQ c) a := by
  have h := congrArg (fun x : Coeff ell => (quotientBasis K).repr (K.mkQ x) a)
    (pi_eq_sum_univ' c)
  simpa only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,
    RingHom.id_apply,coefficients] using h.symm

private theorem coefficient_section (K : Submodule (ZMod 2) (Coeff ell))
    (a b : Fin (quotientRank K)) :
    (∑i,basisLift K a i * coefficients K b i)=if a=b then 1 else 0 := by
  rw [coefficient_sum,basisLift_spec]
  by_cases h : a=b
  · subst b; simp
  · simp [h,Ne.symm h,Finsupp.single_apply]

private theorem coefficient_kernel (K : Submodule (ZMod 2) (Coeff ell))
    (c : K) (a : Fin (quotientRank K)) : ∑i,c.val i * coefficients K a i=0 := by
  rw [coefficient_sum]
  have hz : K.mkQ c.val=0 := (Submodule.Quotient.mk_eq_zero K).mpr c.property
  rw [hz,map_zero,Finsupp.zero_apply]

def kernelProjection (K : Submodule (ZMod 2) (Coeff ell)) :
    Matrix (Fin (Module.finrank (ZMod 2) K)) (Fin ell) (ZMod 2) :=
  fun a i => (Module.finBasis (ZMod 2) K a).val i

theorem kernelProjection_full_rank (K : Submodule (ZMod 2) (Coeff ell)) :
    (kernelProjection K).rank=Module.finrank (ZMod 2) K := by
  have h : LinearIndependent (ZMod 2) (kernelProjection K).row := by
    exact (Module.finBasis (ZMod 2) K).linearIndependent.map' K.subtype K.ker_subtype
  simpa only [Fintype.card_fin] using h.rank_matrix

def candidatePair (K : Submodule (ZMod 2) (Coeff ell))
    (v : RowTuple W (ell+quotientRank K)) : RowTuple W ell × RowTuple W ell :=
  (fun i=>v (i.castAdd (quotientRank K)),
   fun i=>v (i.castAdd (quotientRank K))+
     ∑a,coefficients K a i • v (Fin.natAdd ell a))

private theorem candidate_difference (K : Submodule (ZMod 2) (Coeff ell))
    (v : RowTuple W (ell+quotientRank K)) (i : Fin ell) :
    (candidatePair K v).1 i+(candidatePair K v).2 i=
      ∑a,coefficients K a i • v (Fin.natAdd ell a) := by
  simp only [candidatePair,←add_assoc,label_add_self,zero_add]

/-- Actual quotient-basis lifts give a left inverse for every radical row. -/
theorem candidate_radical_section (K : Submodule (ZMod 2) (Coeff ell))
    (v : RowTuple W (ell+quotientRank K)) (a : Fin (quotientRank K)) :
    (∑i,basisLift K a i • ((candidatePair K v).1 i+(candidatePair K v).2 i))=
      v (Fin.natAdd ell a) := by
  simp_rw [candidate_difference,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,coefficient_section]
  simp

theorem candidatePair_injective (K : Submodule (ZMod 2) (Coeff ell)) :
    Function.Injective (candidatePair (W:=W) K) := by
  intro v w h
  funext i
  refine Fin.addCases (fun j=>?_) (fun a=>?_) i
  · exact congrArg (fun p : RowTuple W ell × RowTuple W ell=>p.1 j) h
  · rw [←candidate_radical_section K v a,←candidate_radical_section K w a,h]

theorem candidate_projection_equal (K : Submodule (ZMod 2) (Coeff ell))
    (v : RowTuple W (ell+quotientRank K)) :
    projection (kernelProjection K) (candidatePair K v).1=
      projection (kernelProjection K) (candidatePair K v).2 := by
  funext a
  unfold projection
  simp only [candidatePair,smul_add,Finset.sum_add_distrib]
  have hz : (∑i,kernelProjection K a i •
      ∑b,coefficients K b i • v (Fin.natAdd ell b))=0 := by
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_smul]
    simp only [kernelProjection,coefficient_kernel,zero_smul,Finset.sum_const_zero]
  rw [hz,add_zero]

private theorem candidatePair_natural (K : Submodule (ZMod 2) (Coeff ell))
    (C : PhysicalNormalizerChannel W) (v : RowTuple W (ell+quotientRank K)) :
    candidatePair K (fun i=>labelImage C (v i))=
      (fun i=>labelImage C ((candidatePair K v).1 i),
       fun i=>labelImage C ((candidatePair K v).2 i)) := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [candidatePair,map_add,map_sum,map_smul]

private theorem candidate_crossGram (K : Submodule (ZMod 2) (Coeff ell))
    {G : Fin ell→Fin ell→ZMod 2}
    (v : RowTuple W (ell+quotientRank K))
    (hbase : ∀i j,labelPairing (v (i.castAdd (quotientRank K)))
      (v (j.castAdd (quotientRank K)))=G i j)
    (hcross : ∀(i : Fin ell) (a : Fin (quotientRank K)),labelPairing (v (i.castAdd (quotientRank K)))
      (v (Fin.natAdd ell a))=0) :
    crossGram (candidatePair K v).1 (candidatePair K v).2=G := by
  funext i j
  simp only [crossGram,candidatePair,map_add,map_sum,map_smul,hbase,hcross,
    smul_zero,Finset.sum_const_zero,add_zero]

private theorem fiberEnergy_pairs (B : Finset (RowTuple W ell))
    {s : ℕ} (L : Matrix (Fin s) (Fin ell) (ZMod 2)) :
    fiberEnergy B L=
      ∑p∈B,∑q∈B,if projection L p=projection L q then (1 : ℝ) else 0 := by
  unfold fiberEnergy fiberCount
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : projection L p=projection L q
  · simp [h]
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hpv : projection L p=v <;> by_cases hqv : projection L q=v
    · exact False.elim (h (hpv.trans hqv.symm))
    all_goals simp [hpv,hqv]

private theorem target_pairs_card (B : Finset (RowTuple W ell))
    (P : RowTuple W ell→RowTuple W ell→Prop) :
    (Nat.card {pq : RowTuple W ell × RowTuple W ell //
      pq.1∈B ∧ pq.2∈B ∧ P pq.1 pq.2} : ℝ)=
      ∑p∈B,∑q∈B,if P p q then (1 : ℝ) else 0 := by
  classical
  letI := Fintype.ofFinite {pq : RowTuple W ell × RowTuple W ell // pq.1∈B ∧ pq.2∈B ∧ P pq.1 pq.2}
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  simp [Finset.sum_ite,Finset.sum_filter,and_assoc]
  calc
    _ = ∑x∈B,(((Finset.univ : Finset (RowTuple W ell)).filter
        (fun y=>x∈B ∧ y∈B ∧ P x y)).card : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ B)
      intro x hx hxb
      simp [hxb]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      have he : ((Finset.univ : Finset (RowTuple W ell)).filter
          (fun y=>x∈B ∧ y∈B ∧ P x y))=B.filter (P x) := by
        ext y
        simp [hx]
      rw [he]

private theorem joint_event_bound {r : ℕ} {G : Fin (ell+r)→Fin (ell+r)→ZMod 2}
    (p : GramTuple W (ell+r) G) (mass : ∀q,(gramTupleLaw p).mass q=
      (Fintype.card (GramTuple W (ell+r) G) : ℝ)⁻¹)
    (f : GramTuple W (ell+r) G→RowTuple W ell × RowTuple W ell)
    (hf : Function.Injective f) (B : Finset (RowTuple W ell))
    (P : RowTuple W ell→RowTuple W ell→Prop) (hP : ∀q,P (f q).1 (f q).2) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>(f (gramTupleAction C p)).1∈B ∧
      (f (gramTupleAction C p)).2∈B) ≤
      (∑x∈B,∑y∈B,if P x y then (1 : ℝ) else 0)/
        Fintype.card (GramTuple W (ell+r) G) := by
  classical
  letI := Fintype.ofFinite {xy : RowTuple W ell × RowTuple W ell // xy.1∈B ∧ xy.2∈B ∧ P xy.1 xy.2}
  let code : {q : GramTuple W (ell+r) G // (f q).1∈B ∧ (f q).2∈B} →
      {xy : RowTuple W ell × RowTuple W ell // xy.1∈B ∧ xy.2∈B ∧ P xy.1 xy.2} :=
    fun q=>⟨f q.val,q.property.1,q.property.2,hP q.val⟩
  have hi : Function.Injective code := by
    intro q s h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  have hc : (Fintype.card {q : GramTuple W (ell+r) G // (f q).1∈B ∧ (f q).2∈B} : ℝ)≤
      Nat.card {xy : RowTuple W ell × RowTuple W ell // xy.1∈B ∧ xy.2∈B ∧ P xy.1 xy.2} := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_le_of_injective code hi
  rw [←eventMass_push uniformChannelLaw (fun C=>gramTupleAction C p)
    (fun q=>(f q).1∈B ∧ (f q).2∈B)]
  change eventMass (gramTupleLaw p) (fun q=>(f q).1∈B ∧ (f q).2∈B)≤_
  rw [eventMass_constant _ _ _ mass]
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [←Nat.card_eq_fintype_card] using hc.trans_eq (target_pairs_card B P)

section ActualCorrections
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

private def blankMap : (Z→ZMod 2) →ₗ[ZMod 2] BinaryLabel (ClassicalWires D F Z) where
  toFun := blankCorrection
  map_add' a b := by
    apply Prod.ext
    · rfl
    · funext w
      rcases w with d | (f | z) <;> simp [blankCorrection]
  map_smul' a b := by
    apply Prod.ext
    · simp [blankCorrection]
    · funext w
      rcases w with d | (f | z) <;> simp [blankCorrection]

private theorem blankMap_injective : Function.Injective (blankMap (D:=D) (F:=F) (Z:=Z)) := by
  intro a b h
  funext z
  exact congrArg (fun v : BinaryLabel (ClassicalWires D F Z)=>v.2 (.inr (.inr z))) h

private def sourceRows (index : Fin ell ↪ Bool×D) (eta : Corrections Z ell) :
    RowTuple (ClassicalWires D F Z) ell :=
  fun i=>diaryAxis (index i).1 (index i).2+blankCorrection (eta i)

private theorem readout_source (index : Fin ell ↪ Bool×D) (eta : Corrections Z ell)
    (i j : Fin ell) : DiaryTuples.diaryReadout (F:=F) (Z:=Z) (index i)
      (sourceRows index eta j)=if i=j then 1 else 0 := by
  have h (a b : Bool×D) (c : Z→ZMod 2) :
      DiaryTuples.diaryReadout (F:=F) (Z:=Z) a (diaryAxis b.1 b.2+blankCorrection c)=
        if a=b then 1 else 0 := by
    rcases a with ⟨axis,d⟩
    rcases b with ⟨other,e⟩
    cases axis <;> cases other <;>
      simp [DiaryTuples.diaryReadout,diaryAxis,blankCorrection,xLabel,zLabel,
        Pi.single_apply,Prod.mk.injEq,eq_comm]
  simpa only [sourceRows,index.injective.eq_iff] using h (index i) (index j) (eta j)

private theorem readout_blank (a : Bool×D) (v : Z→ZMod 2) :
    DiaryTuples.diaryReadout (F:=F) (Z:=Z) a (blankMap v)=0 := by
  rcases a with ⟨axis,d⟩
  cases axis <;> rfl

private theorem source_blank_gram (index : Fin ell ↪ Bool×D) (eta : Corrections Z ell)
    (i : Fin ell) (v : Z→ZMod 2) :
    labelPairing (sourceRows (F:=F) index eta i) (blankMap v)=0 := by
  have hh := diaryAxis_blank_orthogonal (F:=F) (Z:=Z) (index i).1 (index i).2
  have hd : labelPairing (diaryAxis (index i).1 (index i).2) (blankCorrection v)=0 :=
    (pairing_symm _ _).trans (hh _ (blankCorrection_mem v))
  change labelPairing (diaryAxis (index i).1 (index i).2+blankCorrection (eta i)) (blankCorrection v)=0
  rw [map_add,LinearMap.add_apply,hd,
    blank_pairing_zero _ _ (blankCorrection_mem _) (blankCorrection_mem _),add_zero]

private def augmentedRows (index : Fin ell ↪ Bool×D) (eta theta : Corrections Z ell)
    (K : Submodule (ZMod 2) (Coeff ell)) :
    RowTuple (ClassicalWires D F Z) (ell+quotientRank K) :=
  Fin.addCases (sourceRows index eta) (fun a=>blankMap (radicals K eta theta a))

private theorem augmented_independent (index : Fin ell ↪ Bool×D)
    (eta theta : Corrections Z ell) (K : Submodule (ZMod 2) (Coeff ell))
    (hker : kernel eta theta=K) :
    LinearIndependent (ZMod 2) (augmentedRows (F:=F) index eta theta K) := by
  have hu := (radicals_linearIndependent K eta theta hker).map'
    (blankMap (D:=D) (F:=F)) (LinearMap.ker_eq_bot.mpr blankMap_injective)
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc j
  rw [sum_blocks] at hc
  simp only [augmentedRows,Fin.addCases_left,Fin.addCases_right] at hc
  have hfirst (i : Fin ell) : c (i.castAdd (quotientRank K))=0 := by
    have h := congrArg (DiaryTuples.diaryReadout (F:=F) (Z:=Z) (index i)) hc
    simpa only [map_add,map_sum,map_smul,map_zero,readout_source,readout_blank,
      RingHom.id_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Finset.sum_const_zero,add_zero] using h
  have hlast (a : Fin (quotientRank K)) : c (Fin.natAdd ell a)=0 := by
    have ht : (∑a,c (Fin.natAdd ell a) • blankMap (D:=D) (F:=F) (radicals K eta theta a))=0 := by
      simpa only [hfirst,zero_smul,Finset.sum_const_zero,zero_add] using hc
    exact hu (fun a=>c (Fin.natAdd ell a)) ht a
  exact Fin.addCases hfirst hlast j

private def classicalIndex {m : ℕ} (e : D≃Fin m) : Fin m ↪ Bool×D where
  toFun i := (true,e.symm i)
  inj' _ _ h := e.symm.injective (congrArg Prod.snd h)

private def coherentIndex {m : ℕ} (e : D≃Fin m) : Fin (2*m) ↪ Bool×D where
  toFun i := ((hyperbolicIndex m i).1,e.symm (hyperbolicIndex m i).2)
  inj' i j h := by
    apply (hyperbolicIndex m).injective
    exact Prod.ext (congrArg (fun p : Bool×D=>p.1) h)
      (e.symm.injective (congrArg (fun p : Bool×D=>p.2) h))

def coherentAugmented {m : ℕ} (e : D≃Fin m) (eta theta : Corrections Z (2*m))
    (K : Submodule (ZMod 2) (Coeff (2*m))) (hker : kernel eta theta=K) :
    GramTuple (ClassicalWires D F Z) (2*m+quotientRank K) (mixedGram m (quotientRank K)) :=
  ⟨augmentedRows (F:=F) (coherentIndex e) eta theta K,by
    constructor
    · exact augmented_independent _ eta theta K hker
    · intro i j
      refine Fin.addCases (fun i=>?_) (fun a=>?_) i
      · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
        · simpa only [augmentedRows,Fin.addCases_left,mixedGram,sourceRows,
            coherentIndex,DiaryTuples.coherentTuple] using
            (DiaryTuples.coherentTuple (F:=F) e eta).property.2 i j
        · simpa only [augmentedRows,Fin.addCases_left,Fin.addCases_right,mixedGram] using
            source_blank_gram (F:=F) (coherentIndex e) eta i (radicals K eta theta b)
      · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
        · rw [pairing_symm]
          simpa only [augmentedRows,Fin.addCases_left,Fin.addCases_right,mixedGram] using
            source_blank_gram (F:=F) (coherentIndex e) eta j (radicals K eta theta a)
        · simpa only [augmentedRows,Fin.addCases_right,mixedGram,blankMap] using
            blank_pairing_zero _ _ (blankCorrection_mem (radicals K eta theta a))
              (blankCorrection_mem (radicals K eta theta b))⟩

def classicalAugmented {m : ℕ} (e : D≃Fin m) (eta theta : Corrections Z m)
    (K : Submodule (ZMod 2) (Coeff m)) (hker : kernel eta theta=K) :
    GramTuple (ClassicalWires D F Z) (m+quotientRank K) (isotropicGram (m+quotientRank K)) :=
  ⟨augmentedRows (F:=F) (classicalIndex e) eta theta K,by
    constructor
    · exact augmented_independent _ eta theta K hker
    · intro i j
      refine Fin.addCases (fun i=>?_) (fun a=>?_) i
      · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
        · simpa only [augmentedRows,Fin.addCases_left,isotropicGram,sourceRows,
            classicalIndex,DiaryTuples.classicalTuple] using
            (DiaryTuples.classicalTuple (F:=F) e eta).property.2 i j
        · simpa only [augmentedRows,Fin.addCases_left,Fin.addCases_right,isotropicGram] using
            source_blank_gram (F:=F) (classicalIndex e) eta i (radicals K eta theta b)
      · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
        · rw [pairing_symm]
          simpa only [augmentedRows,Fin.addCases_left,Fin.addCases_right,isotropicGram] using
            source_blank_gram (F:=F) (classicalIndex e) eta j (radicals K eta theta a)
        · simpa only [augmentedRows,Fin.addCases_right,isotropicGram,blankMap] using
            blank_pairing_zero _ _ (blankCorrection_mem (radicals K eta theta a))
              (blankCorrection_mem (radicals K eta theta b))⟩

private theorem source_pair_reconstruction (index : Fin ell ↪ Bool×D)
    (eta theta : Corrections Z ell) (K : Submodule (ZMod 2) (Coeff ell))
    (hker : kernel eta theta=K) :
    candidatePair K (augmentedRows (F:=F) index eta theta K)=
      (sourceRows index eta,sourceRows index theta) := by
  apply Prod.ext
  · funext i
    simp only [candidatePair,augmentedRows,Fin.addCases_left]
  · funext i
    have hd := congrArg (blankMap (D:=D) (F:=F)) (difference_representation K eta theta hker i)
    simp only [map_add,map_sum,map_smul] at hd
    have hz : blankCorrection (D:=D) (F:=F) (eta i)+blankCorrection (theta i)=
        ∑a,coefficients K a i • blankMap (radicals K eta theta a) := hd
    simp only [candidatePair,augmentedRows,Fin.addCases_left,Fin.addCases_right,sourceRows]
    rw [←hz]
    rw [add_assoc,←add_assoc (blankCorrection (eta i)) (blankCorrection (eta i))
      (blankCorrection (theta i)),label_add_self,zero_add]

theorem coherent_channel_pair {m : ℕ} (e : D≃Fin m) (eta theta : Corrections Z (2*m))
    (K : Submodule (ZMod 2) (Coeff (2*m))) (hker : kernel eta theta=K)
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
    candidatePair K (gramTupleAction C (coherentAugmented (F:=F) e eta theta K hker)).val=
      ((gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)).val,
       (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e theta)).val) := by
  change candidatePair K (fun i=>labelImage C (augmentedRows (F:=F) (coherentIndex e) eta theta K i))=_
  rw [candidatePair_natural,source_pair_reconstruction _ eta theta K hker]
  rfl

theorem classical_channel_pair {m : ℕ} (e : D≃Fin m) (eta theta : Corrections Z m)
    (K : Submodule (ZMod 2) (Coeff m)) (hker : kernel eta theta=K)
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
    candidatePair K (gramTupleAction C (classicalAugmented (F:=F) e eta theta K hker)).val=
      ((gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)).val,
       (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e theta)).val) := by
  change candidatePair K (fun i=>labelImage C (augmentedRows (F:=F) (classicalIndex e) eta theta K i))=_
  rw [candidatePair_natural,source_pair_reconstruction _ eta theta K hker]
  rfl

/-- Actual joint-hit probability, with ONE channel acting on both corrections.
The denominator is the actual mixed-orbit cardinality, not a product law. -/
theorem coherent_joint_fiber_bound {m : ℕ} (e : D≃Fin m)
    (eta theta : Corrections Z (2*m)) (K : Submodule (ZMod 2) (Coeff (2*m)))
    (hker : kernel eta theta=K) (sites : Fin (m+quotientRank K) ↪ ClassicalWires D F Z)
    (B : Finset (RowTuple (ClassicalWires D F Z) (2*m))) :
    eventMass (uniformChannelLaw (W:=ClassicalWires D F Z)) (fun C=>
      (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)).val∈B ∧
      (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e theta)).val∈B) ≤
      fiberEnergy B (kernelProjection K)/
        Fintype.card (GramTuple (ClassicalWires D F Z)
          (2*m+quotientRank K) (mixedGram m (quotientRank K))) := by
  let p := coherentAugmented (F:=F) e eta theta K hker
  have h := joint_event_bound p (mixed_tuple_law_mass m (quotientRank K) sites p)
    (fun q=>candidatePair K q.val)
    (fun _ _ he=>Subtype.ext (candidatePair_injective K he)) B
    (fun x y=>projection (kernelProjection K) x=projection (kernelProjection K) y)
    (fun q=>candidate_projection_equal K q.val)
  rw [fiberEnergy_pairs]
  convert h using 1
  · simp only [p,coherent_channel_pair]
  · congr 1
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : projection (kernelProjection K) x=projection (kernelProjection K) y <;> simp [he]

theorem classical_joint_fiber_bound {m : ℕ} (e : D≃Fin m)
    (eta theta : Corrections Z m) (K : Submodule (ZMod 2) (Coeff m))
    (hker : kernel eta theta=K) (sites : Fin (m+quotientRank K) ↪ ClassicalWires D F Z)
    (B : Finset (RowTuple (ClassicalWires D F Z) m)) :
    eventMass (uniformChannelLaw (W:=ClassicalWires D F Z)) (fun C=>
      (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)).val∈B ∧
      (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e theta)).val∈B) ≤
      fiberEnergy B (kernelProjection K)/
        Fintype.card (GramTuple (ClassicalWires D F Z)
          (m+quotientRank K) (isotropicGram (m+quotientRank K))) := by
  let p := classicalAugmented (F:=F) e eta theta K hker
  have h := joint_event_bound p (isotropic_tuple_law_mass (m+quotientRank K) sites p)
    (fun q=>candidatePair K q.val)
    (fun _ _ he=>Subtype.ext (candidatePair_injective K he)) B
    (fun x y=>projection (kernelProjection K) x=projection (kernelProjection K) y)
    (fun q=>candidate_projection_equal K q.val)
  rw [fiberEnergy_pairs]
  convert h using 1
  · simp only [p,classical_channel_pair]
  · congr 1
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : projection (kernelProjection K) x=projection (kernelProjection K) y <;> simp [he]

/-- Every orbit candidate satisfies the complete cross-Gram constraint.
In particular K=bot is the requested full-rank correction case. -/
theorem coherent_joint_cross_bound {m : ℕ} (e : D≃Fin m)
    (eta theta : Corrections Z (2*m)) (K : Submodule (ZMod 2) (Coeff (2*m)))
    (hker : kernel eta theta=K) (sites : Fin (m+quotientRank K) ↪ ClassicalWires D F Z)
    (B : Finset (RowTuple (ClassicalWires D F Z) (2*m))) :
    eventMass (uniformChannelLaw (W:=ClassicalWires D F Z)) (fun C=>
      (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)).val∈B ∧
      (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e theta)).val∈B) ≤
      crossCount B (hyperbolicGram m)/
        Fintype.card (GramTuple (ClassicalWires D F Z)
          (2*m+quotientRank K) (mixedGram m (quotientRank K))) := by
  let p := coherentAugmented (F:=F) e eta theta K hker
  have hc (q : GramTuple (ClassicalWires D F Z) (2*m+quotientRank K)
      (mixedGram m (quotientRank K))) :
      crossGram (candidatePair K q.val).1 (candidatePair K q.val).2=hyperbolicGram m := by
    apply candidate_crossGram K q.val
    · intro i j
      simpa only [mixedGram,Fin.addCases_left] using q.property.2
        (i.castAdd (quotientRank K)) (j.castAdd (quotientRank K))
    · intro i a
      simpa only [mixedGram,Fin.addCases_left,Fin.addCases_right] using q.property.2
        (i.castAdd (quotientRank K)) (Fin.natAdd (2*m) a)
  have h := joint_event_bound p (mixed_tuple_law_mass m (quotientRank K) sites p)
    (fun q=>candidatePair K q.val)
    (fun _ _ he=>Subtype.ext (candidatePair_injective K he)) B
    (fun x y=>crossGram x y=hyperbolicGram m) hc
  unfold crossCount
  convert h using 1
  · simp only [p,coherent_channel_pair]
  · congr 1
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : crossGram x y=hyperbolicGram m <;> simp [he]

theorem classical_joint_cross_bound {m : ℕ} (e : D≃Fin m)
    (eta theta : Corrections Z m) (K : Submodule (ZMod 2) (Coeff m))
    (hker : kernel eta theta=K) (sites : Fin (m+quotientRank K) ↪ ClassicalWires D F Z)
    (B : Finset (RowTuple (ClassicalWires D F Z) m)) :
    eventMass (uniformChannelLaw (W:=ClassicalWires D F Z)) (fun C=>
      (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)).val∈B ∧
      (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e theta)).val∈B) ≤
      crossCount B (isotropicGram m)/
        Fintype.card (GramTuple (ClassicalWires D F Z)
          (m+quotientRank K) (isotropicGram (m+quotientRank K))) := by
  let p := classicalAugmented (F:=F) e eta theta K hker
  have hc (q : GramTuple (ClassicalWires D F Z) (m+quotientRank K)
      (isotropicGram (m+quotientRank K))) :
      crossGram (candidatePair K q.val).1 (candidatePair K q.val).2=isotropicGram m := by
    apply candidate_crossGram K q.val
    · intro i j
      exact q.property.2 (i.castAdd (quotientRank K)) (j.castAdd (quotientRank K))
    · intro i a
      exact q.property.2 (i.castAdd (quotientRank K)) (Fin.natAdd m a)
  have h := joint_event_bound p (isotropic_tuple_law_mass (m+quotientRank K) sites p)
    (fun q=>candidatePair K q.val)
    (fun _ _ he=>Subtype.ext (candidatePair_injective K he)) B
    (fun x y=>crossGram x y=isotropicGram m) hc
  unfold crossCount
  convert h using 1
  · simp only [p,classical_channel_pair]
  · congr 1
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : crossGram x y=isotropicGram m <;> simp [he]

end ActualCorrections

theorem quotientRank_bot (ell : ℕ) :
    quotientRank (⊥ : Submodule (ZMod 2) (Coeff ell))=ell := by
  simpa only [finrank_bot,add_zero] using
    quotientRank_add_kernel_finrank (⊥ : Submodule (ZMod 2) (Coeff ell))

end SixBirdsBH.Limits.OptimizedBudget.TuplePairJoint


