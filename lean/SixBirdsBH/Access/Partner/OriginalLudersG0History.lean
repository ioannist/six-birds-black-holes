import SixBirdsBH.Access.Partner.OriginalPrefixHistoryReturn

/-! Canonical original history for the declared bare binary Bell infaller.
Source author /root/named_native_review; elaboration checked/repaired by Root.
ONE independently fixed bare binary Lüders apparatus, with every original
cut2 G0 exterior constructor/cap/selector and free whole-record processor.
The same eight-point positive Born law returns BOTH actual uninserted raw
records and actual partner-FIRST joint records, for both original inputs.
Only trace probabilities are coarsened from full Bell effects; coarse NO
quantum output is not identified with a finer measurement's output.
Arbitrary retained refinements, other budgets/times and quantum access retain
their separate scopes. This leaf alone is not the final F37 assembly. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3OriginalLudersG0History
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Access.BoundedImplementation
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero
open SixBirdsBH.P74AllCapTargetFirst SixBirdsBH.P3InfallerDecoderReduction
open SixBirdsBH.P3InfallerRecognition
open SixBirdsBH.P3OriginalPrefixHistoryReturn

variable {cap : ℕ}

local instance nativeDecidable (c : CircuitCode Bool Unit cap 0) :
    DecidableEq (NativeOutcome (compile c)) := Classical.decEq _

def bare : Instrument BellOutcome BellOutcome Bool Unit :=
  luders binaryBellPOVM binary_bell_projective

private def bellBit (v : BellOutcome) : Bool := decide (v=(0,0))

private theorem binary_effect_sum (b : Bool) :
    binaryBellPOVM.effect b=∑ v : BellOutcome,
      if bellBit v=b then bellPOVM.effect v else 0 := by
  cases b with
  | true => simp [binaryBellPOVM,bellBit]
  | false =>
      let S : CMatrix BellOutcome BellOutcome :=
        ∑ v : BellOutcome,if v=(0,0) then 0 else bellPOVM.effect v
      have hs : bellPOVM.effect (0,0)+S=1 := by
        calc
          _=(∑ v : BellOutcome,if v=(0,0) then bellPOVM.effect v else 0)+S := by simp
          _=∑ v : BellOutcome,bellPOVM.effect v := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro v _
            by_cases h : v=(0,0) <;> simp [S,h]
          _=1 := bellPOVM.complete
      have ht : (∑ v : BellOutcome,if bellBit v=false then bellPOVM.effect v else 0)=S := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : v=(0,0) <;> simp [bellBit,S,h]
      rw [ht]
      change 1-bellPOVM.effect (0,0)=S
      rw [← hs]
      abel

private theorem paired_trace {R Ω J : Type*}
    [Fintype R] [DecidableEq R] [Fintype Ω] [DecidableEq Ω]
    [Fintype J] [DecidableEq J]
    (M : FinitePOVM R Ω) (hM : ∀ a,M.effect a*M.effect a=M.effect a)
    (a : Ω) (z : J) (P : CMatrix (R × J) (R × J)) :
    Matrix.trace ((pairedZ M hM J).branch (a,z) P)=
      Matrix.trace ((M.effect a ⊗ₖ (basisState z).matrix)*P) := by
  rw [pairedZ,disjointRecorded,
    disjoint_joint_branch M (basisPOVM J) hM basis_povm_projective a z P,
    Matrix.trace_mul_cycle,← Matrix.mul_kronecker_mul,hM,basis_povm_projective]
  rfl

/-- Only PROBABILITIES are coarsened. Coarse NO retains cross terms quantumly. -/
private theorem binary_trace_sum (b : Bool) (z : EarlyZOutcome) (P : CMatrix Quad Quad) :
    (Matrix.trace ((pairedZ binaryBellPOVM binary_bell_projective EarlyZOutcome).branch (b,z) P)).re=
      ∑ v : BellOutcome,if bellBit v=b then
        (Matrix.trace (baseInstrument.branch (v,z) P)).re else 0 := by
  have ht : binaryBellPOVM.effect b ⊗ₖ (basisState z).matrix=
      ∑ v : BellOutcome,if bellBit v=b then
        bellPOVM.effect v ⊗ₖ (basisState z).matrix else 0 := by
    rw [binary_effect_sum]
    ext ⟨r,u⟩ ⟨s,w⟩
    simp only [Matrix.kronecker_apply,Matrix.sum_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : bellBit v=b <;> simp [h]
  rw [paired_trace,ht,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : bellBit v=b
  · simp only [if_pos h]
    exact (congrArg Complex.re
      (paired_trace bellPOVM bell_povm_projective v z P)).symm
  · simp [h]

/-- Each eight-point target-history atom has this actual positive weight. -/
def weight (b : Bool) : ℝ := if b then 1/16 else 3/16

theorem weight_pos (b : Bool) : 0<weight b := by cases b <;> norm_num [weight]

private theorem binary_source_table (d : Bool) (b : Bool) (z : EarlyZOutcome) :
    (Matrix.trace ((pairedZ binaryBellPOVM binary_bell_projective EarlyZOutcome).branch (b,z) (preparedPhysical d).matrix)).re=
      if z.1=z.2 then 2*weight b else 0 := by
  rw [binary_trace_sum]
  have hv (v : BellOutcome) :
      (Matrix.trace (baseInstrument.branch (v,z) (preparedPhysical d).matrix)).re=
        if z.1=z.2 then (1/8:ℝ) else 0 := original_base_mass d v z
  simp_rw [hv]
  cases b <;> by_cases hz : z.1=z.2 <;>
    norm_num [bellBit,weight,hz,BellOutcome,Qubit,Fintype.sum_prod_type,Fin.sum_univ_succ]

private theorem binary_target_table (d : Bool) (t : Qubit) (b : Bool) (z : EarlyZOutcome) :
    (Matrix.trace ((pairedZ binaryBellPOVM binary_bell_projective EarlyZOutcome).branch (b,z) (targetInput d t))).re=
      if z.1=z.2 then weight b else 0 := by
  rw [binary_trace_sum]
  have hv (v : BellOutcome) :
      (Matrix.trace (baseInstrument.branch (v,z) (targetInput d t))).re=
        if z.1=z.2 then (1/16:ℝ) else 0 := by
    have hh := actual_history_mass d t v z
    change (Matrix.trace (targetFirst.branch (t,(v,z)) (preparedPhysical d).matrix)).re=_ at hh
    rw [targetFirst,Instrument.comp_branch] at hh
    exact hh
  simp_rw [hv]
  cases b <;> by_cases hz : z.1=z.2 <;>
    norm_num [bellBit,weight,hz,BellOutcome,Qubit,Fintype.sum_prod_type,Fin.sum_univ_succ]

private theorem basis_reference_trace {V : Type*} [Fintype V] [DecidableEq V]
    (z : V) (P : CMatrix (BellOutcome × V) (BellOutcome × V)) :
    Matrix.trace (((luders (basisPOVM V) basis_povm_projective).withReference BellOutcome).branch z P)=∑ r : BellOutcome,P (r,z) (r,z) := by
  calc
    _=Matrix.trace (((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState z).matrix)*P) := by
      simp only [Instrument.branch,krausMap,Instrument.withReference,luders,
        Fintype.sum_unique,basisPOVM,Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one,(basisState z).positive.isHermitian.eq]
      rw [Matrix.trace_mul_cycle,← Matrix.mul_kronecker_mul,Matrix.one_mul,
        (basisState_hasPureKet z).idempotent]
    _=_ := by
      simp [Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
        basisState,Density.pure,Matrix.vecMulVec,Fintype.sum_prod_type]

private theorem append_entry (a : ℕ) (P : CMatrix Quad Quad) (r s : BellOutcome)
    (z w : Basis (AncillaWires Bool a)) :
    krausMap ((physicalAppend a).withReference BellOutcome).op P (r,z) (s,w)=
      if freshBits a z=freshZero a ∧ freshBits a w=freshZero a then
        P (r,twoBasisEquiv (oldBits a z)) (s,twoBasisEquiv (oldBits a w)) else 0 := by
  have hc (v : Basis (AncillaWires Bool a)) (x : EarlyZOutcome) :
      (physicalAppend a).op ((),()) v x=
        if twoBasisEquiv (oldBits a v)=x ∧ freshBits a v=freshZero a then 1 else 0 := by
    rw [physical_append_entry,preparation_cell]
    simp only [← Equiv.apply_eq_iff_eq_symm_apply]
  by_cases hz : freshBits a z=freshZero a <;>
    by_cases hw : freshBits a w=freshZero a <;>
    simp [krausMap,KrausFamily.withReference,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,map_one,map_zero,ite_mul,mul_ite,apply_ite,hc,hz,hw]

/-- Generic actual compiler join on arbitrary complex source matrices. -/
private theorem G0_joint_trace (c : CircuitCode Bool Unit cap 0) (b : Bool)
    (y : NativeOutcome (compile c)) (P : CMatrix Quad Quad) :
    Matrix.trace ((joint bare (nativeExterior (compile c))).branch (b,y) P)=
      if freshBits c.ancillas.val (rawChart c y)=freshZero c.ancillas.val then
        Matrix.trace ((pairedZ binaryBellPOVM binary_bell_projective EarlyZOutcome).branch (b,twoBasisEquiv (oldBits c.ancillas.val (rawChart c y))) P) else 0 := by
  have hs (z : EarlyZOutcome) :
      (pairedZ binaryBellPOVM binary_bell_projective EarlyZOutcome).branch (b,z) P=
        ((luders (basisPOVM EarlyZOutcome) basis_povm_projective).withReference BellOutcome).branch z ((localLift bare).branch b P) := by
    rw [pairedZ,disjointRecorded,Instrument.comp_branch]
    rfl
  rw [joint,Instrument.comp_branch,G0_reference_trace,basis_reference_trace]
  simp_rw [append_entry]
  by_cases hf : freshBits c.ancillas.val (rawChart c y)=freshZero c.ancillas.val
  · simp only [hf,and_self,if_true]
    rw [hs,basis_reference_trace]
  · simp [hf]

def diagonalBits (a : ℕ) (s : Qubit) : Basis (AncillaWires Bool a) :=
  appendZero a (twoBasisEquiv.symm (s,s))

def supportedBits (a : ℕ) (z : Basis (AncillaWires Bool a)) : Prop :=
  freshBits a z=freshZero a ∧
    (twoBasisEquiv (oldBits a z)).1=(twoBasisEquiv (oldBits a z)).2

private theorem diagonal_injective (a : ℕ) : Function.Injective (diagonalBits a) := by
  intro s t h
  have he := congrArg (fun z => (twoBasisEquiv (oldBits a z)).1) h
  simpa [diagonalBits,oldBits,appendZero] using he

private theorem qubit_cases (s : Qubit) : s=0 ∨ s=1 := by
  fin_cases s <;> simp

private theorem supported_iff (a : ℕ) (z : Basis (AncillaWires Bool a)) :
    supportedBits a z ↔ diagonalBits a 0=z ∨ diagonalBits a 1=z := by
  constructor
  · rintro ⟨hf,hd⟩
    have hz : z=diagonalBits a (twoBasisEquiv (oldBits a z)).1 := by
      apply (bitsChart a).injective
      simp only [diagonalBits,appendZero,Equiv.apply_symm_apply]
      apply Prod.ext
      · change oldBits a z=twoBasisEquiv.symm
          ((twoBasisEquiv (oldBits a z)).1,(twoBasisEquiv (oldBits a z)).1)
        apply twoBasisEquiv.injective
        simp only [Equiv.apply_symm_apply]
        exact Prod.ext rfl hd.symm
      · exact hf
    rcases qubit_cases (twoBasisEquiv (oldBits a z)).1 with h|h
    · exact Or.inl (by simpa only [h] using hz.symm)
    · exact Or.inr (by simpa only [h] using hz.symm)
  · rintro (h|h) <;> subst z <;>
      simp [supportedBits,diagonalBits,oldBits,freshBits,appendZero]

def good (c : CircuitCode Bool Unit cap 0) (y : NativeOutcome (compile c)) : Prop :=
  supportedBits c.ancillas.val (rawChart c y)

local instance goodDecidable (c : CircuitCode Bool Unit cap 0)
    (y : NativeOutcome (compile c)) : Decidable (good c y) := Classical.propDecidable _

theorem actual_raw_probability (c : CircuitCode Bool Unit cap 0)
    (d : Bool) (b : Bool) (y : NativeOutcome (compile c)) :
    (joint bare (nativeExterior (compile c))).probability (b,y) (preparedPhysical d)=
      if good c y then 2*weight b else 0 := by
  unfold Instrument.probability
  rw [G0_joint_trace]
  by_cases hf : freshBits c.ancillas.val (rawChart c y)=freshZero c.ancillas.val
  · rw [if_pos hf,binary_source_table]
    by_cases hd : (twoBasisEquiv (oldBits c.ancillas.val (rawChart c y))).1=
        (twoBasisEquiv (oldBits c.ancillas.val (rawChart c y))).2 <;>
      simp [good,supportedBits,hf,hd]
  · simp [hf,good,supportedBits]

theorem actual_target_probability (c : CircuitCode Bool Unit cap 0)
    (d : Bool) (t : Qubit) (b : Bool) (y : NativeOutcome (compile c)) :
    (jointTarget bare (nativeExterior (compile c))).probability (t,(b,y)) (preparedPhysical d)=
      if good c y then weight b else 0 := by
  unfold Instrument.probability
  rw [jointTarget,Instrument.comp_branch]
  change (Matrix.trace ((joint bare (nativeExterior (compile c))).branch (b,y) (targetInput d t))).re=_
  rw [G0_joint_trace]
  by_cases hf : freshBits c.ancillas.val (rawChart c y)=freshZero c.ancillas.val
  · rw [if_pos hf,binary_target_table]
    by_cases hd : (twoBasisEquiv (oldBits c.ancillas.val (rawChart c y))).1=
        (twoBasisEquiv (oldBits c.ancillas.val (rawChart c y))).2 <;>
      simp [good,supportedBits,hf,hd]
  · simp [hf,good,supportedBits]

/-- Exact target-forgotten return for EVERY raw native record, both inputs. -/
theorem target_forgotten_raw_return (c : CircuitCode Bool Unit cap 0)
    (d : Bool) (b : Bool) (y : NativeOutcome (compile c)) :
    (∑ t : Qubit,(jointTarget bare (nativeExterior (compile c))).probability
      (t,(b,y)) (preparedPhysical d))=
        (joint bare (nativeExterior (compile c))).probability (b,y) (preparedPhysical d) := by
  simp_rw [actual_target_probability]
  rw [actual_raw_probability]
  by_cases h : good c y <;> simp [h,Qubit,Fin.sum_univ_succ] <;> ring

/-- Fixed before all caps, exterior codes, source d and free handlers. -/
abbrev History := Bool × (Qubit × Qubit)
def qA (h : History) : Bool := h.1
def qB (h : History) : Qubit := h.2.1

def historyLaw : FiniteLaw History where
  mass h := weight h.1
  nonneg h := le_of_lt (weight_pos h.1)
  total := by norm_num [History,weight,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,Fin.sum_univ_succ]

def nativeRecord (c : CircuitCode Bool Unit cap 0) (h : History) :
    Bool × NativeOutcome (compile c) :=
  (h.1,(rawChart c).symm (diagonalBits c.ancillas.val h.2.2))

private theorem native_record_eq (c : CircuitCode Bool Unit cap 0)
    (h : History) (b : Bool) (y : NativeOutcome (compile c)) :
    nativeRecord c h=(b,y) ↔ h.1=b ∧ diagonalBits c.ancillas.val h.2.2=rawChart c y := by
  constructor
  · intro he
    refine ⟨congrArg Prod.fst he,?_⟩
    have ht := congrArg (fun r : Bool × NativeOutcome (compile c) => rawChart c r.2) he
    simpa only [nativeRecord,Equiv.apply_symm_apply] using ht
  · rintro ⟨hb,hy⟩
    apply Prod.ext hb
    apply (rawChart c).injective
    simpa only [nativeRecord,Equiv.apply_symm_apply] using hy

/-- Full UNINSERTED record-law return, including its entire native history. -/
theorem original_record_law_return (c : CircuitCode Bool Unit cap 0) (d : Bool) :
    historyLaw.push (nativeRecord c)=(joint bare (nativeExterior (compile c))).outcomeLaw (preparedPhysical d) := by
  classical
  apply FiniteLaw.ext
  rintro ⟨b,y⟩
  change (∑ h : History,if nativeRecord c h=(b,y) then weight h.1 else 0)=
    (joint bare (nativeExterior (compile c))).probability (b,y) (preparedPhysical d)
  rw [actual_raw_probability]
  simp_rw [native_record_eq]
  have hd : diagonalBits c.ancillas.val 0≠diagonalBits c.ancillas.val 1 := by
    intro he
    have := diagonal_injective c.ancillas.val he
    norm_num at this
  by_cases h0 : diagonalBits c.ancillas.val 0=rawChart c y
  · have h1 : diagonalBits c.ancillas.val 1≠rawChart c y := fun he => hd (h0.trans he.symm)
    have hg : good c y := (supported_iff _ _).mpr (Or.inl h0)
    cases b <;> norm_num [History,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,
      Fin.sum_univ_succ,weight,h0,h1,hg]
  · by_cases h1 : diagonalBits c.ancillas.val 1=rawChart c y
    · have hg : good c y := (supported_iff _ _).mpr (Or.inr h1)
      cases b <;> norm_num [History,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,
        Fin.sum_univ_succ,weight,h0,h1,hg]
    · have hg : ¬good c y := fun h => ((supported_iff _ _).mp h).elim h0 h1
      cases b <;> norm_num [History,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,
        Fin.sum_univ_succ,weight,h0,h1,hg]

/-- Actual measured target correlation, not a coupling of marginal laws. -/
theorem original_target_law_return (c : CircuitCode Bool Unit cap 0) (d : Bool) :
    historyLaw.push (fun h => (qB h,nativeRecord c h))=
      (jointTarget bare (nativeExterior (compile c))).outcomeLaw (preparedPhysical d) := by
  classical
  apply FiniteLaw.ext
  rintro ⟨t,b,y⟩
  change (∑ h : History,if (qB h,nativeRecord c h)=(t,(b,y)) then weight h.1 else 0)=
    (jointTarget bare (nativeExterior (compile c))).probability (t,(b,y)) (preparedPhysical d)
  rw [actual_target_probability]
  have hp (h : History) : (qB h,nativeRecord c h)=(t,(b,y)) ↔
      qB h=t ∧ h.1=b ∧ diagonalBits c.ancillas.val h.2.2=rawChart c y := by
    constructor
    · intro he
      exact ⟨congrArg Prod.fst he,(native_record_eq c h b y).mp (congrArg Prod.snd he)⟩
    · rintro ⟨ht,hr⟩
      exact Prod.ext ht ((native_record_eq c h b y).mpr hr)
  simp_rw [hp]
  have hd : diagonalBits c.ancillas.val 0≠diagonalBits c.ancillas.val 1 := by
    intro he
    have := diagonal_injective c.ancillas.val he
    norm_num at this
  by_cases h0 : diagonalBits c.ancillas.val 0=rawChart c y
  · have h1 : diagonalBits c.ancillas.val 1≠rawChart c y := fun he => hd (h0.trans he.symm)
    have hg : good c y := (supported_iff _ _).mpr (Or.inl h0)
    fin_cases t <;> cases b <;> norm_num [History,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,
      Fin.sum_univ_succ,qB,weight,h0,h1,hg]
  · by_cases h1 : diagonalBits c.ancillas.val 1=rawChart c y
    · have hg : good c y := (supported_iff _ _).mpr (Or.inr h1)
      fin_cases t <;> cases b <;> norm_num [History,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,
        Fin.sum_univ_succ,qB,weight,h0,h1,hg]
    · have hg : ¬good c y := fun h => ((supported_iff _ _).mp h).elim h0 h1
      fin_cases t <;> cases b <;> norm_num [History,Fintype.sum_prod_type,Fintype.sum_bool,Qubit,
        Fin.sum_univ_succ,qB,weight,h0,h1,hg]

/-- Every FREE processor of the same WHOLE record inherits the actual return. -/
theorem every_free_handler_return {J : Type*} [Fintype J] [DecidableEq J]
    (c : CircuitCode Bool Unit cap 0) (d : Bool) (f : Bool × NativeOutcome (compile c) → J) :
    (historyLaw.push (nativeRecord c)).push f=
      ((joint bare (nativeExterior (compile c))).outcomeLaw (preparedPhysical d)).push f := by
  rw [original_record_law_return]

theorem history_target_probability (c : CircuitCode Bool Unit cap 0) (d : Bool) (h : History) :
    (jointTarget bare (nativeExterior (compile c))).probability
      (qB h,nativeRecord c h) (preparedPhysical d)=weight (qA h) := by
  rw [actual_target_probability]
  simp [good,supportedBits,nativeRecord,diagonalBits,oldBits,freshBits,appendZero,qA]

/-- The SAME whole-record pair has positive partner-0/1 cells for BOTH d. -/
theorem positive_partner_split {J : Type*} (c : CircuitCode Bool Unit cap 0)
    (f : Bool × NativeOutcome (compile c) → J) :
    ∃ h0 h1 : History,f (nativeRecord c h0)=f (nativeRecord c h1) ∧ qB h0≠qB h1 ∧
      ∀ d : Bool,
        0<(jointTarget bare (nativeExterior (compile c))).probability
          (qB h0,nativeRecord c h0) (preparedPhysical d) ∧
        0<(jointTarget bare (nativeExterior (compile c))).probability
          (qB h1,nativeRecord c h1) (preparedPhysical d) := by
  refine ⟨(true,(0,0)),(true,(1,0)),rfl,by decide,?_⟩
  intro d
  constructor <;> rw [history_target_probability] <;> exact weight_pos _

/-- The declared infalling outcome is literally a fixed quotient on this H. -/
theorem binary_factor (c : CircuitCode Bool Unit cap 0) :
    (fun r : Bool × NativeOutcome (compile c) => r.1) ∘ nativeRecord c=qA := rfl

/-- Return from this physical source to the ORIGINAL cut2 marginal, both d. -/
theorem original_cut2_record_law_return (c : CircuitCode Bool Unit cap 0) (d : Bool) :
    historyLaw.push (nativeRecord c)=
      (joint bare (nativeExterior (compile c))).outcomeLaw
        (((originalFull d 2).marginalRight).reindex physicalChart) := by
  rw [original_physical_return d 2 (by decide)]
  exact original_record_law_return c d

end SixBirdsBH.P3OriginalLudersG0History
