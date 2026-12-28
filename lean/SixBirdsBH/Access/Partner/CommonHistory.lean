import SixBirdsBH.Access.Partner.PhysicalF37

/-! Canonical P3.F37 supporting construction. Author /root/control_memory_return.
Proof bodies elaborated by Root; reviewed and checked before adoption.
One common stochastic history for a finite family of actual sharp Bell/full-Z
refinements. Its kernels are Born laws on normalized actual base projectors,
fixed before the original diary input. No desired marginal or split is a field.
This mathematical common history does not implement all refinements at once,
recognize every original J_D code, or cover an uncountable/all-time family. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3BoundedCommonHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory

abbrev Base := BellOutcome × EarlyZOutcome
def E (s : Base) : CMatrix Quad Quad := baseEffect s.1 s.2

/-- A normalized rank-one density, constructed from the actual Bell vector
and the actual full-Z basis vector. It has no original-source/target input. -/
def baseDensity (s : Base) : Density Quad :=
  ((basisState s.1).encode bellBasisUnitary bell_basis_isometry).tensor (basisState s.2)
theorem baseDensity_matrix (s : Base) : (baseDensity s).matrix=E s := rfl

private theorem basis_mul {I : Type*} [Fintype I] [DecidableEq I] (a b : I) :
    (basisState a).matrix*(basisState b).matrix=
      if a=b then (basisState a).matrix else 0 := by
  by_cases h : a=b
  · subst b
    rw [if_pos rfl]
    exact (basisState_hasPureKet a).idempotent
  · ext i j
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,h,eq_comm]

private theorem bell_mul (a b : BellOutcome) :
    bellPOVM.effect a*bellPOVM.effect b=if a=b then bellPOVM.effect a else 0 := by
  change (bellBasisUnitary*(basisState a).matrix*bellBasisUnitaryᴴ)*
    (bellBasisUnitary*(basisState b).matrix*bellBasisUnitaryᴴ)=_
  calc
    _=bellBasisUnitary*((basisState a).matrix*(bellBasisUnitaryᴴ*bellBasisUnitary)*
      (basisState b).matrix)*bellBasisUnitaryᴴ := by noncomm_ring
    _=_ := by
      rw [bell_basis_isometry,Matrix.mul_one,basis_mul]
      split_ifs <;> simp [bellPOVM,rotatePOVM,basisPOVM]

private theorem E_mul (s v : Base) : E s*E v=if s=v then E s else 0 := by
  rcases s with ⟨b,z⟩
  rcases v with ⟨c,w⟩
  simp only [E,SixBirdsBH.Exploration.PartnerHistory.baseEffect,basisPOVM,
    ← Matrix.mul_kronecker_mul,bell_mul,basis_mul]
  by_cases hb : b=c <;> by_cases hz : z=w <;> simp [hb,hz,Prod.mk.injEq]

private theorem E_hermitian (s : Base) : (E s)ᴴ=E s :=
  (baseDensity s).positive.isHermitian.eq

section OneInstrument
variable {O Ω K : Type*} [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

def tags (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome) (a : Ω) : Base :=
  (bell a,earlyZ a)
def kernel (M : Instrument Quad O Ω K) (s : Base) : FiniteLaw Ω :=
  M.outcomeLaw (baseDensity s)

/-- Derived from the two actual sharp operator coarsenings, not assumed as
a stochastic compatibility or desired source-law hypothesis. -/
theorem sharp_support (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (a : Ω) (k : K) :
    M.op a k=M.op a k*E (tags bell earlyZ a) := by
  have hp := instrument_sharp_coarse_right_support M bell
    (fun b=>bellPOVM.effect b ⊗ₖ (1 : CMatrix (Qubit × Qubit) _))
    (fun b=>by simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (bellPOVM.positive b).isHermitian.eq])
    (fun b=>by rw [← Matrix.mul_kronecker_mul,bell_povm_projective,Matrix.one_mul]) hc.1 a k
  have hz := instrument_sharp_coarse_right_support M earlyZ
    (fun z=>(1 : CMatrix (Qubit × Qubit) _) ⊗ₖ (basisPOVM (Qubit × Qubit)).effect z)
    (fun z=>by simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ((basisPOVM (Qubit × Qubit)).positive z).isHermitian.eq])
    (fun z=>by rw [← Matrix.mul_kronecker_mul,basis_povm_projective,Matrix.one_mul]) hc.2 a k
  simpa only [E,tags,SixBirdsBH.Exploration.PartnerHistory.baseEffect,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    using two_right_supports_product (M.op a k) _ _ hp hz

theorem kernel_wrong_tags (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (s : Base) (a : Ω)
    (hne : tags bell earlyZ a≠s) : (kernel M s).mass a=0 := by
  have hz (k : K) : M.op a k*E s=0 := by
    calc
      _=(M.op a k*E (tags bell earlyZ a))*E s := by rw [← sharp_support M bell earlyZ hc]
      _=0 := by rw [Matrix.mul_assoc,E_mul,if_neg hne,Matrix.mul_zero]
  simp [kernel,Instrument.outcomeLaw,Instrument.probability,Instrument.branch,
    krausMap,baseDensity_matrix,hz]

private theorem branch_block (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (a : Ω) (A : CMatrix Quad Quad) (c : ℂ)
    (hb : E (tags bell earlyZ a)*A*E (tags bell earlyZ a)=c • E (tags bell earlyZ a)) :
    M.branch a A=c • M.branch a (E (tags bell earlyZ a)) := by
  have hk (k : K) : M.op a k*A*(M.op a k)ᴴ=
      c • (M.op a k*E (tags bell earlyZ a)*(M.op a k)ᴴ) := by
    have hs := sharp_support M bell earlyZ hc a k
    have hh : (M.op a k)ᴴ=E (tags bell earlyZ a)*(M.op a k)ᴴ := by
      simpa only [Matrix.conjTranspose_mul,E_hermitian] using congrArg Matrix.conjTranspose hs
    calc
      _=M.op a k*(E (tags bell earlyZ a)*A*E (tags bell earlyZ a))*(M.op a k)ᴴ := by
        calc
          _=(M.op a k*E (tags bell earlyZ a))*A*(E (tags bell earlyZ a)*(M.op a k)ᴴ) := by rw [← hs,← hh]
          _=_ := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hb,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Instrument.branch,krausMap,hk,Finset.smul_sum]

def targetFirstRefinement (M : Instrument Quad O Ω K) :=
  (partnerLuders.withReference (Qubit × Qubit)).comp M

/-- Actual full quantum branch, from the original-source block theorem. -/
theorem actual_target_branch (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (d : Bool) (t : Qubit) (a : Ω) :
    (targetFirstRefinement M).branch (t,a) (preparedPhysical d).matrix=
      (if (earlyZ a).1=(earlyZ a).2 then (1/16:ℂ) else 0) •
        M.branch a (baseDensity (tags bell earlyZ a)).matrix := by
  rw [targetFirstRefinement,Instrument.comp_branch]
  have ht : (partnerLuders.withReference (Qubit × Qubit)).branch t (preparedPhysical d).matrix=
      globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [partnerLuders,reference_luders,luders_branch] <;> rfl
  rw [ht,baseDensity_matrix]
  apply branch_block M bell earlyZ hc
  simpa only [E,tags,Matrix.mul_assoc] using original_target_source_block d t (bell a) (earlyZ a)

theorem actual_target_mass (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (d : Bool) (t : Qubit) (a : Ω) :
    (targetFirstRefinement M).probability (t,a) (preparedPhysical d)=
      (if (earlyZ a).1=(earlyZ a).2 then (1/16:ℝ) else 0)*
        (kernel M (tags bell earlyZ a)).mass a := by
  unfold Instrument.probability
  rw [actual_target_branch M bell earlyZ hc,Matrix.trace_smul]
  by_cases hz : (earlyZ a).1=(earlyZ a).2 <;>
    simp [hz,kernel,Instrument.outcomeLaw,Instrument.probability,Complex.mul_re]

theorem actual_source_branch (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (d : Bool) (a : Ω) :
    M.branch a (preparedPhysical d).matrix=
      (if (earlyZ a).1=(earlyZ a).2 then (1/8:ℂ) else 0) •
        M.branch a (baseDensity (tags bell earlyZ a)).matrix := by
  rw [baseDensity_matrix]
  apply branch_block M bell earlyZ hc
  exact original_base_source_block d (bell a) (earlyZ a)

/-- Dropping the earlier target returns the actual instrument law on the
original unmeasured source; it is not an arbitrarily coupled marginal. -/
theorem actual_drop_target (M : Instrument Quad O Ω K)
    (bell : Ω → BellOutcome) (earlyZ : Ω → EarlyZOutcome)
    (hc : SharpJointCoarsening M bell earlyZ) (d : Bool) :
    ((targetFirstRefinement M).outcomeLaw (preparedPhysical d)).push Prod.snd=
      M.outcomeLaw (preparedPhysical d) := by
  apply FiniteLaw.ext
  intro a
  have hh (t : Qubit) : (targetFirstRefinement M).probability (t,a) (preparedPhysical d)=
      (1/2:ℝ)*M.probability a (preparedPhysical d) := by
    unfold Instrument.probability
    rw [actual_target_branch M bell earlyZ hc,actual_source_branch M bell earlyZ hc,
      Matrix.trace_smul,Matrix.trace_smul]
    by_cases hz : (earlyZ a).1=(earlyZ a).2 <;> simp [hz,Complex.mul_re] <;> ring
  change (∑ p : Qubit × Ω,if p.2=a then
    (targetFirstRefinement M).probability p (preparedPhysical d) else 0)=
      M.probability a (preparedPhysical d)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,hh]
  norm_num [Qubit,Fin.sum_univ_succ] <;> ring

end OneInstrument

section FiniteFamily
variable {A : Type*} [Fintype A] [DecidableEq A]
  {O Ω K : A → Type*} [∀ i,Fintype (O i)] [∀ i,DecidableEq (O i)]
  [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)] [∀ i,Fintype (K i)]
  (M : ∀ i,Instrument Quad (O i) (Ω i) (K i))

abbrev Noise := ∀ i,Ω i
abbrev CommonHistory := CanonicalPartnerHistory × Noise (Ω:=Ω)
def baseOf (v : CanonicalPartnerHistory) : Base := (v.2.1,(v.2.2,v.2.2))
def rawBase (v : CanonicalPartnerHistory) : RawHistory := (v.1,baseOf v)

/-- Conditional product of ACTUAL instrument Born kernels. No common seed
with prescribed finite uniform denominator is assumed. -/
def noiseLaw (s : Base) : FiniteLaw (Noise (Ω:=Ω)) where
  mass w := ∏ i,(kernel (M i) s).mass (w i)
  nonneg w := Finset.prod_nonneg (fun i _=>(kernel (M i) s).nonneg (w i))
  total := by
    rw [← Fintype.prod_sum]
    simp only [(kernel _ _).total,Finset.prod_const_one]

private theorem prod_split (f : A → ℝ) (i : A) :
    (∏ j,f j)=f i*∏ j : {j //j≠i},f j := by
  calc
    _=f i*∏ j∈Finset.univ.erase i,f j :=
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
    _=_ := congrArg (fun x : ℝ=>f i*x)
      (Finset.prod_subtype (Finset.univ.erase i) (fun j=>by simp) f)

private theorem noise_coordinate (s : Base) (i : A) (a : Ω i) :
    ((noiseLaw M s).push (fun w=>w i)).mass a=(kernel (M i) s).mass a := by
  let e := Equiv.piSplitAt i Ω
  have hfirst (u : Ω i) (w : ∀ j : {j //j≠i},Ω j) :
      e.symm (u,w) i=u := by simp [e,Equiv.piSplitAt]
  have hother (u : Ω i) (w : ∀ j : {j //j≠i},Ω j) (j : {j //j≠i}) :
      e.symm (u,w) j.val=w j := by simp [e,Equiv.piSplitAt,j.property]
  have he (u : Ω i) (w : ∀ j : {j //j≠i},Ω j) :
      (noiseLaw M s).mass (e.symm (u,w))=
        (kernel (M i) s).mass u*∏ j : {j //j≠i},(kernel (M j) s).mass (w j) := by
    change (∏ j,(kernel (M j) s).mass (e.symm (u,w) j))=_
    rw [prod_split _ i,hfirst]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [hother]
  change (∑ w,if w i=a then (noiseLaw M s).mass w else 0)=_
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  simp_rw [he,hfirst]
  have htotal : (∑ w : ∀ j : {j //j≠i},Ω j,
      ∏ j : {j //j≠i},(kernel (M j) s).mass (w j))=1 := by
    rw [← Fintype.prod_sum]
    simp only [(kernel _ _).total,Finset.prod_const_one]
  rw [Finset.sum_eq_single a]
  · simpa only [if_pos rfl,ite_true,Finset.mul_sum,mul_one] using
      congrArg (fun x : ℝ=>(kernel (M i) s).mass a*x) htotal
  · intro u _ hua
    simp [hua]
  · simp

/-- ONE finite law/carrier, fixed before d and shared by every selected i. -/
def commonLaw : FiniteLaw (CommonHistory (Ω:=Ω)) where
  mass h := (1/16:ℝ)*(noiseLaw M (baseOf h.1)).mass h.2
  nonneg h := mul_nonneg (by norm_num) ((noiseLaw M _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    calc
      _=∑ _ : CanonicalPartnerHistory,(1/16:ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        change (∑ w,(1/16:ℝ)*(noiseLaw M (baseOf v)).mass w)=(1/16:ℝ)
        rw [← Finset.mul_sum,(noiseLaw M _).total,mul_one]
      _=1 := by
        norm_num [CanonicalPartnerHistory,BellOutcome,Qubit,Fintype.sum_prod_type,Fin.sum_univ_succ]

def commonRecord (h : CommonHistory (Ω:=Ω)) : BellOutcome × Qubit × Noise (Ω:=Ω) :=
  (h.1.2.1,h.1.2.2,h.2)
def CommonSupported := {h : CommonHistory (Ω:=Ω) //0<(commonLaw M).mass h}

private theorem common_coordinate (i : A) (v : CanonicalPartnerHistory) (a : Ω i) :
    ((commonLaw M).push (fun h=>(h.1,h.2 i))).mass (v,a)=
      (1/16:ℝ)*(kernel (M i) (baseOf v)).mass a := by
  change (∑ h : CommonHistory (Ω:=Ω),if (h.1,h.2 i)=(v,a) then
    (1/16:ℝ)*(noiseLaw M (baseOf h.1)).mass h.2 else 0)=_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Prod.mk.injEq]
  have hs (w : Noise (Ω:=Ω)) :
      (∑ u : CanonicalPartnerHistory,if u=v ∧ w i=a then
        (1/16:ℝ)*(noiseLaw M (baseOf u)).mass w else 0)=
      (1/16:ℝ)*(if w i=a then (noiseLaw M (baseOf v)).mass w else 0) := by
    by_cases hw : w i=a <;> simp [hw]
  simp_rw [hs]
  rw [← Finset.mul_sum]
  exact congrArg ((1/16:ℝ)*·) (noise_coordinate M (baseOf v) i a)

private theorem push_comp {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (p : FiniteLaw X) (f : X → Y) (g : Y → Z) :
    (p.push f).push g=p.push (g ∘ f) := by
  apply FiniteLaw.ext
  intro z
  change (∑ y,if g y=z then ∑ x,if f x=y then p.mass x else 0 else 0)=_
  have hd (y : Y) : (if g y=z then ∑ x,if f x=y then p.mass x else 0 else 0)=
      ∑ x,if g y=z then (if f x=y then p.mass x else 0) else 0 := by
    by_cases h : g y=z <;> simp [h]
  simp_rw [hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (y : Y) : (if g y=z then (if f x=y then p.mass x else 0) else 0)=
      if f x=y then (if g (f x)=z then p.mass x else 0) else 0 := by
    by_cases h : f x=y
    · subst y
      simp
    · simp [h]
  simp_rw [he]
  simp [Function.comp_apply]

/-- The shared sixteen-point base returns the actual target/Bell/full-Z
experiment, for BOTH original sources, before selecting any family member. -/
theorem common_base_marginal (d : Bool) :
    (commonLaw M).push (fun h=>rawBase h.1)=actualHistoryLaw d := by
  apply FiniteLaw.ext
  rintro ⟨t,b,⟨u,v⟩⟩
  change (∑ h : CommonHistory (Ω:=Ω),if rawBase h.1=(t,(b,(u,v))) then
    (1/16:ℝ)*(noiseLaw M (baseOf h.1)).mass h.2 else 0)=_
  rw [Fintype.sum_prod_type,actual_history_mass]
  have hs (x : CanonicalPartnerHistory) :
      (∑ w : Noise (Ω:=Ω),if rawBase x=(t,(b,(u,v))) then
        (1/16:ℝ)*(noiseLaw M (baseOf x)).mass w else 0)=
      if rawBase x=(t,(b,(u,v))) then (1/16:ℝ) else 0 := by
    by_cases hx : rawBase x=(t,(b,(u,v)))
    · simp only [if_pos hx]
      rw [← Finset.mul_sum,(noiseLaw M _).total,mul_one]
    · simp [hx]
  simp_rw [hs]
  by_cases huv : u=v
  · subst v
    have he (x : CanonicalPartnerHistory) :
        rawBase x=(t,(b,(u,u))) ↔ x=(t,(b,u)) := by
      rcases x with ⟨s,c,w⟩
      simp [rawBase,baseOf,Prod.mk.injEq,and_assoc]
    simp_rw [he]
    simp
  · have hn (x : CanonicalPartnerHistory) : rawBase x≠(t,(b,(u,v))) := by
      intro he
      have hz := congrArg (fun h : RawHistory=>h.2.2) he
      exact huv ((congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz))
    simp [hn,huv]

theorem common_Bell_Z_marginal (d : Bool) :
    (commonLaw M).push (fun h=>baseOf h.1)=originalBaseLaw d := by
  calc
    _=((commonLaw M).push (fun h=>rawBase h.1)).push Prod.snd := by
      simpa only [Function.comp_def,rawBase] using
        (push_comp (commonLaw M) (fun h=>rawBase h.1) Prod.snd).symm
    _=_ := by rw [common_base_marginal,actual_history_base_law_return]

/-- The common marginal retains TARGET, FULL Bell, FULL Z, and the entire
visible refinement outcome. Right side is the actual target-FIRST experiment. -/
theorem common_actual_target_record_marginal
    (bell : ∀ i,Ω i → BellOutcome) (earlyZ : ∀ i,Ω i → EarlyZOutcome)
    (hc : ∀ i,SharpJointCoarsening (M i) (bell i) (earlyZ i))
    (d : Bool) (i : A) :
    (commonLaw M).push (fun h=>(rawBase h.1,h.2 i))=
      ((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d)).push
        (fun p=>((p.1,tags (bell i) (earlyZ i) p.2),p.2)) := by
  apply FiniteLaw.ext
  rintro ⟨⟨t,b,⟨u,v⟩⟩,a⟩
  have hl : ((commonLaw M).push (fun h=>(rawBase h.1,h.2 i))).mass ((t,(b,(u,v))),a)=
      if u=v then (1/16:ℝ)*(kernel (M i) (b,(u,v))).mass a else 0 := by
    change (∑ h,if (rawBase h.1,h.2 i)=((t,(b,(u,v))),a) then
      (commonLaw M).mass h else 0)=_
    by_cases huv : u=v
    · subst v
      have he (h : CommonHistory (Ω:=Ω)) :
          (rawBase h.1,h.2 i)=((t,(b,(u,u))),a) ↔ (h.1,h.2 i)=((t,(b,u)),a) := by
        rcases h with ⟨⟨s,c,w⟩,noise⟩
        simp [rawBase,baseOf,Prod.mk.injEq,and_assoc]
      simp_rw [he]
      simp only [ite_true]
      exact common_coordinate M i (t,(b,u)) a
    · rw [if_neg huv]
      apply Finset.sum_eq_zero
      intro h _
      have hn : (rawBase h.1,h.2 i)≠((t,(b,(u,v))),a) := by
        intro he
        have hz := congrArg (fun p : RawHistory × Ω i=>p.1.2.2) he
        have hu := congrArg Prod.fst hz
        have hv := congrArg Prod.snd hz
        exact huv (hu.symm.trans hv)
      simp [hn]
  have hr : ((((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d)).push
      (fun p=>((p.1,tags (bell i) (earlyZ i) p.2),p.2))).mass ((t,(b,(u,v))),a))=
      if tags (bell i) (earlyZ i) a=(b,(u,v)) then
        (targetFirstRefinement (M i)).probability (t,a) (preparedPhysical d) else 0 := by
    change (∑ p : Qubit × Ω i,if ((p.1,tags (bell i) (earlyZ i) p.2),p.2)=
      ((t,(b,(u,v))),a) then (targetFirstRefinement (M i)).probability p (preparedPhysical d) else 0)=_
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    rw [Finset.sum_eq_single a]
    · by_cases ha : tags (bell i) (earlyZ i) a=(b,(u,v)) <;>
        simp [ha,Prod.mk.injEq]
    · intro x _ hxa
      simp [Prod.mk.injEq,hxa]
    · simp
  rw [hl,hr]
  by_cases ha : tags (bell i) (earlyZ i) a=(b,(u,v))
  · rw [if_pos ha,actual_target_mass (M i) (bell i) (earlyZ i) (hc i)]
    have hz := congrArg Prod.snd ha
    simp only [tags] at hz
    rw [hz,ha]
    split_ifs <;> ring
  · rw [if_neg ha,kernel_wrong_tags (M i) (bell i) (earlyZ i) (hc i) _ _ ha]
    split_ifs <;> simp

/-- Every free handler of the actual target/Bell/Z/refinement record inherits
the SAME common-history law, without choosing a separate history for i. -/
theorem common_every_handler_return {B : Type*} [Fintype B] [DecidableEq B]
    (bell : ∀ i,Ω i → BellOutcome) (earlyZ : ∀ i,Ω i → EarlyZOutcome)
    (hc : ∀ i,SharpJointCoarsening (M i) (bell i) (earlyZ i))
    (d : Bool) (i : A) (f : RawHistory × Ω i → B) :
    (commonLaw M).push (fun h=>f (rawBase h.1,h.2 i))=
      ((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d)).push
        (fun p=>f ((p.1,tags (bell i) (earlyZ i) p.2),p.2)) := by
  calc
    _=((commonLaw M).push (fun h=>(rawBase h.1,h.2 i))).push f := by
      simpa only [Function.comp_def] using
        (push_comp (commonLaw M) (fun h=>(rawBase h.1,h.2 i)) f).symm
    _=(((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d)).push
        (fun p=>((p.1,tags (bell i) (earlyZ i) p.2),p.2))).push f :=
      congrArg (fun p : FiniteLaw (RawHistory × Ω i)=>p.push f)
        (common_actual_target_record_marginal M bell earlyZ hc d i)
    _=_ := by
      simpa only [Function.comp_def] using
        (push_comp ((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d))
          (fun p=>((p.1,tags (bell i) (earlyZ i) p.2),p.2)) f)

/-- The same common law also returns the instrument performed directly on
the original source, with its full Bell/Z tags and refinement record. -/
theorem common_actual_record_marginal
    (bell : ∀ i,Ω i → BellOutcome) (earlyZ : ∀ i,Ω i → EarlyZOutcome)
    (hc : ∀ i,SharpJointCoarsening (M i) (bell i) (earlyZ i))
    (d : Bool) (i : A) :
    (commonLaw M).push (fun h=>(baseOf h.1,h.2 i))=
      ((M i).outcomeLaw (preparedPhysical d)).push
        (fun a=>(tags (bell i) (earlyZ i) a,a)) := by
  have he := common_every_handler_return M bell earlyZ hc d i
    (fun p : RawHistory × Ω i=>(p.1.2,p.2))
  change (commonLaw M).push (fun h=>(baseOf h.1,h.2 i))=
    ((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d)).push
      (fun p=>(tags (bell i) (earlyZ i) p.2,p.2)) at he
  calc
    _=_ := he
    _=(((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d)).push Prod.snd).push
        (fun a=>(tags (bell i) (earlyZ i) a,a)) := by
      simpa only [Function.comp_def] using
        (push_comp ((targetFirstRefinement (M i)).outcomeLaw (preparedPhysical d))
          Prod.snd (fun a=>(tags (bell i) (earlyZ i) a,a))).symm
    _=_ := by rw [actual_drop_target (M i) (bell i) (earlyZ i) (hc i) d]

/-- All labels supplied by sharp coarsenings agree on every positive common
history; the shared Bell/Z coordinates are earned, rather than only marginal. -/
theorem common_supported_tags
    (bell : ∀ i,Ω i → BellOutcome) (earlyZ : ∀ i,Ω i → EarlyZOutcome)
    (hc : ∀ i,SharpJointCoarsening (M i) (bell i) (earlyZ i))
    (h : CommonSupported M) (i : A) :
    tags (bell i) (earlyZ i) (h.val.2 i)=baseOf h.val.1 := by
  by_contra hn
  have hz := kernel_wrong_tags (M i) (bell i) (earlyZ i) (hc i) _ _ hn
  have hp : (noiseLaw M (baseOf h.val.1)).mass h.val.2=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  have he : (commonLaw M).mass h.val=0 := by simp [commonLaw,hp]
  exact (ne_of_gt h.property) he

/-- Positive-mass same-WHOLE-record histories, on this ONE common carrier.
The actual instrument kernels, including all their intrinsic noise, are fixed
before the target/diary input and are independent of t by construction. -/
theorem common_supported_same_record_split {B : Type*}
    (f : (BellOutcome × Qubit × Noise (Ω:=Ω)) → B) :
    ∃ h₀ h₁ : CommonSupported M,
      f (commonRecord h₀.val)=f (commonRecord h₁.val) ∧ h₀.val.1.1≠h₁.val.1.1 := by
  have hex : ∃ w,0<(noiseLaw M ((0,0),(0,0))).mass w := by
    by_contra hn
    push_neg at hn
    have hs := Finset.sum_nonpos (s:=Finset.univ) (fun w _=>hn w)
    rw [(noiseLaw M ((0,0),(0,0))).total] at hs
    norm_num at hs
  obtain ⟨w,hw⟩ := hex
  have hp (t : Qubit) : 0<(commonLaw M).mass ((t,((0,0),0)),w) := by
    change 0<(1/16:ℝ)*(noiseLaw M ((0,0),(0,0))).mass w
    exact mul_pos (by norm_num) hw
  exact ⟨⟨((0,((0,0),0)),w),hp 0⟩,⟨((1,((0,0),0)),w),hp 1⟩,
    rfl,by change (0:Qubit)≠1; decide⟩

end FiniteFamily
end SixBirdsBH.P3BoundedCommonHistory
