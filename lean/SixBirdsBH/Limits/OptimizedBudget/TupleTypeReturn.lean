import SixBirdsBH.Limits.OptimizedBudget.OriginalTupleReturn
import SixBirdsBH.Limits.OptimizedBudget.TupleTypeFibers
import SixBirdsBH.Limits.OptimizedBudget.TupleEnvelopeLimit

/-! Exact finite normalization of the ORIGINAL concrete tuple-type failure bound.
Target/image cardinalities and constant projection fibers are earned by the
actual histogram construction. Actual mixed Gram carriers are nonempty at
precisely the physical marked-site hypotheses already used by OriginalTupleReturn.
No moment, variance, fiber, target-success or probability bound is an input to
the original physical endpoints. No asymptotic assertion is made here. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.TupleTypeReturn
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.NormalizerFrames SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical
open TupleSupport TupleWalsh TupleCorrectionKernels TuplePairJoint TupleMoments TupleTypeFibers
open TupleEnvelopeLimit
variable {W : Type*} [Fintype W] [DecidableEq W] {ell : ℕ}

def projectionCard (B : Finset (RowTuple W ell)) (s : ℕ)
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) : ℝ := (projectionImage B L).card

private theorem projection_card_pos (B : Finset (RowTuple W ell)) (hB : B.Nonempty)
    (s : ℕ) (L : Matrix (Fin s) (Fin ell) (ZMod 2)) : 0 < projectionCard B s L := by
  unfold projectionCard projectionImage
  exact_mod_cast Finset.card_pos.mpr (hB.image (TupleWalsh.projection L))

private theorem sqrt_energy (M p r : ℝ) :
    Real.sqrt ((M^2/p)*(M^2/r))=M^2/Real.sqrt (p*r) := by
  calc
    _=Real.sqrt ((M^2)^2/(p*r)) := by congr 1; ring
    _=_ := by rw [Real.sqrt_div (sq_nonneg (M^2)),Real.sqrt_sq (sq_nonneg M)]

/-- Exact algebra, not an upper bound: all count energies are replaced by
independently earned constant-fiber identities. Every finite K and H remains. -/
private theorem normalized_walsh_identity (R A : ℝ) (B : Finset (RowTuple W ell))
    (D : Submodule (ZMod 2) (Coeff ell) → ℝ)
    (hR : 0 < R) (hA : 0 < A) (hB : B.Nonempty) (hD : ∀K,0 < D K)
    (hE : ∀s (L : Matrix (Fin s) (Fin ell) (ZMod 2)),
      fiberEnergy B L=(B.card : ℝ)^2/projectionCard B s L) :
    (walshSecondEnvelope R B.card A B D-(R^ell*(B.card : ℝ)/A)^2)/
      (R^ell*(B.card : ℝ)/A)^2=
      factoredEnvelope ell ((4 : ℝ)^Fintype.card W) R B.card A D (projectionCard B) := by
  let M : ℝ := B.card
  let E : ℝ := ∑H∈(Finset.univ : Finset (CoefficientMatrix ell)).erase 0,
    Real.sqrt (((4 : ℝ)^Fintype.card W)^H.rank)/
      Real.sqrt (projectionCard B H.rank (rankFactor H).left*projectionCard B H.rank (rankFactor H).right)
  have hM : 0 < M := by
    dsimp only [M]
    exact_mod_cast Finset.card_pos.mpr hB
  have hP := projection_card_pos B hB
  have hnum : walshNumerator B=M^2*(1+E) := by
    unfold walshNumerator
    simp_rw [hE,sqrt_energy]
    have ht (H : CoefficientMatrix ell) :
        Real.sqrt (((4 : ℝ)^Fintype.card W)^H.rank)*
          ((B.card : ℝ)^2/Real.sqrt (projectionCard B H.rank (rankFactor H).left*
            projectionCard B H.rank (rankFactor H).right))=
        M^2*(Real.sqrt (((4 : ℝ)^Fintype.card W)^H.rank)/
          Real.sqrt (projectionCard B H.rank (rankFactor H).left*projectionCard B H.rank (rankFactor H).right)) := by
      dsimp only [M]
      ring
    simp_rw [ht]
    rw [←Finset.mul_sum]
    dsimp only [E,M]
    ring
  have hmid : A^2/(R^ell*M^2)*
      (∑K∈middleKernels ell,R^quotientRank K*(fiberEnergy B (kernelProjection K)/D K))=
      ∑K∈middleKernels ell,A^2*R^quotientRank K/
        (R^ell*D K*projectionCard B (Module.finrank (ZMod 2) K) (kernelProjection K)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K hK
    rw [hE]
    dsimp only [M]
    field_simp [ne_of_gt hR,ne_of_gt hM,ne_of_gt (hD K),
      ne_of_gt (hP _ (kernelProjection K))]
    <;> ring
  have hraw : (walshSecondEnvelope R B.card A B D-(R^ell*(B.card : ℝ)/A)^2)/
      (R^ell*(B.card : ℝ)/A)^2=
      A/(R^ell*M)+A^2/(R^ell*M^2)*
        (∑K∈middleKernels ell,R^quotientRank K*(fiberEnergy B (kernelProjection K)/D K))+
      fullFactor ell A (D ⊥)*(1+E)-1 := by
    unfold walshSecondEnvelope
    rw [hnum]
    unfold fullFactor
    change (R^ell*(M/A+_+R^ell*((M^2*(1+E)/(2 : ℝ)^(ell^2))/D ⊥))-(R^ell*M/A)^2)/
      (R^ell*M/A)^2=_
    field_simp [ne_of_gt hR,ne_of_gt hA,ne_of_gt hM,ne_of_gt (hD ⊥),
      pow_ne_zero (ell^2) (by norm_num : (2 : ℝ)≠0)]
    <;> ring
  rw [hraw,hmid]
  change _=A/(R^ell*M)+_+(fullFactor ell A (D ⊥)-1)+fullFactor ell A (D ⊥)*E
  ring

private def axisRead (a : Bool×W) : BinaryLabel W →ₗ[ZMod 2] ZMod 2 where
  toFun v := if a.1 then v.2 a.2 else v.1 a.2
  map_add' v w := by cases a.1 <;> rfl
  map_smul' c v := by cases a.1 <;> rfl

private theorem axes_independent {r : ℕ} (a : Fin r ↪ Bool×W) :
    LinearIndependent (ZMod 2) (fun i=>axisLabel (a i)) := by
  have he (i j : Fin r) : axisRead (a i) (axisLabel (a j))=if i=j then 1 else 0 := by
    rcases h1 : a i with ⟨bi,wi⟩
    rcases h2 : a j with ⟨bj,wj⟩
    have hinj : (bi,wi)=(bj,wj) ↔ i=j := by simpa only [←h1,←h2] using a.injective.eq_iff
    cases bi <;> cases bj <;>
      simp [axisRead,axisLabel,xLabel,zLabel,Pi.single_apply,←hinj,Prod.mk.injEq,eq_comm]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hh := congrArg (fun v : BinaryLabel W=>axisRead (a i) v) hc
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  simp_rw [he] at hh
  simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] using hh

private theorem mixedSlot_injective (m r : ℕ) : Function.Injective (mixedSlot m r) := by
  intro i
  refine Fin.addCases (fun i=>?_) (fun a=>?_) i
  · intro j
    refine Fin.addCases (fun j=>?_) (fun b=>?_) j
    · intro h
      apply congrArg (fun x : Fin (2*m)=>x.castAdd r)
      apply (hyperbolicIndex m).injective
      have hs := h
      simp only [mixedSlot,Fin.addCases_left] at hs
      apply Prod.ext
      · exact congrArg (fun p : Bool×Fin (m+r)=>p.1) hs
      · apply Fin.ext
        exact congrArg (fun p : Bool×Fin (m+r)=>p.2.val) hs
    · intro h
      simp only [mixedSlot,Fin.addCases_left,Fin.addCases_right] at h
      have hs := congrArg (fun p : Bool×Fin (m+r)=>p.2.val) h
      change ((hyperbolicIndex m i).2).val=m+b.val at hs
      have hi := ((hyperbolicIndex m i).2).isLt
      omega
  · intro j
    refine Fin.addCases (fun j=>?_) (fun b=>?_) j
    · intro h
      simp only [mixedSlot,Fin.addCases_left,Fin.addCases_right] at h
      have hs := congrArg (fun p : Bool×Fin (m+r)=>p.2.val) h
      change m+a.val=((hyperbolicIndex m j).2).val at hs
      have hj := ((hyperbolicIndex m j).2).isLt
      omega
    · intro h
      apply Fin.ext
      simp only [mixedSlot,Fin.addCases_left,Fin.addCases_right] at h
      have hs := congrArg (fun p : Bool×Fin (m+r)=>p.2.val) h
      change m+a.val=m+b.val at hs
      change 2*m+a.val=2*m+b.val
      omega

private theorem mixedSlot_gram (m r : ℕ) (i j : Fin (2*m+r)) :
    axisGram (mixedSlot m r i) (mixedSlot m r j)=mixedGram m r i j := by
  refine Fin.addCases (fun i=>?_) (fun a=>?_) i
  · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
    · simp [mixedSlot,mixedGram,hyperbolicGram,axisGram]
    · have hn : (hyperbolicIndex m i).2.castAdd r≠Fin.natAdd m b := by
        intro h
        have hh := congrArg Fin.val h
        have hi := ((hyperbolicIndex m i).2).isLt
        change ((hyperbolicIndex m i).2).val=m+b.val at hh
        omega
      simp [mixedSlot,mixedGram,axisGram,hn]
  · refine Fin.addCases (fun j=>?_) (fun b=>?_) j
    · have hn : Fin.natAdd m a≠(hyperbolicIndex m j).2.castAdd r := by
        intro h
        have hh := congrArg Fin.val h
        have hj := ((hyperbolicIndex m j).2).isLt
        change m+a.val=((hyperbolicIndex m j).2).val at hh
        omega
      simp [mixedSlot,mixedGram,axisGram,hn]
    · simp [mixedSlot,mixedGram,axisGram]

/-- Positive ACTUAL mixed carrier at m+r physical sites; no spurious
2m+r<=N restriction from a coarse arbitrary-Gram bound is introduced. -/
private theorem mixed_card_pos (m r : ℕ) (sites : Fin (m+r) ↪ W) :
    (0 : ℝ) < Fintype.card (GramTuple W (2*m+r) (mixedGram m r)) := by
  let a : Fin (2*m+r) ↪ Bool×W :=
    ⟨fun i=>((mixedSlot m r i).1,sites (mixedSlot m r i).2),by
      intro i j h
      apply mixedSlot_injective m r
      exact Prod.ext (congrArg (fun p : Bool×W=>p.1) h)
        (sites.injective (congrArg (fun p : Bool×W=>p.2) h))⟩
  let p : GramTuple W (2*m+r) (mixedGram m r) := ⟨fun i=>axisLabel (a i),axes_independent a,by
    intro i j
    change labelPairing (axisLabel (a i)) (axisLabel (a j))=_
    rw [inputAxis_pairing]
    change axisGram ((mixedSlot m r i).1,sites (mixedSlot m r i).2)
      ((mixedSlot m r j).1,sites (mixedSlot m r j).2)=_
    simpa only [axisGram,sites.injective.eq_iff] using mixedSlot_gram m r i j⟩
  letI : Nonempty (GramTuple W (2*m+r) (mixedGram m r)) := ⟨p⟩
  exact_mod_cast Fintype.card_pos

private theorem isotropic_card_pos (r : ℕ) (sites : Fin r ↪ W) :
    (0 : ℝ) < Fintype.card (GramTuple W r (isotropicGram r)) := by
  let a : Fin r ↪ Bool×W := ⟨fun i=>(true,sites i),by
    intro i j h
    exact sites.injective (congrArg Prod.snd h)⟩
  let p : GramTuple W r (isotropicGram r) := ⟨fun i=>axisLabel (a i),axes_independent a,by
    intro i j
    change labelPairing (axisLabel (a i)) (axisLabel (a j))=_
    rw [inputAxis_pairing]
    simp [a,axisGram,isotropicGram]⟩
  letI : Nonempty (GramTuple W r (isotropicGram r)) := ⟨p⟩
  exact_mod_cast Fintype.card_pos

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {m n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

private theorem rank_le (ell : ℕ) (K : Submodule (ZMod 2) (Coeff ell)) : quotientRank K ≤ ell := by
  have h := quotientRank_add_kernel_finrank K
  omega

private def markedSites {a : ℕ} (ha : a ≤ n+1) : Fin a ↪ ClassicalWires D F Z :=
  (Fin.castLEEmb ha).trans order.symm.toEmbedding

def classicalTypeEnvelope (m : ℕ) (I : Finset (ClassicalWires D F Z)) (b : ℕ) : ℝ :=
  factoredEnvelope m ((4 : ℝ)^Fintype.card (ClassicalWires D F Z)) ((2 : ℝ)^Fintype.card Z)
    (classicalSet m I b).card (Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m)))
    (classicalOrbitCard (D:=D) (F:=F) (Z:=Z)) (projectionCard (classicalSet m I b))

def quantumTypeEnvelope (m : ℕ) (I : Finset (ClassicalWires D F Z)) (b : ℕ) : ℝ :=
  factoredEnvelope (2*m) ((4 : ℝ)^Fintype.card (ClassicalWires D F Z)) ((2 : ℝ)^Fintype.card Z)
    (quantumSet m I b).card (Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)))
    (coherentOrbitCard (D:=D) (F:=F) (Z:=Z)) (projectionCard (quantumSet m I b))

include order

private theorem classical_normalization (hm : 0 < m) (hsize : m+m ≤ n+1)
    (I : Finset (ClassicalWires D F Z)) (b : ℕ) (hb : 4^m-1 ≤ b) (hbh : b ≤ I.card) :
    (classicalWalshEnvelope (TupleType.classicalTarget m I b)-
      (classicalMean (TupleType.classicalTarget m I b))^2)/
      (classicalMean (TupleType.classicalTarget m I b))^2=classicalTypeEnvelope m I b := by
  have hB := TupleType.classical_target_nonempty m hm I b hb hbh
  have hraw : rawTarget (TupleType.classicalTarget m I b)=classicalSet m I b := rfl
  have hc : (classicalSet m I b).card=(TupleType.classicalTarget m I b).card := rawTarget_card _
  have hBR : (classicalSet m I b).Nonempty := by rw [←hraw]; exact hB.image Subtype.val
  have hA : (0 : ℝ) < Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m)) :=
    isotropic_card_pos m (markedSites (order:=order) (by omega))
  have hD (K : Submodule (ZMod 2) (Coeff m)) :
      0 < classicalOrbitCard (D:=D) (F:=F) (Z:=Z) K := by
    have hr := rank_le m K
    exact isotropic_card_pos (m+quotientRank K) (markedSites (order:=order) (by omega))
  have he := normalized_walsh_identity ((2 : ℝ)^Fintype.card Z) _ (classicalSet m I b)
    (classicalOrbitCard (D:=D) (F:=F) (Z:=Z)) (by positivity) hA hBR hD
    (fun s L=>classical_fiber_energy m hm I b hb hbh L)
  simpa only [classicalWalshEnvelope,classicalMean,classicalTypeEnvelope,hraw,hc,Nat.cast_pow,Nat.cast_ofNat,←Nat.card_eq_fintype_card] using he

private theorem quantum_normalization (hm : 0 < m) (hsize : m+2*m ≤ n+1)
    (I : Finset (ClassicalWires D F Z)) (b : ℕ) (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ I.card) :
    (coherentWalshEnvelope (TupleType.quantumTarget m I b)-
      (coherentMean (TupleType.quantumTarget m I b))^2)/
      (coherentMean (TupleType.quantumTarget m I b))^2=quantumTypeEnvelope m I b := by
  have hB := TupleType.quantum_target_nonempty m hm I b hb hbh
  have hraw : rawTarget (TupleType.quantumTarget m I b)=quantumSet m I b := rfl
  have hc : (quantumSet m I b).card=(TupleType.quantumTarget m I b).card := rawTarget_card _
  have hBR : (quantumSet m I b).Nonempty := by rw [←hraw]; exact hB.image Subtype.val
  have hA : (0 : ℝ) < Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)) := by
    obtain ⟨p,hp⟩ := hB
    letI : Nonempty (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)) := ⟨p⟩
    exact_mod_cast Fintype.card_pos
  have hD (K : Submodule (ZMod 2) (Coeff (2*m))) :
      0 < coherentOrbitCard (D:=D) (F:=F) (Z:=Z) K := by
    have hr := rank_le (2*m) K
    exact mixed_card_pos m (quotientRank K) (markedSites (order:=order) (by omega))
  have he := normalized_walsh_identity ((2 : ℝ)^Fintype.card Z) _ (quantumSet m I b)
    (coherentOrbitCard (D:=D) (F:=F) (Z:=Z)) (by positivity) hA hBR hD
    (fun s L=>quantum_fiber_energy m hm I b hb hbh L)
  simpa only [coherentWalshEnvelope,coherentMean,quantumTypeEnvelope,hraw,hc,Nat.cast_pow,Nat.cast_ofNat,←Nat.card_eq_fintype_card] using he

/-- Actual original classical type failure, with ALL earned fibers and orbit
cards now in the finite factorized scalar formula used by TupleEnvelopeLimit. -/
theorem original_classical_type_factorized (e : D≃Fin m) (hm : 0 < m) (hsize : m+m ≤ n+1)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ (interiorSet (order:=order) c).card) :
    eventMass (scheduleLaw (order:=order)) (fun x=>b < descriptiveBudget (sampledSchedule x.1 x.2) c) ≤ classicalTypeEnvelope m (interiorSet (order:=order) c) b := by
  rw [←classical_normalization (order:=order) hm hsize _ b hb hbh]
  exact OriginalTupleReturn.original_classical_type_failure e hm hsize c hc b hb hbh

theorem original_operational_type_factorized (e : D≃Fin m) (hm : 0 < m) (hsize : m+m ≤ n+1)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ (interiorSet (order:=order) c).card) :
    eventMass (scheduleLaw (order:=order)) (fun x=>b < operationalBudget (sampledSchedule x.1 x.2) c) ≤ classicalTypeEnvelope m (interiorSet (order:=order) c) b := by
  simpa only [classical_budgets_equal] using original_classical_type_factorized e hm hsize c hc b hb hbh

/-- Actual original quantum type failure. The finite size premise remains
m+2m<=N, not the unnecessarily stronger 4m<=N coarse-cardinality condition. -/
theorem original_coherent_type_factorized (e : D≃Fin m) (hm : 0 < m) (hsize : m+2*m ≤ n+1)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ (interiorSet (order:=order) c).card) :
    eventMass (scheduleLaw (order:=order)) (fun x=>b < coherentBudget (sampledSchedule x.1 x.2) c) ≤ quantumTypeEnvelope m (interiorSet (order:=order) c) b := by
  rw [←quantum_normalization (order:=order) hm hsize _ b hb hbh]
  exact OriginalTupleReturn.original_coherent_type_failure e hm hsize c hc b hb hbh

end SixBirdsBH.Limits.OptimizedBudget.TupleTypeReturn
