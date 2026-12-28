import SixBirdsBH.Access.Partner.CommonHistory

/-! Canonical binary Bell YES-branch split. Author /root/control_memory_return.
Root made the intended coarse-effect binders explicit and checked the proof.
Only the actual BINARY Bell coarsening Q00 versus I-Q00 is assumed. Its YES
branch is rank one after the full-Z coarsening. An actual positive YES outcome
therefore supplies a same-entire-record target split, even if NO leaks target.
The history is the actual PARTNER-FIRST experiment. No return to the original
untargeted record law, full J_D recognition, all-time or binary/full-Bell
identification is asserted. Existing canonical Sources are unchanged. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3BinaryBellSplit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory
open SixBirdsBH.P3BoundedCommonHistory

def yesEffect (z : EarlyZOutcome) : CMatrix Quad Quad := E ((0,0),z)
def calibrationDensity : Density Quad := baseDensity ((0,0),(0,0))
private theorem calibration_matrix : calibrationDensity.matrix=yesEffect (0,0) := rfl

private theorem yes_idempotent (z : EarlyZOutcome) : yesEffect z*yesEffect z=yesEffect z := by
  change (bellPOVM.effect (0,0) ⊗ₖ (basisState z).matrix)*
    (bellPOVM.effect (0,0) ⊗ₖ (basisState z).matrix)=_
  rw [← Matrix.mul_kronecker_mul,bell_povm_projective,(basisState_hasPureKet z).idempotent]
  rfl

private theorem basis_mul {I : Type*} [Fintype I] [DecidableEq I] (a b : I) :
    (basisState a).matrix*(basisState b).matrix=
      if a=b then (basisState a).matrix else 0 := by
  by_cases h : a=b
  · subst b
    rw [if_pos rfl]
    exact (basisState_hasPureKet a).idempotent
  · ext i j
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,h,eq_comm]

def binaryProjector (q : Bool) : CMatrix Quad Quad :=
  binaryBellPOVM.effect q ⊗ₖ (1 : CMatrix EarlyZOutcome EarlyZOutcome)
def zProjector (z : EarlyZOutcome) : CMatrix Quad Quad :=
  (1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisPOVM EarlyZOutcome).effect z

variable {O Ω K : Type*} [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]
  (M : Instrument Quad O Ω K) (bell : Ω → Bool) (earlyZ : Ω → EarlyZOutcome)
  (hBell : ∀ q,(∑ a,if bell a=q then (∑ k,(M.op a k)ᴴ*M.op a k) else 0)=binaryProjector q)
  (hZ : ∀ z,(∑ a,if earlyZ a=z then (∑ k,(M.op a k)ᴴ*M.op a k) else 0)=zProjector z)

include hBell in
private theorem binary_support (a : Ω) (k : K) :
    M.op a k=M.op a k*binaryProjector (bell a) :=
  instrument_sharp_coarse_right_support M bell binaryProjector
    (fun q=>by simp only [binaryProjector,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,(binaryBellPOVM.positive q).isHermitian.eq])
    (fun q=>by simp only [binaryProjector,← Matrix.mul_kronecker_mul,
      binary_bell_projective,Matrix.one_mul]) hBell a k

include hZ in
private theorem z_support (a : Ω) (k : K) :
    M.op a k=M.op a k*zProjector (earlyZ a) :=
  instrument_sharp_coarse_right_support M earlyZ zProjector
    (fun z=>by simp only [zProjector,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,((basisPOVM EarlyZOutcome).positive z).isHermitian.eq])
    (fun z=>by simp only [zProjector,← Matrix.mul_kronecker_mul,
      basis_povm_projective,Matrix.one_mul]) hZ a k

include hBell hZ in
/-- No full four-outcome Bell premise is used to earn this YES support. -/
theorem yes_kraus_support (a : Ω) (ha : bell a=true) (k : K) :
    M.op a k=M.op a k*yesEffect (earlyZ a) := by
  have hp := binary_support M bell hBell a k
  have hz := z_support M earlyZ hZ a k
  have hs := two_right_supports_product (M.op a k) _ _ hp hz
  simpa only [binaryProjector,zProjector,ha,binaryBellPOVM,ite_true,yesEffect,E,
    SixBirdsBH.Exploration.PartnerHistory.baseEffect,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one] using hs

include hBell hZ in
/-- Actual whole quantum branch on YES; no statement about the NO branch. -/
theorem yes_actual_target_branch (d : Bool) (t : Qubit) (a : Ω) (ha : bell a=true) :
    (targetFirstRefinement M).branch (t,a) (preparedPhysical d).matrix=
      (if (earlyZ a).1=(earlyZ a).2 then (1/16:ℂ) else 0) •
        M.branch a (yesEffect (earlyZ a)) := by
  rw [targetFirstRefinement,Instrument.comp_branch]
  have ht : (partnerLuders.withReference BellOutcome).branch t (preparedPhysical d).matrix=
      globalTarget t*(preparedPhysical d).matrix*globalTarget t := by
    rw [partnerLuders,reference_luders,luders_branch] <;> rfl
  rw [ht]
  have hE : (yesEffect (earlyZ a))ᴴ=yesEffect (earlyZ a) :=
    (baseDensity ((0,0),earlyZ a)).positive.isHermitian.eq
  have hblock : yesEffect (earlyZ a)*(globalTarget t*(preparedPhysical d).matrix*globalTarget t)*
      yesEffect (earlyZ a)=
      (if (earlyZ a).1=(earlyZ a).2 then (1/16:ℂ) else 0) •
        (yesEffect (earlyZ a)*yesEffect (earlyZ a)*yesEffect (earlyZ a)) := by
    rw [yes_idempotent,yes_idempotent]
    simpa only [yesEffect,E,Matrix.mul_assoc] using
      original_target_source_block d t (0,0) (earlyZ a)
  unfold Instrument.branch krausMap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact kraus_block_return _ _ _ _ hE (yes_kraus_support M bell earlyZ hBell hZ a ha k) _ hblock

include hBell hZ in
theorem yes_actual_target_probability (d : Bool) (t : Qubit) (a : Ω) (ha : bell a=true) :
    (targetFirstRefinement M).probability (t,a) (preparedPhysical d)=
      (if (earlyZ a).1=(earlyZ a).2 then (1/16:ℝ) else 0)*
        M.probability a (baseDensity ((0,0),earlyZ a)) := by
  unfold Instrument.probability
  rw [yes_actual_target_branch M bell earlyZ hBell hZ d t a ha,Matrix.trace_smul]
  by_cases hz : (earlyZ a).1=(earlyZ a).2 <;>
    simp [hz,Complex.mul_re,baseDensity_matrix,yesEffect]

private theorem calibration_annihilated (a : Ω)
    (h : ∀ k,M.op a k*calibrationDensity.matrix=0) :
    M.probability a calibrationDensity=0 := by
  simp only [Instrument.probability,Instrument.branch,krausMap,h,Matrix.zero_mul,
    Finset.sum_const_zero,Matrix.trace_zero,Complex.zero_re]

include hBell hZ in
private theorem positive_calibration_labels (a : Ω)
    (hp : 0<M.probability a calibrationDensity) : bell a=true ∧ earlyZ a=(0,0) := by
  have hy : bell a=true := by
    by_contra hn
    have hf : bell a=false := by cases hb : bell a <;> simp_all
    have hno : binaryProjector false*calibrationDensity.matrix=0 := by
      change (((1 : CMatrix BellOutcome BellOutcome)-bellPOVM.effect (0,0)) ⊗ₖ
        (1 : CMatrix EarlyZOutcome EarlyZOutcome))*
          (bellPOVM.effect (0,0) ⊗ₖ (basisState ((0,0):EarlyZOutcome)).matrix)=0
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.one_mul,
        bell_povm_projective,sub_self]
      simp
    have hz : M.probability a calibrationDensity=0 := by
      apply calibration_annihilated M a
      intro k
      calc
        _=(M.op a k*binaryProjector false)*calibrationDensity.matrix := by
          rw [← hf,← binary_support M bell hBell a k]
        _=0 := by rw [Matrix.mul_assoc,hno,Matrix.mul_zero]
    exact (ne_of_gt hp) hz
  have hz : earlyZ a=(0,0) := by
    by_contra hn
    have hno : zProjector (earlyZ a)*calibrationDensity.matrix=0 := by
      change ((1 : CMatrix BellOutcome BellOutcome) ⊗ₖ (basisState (earlyZ a)).matrix)*
        (bellPOVM.effect (0,0) ⊗ₖ (basisState ((0,0):EarlyZOutcome)).matrix)=0
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,basis_mul,if_neg hn]
      simp
    have he : M.probability a calibrationDensity=0 := by
      apply calibration_annihilated M a
      intro k
      calc
        _=(M.op a k*zProjector (earlyZ a))*calibrationDensity.matrix := by
          rw [← z_support M earlyZ hZ a k]
        _=0 := by rw [Matrix.mul_assoc,hno,Matrix.mul_zero]
    exact (ne_of_gt hp) he
  exact ⟨hy,hz⟩

include hBell hZ in
/-- Completeness supplies a positive YES,z00 outcome. Both actual target
values reach that SAME ENTIRE visible outcome, for each original diary d. -/
theorem positive_yes_same_actual_record :
    ∃ a : Ω,bell a=true ∧ earlyZ a=(0,0) ∧ ∀ d : Bool,
      0<(targetFirstRefinement M).probability (0,a) (preparedPhysical d) ∧
      0<(targetFirstRefinement M).probability (1,a) (preparedPhysical d) := by
  have hex : ∃ a,0<M.probability a calibrationDensity := by
    by_contra hn
    push_neg at hn
    have hs := Finset.sum_nonpos (s:=Finset.univ) (fun a _=>hn a)
    rw [M.probability_sum calibrationDensity] at hs
    norm_num at hs
  obtain ⟨a,hp⟩ := hex
  obtain ⟨hy,hz⟩ := positive_calibration_labels M bell earlyZ hBell hZ a hp
  have hpos (d : Bool) (t : Qubit) :
      0<(targetFirstRefinement M).probability (t,a) (preparedPhysical d) := by
    rw [yes_actual_target_probability M bell earlyZ hBell hZ d t a hy,hz]
    change 0<(1/16:ℝ)*M.probability a calibrationDensity
    exact mul_pos (by norm_num) hp
  exact ⟨a,hy,hz,fun d=>⟨hpos d 0,hpos d 1⟩⟩

include hBell hZ in
/-- Unrestricted handlers see the whole a, including every intrinsic noise
coordinate. No half-law on NO or unmeasured-source return is assumed. -/
theorem every_whole_record_target_split {B : Type*} (d : Bool) (f : Ω → B) :
    ∃ h₀ h₁ : {p : Qubit × Ω //
        0<(targetFirstRefinement M).probability p (preparedPhysical d)},
      f h₀.val.2=f h₁.val.2 ∧ h₀.val.1≠h₁.val.1 := by
  obtain ⟨a,_,_,hp⟩ := positive_yes_same_actual_record M bell earlyZ hBell hZ
  obtain ⟨h0,h1⟩ := hp d
  exact ⟨⟨(0,a),h0⟩,⟨(1,a),h1⟩,rfl,by change (0:Qubit)≠1; decide⟩

end SixBirdsBH.P3BinaryBellSplit
