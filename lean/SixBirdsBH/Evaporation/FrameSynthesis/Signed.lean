import SixBirdsBH.Evaporation.FrameSynthesis.Pair

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Evaporation.FrameSynthesis
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.NormalizerFrames
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem phase_parity_hermitian (p : Pauli W)
    (hp : p.phaseIndex.val%2=overlapCount p%2) : p.matrixᴴ=p.matrix := by
  have hev : Even (p.phaseIndex.val+overlapCount p) := Nat.even_iff.mpr (by omega)
  have hs : p.matrix*p.matrix=1 := by
    rw [pauli_square_sign,Even.neg_one_pow hev,one_smul]
  have hi := p.isometry
  change p.matrixᴴ*p.matrix=1 at hi
  have h := congrArg (fun M : CMatrix (Basis W) (Basis W)=>p.matrixᴴ*M) hs
  simpa only [←Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_one] using h.symm

theorem hermitian_iff_phase_parity (p : Pauli W) : p.matrixᴴ=p.matrix ↔
    p.phaseIndex.val%2=overlapCount p%2 :=
  ⟨hermitian_phase_parity p,phase_parity_hermitian p⟩

theorem bitValue_injective : Function.Injective bitValue := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitValue]

theorem pauli_eq_of_binary_phase (p q : Pauli W) (h:p.binary=q.binary)
    (hr:p.phaseIndex=q.phaseIndex) : p=q := by
  apply Pauli.ext_labels hr
  · intro w; apply bitValue_injective
    exact congrArg (fun b : BinaryLabel W=>b.1 w) h
  · intro w; apply bitValue_injective
    exact congrArg (fun b : BinaryLabel W=>b.2 w) h

def rephase (r : Fin 4) (p : Pauli W) : Pauli W := ⟨r,p.x,p.z⟩

theorem rephase_binary (r : Fin 4) (p : Pauli W) : (rephase r p).binary=p.binary := rfl

theorem signed_axis_phase (c : W) (p : Pauli W) (b : Bool)
    (hp:p.matrixᴴ=p.matrix) (hb:p.binary=(inputAxis (b,c)).binary) :
    p.phaseIndex=0 ∨ p.phaseIndex=2 := by
  have he : p=rephase p.phaseIndex (inputAxis (b,c)) :=
    pauli_eq_of_binary_phase p _ hb rfl
  have hv := hermitian_phase_parity p hp
  have ho : overlapCount p=0 := by
    rw [he]
    cases b <;> simp [overlapCount,rephase,inputAxis,inputX,inputZ]
  rw [ho] at hv
  have hr := p.phaseIndex.isLt
  apply or_iff_not_imp_left.mpr
  intro h
  apply Fin.ext
  have hh : p.phaseIndex.val≠0 := by intro hh; apply h; exact Fin.ext hh
  simp only [Nat.zero_mod] at hv
  omega

def signWord (c : W) (r s : Fin 4) : List (CliffordGate W) :=
  (if r=0 then [] else [.single .x c])++(if s=0 then [] else [.single .z c])

theorem signWord_axes (c : W) (r s : Fin 4) (hr:r=0 ∨ r=2) (hs:s=0 ∨ s=2) :
    pauliAfter (signWord c r s) (rephase r (inputZ c))=inputZ c ∧
    pauliAfter (signWord c r s) (rephase s (inputX c))=inputX c := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
  all_goals constructor <;> apply Pauli.ext_labels
  all_goals try {intro w; by_cases hw:w=c <;> simp [signWord,pauliAfter,
    CliffordGate.updatePauli_eq_updateBits,CliffordGate.updateBits,
    SingleClifford.update,rephase,inputZ,inputX,phaseAdd,hw]}
  all_goals apply Fin.ext
  all_goals simp [signWord,pauliAfter,CliffordGate.updatePauli_eq_updateBits,
    CliffordGate.updateBits,SingleClifford.update,rephase,inputZ,inputX,phaseAdd]

theorem pauliAfter_append (a b : List (CliffordGate W)) (p : Pauli W) :
    pauliAfter (a++b) p=pauliAfter b (pauliAfter a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons g a ih => exact ih (g.updatePauli p)

theorem pauliAfter_hermitian (word : List (CliffordGate W)) (p : Pauli W)
    (hp:p.matrixᴴ=p.matrix) : (pauliAfter word p).matrixᴴ=(pauliAfter word p).matrix := by
  rw [←pauliAfter_matrix]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hp,Matrix.mul_assoc]

/-- A single chronological word on the ORIGINAL wires normalizes an arbitrary
signed Hermitian anticommuting pair. Sign correction is earned; no fresh
ancilla or unsigned-frame realization premise occurs. -/
theorem signed_pair_to_zx (c : W) (p q : Pauli W)
    (hp:p.matrixᴴ=p.matrix) (hq:q.matrixᴴ=q.matrix)
    (hpq:labelPairing p.binary q.binary=1) :
    ∃ word : List (CliffordGate W),pauliAfter word p=inputZ c ∧
      pauliAfter word q=inputX c := by
  obtain ⟨a,ha,hb⟩ := binary_pair_to_zx c p.binary q.binary hpq
  let u := pauliAfter a p
  let v := pauliAfter a q
  have hu : u.binary=(inputZ c).binary := by
    rw [←wordBinary_actual,ha]
    exact (inputAxis_binary (true,c)).symm
  have hv : v.binary=(inputX c).binary := by
    rw [←wordBinary_actual,hb]
    exact (inputAxis_binary (false,c)).symm
  have hur : u.phaseIndex=0 ∨ u.phaseIndex=2 :=
    signed_axis_phase c u true (pauliAfter_hermitian a p hp) hu
  have hvr : v.phaseIndex=0 ∨ v.phaseIndex=2 :=
    signed_axis_phase c v false (pauliAfter_hermitian a q hq) hv
  have hue : u=rephase u.phaseIndex (inputZ c) := pauli_eq_of_binary_phase u _ hu rfl
  have hve : v=rephase v.phaseIndex (inputX c) := pauli_eq_of_binary_phase v _ hv rfl
  have hh := signWord_axes c u.phaseIndex v.phaseIndex hur hvr
  refine ⟨a++signWord c u.phaseIndex v.phaseIndex,?_,?_⟩
  · rw [pauliAfter_append]; change pauliAfter _ u=_; rw [hue]; exact hh.1
  · rw [pauliAfter_append]; change pauliAfter _ v=_; rw [hve]; exact hh.2

#print axioms phase_parity_hermitian
#print axioms hermitian_iff_phase_parity
#print axioms signed_axis_phase
#print axioms signWord_axes
#print axioms signed_pair_to_zx
end SixBirdsBH.Evaporation.FrameSynthesis
