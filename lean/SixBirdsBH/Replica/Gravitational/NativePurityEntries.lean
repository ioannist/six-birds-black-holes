import SixBirdsBH.Replica.Gravitational.NativePurityCone
import SixBirdsBH.Limits.NativeSaturationTime
import SixBirdsBH.Evaporation.FormationPurification

/-! The entry-ring check for the original H/S/T/CX history carrier,
including all active-hole suffixes, both diary preparations, conditioned
formation, its uniform average and its separate Bell purification. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.NativePurityCone
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeSaturationTime SixBirdsBH.Limits.NativeNearestGrid
open scoped Matrix Kronecker

variable {I J : Type*}

theorem Native.one [DecidableEq I] : Native (1 : CMatrix I I) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem Native.mul [Fintype I] {A B : CMatrix I I} (hA : Native A) (hB : Native B) :
    Native (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact entries.sum_mem (fun k _ => entries.mul_mem (hA i k) (hB k j))

theorem Native.adjoint {A : CMatrix I I} (hA : Native A) : Native Aᴴ :=
  fun i j => star_mem (hA j i)

theorem Native.tensor {A : CMatrix I I} {B : CMatrix J J} (hA : Native A) (hB : Native B) :
    Native (A ⊗ₖ B) :=
  fun i j => entries.mul_mem (hA i.1 j.1) (hB i.2 j.2)

theorem Native.reindex {A : CMatrix I I} (hA : Native A) (e : I ≃ J) :
    Native (relocate e A) :=
  fun i j => hA (e.symm i) (e.symm j)

theorem Native.traceOut [Fintype J] {A : CMatrix (I × J) (I × J)} (hA : Native A) :
    Native (partialTraceRight A) :=
  fun i j => entries.sum_mem (fun k _ => hA (i,k) (j,k))

theorem Native.wires {U V : Type*} {A : CMatrix (Basis U) (Basis U)}
    {B : CMatrix (Basis V) (Basis V)} (hA : Native A) (hB : Native B) :
    Native (tensorOnSum A B) :=
  (hA.tensor hB).reindex (sumBasisEquiv U V).symm

theorem hadamard_mem : hadamardCoefficient ∈ entries := by
  have he : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hh := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hadamardCoefficient, ← Complex.ofReal_inv, he]
  exact ⟨⟨0,1/2,by simp [value]; ring⟩,by simp⟩

theorem letter_entries (g : NativeSingle) : Native g.toOne.matrix := by
  have hi : Complex.I ∈ entries := ⟨by simp, by simp⟩
  have ht := entries.mul_mem hadamard_mem (entries.add_mem entries.one_mem hi)
  intro i j
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [NativeSingle.toOne, OneGate.matrix, SingleClifford.matrix, tMatrix,
      hadamard_mem, hi, ht, entries.neg_mem hadamard_mem]

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem native_letter (g : NativeLetter W) : Native g.matrix := by
  cases g with
  | single gate i =>
    exact (((letter_entries gate).reindex unitBasisEquiv.symm).wires Native.one).reindex
      (wireBasisEquiv (singleSplit i))
  | cx p =>
    have h : Native cxMatrix := by
      intro i j
      unfold cxMatrix
      split_ifs <;> simp
    exact ((h.reindex twoBasisEquiv.symm).wires Native.one).reindex
      (wireBasisEquiv (pairSplit p.val.1 p.val.2 p.property))

theorem word_entries (w : List (NativeLetter W)) : Native (nativeListMatrix w) := by
  induction w with
  | nil => exact Native.one
  | cons g w ih => exact ih.mul (native_letter g)

section Preparations
variable [Fintype I] [DecidableEq I]

theorem basis_entries (i : I) : Native (basisState i).matrix := by
  intro j k
  simp only [basisState, Density.pure, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply]
  split_ifs <;> simp

theorem bell_entries [Nonempty I] : Native (bellDensity I).matrix := by
  have hi : (Fintype.card I : ℂ)⁻¹ ∈ entries := by
    simpa using rational ((Fintype.card I : ℚ)⁻¹)
  intro i j
  simp only [bellDensity, Density.pure, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, bellKet]
  split_ifs <;> simp [bellCoefficient_sq,hi]

theorem mixed_entries [Nonempty I] : Native (maximallyMixed I).matrix := by
  have hi : (Fintype.card I : ℂ)⁻¹ ∈ entries := by
    simpa using rational ((Fintype.card I : ℚ)⁻¹)
  intro i j
  simp only [maximallyMixed, Matrix.diagonal_apply]
  split <;> simp [hi]

omit [DecidableEq I] in
theorem formation_entries [Fintype J] [DecidableEq J] [Nonempty J] (ρ : Density I)
    (hρ : Native ρ.matrix) :
    Native (formationAverage (F := J) ρ).matrix ∧
    Native (formationPurified (F := J) ρ).matrix :=
  ⟨hρ.tensor mixed_entries, (hρ.tensor bell_entries).reindex (Equiv.prodAssoc I J J).symm⟩

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z]

theorem classical_entries (d : D → Bool) (f : F → Bool) :
    Native (classicalScheduleInitial (Z:=Z) d f).marginalRight.matrix :=
  ((basis_entries (flagWord (classicalFlags (Z:=Z) d f))).tensor
    (basis_entries (zeroWord (Fin 0)))).traceOut

theorem quantum_entries (f : F → Bool) :
    Native (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight.matrix := by
  have hb : Native (bellWireDensity D).matrix :=
    bell_entries.reindex (sumBasisEquiv D D).symm
  have hc : Native (quantumConditioned (D:=D) (Z:=Z) f).matrix :=
    (hb.tensor (basis_entries (flagWord (formationFlags (Z:=Z) f)))).reindex
      (sumBasisEquiv _ _).symm
  exact ((hc.reindex quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)).traceOut

end Preparations

/-- All prefix lengths, including the empty and terminal cuts, in the
original syntax order. No gate multiplicity or reference is modified. -/
theorem native_cut_cone {n L : ℕ} (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (w : NativeHistory order L depth) (t : ℕ) (ρ : Density (Basis W)) (hρ : Native ρ.matrix) :
    nativePrefixPurity (physicalCut order t) order w t ρ ∈ cone := by
  have hU := word_entries ((nativeSampledSchedule order w).prefixWord t)
  have he : Native (nativePrefixDensity order w t ρ).matrix := (hU.mul hρ).mul hU.adjoint
  exact purity_in_cone _ ((he.reindex (cutBasisEquiv (physicalCut order t))).traceOut)

theorem native_cut_margin [Nonempty W] {n L : ℕ} (order : W ≃ Fin (n+1)) {depth : Fin n → ℕ}
    (w : NativeHistory order L depth) (t r : ℕ) (ρ : Density (Basis W)) (hρ : Native ρ.matrix) :
    let p := nativePrefixPurity (physicalCut order t) order w t ρ
    0 < p ∧ p ≤ 1 ∧ bin r p = nearestGridIndex r (nativeEntropy order w ρ t) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x-p| < δ → bin r x = bin r p := by
  let σ := ((nativePrefixDensity order w t ρ).reindex (cutBasisEquiv (physicalCut order t))).marginalRight
  have hp := purity_pos σ
  have hu := purity_le_one σ
  refine ⟨hp,hu,?_,local_margin hp hu (native_cut_cone order w t ρ hρ) r⟩
  change nearestGridIndex r (bits (purity σ)) = nearestGridIndex r (renyiTwoBits σ)
  rw [renyiTwoBits_eq_purity]
  rfl

#print axioms native_letter
#print axioms word_entries
#print axioms formation_entries
#print axioms classical_entries
#print axioms quantum_entries
#print axioms native_cut_cone
#print axioms native_cut_margin

end SixBirdsBH.Replica.Gravitational.NativePurityCone
