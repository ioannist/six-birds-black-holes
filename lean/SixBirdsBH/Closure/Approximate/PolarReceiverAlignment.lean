import SixBirdsBH.Closure.Approximate.PolarReceiverSpectrum
import SixBirdsQGGR.Foundation.BasisEncoding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Align the first-cell polar columns with the named Hole cells. The state
after alignment depends only on the action on the four polar columns. -/
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.PolarReceiverAlignment
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Replica.Scrambling NativeLaw SelectedEntropy127
open SelectedReferenceDefect PolarReceiverSpectrum

private theorem complete_columns {P H : Type*} [Fintype P] [DecidableEq P]
    [Fintype H] [DecidableEq H] (f : P → H) (hf : Function.Injective f)
    (Q : CMatrix H P) (hQ : IsEncoding Q) :
    ∃ U : Matrix.unitaryGroup H ℂ, U.val * basisEncoding f = Q := by
  classical
  let col (i : P) : EuclideanSpace ℂ H := WithLp.toLp 2 (fun p => Q p i)
  have ho : Orthonormal ℂ col := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congrArg (fun M : CMatrix P P => M i j) hQ
    simpa only [col,PiLp.inner_apply,Complex.inner,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.one_apply,starRingEnd_apply,mul_comm] using h
  let e := Equiv.ofInjective f hf
  let v (k : H) : EuclideanSpace ℂ H :=
    if h : k ∈ Set.range f then col (e.symm ⟨k,h⟩) else 0
  have hv : Orthonormal ℂ ((Set.range f).restrict v) := by
    have hfun : (Set.range f).restrict v = col ∘ e.symm := by
      funext k
      change (if h : k.val ∈ Set.range f then col (e.symm ⟨k.val,h⟩) else 0) = col (e.symm k)
      rw [dif_pos k.property]
    rw [hfun]
    exact ho.comp _ e.symm.injective
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  let a := EuclideanSpace.basisFun H ℂ
  refine ⟨⟨a.toBasis.toMatrix b,a.toMatrix_orthonormalBasis_mem_unitary b⟩,?_⟩
  ext k i
  rw [mul_basisEncoding]
  change a.repr (b (f i)) k = _
  rw [hb (f i) (Set.mem_range_self i)]
  simp [a,v,col,e]

private theorem align_columns {P H : Type*} [Fintype P] [DecidableEq P]
    [Fintype H] [DecidableEq H] (f : P → H) (hf : Function.Injective f)
    (Q : CMatrix H P) (hQ : IsEncoding Q) :
    ∃ V : Matrix.unitaryGroup H ℂ, V.val * Q = basisEncoding f := by
  obtain ⟨U,hU⟩ := complete_columns f hf Q hQ
  refine ⟨U⁻¹,?_⟩
  change U.valᴴ * Q = _
  have hunit : U.valᴴ * U.val = 1 := U.property.1
  rw [← hU,← Matrix.mul_assoc,hunit,Matrix.one_mul]

private abbrev FirstRef := Basis (Fin 1) × Basis (Radiation emissionOrder 1)
private abbrev FirstHole := Basis (Hole emissionOrder 1)

/-- In the common emission order the first B cell has rank 0, the
original diary has rank 63, and the first A cell has rank 64. -/
def outgoingB : Radiation emissionOrder 1 := ⟨emissionOrder.symm 0,by simp⟩
def interiorA : Hole emissionOrder 1 := ⟨emissionOrder.symm 64,by simp⟩
def interiorDiary : Hole emissionOrder 1 := ⟨emissionOrder.symm 63,by simp⟩

private theorem output_cells_distinct : interiorA ≠ interiorDiary := by
  intro h
  have hRank := congrArg (fun p : Hole emissionOrder 1 => emissionOrder p.val) h
  simp [interiorA,interiorDiary] at hRank

/-- Put B's bit in A, Ref's bit in the original diary cell, and every
other Hole bit in its declared zero state. -/
def outputBasis (a : FirstRef) : FirstHole := fun p =>
  if p = interiorA then a.2 outgoingB else if p = interiorDiary then a.1 0 else 0

theorem output_basis_injective : Function.Injective outputBasis := by
  intro a b h
  apply Prod.ext
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    have hd := congrFun h interiorDiary
    simpa [outputBasis,output_cells_distinct.symm,hi] using hd
  · funext p
    have hp : p = outgoingB := by
      apply Subtype.ext
      apply emissionOrder.injective
      apply Fin.ext
      have hlt := p.property
      simpa [outgoingB] using (show (emissionOrder p.val).val = 0 by omega)
    have ha := congrFun h interiorA
    simpa [outputBasis,hp] using ha

def namedOutput : CMatrix FirstHole FirstRef := basisEncoding outputBasis

theorem named_output_isometry : IsEncoding namedOutput :=
  basisEncoding_isometry outputBasis output_basis_injective

/-- Every completion with the required column action has the same output
on the occupied Hole columns of this source. -/
private theorem aligned_columns {P H : Type*} [Fintype P] [DecidableEq P]
    [Fintype H] [DecidableEq H] (V : Matrix.unitaryGroup H ℂ)
    (W E : CMatrix H P) (S : CMatrix P P) (hS : IsUnit S)
    (hVE : V.val * (W * S⁻¹) = E) :
    V.val * W = E * S := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [← hVE,← Matrix.mul_assoc V.val W S⁻¹, Matrix.mul_assoc (V.val * W),
    Matrix.nonsing_inv_mul _ hdet,Matrix.mul_one]

private theorem sqrt_transpose_trace {P : Type*} [Fintype P] [DecidableEq P]
    (A : CMatrix P P) (hA : A.PosSemidef) :
    Matrix.trace (CFC.sqrt Aᵀ) = Matrix.trace (CFC.sqrt A) := by
  have ht : CFC.sqrt Aᵀ = (CFC.sqrt A)ᵀ := by
    apply (CFC.sqrt_eq_iff _ _ hA.transpose.nonneg
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).transpose.nonneg).mpr
    rw [← Matrix.transpose_mul,CFC.sqrt_mul_sqrt_self _ hA.nonneg]
  rw [ht,Matrix.trace_transpose]

/-- The ideal Bell-pair/diary output has coefficient matrix
`(1/2) • namedOutput`. This inner product uses the actual aligned state. -/
def alignedOverlap (V : Matrix.unitaryGroup FirstHole ℂ) (Z : CMatrix FirstRef FirstHole) : ℝ :=
  (Matrix.trace (((1/2 : ℝ) • namedOutput)ᴴ * (V.val * Zᵀ))).re

private theorem overlap_of_column_action (V : Matrix.unitaryGroup FirstHole ℂ)
    (Z : CMatrix FirstRef FirstHole) (S : CMatrix FirstRef FirstRef) (hS : IsUnit S)
    (hVE : V.val * (Zᵀ * S⁻¹) = namedOutput) :
    alignedOverlap V Z = (Matrix.trace S).re / 2 := by
  have hE : namedOutputᴴ * namedOutput = 1 := named_output_isometry
  unfold alignedOverlap
  rw [aligned_columns V Zᵀ namedOutput S hS hVE,Matrix.conjTranspose_smul,star_trivial,
    Matrix.smul_mul,← Matrix.mul_assoc namedOutputᴴ, hE,Matrix.one_mul, Matrix.trace_smul,
    Complex.real_smul,Complex.mul_re]
  norm_num
  ring

/-- The aligned result for a specified coefficient matrix of the actual source. -/
theorem first_cell_alignment_given_columns {L : ℕ} (x : History emissionOrder L)
    (Z : CMatrix FirstRef FirstHole)
    (hZ : (receiverJoint x).matrix = IsometricCut.pureMatrix Z)
    (hx : referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1)
      (fun i => Fin.elim0 i) ≤ 1/64) :
    let ρ := (receiverJoint x).marginalRight
    (∃ V : Matrix.unitaryGroup FirstHole ℂ,
      V.val * (Zᵀ * (CFC.sqrt ρ.matrixᵀ)⁻¹) = namedOutput) ∧
    (∀ V : Matrix.unitaryGroup FirstHole ℂ,
      V.val * (Zᵀ * (CFC.sqrt ρ.matrixᵀ)⁻¹) = namedOutput →
        alignedOverlap V Z = (Matrix.trace (CFC.sqrt ρ.matrix)).re / 2 ∧
        1 - referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1)
          (fun i => Fin.elim0 i) / 2 ≤ alignedOverlap V Z) := by
  intro ρ
  have hQ := first_cell_whitened_given_columns x Z hZ hx
  obtain ⟨_,_,hS,hl⟩ := first_cell_polar_spectrum x hx
  let Q := Zᵀ * (CFC.sqrt ρ.matrixᵀ)⁻¹
  refine ⟨align_columns outputBasis output_basis_injective Q hQ,?_⟩
  intro V hV
  have hoverlap := overlap_of_column_action V Z (CFC.sqrt ρ.matrixᵀ) hS hV
  rw [sqrt_transpose_trace ρ.matrix ρ.positive] at hoverlap
  refine ⟨hoverlap,?_⟩
  rw [hoverlap]
  exact hl

/-- There is a Hole-only unitary carrying the actual polar frame to the
named output frame. The trace-root overlap holds for every such completion. -/
theorem first_cell_alignment {L : ℕ} (x : History emissionOrder L)
    (hx : referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1)
      (fun i => Fin.elim0 i) ≤ 1/64) :
    let ρ := (receiverJoint x).marginalRight
    ∃ Z : CMatrix FirstRef FirstHole,
      (receiverJoint x).matrix = IsometricCut.pureMatrix Z ∧
      (∃ V : Matrix.unitaryGroup FirstHole ℂ,
        V.val * (Zᵀ * (CFC.sqrt ρ.matrixᵀ)⁻¹) = namedOutput) ∧
      (∀ V : Matrix.unitaryGroup FirstHole ℂ,
        V.val * (Zᵀ * (CFC.sqrt ρ.matrixᵀ)⁻¹) = namedOutput →
          alignedOverlap V Z = (Matrix.trace (CFC.sqrt ρ.matrix)).re / 2 ∧
          1 - referenceTraceDefect emissionOrder x 1 (physicalCut emissionOrder 1)
            (fun i => Fin.elim0 i) / 2 ≤ alignedOverlap V Z) := by
  obtain ⟨Z,hZ,_,_⟩ := first_cell_whitened_columns x hx
  exact ⟨Z,hZ,first_cell_alignment_given_columns x Z hZ hx⟩

#print axioms output_basis_injective
#print axioms named_output_isometry
#print axioms first_cell_alignment

end SixBirdsBH.Closure.Approximate.PolarReceiverAlignment
