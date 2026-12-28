import SixBirdsBH.Closure.Smoothness.NormalFluxProgramme
import SixBirdsBH.Access.ThermalCoolingHeralded
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

noncomputable section
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator CStarAlgebra
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Scrambling

namespace SixBirdsBH.Closure.Smoothness.NormalFlux

private abbrev CellObservable := Matrix Qubit Qubit ℂ
private abbrev CellOperator := CStarMatrix Qubit Qubit ℂ

private lemma sum_qubit_diagonal : ∑ i : Qubit, (Matrix.single i i 1 : CellObservable) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two]

private lemma cp_matrix_unit_gram {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (M : CellOperator →CP D) :
    ∃ B : CStarMatrix Qubit Qubit D, ∀ i j,
      M (CStarMatrix.ofMatrix (Matrix.single i j 1)) = ∑ k, star (B k i) * B k j := by
  let T : CStarMatrix Qubit Qubit CellOperator := CStarMatrix.ofMatrix
    (fun k i => if k = 0 then CStarMatrix.ofMatrix (Matrix.single 0 i 1) else 0)
  have hT (i j : Qubit) : (star T * T) i j = CStarMatrix.ofMatrix (Matrix.single i j 1) := by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single (0 : Qubit)]
    · change CStarMatrix.ofMatrix (star (Matrix.single 0 i 1) * Matrix.single 0 j 1) = _
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
    · intro k _ hk
      simp [T, CStarMatrix.star_eq_conjTranspose, hk]
    · simp
  let H := (star T * T).map M
  have hH : 0 ≤ H := M.map_cstarMatrix_nonneg _ (star_mul_self_nonneg T)
  let B := CFC.sqrt H
  have hB : star B * B = H := by
    rw [(CFC.sqrt_nonneg H).star_eq]
    exact CFC.sqrt_mul_sqrt_self H
  refine ⟨B, fun i j => ?_⟩
  have h := congrArg (fun (Z : CStarMatrix Qubit Qubit D) => Z i j) hB
  change (star B * B) i j = M ((star T * T) i j) at h
  rw [hT i j] at h
  simpa only [CStarMatrix.mul_apply, CStarMatrix.star_eq_conjTranspose,
    CStarMatrix.conjTranspose_apply] using h.symm

private lemma cp_block_quadratic {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (C : CellOperator →CP A)
    (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ)
    (hY : Y.PosSemidef) (v : Qubit × Qubit → A) :
    0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
      star (v p) * C (CStarMatrix.ofMatrix (fun a b => Y (p,a) (q,b))) * v q := by
  let block (X : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ) :
      CStarMatrix (Qubit × Qubit) (Qubit × Qubit) CellOperator :=
    CStarMatrix.ofMatrix fun p q => CStarMatrix.ofMatrix fun a b => X (p,a) (q,b)
  have hblock : 0 ≤ block Y := by
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
    have h : block Y = star (block S) * block S := by
      apply CStarMatrix.ext
      intro p q
      apply CStarMatrix.ext
      intro a b
      rw [CStarMatrix.mul_apply]
      change Y (p,a) (q,b) = ∑ r : Qubit × Qubit, ∑ t : Qubit,
        star (S (r,t) (p,a)) * S (r,t) (q,b)
      rw [hS, Matrix.mul_apply, Fintype.sum_prod_type]
      rfl
    rw [h]
    exact star_mul_self_nonneg _
  let H := (block Y).map C
  have hH : 0 ≤ H := C.map_cstarMatrix_nonneg _ hblock
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH
  have hEntry (p q : Qubit × Qubit) :
      C (CStarMatrix.ofMatrix (fun a b => Y (p,a) (q,b))) = ∑ r, star (S r p) * S r q := by
    exact congrArg (fun (Z : CStarMatrix (Qubit × Qubit) (Qubit × Qubit) A) => Z p q) hS
  let w (r : Qubit × Qubit) := ∑ q, S r q * v q
  calc
    0 ≤ ∑ r, star (w r) * w r := Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
    _ = _ := by
      simp_rw [hEntry, w, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]

private theorem completed_memory_with_block_test
    {A D : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι : D →⋆ₐ[ℂ] A) (R : CellObservable →⋆ₐ[ℂ] A)
    (M : CellOperator →CP D) (hM1 : M 1 = 1)
    (C : CellObservable →ₗ[ℂ] A) (hC1 : C 1 = 1)
    (hDR : ∀ x y, Commute (ι x) (R y))
    (hDC : ∀ x y, Commute (ι x) (C y))
    (hRC : ∀ x y, Commute (R x) (C y))
    (hC4 : ∀ (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ),
      Y.PosSemidef → ∀ v : Qubit × Qubit → A,
        0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          star (v p) * C (Matrix.of fun a b => Y (p,a) (q,b)) * v q)
    (e : ℝ) (he : e ≤ 1 / 64000) :
    let held := (ω (∑ a : Qubit, ∑ b : Qubit,
      (2 : ℂ)⁻¹ • (ι (M (CStarMatrix.ofMatrix (Matrix.single a b 1))) *
        R (Matrix.single a b 1)))).re
    let field := nfDecoderBellOverlap ω R C
    held + field ≤ 3 / 2 ∧
      (1 - e ≤ held → 63999 / 64000 ≤ held ∧ field ≤ 1 / 2 + e ∧ field ≤ 32001 / 64000) := by
  intro held field
  obtain ⟨B, hB⟩ := cp_matrix_unit_gram M
  let T (a b : Qubit) : A := ι (M (CStarMatrix.ofMatrix (Matrix.single a b 1)))
  let E (p q : Qubit × Qubit) : A := T p.1 q.1 * R (Matrix.single p.2 q.2 1)
  let V (k : Qubit) (p : Qubit × Qubit) : A := ι (B k p.1) * R (Matrix.single 0 p.2 1)
  have hE (p q : Qubit × Qubit) : E p q = ∑ k, star (V k p) * V k q := by
    simp only [E, T, hB, map_sum, Finset.sum_mul, V, star_mul, ← map_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hR : star (Matrix.single (0 : Qubit) p.2 (1 : ℂ)) * Matrix.single 0 q.2 1 =
        Matrix.single p.2 q.2 1 := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
    rw [← hR, map_mul, map_mul]
    let b := R (star (Matrix.single (0 : Qubit) p.2 (1 : ℂ)))
    let c := ι (star (B k p.1))
    let d := ι (B k q.1)
    let f := R (Matrix.single (0 : Qubit) q.2 (1 : ℂ))
    change (c * d) * (b * f) = (b * c) * (d * f)
    have hcd : Commute (c * d) b := (hDR _ _).mul_left (hDR _ _)
    rw [← mul_assoc, hcd.eq]
    simp only [mul_assoc]
  have hVc (k : Qubit) (p : Qubit × Qubit) (Y : CellObservable) : Commute (V k p) (C Y) :=
    (hDC _ _).mul_left (hRC _ _)
  let block (p q : Qubit × Qubit) : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] CellObservable :=
    { toFun := fun X => Matrix.of fun a b => X (nfTripleIdx (p,a)) (nfTripleIdx (q,b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] A :=
    ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit, (LinearMap.mulLeft ℂ (E p q)).comp (C.comp (block p q))
  have hΦ X : Φ X = ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit, E p q * C (block p q X) := by
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have hpos (X : Matrix (Fin 8) (Fin 8) ℂ) (hX : X.PosSemidef) : 0 ≤ Φ X := by
    rw [hΦ]
    simp_rw [hE, Finset.sum_mul]
    let F (p q : Qubit × Qubit) (k : Qubit) := star (V k p) * V k q * C (block p q X)
    change 0 ≤ ∑ p, ∑ q, ∑ k, F p q k
    have hswap : (∑ p, ∑ q, ∑ k, F p q k) = ∑ k, ∑ p, ∑ q, F p q k := by
      calc
        _ = ∑ p, ∑ k, ∑ q, F p q k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    apply Finset.sum_nonneg
    intro k _
    have h := hC4 (X.submatrix nfTripleIdx nfTripleIdx) (hX.submatrix nfTripleIdx) (V k)
    convert h using 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only [F]
    rw [mul_assoc, (hVc k q _).eq, ← mul_assoc]
    rfl
  have hT1 : ∑ i : Qubit, T i i = 1 := by
    simp only [T, ← map_sum]
    have h : ∑ i : Qubit, CStarMatrix.ofMatrix (Matrix.single i i 1 : CellObservable) = 1 :=
      sum_qubit_diagonal
    rw [h, hM1, map_one]
  have hR1 : ∑ i : Qubit, R (Matrix.single i i 1) = 1 := by
    rw [← map_sum, sum_qubit_diagonal, map_one]
  have hΦ1 : Φ 1 = 1 := by
    have hb (p q : Qubit × Qubit) : block p q 1 = if p = q then 1 else 0 := by
      ext i j
      change (1 : Matrix (Fin 8) (Fin 8) ℂ) (nfTripleIdx (p,i)) (nfTripleIdx (q,j)) = _
      by_cases hp : p = q <;> simp [Matrix.one_apply, hp]
    rw [hΦ]
    have hrow (p : Qubit × Qubit) : (∑ q, E p q * C (block p q 1)) = E p p := by
      rw [Finset.sum_eq_single p]
      · simp [hb, hC1]
      · intro q _ hn
        simp [hb, hn.symm]
      · simp
    simp_rw [hrow]
    simp only [E, Fintype.sum_prod_type, ← Finset.mul_sum, hR1, mul_one, hT1]
  have hΦheld : Φ infallProjector = ∑ a : Qubit, ∑ b : Qubit,
      (2 : ℂ)⁻¹ • E (a,a) (b,b) := by
    have hb (p q : Qubit × Qubit) : block p q infallProjector =
        (if p.1 = p.2 ∧ q.1 = q.2 then (2 : ℂ)⁻¹ else 0) • (1 : CellObservable) := by
      rcases p with ⟨p1,p2⟩
      rcases q with ⟨q1,q2⟩
      ext a b
      simp only [block, LinearMap.coe_mk, AddHom.coe_mk, infallProjector, nfTripleIdx, relocate,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.kronecker_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, bell_density_entry]
      split_ifs <;> simp
    rw [hΦ]
    simp_rw [hb, map_smul, hC1, mul_smul_comm, mul_one]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, zero_smul, add_zero,
      zero_add, Fin.reduceEq, and_false, false_and, and_self]
  have hΦfield : Φ exteriorProjector = ∑ a : Qubit, ∑ b : Qubit,
      (2 : ℂ)⁻¹ • (R (Matrix.single a b 1) * C (Matrix.single a b 1)) := by
    have hb (p q : Qubit × Qubit) : block p q exteriorProjector =
        if p.1 = q.1 then (2 : ℂ)⁻¹ • Matrix.single p.2 q.2 (1 : ℂ) else 0 := by
      rcases p with ⟨p1,p2⟩
      rcases q with ⟨q1,q2⟩
      ext a b
      simp only [block, LinearMap.coe_mk, AddHom.coe_mk, exteriorProjector, nfTripleIdx, relocate,
        Equiv.trans_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_apply,
        Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply, bell_density_entry]
      by_cases h : p1 = q1
      · subst q1
        simp only [↓reduceIte, one_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        by_cases hab : p2 = a ∧ q2 = b
        · rcases hab with ⟨rfl,rfl⟩
          simp
        · rw [if_neg hab, if_neg (fun ⟨hp,hq⟩ => hab ⟨hp,hq⟩), mul_zero]
      · simp [h]
    rw [hΦ]
    simp_rw [hb, Fintype.sum_prod_type]
    have hcollapse (m a : Qubit) :
        (∑ n : Qubit, ∑ b : Qubit, E (m,a) (n,b) *
          C (if m = n then (2 : ℂ)⁻¹ • Matrix.single a b 1 else 0)) =
          ∑ b : Qubit, E (m,a) (m,b) * ((2 : ℂ)⁻¹ • C (Matrix.single a b 1)) := by
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, map_smul]
      · intro n _ hn
        simp [hn.symm]
      · simp
    simp_rw [hcollapse, E, mul_smul_comm, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum, ← Finset.sum_mul, hT1, one_mul]
  have hgap := ω.map_nonneg (hpos _ bell_gap_positive)
  rw [map_sub, map_smul, hΦ1, bellSum, map_add, hΦheld, hΦfield, map_sub, map_smul, hω, map_add] at hgap
  have hre := (Complex.nonneg_iff.mp hgap).1
  rw [Complex.sub_re, Complex.add_re, smul_eq_mul, mul_one] at hre
  change 0 ≤ (3 / 2 : ℂ).re - (held + field) at hre
  norm_num [Complex.div_re] at hre
  exact ⟨by linarith, fun hHeld => ⟨by linarith, by linarith, by linarith⟩⟩

/-- The held-memory and decoder Bell bounds also hold for a completed local
memory channel, including a qubit returned on a failed capture. The material
algebra on which the channel acts commutes with the reference and the decoder. -/
theorem normalflux_completed_memory_monogamy
    {A D : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι : D →⋆ₐ[ℂ] A) (R : CellObservable →⋆ₐ[ℂ] A)
    (M : CellOperator →CP D) (hM1 : M 1 = 1)
    (C : CellOperator →CP A) (hC1 : C 1 = 1)
    (hDR : ∀ x y, Commute (ι x) (R y))
    (hDC : ∀ x y, Commute (ι x) (C (CStarMatrix.ofMatrix y)))
    (hRC : ∀ x y, Commute (R x) (C (CStarMatrix.ofMatrix y)))
    (e : ℝ) (he : e ≤ 1 / 64000) :
    let held := (ω (∑ a : Qubit, ∑ b : Qubit,
      (2 : ℂ)⁻¹ • (ι (M (CStarMatrix.ofMatrix (Matrix.single a b 1))) *
        R (Matrix.single a b 1)))).re
    let field := nfDecoderBellOverlap ω R (C.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)
    held + field ≤ 3 / 2 ∧
      (1 - e ≤ held → 63999 / 64000 ≤ held ∧ field ≤ 1 / 2 + e ∧ field ≤ 32001 / 64000) :=
  completed_memory_with_block_test ω hω ι R M hM1
    (C.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap) hC1 hDR hDC hRC
    (cp_block_quadratic C) e he

/-- Full-reference accuracy of the completed memory gives the held-Bell input
with the same half trace-distance allowance. -/
theorem normalflux_held_bell_from_distance (ρ : Density (Qubit × Qubit)) (e : ℝ)
    (h : traceNorm ((bellDensity Qubit).matrix - ρ.matrix) / 2 ≤ e) :
    1 - e ≤ bellOverlap ρ := by
  let Δ := (bellDensity Qubit).matrix - ρ.matrix
  have hΔ : Matrix.trace Δ = 0 := by
    rw [Matrix.trace_sub, (bellDensity Qubit).trace_one, ρ.trace_one, sub_self]
  have hp := ThermalCoolingHeralded.bell_projector_trace_diff_le_half_traceNorm Δ hΔ
  have hBell : ThermalCoolingHeralded.thermalBellProjector = (bellDensity Qubit).matrix := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [ThermalCoolingHeralded.thermalBellProjector, Matrix.of_apply, bell_density_entry]
    norm_num [div_eq_mul_inv]
  have hOne : bellOverlap (bellDensity Qubit) = 1 := by
    unfold bellOverlap
    rw [← hBell]
    norm_num [ThermalCoolingHeralded.thermalBellProjector, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hBell] at hp
  change (Matrix.trace ((bellDensity Qubit).matrix * ((bellDensity Qubit).matrix - ρ.matrix))).re ≤
    traceNorm Δ / 2 at hp
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hp
  change bellOverlap (bellDensity Qubit) - bellOverlap ρ ≤ traceNorm Δ / 2 at hp
  rw [hOne] at hp
  linarith

#print axioms normalflux_completed_memory_monogamy
#print axioms normalflux_held_bell_from_distance

end SixBirdsBH.Closure.Smoothness.NormalFlux
