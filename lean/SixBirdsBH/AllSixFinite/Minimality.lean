import SixBirdsBH.Access.MonogamyMarginals
import SixBirdsBH.Evaporation.ScheduleEmission
import SixBirdsQGGR.Entropy.Tensor
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Independent lower bounds for the common finite circuit's wire count. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.AllSixFinite
open SixBirdsQGGR Evaporation

private def bellColumn {J : Type*} [DecidableEq J] (j : J) :
    (Qubit × Qubit) × J → ℂ :=
  fun i => if i.2 = j then bellKet Qubit i.1 else 0

private theorem bellColumn_normalized {J : Type*} [Fintype J] [DecidableEq J] (j : J) :
    ∑ i, bellColumn j i * star (bellColumn j i) = 1 := by
  simpa [bellColumn, Fintype.sum_prod_type] using bellKet_normalized Qubit

private theorem bell_projector_columns {J : Type*} [Fintype J] [DecidableEq J] :
    (bellDensity Qubit).matrix ⊗ₖ (1 : CMatrix J J) =
      ∑ j : J, Matrix.vecMulVec (bellColumn j) (star (bellColumn j)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, bellColumn, Pi.star_apply]
  by_cases h : i = j
  · subst j
    simp [bellDensity, Density.pure, Matrix.vecMulVec_apply, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  · simp [h, bellDensity, Density.pure, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

/-- Summing the Bell overlaps over a full orthonormal catalog consumes at
most the trace of the fixed Bell projector tensored with spectator identity. -/
theorem bell_catalog_trace_sum {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (ψ : X → EuclideanSpace ℂ ((Qubit × Qubit) × J)) (hψ : Orthonormal ℂ ψ) :
    ∑ x, (Matrix.trace (((bellDensity Qubit).matrix ⊗ₖ (1 : CMatrix J J)) *
      Matrix.vecMulVec (ψ x) (star (ψ x)))).re ≤ (Fintype.card J : ℝ) := by
  classical
  rw [bell_projector_columns]
  simp only [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j : J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      let w : EuclideanSpace ℂ ((Qubit × Qubit) × J) := WithLp.toLp 2 (bellColumn j)
      have hw : ‖w‖ ^ 2 = 1 := by
        have hinner : inner (𝕜 := ℂ) w w = 1 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          exact bellColumn_normalized j
        have hnorm := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w)
        rw [hinner] at hnorm
        change (1 : ℝ) = (((‖w‖ : ℝ) : ℂ)^2).re at hnorm
        rw [← Complex.ofReal_pow, Complex.ofReal_re] at hnorm
        exact hnorm.symm
      have hB := hψ.sum_inner_products_le w (s := Finset.univ)
      rw [hw] at hB
      convert hB using 2 with x
      rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, Matrix.trace_smul, Matrix.trace_vecMulVec]
      have hc : star (bellColumn j) ⬝ᵥ (ψ x) =
          star (inner (𝕜 := ℂ) (ψ x) w) := by
        rw [← inner_conj_symm, starRingEnd_apply, star_star, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct_comm]
      rw [hc]
      change (star (inner (𝕜 := ℂ) (ψ x) w) * inner (𝕜 := ℂ) (ψ x) w).re = _
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by simp

/-- Two permutations of an at most two-element carrier commute. -/
theorem small_permutations_commute {X : Type*} [Fintype X]
    (hX : Fintype.card X ≤ 2) (f g : Equiv.Perm X) : Commute f g := by
  have hc : Nat.card (Equiv.Perm X) = 1 ∨ Nat.card (Equiv.Perm X) = 2 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
    interval_cases Fintype.card X <;> decide
  rcases hc with h | h
  · exact @Subsingleton.elim _ (Nat.card_eq_one_iff_unique.mp h).1 _ _
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : IsCyclic (Equiv.Perm X) := isCyclic_of_prime_card h
    exact IsCyclic.commGroup.mul_comm f g

theorem noncommuting_formation_requires_two_bits {k : ℕ}
    (f g : Equiv.Perm (Fin (2 ^ k))) (h : ¬ Commute f g) : 2 ≤ k := by
  by_contra! hsmall
  apply h
  apply small_permutations_commute
  rw [Fintype.card_fin]
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl <;> decide

/-- Strict Bell overlap above one half costs two blank wires. -/
theorem early_bell_catalog_minimality (n m k : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (f g : Equiv.Perm (Fin (2 ^ k))) (hfg : ¬ Commute f g)
    (ψ : Fin (2 ^ (m + k)) → EuclideanSpace ℂ ((Qubit × Qubit) × Fin (2 ^ (n - 2))))
    (hψ : Orthonormal ℂ ψ)
    (hbell : ∀ x, (1/2 : ℝ) <
      (Matrix.trace (((bellDensity Qubit).matrix ⊗ₖ
        (1 : CMatrix (Fin (2 ^ (n - 2))) (Fin (2 ^ (n - 2))))) *
        Matrix.vecMulVec (ψ x) (star (ψ x)))).re) :
    2 ^ (m + k - 1) < 2 ^ (n - 2) ∧ m + k ≤ n - 2 ∧
      5 ≤ m + k + 2 ∧ m + k + 2 ≤ n := by
  have hk := noncommuting_formation_requires_two_bits f g hfg
  have htrace := bell_catalog_trace_sum ψ hψ
  have hs := Finset.sum_lt_sum_of_nonempty
    (s := (Finset.univ : Finset (Fin (2 ^ (m + k))))) Finset.univ_nonempty
    (fun x _ => hbell x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hp := hs.trans_le (by simpa only [Fintype.card_fin] using htrace)
  rw [show m + k = m + k - 1 + 1 by omega, pow_succ] at hp
  have hstrict : ((2 ^ (m + k - 1) : ℕ) : ℝ) < ((2 ^ (n - 2) : ℕ) : ℝ) := by
    push_cast at hp ⊢
    linarith
  have hstrict' : (2 : ℕ) ^ (m + k - 1) < 2 ^ (n - 2) := by exact_mod_cast hstrict
  have hpow : m + k - 1 < n - 2 := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).lt_iff_lt.mp hstrict'
  exact ⟨hstrict', by omega, by omega, by omega⟩

/-- Arithmetic return for a fixed Bell partner. Here the entropy hypothesis
is the post-emission entropy bound, and p leaves both named inside wires
available immediately before release. -/
theorem late_bell_partner_wire_bound (n m p : ℕ) (hp : p ≤ n - 2) (hm : 1 ≤ m)
    (hbound : min (p + 1) (n - p - 1 + m) ≤ p - 1) :
    n + m ≤ 2 * p ∧ 5 ≤ m + 4 ∧ m + 4 ≤ n := by
  have hn : p + 2 ≤ n := by
    rcases min_choice (p + 1) (n - p - 1 + m) with h | h <;> rw [h] at hbound <;> omega
  have hs : n - p - 1 + m ≤ p - 1 := by
    rcases min_choice (p + 1) (n - p - 1 + m) with h | h <;> rw [h] at hbound <;> omega
  exact ⟨by omega, by omega, by omega⟩

section Decoder
variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J]

private theorem renyi_tensor {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : Density X) (σ : Density Y) :
    renyiTwoBits (ρ.tensor σ) = renyiTwoBits ρ + renyiTwoBits σ := by
  have hp : purity (ρ.tensor σ) = purity ρ * purity σ := by
    change (Matrix.trace ((ρ.matrix ⊗ₖ σ.matrix) * (ρ.matrix ⊗ₖ σ.matrix))).re = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    unfold purity
    have realTrace : (Matrix.trace (ρ.matrix * ρ.matrix)).im = 0 := by
      have hh := congrArg Complex.im (Matrix.trace_conjTranspose (ρ.matrix * ρ.matrix))
      rw [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq] at hh
      simp only [Complex.star_def, Complex.conj_im] at hh
      linarith
    rw [Complex.mul_re, realTrace, zero_mul, sub_zero]
  simp only [renyiTwoBits_eq_purity]
  change -Real.log (purity (ρ.tensor σ)) / Real.log 2 = _
  rw [hp, Real.log_mul (ne_of_gt (purity_pos ρ)) (ne_of_gt (purity_pos σ))]
  change -(_ + _) / _ = -Real.log (purity ρ) / _ + -Real.log (purity σ) / _
  rw [neg_add, add_div]

private theorem renyi_rectangular_encode {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : Density X) (U : CMatrix Y X) (hU : IsEncoding U) :
    renyiTwoBits (ρ.encode U hU) = renyiTwoBits ρ := by
  unfold renyiTwoBits
  rw [show (ρ.encode U hU).matrix = U * ρ.matrix * Uᴴ from rfl,
    renyiEntropy_isometry 2 (by norm_num) U hU ρ.matrix ρ.positive.isHermitian]

private theorem encoded_marginal {X Y Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (ρ : Density (X × Z)) (U : CMatrix Y X) (hU : IsEncoding U) :
    (ρ.encode (U ⊗ₖ (1 : CMatrix Z Z))
      (local_product_isometry U 1 hU (by simp [IsEncoding]))).marginalRight =
        ρ.marginalRight.encode U hU := by
  apply density_ext
  exact partialTraceRight_local_isometry U (1 : CMatrix Z Z) (by simp [IsEncoding]) ρ.matrix

/-- Arrange the decoded companion and the outgoing mode into the Bell port. -/
def bellDecoderChart : ((J × Qubit) × (A × Qubit)) ≃ ((J × A) × (Qubit × Qubit)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Apply the deterministic exterior decoder isometrically, retaining its
entire environment J, and put the original outgoing mode in the Bell chart. -/
def decodedBellJoint (ρ : Density (I × (A × Qubit)))
    (D : CMatrix (J × Qubit) I) (hD : IsEncoding D) :
    Density ((J × A) × (Qubit × Qubit)) :=
  (ρ.encode (D ⊗ₖ (1 : CMatrix (A × Qubit) (A × Qubit)))
    (local_product_isometry D 1 hD (by simp [IsEncoding]))).reindex bellDecoderChart

omit [DecidableEq A] [DecidableEq J] in
private theorem bell_product_old (σ : Density (J × A)) :
    ((σ.tensor (bellDensity Qubit)).reindex bellDecoderChart.symm).marginalRight =
      σ.marginalRight.tensor (maximallyMixed Qubit) := by
  rw [← bellDensity_marginal]
  apply density_ext
  ext ⟨j,c⟩ ⟨j',c'⟩
  change (∑ ab : A × Qubit, σ.matrix (j,ab.1) (j',ab.1) *
    (bellDensity Qubit).matrix (c,ab.2) (c',ab.2)) =
    (∑ a : A, σ.matrix (j,a) (j',a)) * ∑ b : Qubit, (bellDensity Qubit).matrix (c,b) (c',b)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [DecidableEq A] [DecidableEq J] in
private theorem bell_product_post (σ : Density (J × A)) :
    (((σ.tensor (bellDensity Qubit)).reindex bellDecoderChart.symm).reindex
      (emissionRegroup (J × Qubit) A Qubit)).marginalRight =
      (σ.marginalRight.tensor (bellDensity Qubit)).reindex (Equiv.prodAssoc J Qubit Qubit).symm := by
  apply density_ext
  ext ⟨⟨j,c⟩,b⟩ ⟨⟨j',c'⟩,b'⟩
  change (∑ a : A, σ.matrix (j,a) (j',a) * (bellDensity Qubit).matrix (c,b) (c',b')) =
    (∑ a : A, σ.matrix (j,a) (j',a)) * (bellDensity Qubit).matrix (c,b) (c',b')
  rw [Finset.sum_mul]

private theorem decode_commutes_with_emission (ρ : Density (I × (A × Qubit)))
    (D : CMatrix (J × Qubit) I) (hD : IsEncoding D) :
    (((decodedBellJoint ρ D hD).reindex bellDecoderChart.symm).reindex
      (emissionRegroup (J × Qubit) A Qubit)).marginalRight =
    ((ρ.reindex (emissionRegroup I A Qubit)).marginalRight).encode
      (D ⊗ₖ (1 : CMatrix Qubit Qubit)) (local_product_isometry D 1 hD (by simp [IsEncoding])) := by
  classical
  have hfull :
      ((decodedBellJoint ρ D hD).reindex bellDecoderChart.symm).reindex
        (emissionRegroup (J × Qubit) A Qubit) =
      (ρ.reindex (emissionRegroup I A Qubit)).encode
        ((D ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix A A))
        (local_product_isometry _ _
          (local_product_isometry D 1 hD (by simp [IsEncoding])) (by simp [IsEncoding])) := by
    unfold decodedBellJoint
    rw [density_reindex_symm]
    apply density_ext
    ext ⟨⟨j,b⟩,a⟩ ⟨⟨j',b'⟩,a'⟩
    simp only [Density.encode, Density.reindex, Matrix.submatrix_apply,
      emissionRegroup, Equiv.coe_fn_symm_mk, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kronecker_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Prod.mk.injEq, ite_and]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hfull, encoded_marginal]

private theorem decodedBell_marginals (ρ : Density (I × (A × Qubit)))
    (D : CMatrix (J × Qubit) I) (hD : IsEncoding D)
    (hBell : ((decodedBellJoint ρ D hD).reindex
      (Equiv.prodComm (J × A) (Qubit × Qubit))).marginalRight = bellDensity Qubit) :
    let τ := (decodedBellJoint ρ D hD).marginalRight.marginalRight
    ρ.marginalRight.encode D hD = τ.tensor (maximallyMixed Qubit) ∧
    ((ρ.reindex (emissionRegroup I A Qubit)).marginalRight).encode
      (D ⊗ₖ (1 : CMatrix Qubit Qubit)) (local_product_isometry D 1 hD (by simp [IsEncoding])) =
    (τ.tensor (bellDensity Qubit)).reindex (Equiv.prodAssoc J Qubit Qubit).symm := by
  let ω := decodedBellJoint ρ D hD
  have hfactor : ω = ω.marginalRight.tensor (bellDensity Qubit) :=
    Access.bell_marginal_product ω hBell
  have hold := congrArg (fun τ : Density ((J × A) × (Qubit × Qubit)) =>
    (τ.reindex bellDecoderChart.symm).marginalRight) hfactor
  change ((decodedBellJoint ρ D hD).reindex bellDecoderChart.symm).marginalRight =
    ((ω.marginalRight.tensor (bellDensity Qubit)).reindex bellDecoderChart.symm).marginalRight at hold
  rw [decodedBellJoint, density_reindex_symm, encoded_marginal ρ D hD, bell_product_old] at hold
  have hpost := decode_commutes_with_emission ρ D hD
  change (((ω.reindex bellDecoderChart.symm).reindex
    (emissionRegroup (J × Qubit) A Qubit)).marginalRight) = _ at hpost
  rw [hfactor, bell_product_post] at hpost
  exact ⟨hold,hpost.symm⟩

private theorem rank_isometric_transport {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] (M : CMatrix X X) (U : CMatrix Y X) (hU : IsEncoding U) :
    (U * M * Uᴴ).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · change Uᴴ * U = 1 at hU
    have hre : Uᴴ * (U * M * Uᴴ) * U = M := by
      calc
        _ = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hre]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem density_tensor_rank {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : Density X) (σ : Density Y) :
    (ρ.tensor σ).matrix.rank = ρ.matrix.rank * σ.matrix.rank := by
  classical
  let a := ρ.positive.isHermitian
  let b := σ.positive.isHermitian
  obtain ⟨U,hU,hdiag⟩ := tensor_spectral_diagonalization ρ.matrix σ.matrix a b
  change (ρ.matrix ⊗ₖ σ.matrix).rank = _
  rw [hdiag, rank_isometric_transport _ U hU, Matrix.rank_diagonal,
    a.rank_eq_card_non_zero_eigs, b.rank_eq_card_non_zero_eigs]
  let e :
      {p : X × Y // ((a.eigenvalues p.1 * b.eigenvalues p.2 : ℝ) : ℂ) ≠ 0} ≃
        ({i : X // a.eigenvalues i ≠ 0} × {j : Y // b.eigenvalues j ≠ 0}) :=
    { toFun := fun ⟨p,hp⟩ => ⟨⟨p.1,by
        intro h
        exact hp (by simp [h])⟩,⟨p.2,by
        intro h
        exact hp (by simp [h])⟩⟩
      invFun := fun ⟨i,j⟩ => ⟨(i,j),by
        exact_mod_cast mul_ne_zero i.property j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_prod _ _)

private theorem bell_rank : (bellDensity Qubit).matrix.rank = 1 := by
  change (Matrix.vecMulVec (bellKet Qubit) (star (bellKet Qubit))).rank = 1
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  have hmap := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
  have he : Matrix.vecMulVec (bellKet Qubit) (star (bellKet Qubit)) = 0 :=
    Matrix.toLin'.injective (by simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using hmap)
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_vecMulVec] at ht
  exact one_ne_zero ((bellKet_normalized Qubit).symm.trans (by simpa [dotProduct] using ht))

private theorem mixed_qubit_rank : (maximallyMixed Qubit).matrix.rank = 2 := by
  change (Matrix.diagonal (fun _ : Qubit => (Fintype.card Qubit : ℂ)⁻¹)).rank = 2
  rw [Matrix.rank_diagonal]
  simp [Qubit]

/-- On the same deterministic decoder, tracing out the outgoing mode doubles
the pre-release rank compared with retaining it in the emitted radiation. -/
theorem fixed_bell_decoder_rank_drop (ρ : Density (I × (A × Qubit)))
    (D : CMatrix (J × Qubit) I) (hD : IsEncoding D)
    (hBell : ((decodedBellJoint ρ D hD).reindex
      (Equiv.prodComm (J × A) (Qubit × Qubit))).marginalRight = bellDensity Qubit) :
    ρ.marginalRight.matrix.rank =
      2 * (ρ.reindex (emissionRegroup I A Qubit)).marginalRight.matrix.rank := by
  obtain ⟨hold,hpost⟩ := decodedBell_marginals ρ D hD hBell
  have h₁ := congrArg (fun τ => τ.matrix.rank) hold
  have h₂ := congrArg (fun τ => τ.matrix.rank) hpost
  let τ := (decodedBellJoint ρ D hD).marginalRight.marginalRight
  let U := D ⊗ₖ (1 : CMatrix Qubit Qubit)
  let after := (ρ.reindex (emissionRegroup I A Qubit)).marginalRight
  change (D * ρ.marginalRight.matrix * Dᴴ).rank = (τ.tensor (maximallyMixed Qubit)).matrix.rank at h₁
  change (U * after.matrix * Uᴴ).rank =
    ((τ.tensor (bellDensity Qubit)).matrix.submatrix (Equiv.prodAssoc J Qubit Qubit)
      (Equiv.prodAssoc J Qubit Qubit)).rank at h₂
  rw [rank_isometric_transport _ D hD, density_tensor_rank, mixed_qubit_rank] at h₁
  rw [rank_isometric_transport _ _
    (local_product_isometry D (1 : CMatrix Qubit Qubit) hD (by simp [IsEncoding])),
    Matrix.rank_submatrix, density_tensor_rank, bell_rank, mul_one] at h₂
  change ρ.marginalRight.matrix.rank = 2 * after.matrix.rank
  omega

/-- The post-release radiation rank fits in half the old wire dimension. -/
theorem fixed_bell_decoder_rank_bound (p : ℕ) (hI : Fintype.card I = 2 ^ p)
    (ρ : Density (I × (A × Qubit))) (D : CMatrix (J × Qubit) I) (hD : IsEncoding D)
    (hBell : ((decodedBellJoint ρ D hD).reindex
      (Equiv.prodComm (J × A) (Qubit × Qubit))).marginalRight = bellDensity Qubit) :
    (ρ.reindex (emissionRegroup I A Qubit)).marginalRight.matrix.rank ≤ 2 ^ (p - 1) := by
  have h := ρ.marginalRight.matrix.rank_le_card_width
  rw [fixed_bell_decoder_rank_drop ρ D hD hBell, hI] at h
  cases p with
  | zero => simp at h ⊢; omega
  | succ p => simp only [pow_succ, Nat.add_sub_cancel] at h ⊢; omega

/-- A fixed pure Bell output from the exterior decoder costs exactly one bit
of old-radiation entropy. It factors off after the original mode is emitted. -/
theorem fixed_bell_decoder_entropy_drop (ρ : Density (I × (A × Qubit)))
    (D : CMatrix (J × Qubit) I) (hD : IsEncoding D)
    (hBell : ((decodedBellJoint ρ D hD).reindex
      (Equiv.prodComm (J × A) (Qubit × Qubit))).marginalRight = bellDensity Qubit) :
    renyiTwoBits (ρ.reindex (emissionRegroup I A Qubit)).marginalRight + 1 =
      renyiTwoBits ρ.marginalRight := by
  obtain ⟨hold,hpost⟩ := decodedBell_marginals ρ D hD hBell
  have holdEntropy := congrArg renyiTwoBits hold
  have hpostEntropy := congrArg renyiTwoBits hpost
  rw [renyi_rectangular_encode, renyi_tensor, maximallyMixed_entropy] at holdEntropy
  have hbit : Real.log (Fintype.card Qubit) / Real.log 2 = 1 := by
    simp [Qubit, show Real.log 2 ≠ 0 by positivity]
  rw [hbit] at holdEntropy
  rw [renyi_rectangular_encode, renyiTwoBits_reindex, renyi_tensor,
    (show HasPureKet (bellDensity Qubit) from ⟨_,rfl⟩).entropy_zero, add_zero] at hpostEntropy
  rw [hpostEntropy, holdEntropy]

/-- The immediate pre-release state and its very same isometric decoder
give the five-wire minimum with the exact quantum-diary Page value. -/
theorem fixed_bell_decoder_minimality (n m p : ℕ) (hp : p ≤ n - 2) (hm : 1 ≤ m)
    (hI : Fintype.card I = 2 ^ p)
    (ρ : Density (I × (A × Qubit))) (D : CMatrix (J × Qubit) I) (hD : IsEncoding D)
    (hBell : ((decodedBellJoint ρ D hD).reindex
      (Equiv.prodComm (J × A) (Qubit × Qubit))).marginalRight = bellDensity Qubit)
    (hPage : renyiTwoBits (ρ.reindex (emissionRegroup I A Qubit)).marginalRight =
      (min (p + 1) (n - p - 1 + m) : ℕ)) :
    n + m ≤ 2 * p ∧ 5 ≤ m + 4 ∧ m + 4 ≤ n := by
  have hd := fixed_bell_decoder_entropy_drop ρ D hD hBell
  have hb := renyiTwoBits_le_log_card ρ.marginalRight
  rw [hI, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hb
  have hlog : Real.log 2 ≠ 0 := by positivity
  simp only [mul_div_cancel_right₀ _ hlog] at hb
  rw [hPage] at hd
  have hh : ((min (p + 1) (n - p - 1 + m) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := hd.le.trans hb
  have hn : min (p + 1) (n - p - 1 + m) + 1 ≤ p := by exact_mod_cast hh
  exact late_bell_partner_wire_bound n m p hp hm (by omega)

end Decoder

section Schedule
variable {P E J : Type*} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
  {n : ℕ} {order : P ≃ Fin n}

/-- The actual density after the next word, with the original outgoing mode
still written in the complement. This is the input to the exterior decoder. -/
def preReleaseBellCut (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (p : ℕ) (hp : p < n) :
    Density (Basis (Radiation order p) × ((Basis (Hole order (p + 1)) × Basis E) × Qubit)) :=
  ((S.state ρ (p + 1)).reindex (LegalSchedule.chart order p)).reindex
    (Equiv.prodCongr (Equiv.refl _) (splitComplementBasis order p hp))

/-- The second minimum on the actual schedule. Any remaining inside wires and
the diary reference stay in the complement of the decoded Bell port. -/
theorem scheduled_fixed_bell_partner_minimality (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (p m : ℕ) (hp : p < n) (hinside : p + 2 ≤ n)
    (hm : 1 ≤ m) (D : CMatrix (J × Qubit) (Basis (Radiation order p))) (hD : IsEncoding D)
    (hBell : ((decodedBellJoint (preReleaseBellCut S ρ p hp) D hD).reindex
      (Equiv.prodComm _ (Qubit × Qubit))).marginalRight = bellDensity Qubit)
    (hPage : S.entropy ρ (p + 1) = (min (p + 1) (n - p - 1 + m) : ℕ)) :
    n + m ≤ 2 * p ∧ 5 ≤ m + 4 ∧ m + 4 ≤ n := by
  refine fixed_bell_decoder_minimality n m p (by omega) hm ?_ _ D hD hBell ?_
  · simp [Basis, Qubit, radiation_card order p hp.le]
  · have hre :
        (preReleaseBellCut S ρ p hp).reindex (emissionRegroup _ _ Qubit) =
        (S.atCut ρ (p + 1)).reindex
          (Equiv.prodCongr (radiationSuccessorBasis order p hp) (Equiv.refl _)) := by
      unfold preReleaseBellCut
      rw [density_reindex_trans, density_reindex_trans]
      change (S.state ρ (p + 1)).reindex
        ((LegalSchedule.chart order p).trans
          ((Equiv.prodCongr (Equiv.refl _) (splitComplementBasis order p hp)).trans
            (emissionRegroup _ _ Qubit))) = _
      rw [schedule_emission_diagram]
      rfl
    rw [hre, density_marginal_reindex_prod, renyiTwoBits_reindex,
      ← S.entropy_of_le ρ (p + 1) (by omega)]
    exact hPage

end Schedule
end SixBirdsBH.AllSixFinite
