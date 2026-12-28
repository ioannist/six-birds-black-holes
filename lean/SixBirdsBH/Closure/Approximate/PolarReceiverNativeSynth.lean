import SixBirdsBH.Closure.Approximate.PolarReceiverCalibration
import SixBirdsBH.Replica.Gravitational.BohrStreamingWorkspace

/-! Strict `{H, S, T, CX}` clean-workspace synthesis of the 126-wire calibrated polar receiver
on the 127-qubit selected-source circuit, with one universal finite word-length cap `G : ℕ`
independent of the drawn circuit `x`, explicit gate/T/wire bills on `126 + 124 = 250` wires,
arbitrary-reference full trace-norm error `≤ 1/1024`, and the completed Bell YES probability floor
`≥ 383/512 > 7/10` conditional on the separate `≤ 1/1024` physical Bell-YES error allowance. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.PolarReceiverNativeSynth
open NativeLaw SelectedEntropy127 PolarReceiverAlignment PolarReceiverSpectrum
open PolarReceiverChannel PolarReceiverMetric PolarReceiverCalibration

local instance : DecidableEq (FirstCell × Inside) :=
  @instDecidableEqProd FirstCell Inside Fintype.decidablePiFintype Fintype.decidablePiFintype

/-- Explicit emission-rank numbering of the 126 remaining Hole wires. -/
def holeWireEquiv : Hole emissionOrder 1 ≃ Fin 126 where
  toFun w := ⟨(emissionOrder w.val).val - 1, by have := (emissionOrder w.val).isLt; omega⟩
  invFun j := ⟨emissionOrder.symm ⟨j.val + 1, by omega⟩, by simp⟩
  left_inv w := by
    apply Subtype.ext
    apply emissionOrder.injective
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    have hw := w.property
    change 1 ≤ (emissionOrder w.val).val at hw
    change (emissionOrder w.val).val - 1 + 1 = (emissionOrder w.val).val
    omega
  right_inv j := by
    apply Fin.ext
    simp

/-- Computational-basis identification between `Inside` and `Basis (Fin 126)`. -/
def insideBasisEquiv : Inside ≃ Basis (Fin 126) :=
  Equiv.arrowCongr holeWireEquiv (Equiv.refl Qubit)

/-- Bit-word identification between `Inside` and `BohrBitWord 126`. -/
def insideBitEquiv : Inside ≃ BohrBitWord 126 :=
  insideBasisEquiv.trans bohrBitEquiv

/-- Trace-preserving Kraus channel on the 126 Hole wires implementing a strict `{H, S, T, CX}`
word on `Fin 126 ⊕ Fin 124` (`126` Hole wires + `124` clean-zero work wires) and discarding the
`124` work wires. -/
def nativeReceiverKraus (out : List (NativeLetter (BohrWorkSpace 126))) :
    KrausFamily Inside Inside (Basis (Fin 124)) where
  op w := ((bohrWorkDiscardKraus 126).op w * nativeListMatrix out *
    bohrCleanPrepMatrix 126).submatrix insideBasisEquiv insideBasisEquiv
  complete := by
    let P := bohrCleanPrepMatrix 126
    let U := nativeListMatrix out
    have hP : Pᴴ * P = 1 := bohr_cleanPrep_isometry 126
    have hU : Uᴴ * U = 1 := native_list_isometry out
    have hD : (∑ w : Basis (Fin 124), ((bohrWorkDiscardKraus 126).op w)ᴴ *
        (bohrWorkDiscardKraus 126).op w) = 1 := (bohrWorkDiscardKraus 126).complete
    have hsum : (∑ w : Basis (Fin 124),
        ((bohrWorkDiscardKraus 126).op w * U * P)ᴴ *
          ((bohrWorkDiscardKraus 126).op w * U * P)) = 1 := by
      have hterm (w : Basis (Fin 124)) :
          ((bohrWorkDiscardKraus 126).op w * U * P)ᴴ *
            ((bohrWorkDiscardKraus 126).op w * U * P) =
          Pᴴ * (Uᴴ * (((bohrWorkDiscardKraus 126).op w)ᴴ *
            (bohrWorkDiscardKraus 126).op w) * U) * P := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hD, Matrix.mul_one, hU, Matrix.mul_one, hP]
    have hmat : (∑ w : Basis (Fin 124),
        (((bohrWorkDiscardKraus 126).op w * U * P).submatrix insideBasisEquiv insideBasisEquiv)ᴴ *
          ((bohrWorkDiscardKraus 126).op w * U * P).submatrix insideBasisEquiv insideBasisEquiv) =
        (1 : CMatrix (Basis (Fin 126)) (Basis (Fin 126))).submatrix insideBasisEquiv insideBasisEquiv := by
      ext a b
      rw [Matrix.sum_apply, Matrix.submatrix_apply, ← hsum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ insideBasisEquiv,
        Matrix.submatrix_apply]
    exact hmat.trans (Matrix.submatrix_one_equiv insideBasisEquiv)

/-- Output state after the actual 127-qubit `sourceIsometry x` followed by the strict `{H, S, T, CX}`
250-wire receiver word `out` on `Inside` (leaving `FirstCell` and reference `R` untouched). -/
def nativeReceiverOutput {L : ℕ} (x : History emissionOrder L)
    (out : List (NativeLetter (BohrWorkSpace 126)))
    {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)) :
    CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
  let S := sourceIsometry x ⊗ₖ (1 : CMatrix R R)
  let K : Basis (Fin 124) → CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
    fun w => ((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ (1 : CMatrix R R)
  krausMap K (S * X * Sᴴ)

/-- Exact aligned output state using `calibratedReceiver x` on `Inside`. -/
def alignedReceiverOutput {L : ℕ} (x : History emissionOrder L)
    {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)) :
    CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
  let M := alignedIsometry x (calibratedReceiver x) ⊗ₖ (1 : CMatrix R R)
  M * X * Mᴴ

/-- Ideal comparison output state using `idealIsometry`. -/
def idealReceiverOutput {R : Type} [Fintype R] [DecidableEq R]
    (X : CMatrix (Diary × R) (Diary × R)) :
    CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
  let M := idealIsometry ⊗ₖ (1 : CMatrix R R)
  M * X * Mᴴ

/-- The completed Bell YES effect `|Φ⁺⟩⟨Φ⁺|_{B,A} ⊗ I_{Hole \ {A}}` on `FirstCell × Inside`. -/
def bellYesEffect : CMatrix (FirstCell × Inside) (FirstCell × Inside) :=
  fun a b =>
    if (∀ p : Hole emissionOrder 1, p ≠ interiorA → a.2 p = b.2 p) ∧
        a.1 outgoingB = a.2 interiorA ∧ b.1 outgoingB = b.2 interiorA then
      (1 / 2 : ℂ)
    else 0

private theorem firstCell_unique (w : Radiation emissionOrder 1) : w = outgoingB := by
  apply Subtype.ext
  apply emissionOrder.injective
  apply Fin.ext
  have h := w.property
  simpa [outgoingB] using (show (emissionOrder w.val).val = 0 by omega)

private theorem firstCell_eq_iff (a b : FirstCell) : a = b ↔ a outgoingB = b outgoingB := by
  constructor
  · intro h; rw [h]
  · intro h; funext w; rw [firstCell_unique w]; exact h

private theorem interiorA_ne_interiorDiary : interiorA ≠ interiorDiary := by
  intro h
  have hRank := congrArg (fun p : Hole emissionOrder 1 => emissionOrder p.val) h
  simp [interiorA, interiorDiary] at hRank

/-- `bellYesEffect` is a Hermitian orthogonal projector on `FirstCell × Inside`. -/
theorem bellYesEffect_hermitian_idempotent :
    bellYesEffectᴴ = bellYesEffect ∧ bellYesEffect * bellYesEffect = bellYesEffect := by
  have hH : bellYesEffectᴴ = bellYesEffect := by
    ext a b
    simp only [Matrix.conjTranspose_apply, bellYesEffect]
    have hiff :
        ((∀ p, p ≠ interiorA → b.2 p = a.2 p) ∧ b.1 outgoingB = b.2 interiorA ∧
            a.1 outgoingB = a.2 interiorA) ↔
          ((∀ p, p ≠ interiorA → a.2 p = b.2 p) ∧ a.1 outgoingB = a.2 interiorA ∧
            b.1 outgoingB = b.2 interiorA) := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun p hp => (h1 p hp).symm, h3, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun p hp => (h1 p hp).symm, h3, h2⟩
    by_cases h : (∀ p, p ≠ interiorA → a.2 p = b.2 p) ∧
        a.1 outgoingB = a.2 interiorA ∧ b.1 outgoingB = b.2 interiorA
    · rw [if_pos (hiff.mpr h), if_pos h]; norm_num
    · rw [if_neg (hiff.not.mpr h), if_neg h, star_zero]
  refine ⟨hH, ?_⟩
  ext a b
  rw [Matrix.mul_apply]
  by_cases h : (∀ p, p ≠ interiorA → a.2 p = b.2 p) ∧
      a.1 outgoingB = a.2 interiorA ∧ b.1 outgoingB = b.2 interiorA
  · rw [bellYesEffect, if_pos h]
    let k0 : FirstCell × Inside := (fun _ => 0, Function.update a.2 interiorA 0)
    let k1 : FirstCell × Inside := (fun _ => 1, Function.update a.2 interiorA 1)
    have hk01 : k0 ≠ k1 := fun he => by
      have := congrFun (congrArg Prod.fst he) outgoingB
      simp [k0, k1] at this
    rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset _))]
    · rw [Finset.sum_pair hk01]
      have ha0 : (∀ p, p ≠ interiorA → a.2 p = k0.2 p) ∧ a.1 outgoingB = a.2 interiorA ∧
          k0.1 outgoingB = k0.2 interiorA :=
        ⟨fun p hp => by simp [k0, hp], h.2.1, by simp [k0]⟩
      have hb0 : (∀ p, p ≠ interiorA → k0.2 p = b.2 p) ∧ k0.1 outgoingB = k0.2 interiorA ∧
          b.1 outgoingB = b.2 interiorA :=
        ⟨fun p hp => by simp [k0, hp, h.1 p hp], by simp [k0], h.2.2⟩
      have ha1 : (∀ p, p ≠ interiorA → a.2 p = k1.2 p) ∧ a.1 outgoingB = a.2 interiorA ∧
          k1.1 outgoingB = k1.2 interiorA :=
        ⟨fun p hp => by simp [k1, hp], h.2.1, by simp [k1]⟩
      have hb1 : (∀ p, p ≠ interiorA → k1.2 p = b.2 p) ∧ k1.1 outgoingB = k1.2 interiorA ∧
          b.1 outgoingB = b.2 interiorA :=
        ⟨fun p hp => by simp [k1, hp, h.1 p hp], by simp [k1], h.2.2⟩
      simp only [bellYesEffect, if_pos ha0, if_pos hb0, if_pos ha1, if_pos hb1]
      norm_num
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hnot : ¬((∀ p, p ≠ interiorA → a.2 p = k.2 p) ∧ a.1 outgoingB = a.2 interiorA ∧
          k.1 outgoingB = k.2 interiorA) := by
        rintro ⟨hrest, _, hdiag⟩
        generalize hka : k.2 interiorA = bka at hdiag
        fin_cases bka
        · apply hk.1
          apply Prod.ext
          · funext w; rw [firstCell_unique w]; simpa [k0] using hdiag
          · funext p; by_cases hp : p = interiorA
            · subst hp; simpa [k0] using hka
            · simp [k0, hp, (hrest p hp).symm]
        · apply hk.2
          apply Prod.ext
          · funext w; rw [firstCell_unique w]; simpa [k1] using hdiag
          · funext p; by_cases hp : p = interiorA
            · subst hp; simpa [k1] using hka
            · simp [k1, hp, (hrest p hp).symm]
      rw [bellYesEffect, if_neg hnot, zero_mul]
  · rw [bellYesEffect, if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hak : (∀ p, p ≠ interiorA → a.2 p = k.2 p) ∧ a.1 outgoingB = a.2 interiorA ∧
        k.1 outgoingB = k.2 interiorA
    · have hkb : ¬((∀ p, p ≠ interiorA → k.2 p = b.2 p) ∧ k.1 outgoingB = k.2 interiorA ∧
          b.1 outgoingB = b.2 interiorA) := by
        rintro ⟨h1, _, h3⟩
        exact h ⟨fun p hp => (hak.1 p hp).trans (h1 p hp), hak.2.1, h3⟩
      conv_lhs => arg 2; rw [bellYesEffect, if_neg hkb]
      rw [mul_zero]
    · rw [bellYesEffect, if_neg hak, zero_mul]

/-- The ideal comparison isometry scores unit Bell YES probability on every diary input. -/
theorem ideal_bellYes_score :
    idealIsometryᴴ * bellYesEffect * idealIsometry = 1 := by
  have hbw : bellCoefficient Diary * star (bellCoefficient Diary) = (1 / 2 : ℂ) := by
    have hcard : Fintype.card Diary = 2 := by simp [Diary, Basis, Qubit]
    change bellCoefficient Diary * (starRingEnd ℂ) (bellCoefficient Diary) = _
    rw [bellCoefficient_sq, hcard]
    norm_num
  ext i j
  rw [Matrix.mul_apply]
  have hinner (b : FirstCell × Inside) :
      (idealIsometryᴴ * bellYesEffect) i b * idealIsometry b j =
        if b.2 = outputBasis (j, b.1) then
          (if i = j then (1 / 2 : ℂ) else 0)
        else 0 := by
    have hcol : idealIsometry b j =
        if b.2 = outputBasis (j, b.1) then bellCoefficient Diary else 0 := by
      simp [idealIsometry, namedOutput, basisEncoding]
    rw [hcol]
    by_cases hb : b.2 = outputBasis (j, b.1)
    · rw [if_pos hb, if_pos hb, Matrix.mul_apply]
      have hterm (a : FirstCell × Inside) :
          idealIsometryᴴ i a * bellYesEffect a b =
            if a.2 = outputBasis (i, a.1) then
              (if i = j then star (bellCoefficient Diary) * (1 / 2 : ℂ) else 0)
            else 0 := by
        have ha_id : idealIsometryᴴ i a =
            if a.2 = outputBasis (i, a.1) then star (bellCoefficient Diary) else 0 := by
          by_cases ha : a.2 = outputBasis (i, a.1) <;>
            simp [Matrix.conjTranspose_apply, idealIsometry, namedOutput, basisEncoding, ha]
        rw [ha_id]
        by_cases ha : a.2 = outputBasis (i, a.1)
        · rw [if_pos ha, if_pos ha]
          by_cases hij : i = j
          · subst hij
            have hcond : (∀ p, p ≠ interiorA → a.2 p = b.2 p) ∧
                a.1 outgoingB = a.2 interiorA ∧ b.1 outgoingB = b.2 interiorA := by
              refine ⟨fun p hp => ?_, ?_, ?_⟩
              · rw [ha, hb]; simp [outputBasis, hp]
              · rw [ha]; simp [outputBasis]
              · rw [hb]; simp [outputBasis]
            rw [if_pos rfl, bellYesEffect, if_pos hcond]
          · have hnot : ¬((∀ p, p ≠ interiorA → a.2 p = b.2 p) ∧
                a.1 outgoingB = a.2 interiorA ∧ b.1 outgoingB = b.2 interiorA) := by
              rintro ⟨hrest, _, _⟩
              apply hij
              funext z
              have hz : z = 0 := Subsingleton.elim z 0
              subst hz
              have h1 := hrest interiorDiary interiorA_ne_interiorDiary.symm
              rw [ha, hb] at h1
              simpa [outputBasis, interiorA_ne_interiorDiary.symm] using h1
            rw [if_neg hij, bellYesEffect, if_neg hnot, mul_zero]
        · rw [if_neg ha, if_neg ha, zero_mul]
      simp_rw [hterm]
      let a0 : FirstCell × Inside := (fun _ => 0, outputBasis (i, fun _ => 0))
      let a1 : FirstCell × Inside := (fun _ => 1, outputBasis (i, fun _ => 1))
      have ha01 : a0 ≠ a1 := fun he => by
        have := congrFun (congrArg Prod.fst he) outgoingB
        simp [a0, a1] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({a0, a1} : Finset _))]
      · rw [Finset.sum_pair ha01]
        have ha0_eq : a0.2 = outputBasis (i, a0.1) := rfl
        have ha1_eq : a1.2 = outputBasis (i, a1.1) := rfl
        rw [if_pos ha0_eq, if_pos ha1_eq]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
          calc
            (star (bellCoefficient Diary) * (1 / 2 : ℂ) +
                star (bellCoefficient Diary) * (1 / 2 : ℂ)) * bellCoefficient Diary
              = bellCoefficient Diary * star (bellCoefficient Diary) := by ring
            _ = 1 / 2 := hbw
        · simp [hij]
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have hne : a.2 ≠ outputBasis (i, a.1) := by
          intro heq
          generalize ha1v : a.1 outgoingB = b1
          fin_cases b1
          · apply ha.1
            have hf : a.1 = fun _ => 0 := (firstCell_eq_iff _ _).mpr ha1v
            exact Prod.ext hf (by rw [heq, hf])
          · apply ha.2
            have hf : a.1 = fun _ => 1 := (firstCell_eq_iff _ _).mpr ha1v
            exact Prod.ext hf (by rw [heq, hf])
        rw [if_neg hne]
    · rw [if_neg hb, if_neg hb, mul_zero]
  simp_rw [hinner]
  let b0 : FirstCell × Inside := (fun _ => 0, outputBasis (j, fun _ => 0))
  let b1 : FirstCell × Inside := (fun _ => 1, outputBasis (j, fun _ => 1))
  have hb01 : b0 ≠ b1 := fun he => by
    have := congrFun (congrArg Prod.fst he) outgoingB
    simp [b0, b1] at this
  rw [← Finset.sum_subset (Finset.subset_univ ({b0, b1} : Finset _))]
  · rw [Finset.sum_pair hb01]
    have hb0_eq : b0.2 = outputBasis (j, b0.1) := rfl
    have hb1_eq : b1.2 = outputBasis (j, b1.1) := rfl
    rw [if_pos hb0_eq, if_pos hb1_eq, Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]; norm_num
    · rw [if_neg hij, if_neg hij, add_zero]
  · intro b _ hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have hne : b.2 ≠ outputBasis (j, b.1) := by
      intro heq
      generalize hb1v : b.1 outgoingB = b1v
      fin_cases b1v
      · apply hb.1
        have hf : b.1 = fun _ => 0 := (firstCell_eq_iff _ _).mpr hb1v
        exact Prod.ext hf (by rw [heq, hf])
      · apply hb.2
        have hf : b.1 = fun _ => 1 := (firstCell_eq_iff _ _).mpr hb1v
        exact Prod.ext hf (by rw [heq, hf])
    rw [if_neg hne]

/-- Helstrom trace-distance bound for `bellYesEffect ⊗ 1_R` on any pair of equal-trace operators. -/
theorem bellYes_helstrom_bound {R : Type} [Fintype R] [DecidableEq R]
    (ρ σ : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R))
    (htr : Matrix.trace ρ = Matrix.trace σ) :
    |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * ρ)).re -
      (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re| ≤
      traceNorm (ρ - σ) / 2 := by
  let E : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
    bellYesEffect ⊗ₖ (1 : CMatrix R R)
  have hE_H : Eᴴ = E := by
    dsimp [E]
    rw [Matrix.conjTranspose_kronecker, bellYesEffect_hermitian_idempotent.1,
      Matrix.conjTranspose_one]
  have hE_sq : E * E = E := by
    dsimp [E]
    rw [← Matrix.mul_kronecker_mul, bellYesEffect_hermitian_idempotent.2, Matrix.mul_one]
  let U : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) := (2 : ℂ) • E - 1
  have hU_unit : Uᴴ * U = 1 := by
    dsimp [U]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hE_H,
      show star (2 : ℂ) = 2 by norm_num, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hE_sq, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hU_norm : ‖U‖ ≤ 1 := matrix_unitary_norm_le_one ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU_unit⟩
  have hnegU_norm : ‖-U‖ ≤ 1 := by rw [norm_neg]; exact hU_norm
  have htr_diff : Matrix.trace (ρ - σ) = 0 := by rw [Matrix.trace_sub, htr, sub_self]
  have hpair : Matrix.trace (U * (ρ - σ)) = (2 : ℂ) * Matrix.trace (E * (ρ - σ)) := by
    dsimp [U]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      htr_diff, sub_zero, smul_eq_mul]
  have hre : (Matrix.trace (U * (ρ - σ))).re =
      2 * ((Matrix.trace (E * ρ)).re - (Matrix.trace (E * σ)).re) := by
    rw [hpair, Matrix.mul_sub, Matrix.trace_sub]
    simp [Complex.mul_re]
  have hpos := (trace_pair_le_traceNorm U (ρ - σ)).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) hU_norm)
  have hneg := (trace_pair_le_traceNorm (-U) (ρ - σ)).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) hnegU_norm)
  rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, hre] at hneg
  rw [hre] at hpos
  rw [abs_le]
  constructor <;> linarith

private theorem traceNorm_submatrix_equiv_le {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (f : A ≃ B) (M : CMatrix B B) :
    traceNorm (M.submatrix f f) ≤ traceNorm M := by
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (M.submatrix f f)
  let Q : CMatrix B A := fun b a => if f a = b then 1 else 0
  have hQ_iso : Qᴴ * Q = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (f a₂)]
    · by_cases ha : a₁ = a₂
      · subst ha; simp [Q, Matrix.conjTranspose_apply]
      · simp [Q, Matrix.conjTranspose_apply, ha, f.injective.ne ha]
    · intro b _ hb; simp [Q, Ne.symm hb]
    · simp
  have hQ_norm : ‖Q‖ ≤ 1 := by
    have h1 : ‖(1 : CMatrix A A)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup A ℂ)
    rw [← hQ_iso, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
    nlinarith [norm_nonneg Q]
  let T' : CMatrix B B := T.submatrix f.symm f.symm
  have hT'_eq : T' = Q * T * Qᴴ := by
    ext b₁ b₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm b₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm b₁)]
      · simp [T', Q, Matrix.conjTranspose_apply]
      · intro a _ ha
        have hne : f a ≠ b₁ := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
        simp [Q, hne]
      · simp
    · intro a _ ha
      have hne : f a ≠ b₂ := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [Q, Matrix.conjTranspose_apply, hne]
    · simp
  have hT'_norm : ‖T'‖ ≤ 1 := by
    rw [hT'_eq]
    have hQh : ‖Qᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc
      ‖Q * T * Qᴴ‖ ≤ ‖Q * T‖ * ‖Qᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Q * T‖ := mul_le_of_le_one_right (norm_nonneg _) hQh
      _ ≤ ‖Q‖ * ‖T‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 := mul_le_one₀ hQ_norm (norm_nonneg _) hT
  have htr : Matrix.trace (T' * M) = Matrix.trace (T * M.submatrix f f) := by
    have hsub : (T' * M).submatrix f f = T * M.submatrix f f := by
      rw [← Matrix.submatrix_mul_equiv T' M f f f]
      congr 1
      ext i j; simp [T']
    rw [← hsub]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv f _ _ (fun _ => rfl)).symm
  rw [← ht, ← htr]
  exact (trace_pair_le_traceNorm T' M).trans (mul_le_of_le_one_left (traceNorm_nonneg_all M) hT'_norm)

private theorem traceNorm_submatrix_equiv {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (X : CMatrix J J) :
    traceNorm (X.submatrix e e) = traceNorm X := by
  apply le_antisymm (traceNorm_submatrix_equiv_le e X)
  have hinv : (X.submatrix e e).submatrix e.symm e.symm = X := by
    ext i j; simp
  simpa only [hinv] using traceNorm_submatrix_equiv_le e.symm (X.submatrix e e)

private theorem traceNorm_isometry_conj {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (S : CMatrix O I) (hS : Sᴴ * S = 1) (X : CMatrix I I) :
    traceNorm (S * X * Sᴴ) ≤ traceNorm X := by
  let fam : KrausFamily I O Unit := ⟨fun _ => S, by simpa using hS⟩
  have hGram : (∑ k : Unit, (fam.op k)ᴴ * fam.op k) ≤ (1 : ℝ) • (1 : CMatrix I I) := by
    rw [fam.complete, one_smul]
  have h := bohr_rectangular_kraus_trace_norm_bound fam.op (by norm_num : (0 : ℝ) ≤ 1) hGram X
  simpa [fam, krausMap] using h

private theorem ceil_cap_bound (C : ℝ) (hC : 0 < C) (B Aslots : ℕ) :
    let ζ : ℝ := (1 / 64 : ℝ) / (32 * max (Aslots : ℝ) 1)
    let Lcost : ℝ := C * (1 + Real.log (1 / ζ)) ^ bohrNativeExponent
    ((Nat.ceil (4 * ((B : ℝ) + (Aslots : ℝ) * Lcost)) : ℕ) : ℝ) ≤
      4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) + 1 := by
  intro ζ Lcost
  have hmax : (1 : ℝ) ≤ max (Aslots : ℝ) 1 := le_max_right _ _
  have hden : (0 : ℝ) < 32 * max (Aslots : ℝ) 1 := by linarith
  have hζ_pos : (0 : ℝ) < ζ := div_pos (by norm_num) hden
  have hζ_le : ζ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hlog : 0 ≤ Real.log (1 / ζ) := Real.log_nonneg ((one_le_div hζ_pos).mpr hζ_le)
  have hLnn : 0 ≤ Lcost := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have hnn : 0 ≤ 4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) :=
    mul_nonneg (by norm_num)
      (add_nonneg (Nat.cast_nonneg B) (mul_nonneg (Nat.cast_nonneg Aslots) hLnn))
  exact (Nat.ceil_lt_add_one hnn).le

/-- Strict `{H, S, T, CX}` compilation of `calibratedReceiver x` on `126` Hole wires + `124` clean
work wires (`250` wires total), with ONE universal constant `C > 0` and ONE fixed finite pool
length cap `G : ℕ` (independent of `L`, `x`, `R`, `X`), arbitrary-reference full trace-norm
synthesis error `≤ (1/1024) * traceNorm X`, and combined half trace distance
`≤ (1/4 + 1/1024) * traceNorm X` from `idealIsometry` on every passing circuit draw. -/
theorem calibrated_receiver_native_synth :
    ∃ C : ℝ, 0 < C ∧
      let B : ℕ := 92 * 126 ^ 2 * 4 ^ 126
      let Aslots : ℕ := 8 * 126 * 4 ^ 126
      let Tfixed : ℕ := 28 * 126 ^ 2 * 4 ^ 126
      let ζ : ℝ := (1 / 64 : ℝ) / (32 * max (Aslots : ℝ) 1)
      let Lcost : ℝ := C * (1 + Real.log (1 / ζ)) ^ bohrNativeExponent
      ∃ G : ℕ,
        (G : ℝ) ≤ 4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) + 1 ∧
        ∀ {L : ℕ} (x : History emissionOrder L),
          ∃ out : List (NativeLetter (BohrWorkSpace 126)),
            out.length ≤ G ∧
            (out.length : ℝ) ≤ 4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) ∧
            (bohrNativeTCount out : ℝ) ≤ (Tfixed : ℝ) + (Aslots : ℝ) * Lcost ∧
            ∀ {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)),
              traceNorm (nativeReceiverOutput x out X - alignedReceiverOutput x X) ≤
                (1 / 1024 : ℝ) * traceNorm X ∧
              (entranceDefect x ≤ 1 / 64 →
                traceNorm (nativeReceiverOutput x out X - idealReceiverOutput X) / 2 ≤
                  ((1 / 4 : ℝ) + 1 / 1024) * traceNorm X) := by
  obtain ⟨C, hC, hcomp⟩ := bohr_streaming_workspace_hstcx_compile
  refine ⟨C, hC, ?_⟩
  let B : ℕ := 92 * 126 ^ 2 * 4 ^ 126
  let Aslots : ℕ := 8 * 126 * 4 ^ 126
  let Tfixed : ℕ := 28 * 126 ^ 2 * 4 ^ 126
  let ζ : ℝ := (1 / 64 : ℝ) / (32 * max (Aslots : ℝ) 1)
  let Lcost : ℝ := C * (1 + Real.log (1 / ζ)) ^ bohrNativeExponent
  let G : ℕ := Nat.ceil (4 * ((B : ℝ) + (Aslots : ℝ) * Lcost))
  have hG_bound : (G : ℝ) ≤ 4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) + 1 :=
    ceil_cap_bound C hC B Aslots
  refine ⟨G, hG_bound, ?_⟩
  intro L x
  let A : Matrix (BohrBitWord 126) (BohrBitWord 126) ℂ :=
    (calibratedReceiver x).val.submatrix insideBitEquiv.symm insideBitEquiv.symm
  have hA : Aᴴ * A = 1 := by
    have hcalU : (calibratedReceiver x).valᴴ * (calibratedReceiver x).val = 1 :=
      (calibratedReceiver x).property.1
    dsimp [A]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ insideBitEquiv.symm,
      hcalU, Matrix.submatrix_one_equiv]
  obtain ⟨out, hlen, hT, herr⟩ := hcomp (by decide : 0 < 126) A hA (1 / 64 : ℝ) (by norm_num) (by norm_num)
  change (out.length : ℝ) ≤ 4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) at hlen
  have hlenG : out.length ≤ G := by
    have hceil : (out.length : ℝ) ≤ (G : ℝ) := hlen.trans (Nat.le_ceil _)
    exact_mod_cast hceil
  refine ⟨out, hlenG, hlen, hT, ?_⟩
  intro R _ _ X
  let eRef : (FirstCell × Inside) × R ≃ (FirstCell × R) × Basis (Fin 126) :=
    { toFun := fun p => ((p.1.1, p.2), insideBasisEquiv p.1.2)
      invFun := fun p => ((p.1.1, insideBasisEquiv.symm p.2), p.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
  let S : CMatrix ((FirstCell × Inside) × R) (Diary × R) :=
    sourceIsometry x ⊗ₖ (1 : CMatrix R R)
  have hS_iso : Sᴴ * S = 1 := by
    dsimp [S]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      source_isometry x, Matrix.one_mul, Matrix.one_kronecker_one]
  let Y : Matrix ((FirstCell × R) × Basis (Fin 126)) ((FirstCell × R) × Basis (Fin 126)) ℂ :=
    (S * X * Sᴴ).submatrix eRef.symm eRef.symm
  have hY_norm : traceNorm Y ≤ traceNorm X := by
    dsimp [Y]
    rw [traceNorm_submatrix_equiv eRef.symm]
    exact traceNorm_isometry_conj S hS_iso X
  have hA_sub : A.submatrix bohrBitEquiv bohrBitEquiv =
      (calibratedReceiver x).val.submatrix insideBasisEquiv.symm insideBasisEquiv.symm := by
    ext a b
    simp [A, insideBitEquiv]
  let P := (1 : Matrix (FirstCell × R) (FirstCell × R) ℂ) ⊗ₖ bohrCleanPrepMatrix 126
  let N := (1 : Matrix (FirstCell × R) (FirstCell × R) ℂ) ⊗ₖ nativeListMatrix out
  let MA := (1 : Matrix (FirstCell × R) (FirstCell × R) ℂ) ⊗ₖ A.submatrix bohrBitEquiv bohrBitEquiv
  have hK_eq (w : Basis (Fin 124)) :
      (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ (1 : CMatrix R R)) =
        (((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P).submatrix eRef eRef := by
    ext ⟨⟨b₁, h₁⟩, r₁⟩ ⟨⟨b₂, h₂⟩, r₂⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply, eRef,
      Equiv.coe_fn_mk, KrausFamily.withReference, N, P]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq, nativeReceiverKraus,
      Matrix.submatrix_apply]
    by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;> simp [hb, hr]
  have hnat_sub :
      (krausMap ((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op
        (N * (P * Y * Pᴴ) * Nᴴ)).submatrix eRef eRef = nativeReceiverOutput x out X := by
    ext u v
    unfold nativeReceiverOutput krausMap
    rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hassoc :
        ((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w * (N * (P * Y * Pᴴ) * Nᴴ) *
          (((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w)ᴴ =
        (((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P) * Y *
          ((((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P)ᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    dsimp only
    rw [hassoc, hK_eq w]
    change (((((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P) * Y *
        (((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P)ᴴ).submatrix eRef eRef) u v = _
    rw [← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef,
      ← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef, ← Matrix.conjTranspose_submatrix]
    have hY_back : Y.submatrix eRef eRef = S * X * Sᴴ := by ext a b; simp [Y]
    rw [hY_back]
  have halign_sub : (MA * Y * MAᴴ).submatrix eRef eRef = alignedReceiverOutput x X := by
    have hMA_eq : MA.submatrix eRef eRef =
        ((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R) := by
      ext ⟨⟨b₁, h₁⟩, r₁⟩ ⟨⟨b₂, h₂⟩, r₂⟩
      simp only [MA, hA_sub, Matrix.submatrix_apply, eRef, Equiv.coe_fn_mk,
        Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq, Equiv.symm_apply_apply]
      by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;> simp [hb, hr]
    rw [← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef,
      ← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef, ← Matrix.conjTranspose_submatrix, hMA_eq]
    have hY_back : Y.submatrix eRef eRef = S * X * Sᴴ := by ext a b; simp [Y]
    rw [hY_back]
    unfold alignedReceiverOutput alignedIsometry
    dsimp only
    have hprod :
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) * S =
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) * sourceIsometry x) ⊗ₖ
          (1 : CMatrix R R) := by
      dsimp [S]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc
      (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) *
          (S * X * Sᴴ) *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R))ᴴ
        = ((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) * S) *
            X *
            ((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) * S)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hprod]
  have hsynth : traceNorm (nativeReceiverOutput x out X - alignedReceiverOutput x X) ≤
      (1 / 1024 : ℝ) * traceNorm X := by
    have hsub :
        (krausMap ((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op
            (N * (P * Y * Pᴴ) * Nᴴ) - MA * Y * MAᴴ).submatrix eRef eRef =
          (krausMap ((bohrWorkDiscardKraus 126).withReference (FirstCell × R)).op
            (N * (P * Y * Pᴴ) * Nᴴ)).submatrix eRef eRef - (MA * Y * MAᴴ).submatrix eRef eRef := by
      ext a b; simp only [Matrix.submatrix_apply, Matrix.sub_apply]
    rw [← hnat_sub, ← halign_sub, ← hsub, traceNorm_submatrix_equiv eRef]
    have h1 := (herr Y).2
    have hcoef : ((1 / 64 : ℝ) / 16) = (1 / 1024 : ℝ) := by norm_num
    rw [hcoef] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hY_norm (by norm_num))
  refine ⟨hsynth, ?_⟩
  intro hx
  have hcal : traceNorm (alignedReceiverOutput x X - idealReceiverOutput X) / 2 ≤
      (1 / 4 : ℝ) * traceNorm X := (calibrated_receiver_channel x hx X).2
  have htri : traceNorm (nativeReceiverOutput x out X - idealReceiverOutput X) ≤
      traceNorm (nativeReceiverOutput x out X - alignedReceiverOutput x X) +
        traceNorm (alignedReceiverOutput x X - idealReceiverOutput X) := by
    have hsplit : nativeReceiverOutput x out X - idealReceiverOutput X =
        (nativeReceiverOutput x out X - alignedReceiverOutput x X) +
          (alignedReceiverOutput x X - idealReceiverOutput X) := by abel
    rw [hsplit]
    exact traceNorm_add_le _ _
  have hXnn : 0 ≤ traceNorm X := traceNorm_nonneg_all X
  linarith

/-- On a passing circuit draw (`entranceDefect x ≤ 1/64`), every calibrated receiver word lies in
the fixed finite admitted `{H, S, T, CX}` pool of length at most one universal cap `G : ℕ` on the
`250` wires `BohrWorkSpace 126`, and for any normalized input density on `Diary × R` (arbitrary
finite reference `R`) and any physical output `σ` whose Bell YES probability differs from that
compiled native receiver by at most the separate `1/1024` physical-operation allowance, the
completed Bell YES probability is at least `383/512 > 7/10`. -/
theorem calibrated_receiver_completed_bell_floor :
    ∃ G : ℕ, ∀ {L : ℕ} (x : History emissionOrder L),
      ∃ out : List (NativeLetter (BohrWorkSpace 126)),
        out.length ≤ G ∧
        bohrNativeTCount out ≤ G ∧
        (entranceDefect x ≤ 1 / 64 →
          ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Diary × R))
            (σ : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R)),
            |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re -
              (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                nativeReceiverOutput x out ρ.matrix)).re| ≤ (1 / 1024 : ℝ) →
            (383 / 512 : ℝ) ≤ (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re ∧
              (7 / 10 : ℝ) < (383 / 512 : ℝ)) := by
  obtain ⟨C, _, G, _, hsynth⟩ := calibrated_receiver_native_synth
  refine ⟨G, ?_⟩
  intro L x
  obtain ⟨out, hlenG, _, _, herr⟩ := hsynth x
  have hTG : bohrNativeTCount out ≤ G := (List.countP_le_length).trans hlenG
  refine ⟨out, hlenG, hTG, ?_⟩
  intro hx R _ _ ρ σ hphys
  have hρ_norm : traceNorm ρ.matrix = 1 := by
    have habs : CFC.abs ρ.matrix = ρ.matrix := by
      have hpos : (0 : CMatrix (Diary × R) (Diary × R)) ≤ ρ.matrix :=
        Matrix.nonneg_iff_posSemidef.mpr ρ.positive
      have hsq : ρ.matrixᴴ * ρ.matrix = ρ.matrix * ρ.matrix := by rw [ρ.positive.isHermitian.eq]
      change CFC.sqrt (ρ.matrixᴴ * ρ.matrix) = ρ.matrix
      rw [hsq]
      exact CFC.sqrt_mul_self ρ.matrix hpos
    change (Matrix.trace (CFC.abs ρ.matrix)).re = 1
    rw [habs, ρ.trace_one, Complex.one_re]
  have hdist : traceNorm (nativeReceiverOutput x out ρ.matrix - idealReceiverOutput ρ.matrix) / 2 ≤
      (1 / 4 : ℝ) + 1 / 1024 := by
    have h := (herr ρ.matrix).2 hx
    rwa [hρ_norm, mul_one] at h
  have htr_nat : Matrix.trace (nativeReceiverOutput x out ρ.matrix) = 1 := by
    unfold nativeReceiverOutput krausMap
    rw [Matrix.trace_sum]
    have hterm (w : Basis (Fin 124)) :
        Matrix.trace ((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
          (1 : CMatrix R R)) * ((sourceIsometry x ⊗ₖ (1 : CMatrix R R)) * ρ.matrix *
          (sourceIsometry x ⊗ₖ (1 : CMatrix R R))ᴴ) *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
          (1 : CMatrix R R))ᴴ) =
        Matrix.trace (((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
          (1 : CMatrix R R))ᴴ *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
          (1 : CMatrix R R))) *
          ((sourceIsometry x ⊗ₖ (1 : CMatrix R R)) * ρ.matrix *
          (sourceIsometry x ⊗ₖ (1 : CMatrix R R))ᴴ)) := by
      rw [Matrix.trace_mul_cycle]
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul]
    have hcompK : (∑ w : Basis (Fin 124),
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
          (1 : CMatrix R R))ᴴ *
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
          (1 : CMatrix R R))) = 1 := by
      have hterm2 (w : Basis (Fin 124)) :
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
            (1 : CMatrix R R))ᴴ *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (nativeReceiverKraus out).op w) ⊗ₖ
            (1 : CMatrix R R)) =
          ((1 : CMatrix FirstCell FirstCell) ⊗ₖ
            (((nativeReceiverKraus out).op w)ᴴ * (nativeReceiverKraus out).op w)) ⊗ₖ
            (1 : CMatrix R R) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      simp_rw [hterm2]
      ext ⟨⟨b₁, h₁⟩, r₁⟩ ⟨⟨b₂, h₂⟩, r₂⟩
      rw [Matrix.sum_apply]
      simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂
      · subst hb; subst hr
        simp only [↓reduceIte, one_mul, mul_one]
        rw [← Matrix.sum_apply, (nativeReceiverKraus out).complete, Matrix.one_apply]
        by_cases hh : h₁ = h₂ <;> simp [hh]
      · simp [hb, hr]
      · simp [hb, hr]
      · simp [hb, hr]
    rw [hcompK, Matrix.one_mul, Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, source_isometry x, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul, ρ.trace_one]
  have htr_id : Matrix.trace (idealReceiverOutput ρ.matrix) = 1 := by
    unfold idealReceiverOutput
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ideal_isometry, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_mul, ρ.trace_one]
  have h_id_prob :
      (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * idealReceiverOutput ρ.matrix)).re = 1 := by
    unfold idealReceiverOutput
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      ideal_bellYes_score, Matrix.one_kronecker_one, Matrix.one_mul, ρ.trace_one, Complex.one_re]
  have hhel := bellYes_helstrom_bound (nativeReceiverOutput x out ρ.matrix)
    (idealReceiverOutput ρ.matrix) (htr_nat.trans htr_id.symm)
  rw [h_id_prob] at hhel
  have hnat_diff :
      |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
          nativeReceiverOutput x out ρ.matrix)).re - 1| ≤ (1 / 4 : ℝ) + 1 / 1024 :=
    hhel.trans hdist
  have h1 := (abs_le.mp hnat_diff).1
  have h2 := (abs_le.mp hphys).1
  constructor <;> linarith

#print axioms bellYesEffect_hermitian_idempotent
#print axioms ideal_bellYes_score
#print axioms bellYes_helstrom_bound
#print axioms calibrated_receiver_native_synth
#print axioms calibrated_receiver_completed_bell_floor

end SixBirdsBH.Closure.Approximate.PolarReceiverNativeSynth
