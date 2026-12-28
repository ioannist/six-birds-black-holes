import SixBirdsBH.Replica.Gravitational.BohrStreamingDilation

/-! The final polar map needs one environment value for the successful
branch and one per orthogonal complement basis vector. -/
noncomputable section
open Matrix Finset SixBirdsBH.Recovery SixBirdsQGGR SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix ComplexInnerProductSpace Kronecker MatrixOrder

namespace SixBirdsBH.Replica.Gravitational

private theorem bohr_basis_matrix_encoding {B : ℕ}
    (basis : OrthonormalBasis (Fin B) ℂ (EuclideanSpace ℂ (Fin B))) :
    IsEncoding (of fun r j => basis j r : Matrix (Fin B) (Fin B) ℂ) := by
  have h := orthonormal_iff_ite.mp basis.orthonormal
  show _ = 1
  ext i j
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, Matrix.one_apply,
    mul_comm] using h i j

private theorem bohr_reset_rows_map {I O K : Type*}
    [Fintype I] [Fintype O] [Fintype K] [DecidableEq O] (reset : O)
    (A : K → Matrix O I ℂ) (hA : ∀ k o, o ≠ reset → ∀ i, A k o i = 0)
    (X : Matrix I I ℂ) :
    krausMap A X = Matrix.trace ((∑ k, (A k)ᴴ * A k) * X) • Matrix.single reset reset 1 := by
  have hM (k : K) (i j : O) (ho : i ≠ reset ∨ j ≠ reset) :
      (A k * X * (A k)ᴴ) i j = 0 := by
    rcases ho with hi | hj
    · simp [Matrix.mul_apply, hA k i hi]
    · simp [Matrix.mul_apply, hA k j hj]
  have htrace (k : K) : (A k * X * (A k)ᴴ) reset reset =
      Matrix.trace ((A k)ᴴ * A k * X) := by
    rw [← Matrix.trace_mul_cycle (A k) X (A k)ᴴ]
    rw [Matrix.trace, Finset.sum_eq_single reset]
    · rfl
    · intro i _ hi
      exact hM k i i (Or.inl hi)
    · simp
  have hsingle (k : K) :
      A k * X * (A k)ᴴ = Matrix.trace ((A k)ᴴ * A k * X) • Matrix.single reset reset 1 := by
    ext i j
    by_cases hi : i = reset
    · subst i
      by_cases hj : j = reset
      · subst j
        simpa using htrace k
      · simp [hM k reset j (Or.inr hj), Matrix.single_apply, Ne.symm hj]
    · simp [hM k i j (Or.inl hi), Matrix.single_apply, Ne.symm hi]
  unfold krausMap
  simp_rw [hsingle]
  rw [← sum_smul, Matrix.sum_mul, Matrix.trace_sum]

/-- The reset branch is installed on every orthogonal complement vector,
so this is a trace-preserving completion on all memory inputs. -/
theorem bohr_polar_complement_rank_construction {B D : ℕ} (hDB : D ≤ B)
    (W : Matrix (Fin B) (Fin D) ℂ) (hW : IsEncoding W) (reset : Fin D) :
    ∃ (C : KrausFamily (Fin B) (Fin D) (Option (Fin (B - D)))),
      C.op none = Wᴴ ∧
      (∀ X, krausMap C.op X = krausMap (bohrPolarDecoderOperations W reset) X) ∧
      ∃ (basis : OrthonormalBasis (Fin B) ℂ (EuclideanSpace ℂ (Fin B))),
        (∀ (i : Fin D) (b : Fin B), basis (Fin.castLE hDB i) b = W b i) ∧
        ∀ (c : Fin (B - D)) (o : Fin D) (b : Fin B),
          C.op (some c) o b = if o = reset then star (basis (Fin.natAdd D c |> Fin.cast
            (Nat.add_sub_of_le hDB)) b) else 0 := by
  classical
  let e := Fin.castLEEmb hDB
  let v (i : Fin D) : EuclideanSpace ℂ (Fin B) := WithLp.toLp 2 (fun p => W p i)
  have hv : Orthonormal ℂ v := bohr_encoding_columns_orthonormal W hW
  obtain ⟨basis, hbasis⟩ := bohr_extend_register_basis e v hv
  let hi : D + (B - D) = B := Nat.add_sub_of_le hDB
  let chart : Fin D ⊕ Fin (B - D) ≃ Fin B := finSumFinEquiv.trans (finCongr hi)
  let T : Matrix (Fin B) (Fin B) ℂ := of fun r j => basis j r
  have hT : T * Tᴴ = 1 := mul_eq_one_comm.mp (bohr_basis_matrix_encoding basis)
  let f (k : Option (Fin (B - D))) : Matrix (Fin D) (Fin B) ℂ :=
    match k with
    | none => Wᴴ
    | some c => of fun o b => if o = reset then star (T b (chart (Sum.inr c))) else 0
  have hgram (c : Fin (B - D)) (i j : Fin B) :
      ((f (some c))ᴴ * f (some c)) i j =
        T i (chart (Sum.inr c)) * star (T j (chart (Sum.inr c))) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single reset]
    · simp [f]
    · intro o _ ho
      simp [f, ho]
    · simp
  have hsmall (i j : Fin B) (k : Fin D) :
      T i (chart (Sum.inl k)) * star (T j (chart (Sum.inl k))) = W i k * star (W j k) := by
    have he : chart (Sum.inl k) = e k := Fin.ext rfl
    simp [T, he, hbasis, v]
  have hsum : ∑ k, (f k)ᴴ * f k = 1 := by
    ext i j
    rw [Fintype.sum_option, Matrix.add_apply, Matrix.sum_apply]
    rw [show f none = Wᴴ from rfl, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, hgram]
    have h := congrArg (fun A : Matrix (Fin B) (Fin B) ℂ => A i j) hT
    change (T * Tᴴ) i j = (1 : Matrix (Fin B) (Fin B) ℂ) i j at h
    rw [Matrix.mul_apply, ← chart.sum_comp, Fintype.sum_sum_type] at h
    simpa only [Matrix.conjTranspose_apply, hsmall] using h
  refine ⟨⟨f, hsum⟩, rfl, ?_, basis, ?_, ?_⟩
  · intro X
    let g := bohrPolarDecoderOperations W reset
    have hg := bohr_polar_decoder_complete W reset hW
    have hF : (∑ k : Fin (B - D), (f (some k))ᴴ * f (some k)) =
        ∑ k : Fin B, (g (some k))ᴴ * g (some k) := by
      rw [Fintype.sum_option] at hsum hg
      have hleft : (f none)ᴴ * f none = (g none)ᴴ * g none := rfl
      rw [hleft] at hsum
      exact add_left_cancel (hsum.trans hg.symm)
    have hfR (k : Fin (B - D)) (o : Fin D) (ho : o ≠ reset) (i : Fin B) :
        f (some k) o i = 0 := by simp [f, ho]
    have hgR (k : Fin B) (o : Fin D) (ho : o ≠ reset) (i : Fin B) :
        g (some k) o i = 0 := by
      simp [g, bohrPolarDecoderOperations, Matrix.mul_apply, Matrix.single_apply, Ne.symm ho]
    change krausMap f X = krausMap g X
    unfold krausMap
    rw [Fintype.sum_option, Fintype.sum_option]
    change Wᴴ * X * (Wᴴ)ᴴ + krausMap (fun k : Fin (B - D) => f (some k)) X =
      Wᴴ * X * (Wᴴ)ᴴ + krausMap (fun k : Fin B => g (some k)) X
    rw [bohr_reset_rows_map reset _ hfR, bohr_reset_rows_map reset _ hgR, hF]
  · intro i b
    exact congrArg (fun z : EuclideanSpace ℂ (Fin B) => z b) (hbasis i)
  · intro c o b
    rfl

def bohrPolarEnvironmentWireCount (d : ℕ) : ℕ :=
  Nat.clog 2 (1 + (2 ^ d) ^ 2 - 2 ^ d)

/-- The successful branch and the complement fit in exactly the stated
ceiling-log environment for a nontrivial qubit diary. -/
theorem bohr_polar_environment_width {d : ℕ} (hd : 0 < d) :
    bohrPolarEnvironmentWireCount d = 2 * d := by
  have hD : 2 ≤ 2 ^ d := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hd
  have hpow : 2 ^ (2 * d) = (2 ^ d) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have hB : 2 ^ d ≤ (2 ^ d) ^ 2 := by nlinarith
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [hpow]
    omega
  · by_contra! hsmall
    have hceil : bohrPolarEnvironmentWireCount d ≤ 2 * d - 1 := by omega
    have h := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp hceil
    have hsplit : 2 * d = (2 * d - 1) + 1 := by omega
    rw [hsplit, pow_succ] at hpow
    have hquad : 2 * (2 ^ d) ≤ (2 ^ d) ^ 2 := by nlinarith
    omega

def bohrPolarEnvironmentEncoding {B D : ℕ} (hD : 0 < D) (hDB : D ≤ B) :
    Option (Fin (B - D)) ↪ Fin B where
  toFun
    | none => ⟨0, hD.trans_le hDB⟩
    | some k => ⟨k.val + 1, by have := k.isLt; omega⟩
  inj' := by
    intro x y he
    have h := congrArg Fin.val he
    cases x <;> cases y <;> simp_all [Fin.ext_iff]

/-- Choose the fresh d qubits as output and the old 2d memory
qubits as environment. These are names for the register coordinates,
and the complete polar action is an actual unitary on the 3d wires. -/
theorem bohr_polar_fresh_zero_dilation {d : ℕ}
    (W : Matrix (Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d)) ℂ) (hW : IsEncoding W)
    (reset : Fin (2 ^ d)) :
    let M := Fin ((2 ^ d) ^ 2)
    let O := Fin (2 ^ d)
    let K := Option (Fin ((2 ^ d) ^ 2 - 2 ^ d))
    let env := bohrPolarEnvironmentEncoding (by positivity : 0 < 2 ^ d)
      (le_self_pow₀ (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ d))
        (by decide : (2 : ℕ) ≠ 0))
    ∃ (C : KrausFamily M O K) (U : EuclideanSpace ℂ (O × M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (O × M)),
      (∀ X, krausMap C.op X = krausMap (bohrPolarDecoderOperations W reset) X) ∧
      (∀ i o k, U (EuclideanSpace.single (0, i) 1) (o, env k) = C.op k o i) ∧
      ∀ i o p, p ∉ Set.range env → U (EuclideanSpace.single (0, i) 1) (o, p) = 0 := by
  let M := Fin ((2 ^ d) ^ 2)
  let O := Fin (2 ^ d)
  have hD : 0 < 2 ^ d := by positivity
  have hDB : 2 ^ d ≤ (2 ^ d) ^ 2 := by nlinarith
  let env := bohrPolarEnvironmentEncoding hD hDB
  let placeInput : M ↪ O × M := ⟨fun i => (0, i), fun _ _ h => congrArg Prod.snd h⟩
  let placeOutput : (O × Option (Fin ((2 ^ d) ^ 2 - 2 ^ d))) ↪ O × M :=
    (Function.Embedding.refl O).prodMap env
  obtain ⟨C, _, hC, _⟩ := bohr_polar_complement_rank_construction hDB W hW reset
  obtain ⟨U, hU, hzero⟩ := bohr_stinespring_unitary_completion C placeInput placeOutput
  refine ⟨C, U, hC, hU, ?_⟩
  intro i o p hp
  apply hzero i (o, p)
  rintro ⟨⟨o', k⟩, h⟩
  exact hp ⟨k, congrArg Prod.snd h⟩

private theorem bohr_map_ref_comp {I J O K L R : Type*}
    [Fintype I] [Fintype J] [Fintype O] [Fintype K] [Fintype L] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq O] [DecidableEq R]
    (M : KrausFamily I J K) (N : KrausFamily J O L) (X : Matrix (R × I) (R × I) ℂ) :
    krausMap ((M.comp N).withReference R).op X =
      krausMap (N.withReference R).op (krausMap (M.withReference R).op X) := by
  have hop : ((M.comp N).withReference R).op = ((M.withReference R).comp (N.withReference R)).op := by
    funext k
    change (1 : Matrix R R ℂ) ⊗ₖ (N.op k.2 * M.op k.1) =
      ((1 : Matrix R R ℂ) ⊗ₖ N.op k.2) * ((1 : Matrix R R ℂ) ⊗ₖ M.op k.1)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hop, KrausFamily.comp_map]

/-- Compressing the complement to its actual environment size leaves
the complete reference-inclusive error estimate unchanged. -/
theorem bohr_polar_dilated_decoder_error {d : ℕ} {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (ground : Fin (2 ^ d))
    (M : KrausFamily (Fin (2 ^ d)) (Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d)))
    (hlo : (1 - η) • (1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) ≤ (M.op ground)ᴴ * M.op ground)
    (hhi : (M.op ground)ᴴ * M.op ground ≤ 1) :
    let L := Fin ((2 ^ d) ^ 2)
    let I := Fin (2 ^ d)
    let K := Option (Fin ((2 ^ d) ^ 2 - 2 ^ d))
    let env := bohrPolarEnvironmentEncoding (by positivity : 0 < 2 ^ d)
      (le_self_pow₀ (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ d))
        (by decide : (2 : ℕ) ≠ 0))
    ∃ (C : KrausFamily L I K) (U : EuclideanSpace ℂ (I × L) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × L)),
      (∀ i o k, U (EuclideanSpace.single (0, i) 1) (o, env k) = C.op k o i) ∧
      (∀ i o p, p ∉ Set.range env → U (EuclideanSpace.single (0, i) 1) (o, p) = 0) ∧
      ∀ (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ),
        traceNorm (krausMap (((M.comp C).withReference (Fin r)).op) X - X) ≤
          (2 * (1 - Real.sqrt (1 - η)) + η) * traceNorm X := by
  let A := M.op ground
  let hA := (bohr_polar_ground_gram_bounds A hη₀ hη₁ hlo hhi).1
  let W := bohrRectangularPolarFrame A
  let ideal := bohrPolarDecoder A hA ground
  obtain ⟨C, U, hC, hU, hzero⟩ :=
    bohr_polar_fresh_zero_dilation W (bohr_rectangular_polar A hA).1 ground
  refine ⟨C, U, hU, hzero, fun r X => ?_⟩
  have he : krausMap ((M.comp C).withReference (Fin r)).op X =
      krausMap ((M.comp ideal).withReference (Fin r)).op X := by
    rw [bohr_map_ref_comp, bohr_map_ref_comp]
    exact bohr_equal_kraus_with_reference C.op ideal.op hC _
  rw [he]
  exact bohr_polar_decoded_trace_bound ground hη₀ hη₁ M hlo hhi X

/-- The static layout keeps every charged packet, including the packets
that end in zero. The active layout counts memory, the current packet
or the final dilation, and the same clean work bank. -/
theorem bohr_streaming_wire_bill {d : ℕ} (hd : 0 < d) (n : ℕ) (E : Fin (2 ^ d) → ℝ) :
    let packets := n * bohrPacketWires E
    let memory := 2 * d
    let environment := bohrPolarEnvironmentWireCount d
    let final := d + environment
    let data := max (memory + bohrPacketWires E) final
    let work := data - 2
    let total := packets + final + work
    let garbage := packets + environment + work
    total = d + garbage ∧ final + work ≤ 7 * d - 2 ∧ data + work ≤ 8 * d - 2 := by
  have hp := bohr_packet_wires_le E (Fintype.card_fin _)
  simp only [bohr_polar_environment_width hd]
  omega

#print axioms bohr_polar_complement_rank_construction
#print axioms bohr_polar_environment_width
#print axioms bohr_polar_fresh_zero_dilation
#print axioms bohr_polar_dilated_decoder_error
#print axioms bohr_streaming_wire_bill

end SixBirdsBH.Replica.Gravitational
