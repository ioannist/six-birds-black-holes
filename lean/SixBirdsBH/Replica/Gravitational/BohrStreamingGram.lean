import SixBirdsBH.Replica.Gravitational.BohrStreamingCompression

/-! Streaming and retaining the whole history give the same amplitude
Gram, including every off-diagonal input and hole entry. -/
noncomputable section
open Matrix Finset
open scoped BigOperators ComplexInnerProductSpace

namespace SixBirdsBH.Replica.Gravitational

private theorem bohr_padded_packet_inner {K L P : Type*}
    [Fintype K] [Fintype L] [Fintype P] [DecidableEq P]
    (encode : K ↪ P) (x y : K → EuclideanSpace ℂ L) :
    ⟪bohrPaddedPacket encode x, bohrPaddedPacket encode y⟫ = ∑ k, ⟪x k, y k⟫ := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type_right]
  let term (p : P) := ∑ b : L,
    (bohrPaddedPacket encode y) (b, p) * star ((bohrPaddedPacket encode x) (b, p))
  change ∑ p, term p = _
  rw [← Finset.sum_subset (Finset.subset_univ (univ.map encode))]
  · rw [Finset.sum_map]
    have hval (f : K → EuclideanSpace ℂ L) (b : L) (k : K) :
        bohrPaddedPacket encode f (b, encode k) = f k b := by
      simp [bohrPaddedPacket, encode.injective.eq_iff]
    simp only [term, hval]
  · intro p _ hp
    have hne (k : K) : encode k ≠ p := fun he => hp (Finset.mem_map.mpr ⟨k, mem_univ _, he⟩)
    simp [term, bohrPaddedPacket, hne]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bohr_arrival_gram (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    {L : Type*} [Fintype L] (memory : I → I → EuclideanSpace ℂ L) (n : ℕ)
    (hGram : ∀ j i j' i' : I,
      ⟪memory j i, memory j' i'⟫ =
        ⟪bohrRadiationVector E O g Ω δ n j i, bohrRadiationVector E O g Ω δ n j' i'⟫)
    (j i j' i' : I) :
    (∑ k, ⟪bohrPacketSlice (finiteEmissionOperations E O g Ω δ) memory j i k,
      bohrPacketSlice (finiteEmissionOperations E O g Ω δ) memory j' i' k⟫) =
      ⟪bohrRadiationVector E O g Ω δ (n + 1) j i,
        bohrRadiationVector E O g Ω δ (n + 1) j' i'⟫ := by
  let V := bohrRadiationVector E O g Ω δ n
  let T := finiteEmissionOperations E O g Ω δ
  have hslice (a b : I) (k : Option (EmissionFrequency E)) (r : BohrRadiation E n) :
      bohrPacketSlice T V a b k r = bohrRadiationVector E O g Ω δ (n + 1) a b (Fin.snoc r k) := by
    unfold bohrPacketSlice
    simpa [T, V] using (bohr_radiation_vector_arrival E O g Ω δ n k r a b).symm
  have hsum : (∑ k, ⟪bohrPacketSlice T memory j i k, bohrPacketSlice T memory j' i' k⟫) =
      ∑ k, ⟪bohrPacketSlice T V j i k, bohrPacketSlice T V j' i' k⟫ := by
    simp only [bohrPacketSlice, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hGram, V]
  rw [show finiteEmissionOperations E O g Ω δ = T from rfl, hsum]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => Option (EmissionFrequency E))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, hslice]

/-- The source-known streaming sequence has the same amplitude Gram at
every tick as retaining the complete radiation. All operations act on
the same padded memory and the single arriving encoded packet. -/
theorem bohr_streaming_sequence (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    {B P : ℕ} (hB : Fintype.card I ^ 2 ≤ B) (zeroMemory : Fin B) (zeroPacket : Fin P)
    (encode : Option (EmissionFrequency E) ↪ Fin P) :
    ∃ (memory : ℕ → I → I → EuclideanSpace ℂ (Fin B))
      (unitary : ℕ → EuclideanSpace ℂ (Fin B × Fin P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin B × Fin P)),
      (∀ j i, memory 0 j i = EuclideanSpace.single zeroMemory (if j = i then 1 else 0)) ∧
      (∀ (n : ℕ) (j i : I) (b : Fin B) (p : Fin P),
        unitary n (bohrPaddedPacket encode (bohrPacketSlice
          (finiteEmissionOperations E O g Ω δ) (memory n) j i)) (b, p) =
          if p = zeroPacket then memory (n + 1) j i b else 0) ∧
      ∀ n j i j' i', ⟪memory n j i, memory n j' i'⟫ =
        ⟪bohrRadiationVector E O g Ω δ n j i, bohrRadiationVector E O g Ω δ n j' i'⟫ := by
  classical
  let T := finiteEmissionOperations E O g Ω δ
  choose U next hnext using bohr_streaming_compression_step E O g Ω δ hB zeroPacket encode
  let seed (j i : I) := EuclideanSpace.single zeroMemory (if j = i then (1 : ℂ) else 0)
  let memory (n : ℕ) : I → I → EuclideanSpace ℂ (Fin B) :=
    Nat.rec (motive := fun _ => I → I → EuclideanSpace ℂ (Fin B)) seed (fun _ m => next m) n
  refine ⟨memory, (fun n => U (memory n)), (fun _ _ => rfl), (fun n => hnext (memory n)), ?_⟩
  intro n
  induction n with
  | zero =>
    intro j i j' i'
    have hval (a b : I) (r : BohrRadiation E 0) :
        bohrRadiationVector E O g Ω δ 0 a b r = if a = b then 1 else 0 := by
      show (1 : Matrix I I ℂ) a b = _
      exact Matrix.one_apply
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [Finset.sum_eq_single zeroMemory]
    · have hsingle (a b : I) : memory 0 a b zeroMemory = if a = b then 1 else 0 := by
        simp [memory, seed]
      simp [hsingle, hval]
    · intro b _ hb
      simp [memory, seed, hb]
    · simp
  | succ n ih =>
    intro j i j' i'
    let a := bohrPaddedPacket encode (bohrPacketSlice T (memory n) j i)
    let b := bohrPaddedPacket encode (bohrPacketSlice T (memory n) j' i')
    have hreset : ⟪U (memory n) a, U (memory n) b⟫ =
        ⟪memory (n + 1) j i, memory (n + 1) j' i'⟫ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single zeroPacket]
      · simp [a, b, T, memory, hnext]
      · intro p _ hp
        simp [a, b, T, hnext, hp]
      · simp
    rw [← hreset, LinearIsometryEquiv.inner_map_map, bohr_padded_packet_inner]
    exact bohr_arrival_gram E O g Ω δ (memory n) n ih j i j' i'

#print axioms bohr_streaming_sequence

end SixBirdsBH.Replica.Gravitational
