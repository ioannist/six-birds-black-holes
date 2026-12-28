import SixBirdsBH.Replica.Gravitational.BohrStreamingGram
import SixBirdsBH.Replica.Gravitational.BohrIdealDecoder
import SixBirdsBH.Replica.Gravitational.BohrStreamingWireCost

/-! The polar decoder on the compressed memory of the selected retaining
instrument. Its complete error is controlled by the original ground Gram. -/
noncomputable section
open Matrix Finset SixBirdsBH.Recovery SixBirdsQGGR
open SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix MatrixOrder ComplexInnerProductSpace

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def bohrMemoryBranch {L : Type*} [Fintype L]
    (memory : I → I → EuclideanSpace ℂ L) (j : I) : Matrix L I ℂ :=
  fun b i => memory j i b

private theorem bohr_memory_branch_gram {L : Type*} [Fintype L]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (n : ℕ)
    (memory : I → I → EuclideanSpace ℂ L) (j : I)
    (hGram : ∀ i i', ⟪memory j i, memory j i'⟫ =
      ⟪bohrRadiationVector E O g Ω δ n j i, bohrRadiationVector E O g Ω δ n j i'⟫) :
    (bohrMemoryBranch memory j)ᴴ * bohrMemoryBranch memory j =
      (bohrRadiationBranch (bohrRetainedFrame E O g Ω δ n) j)ᴴ *
        bohrRadiationBranch (bohrRetainedFrame E O g Ω δ n) j := by
  ext i i'
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
    bohrMemoryBranch, bohrRadiationBranch, bohrRadiationVector, bohrRetainedHoleOp, mul_comm]
    using hGram i i'

/-- For the final memory produced by the exact streaming steps, the same
ground-population bound gives the full polar recovery inequality on
every finite reference and every matrix input. -/
theorem bohr_streaming_memory_polar_error {L : Type*} [Fintype L] [DecidableEq L]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hs : Function.Injective E) (ground : I) (n : ℕ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hPop : ∀ i, bohrExcitedPopulation ground
      (bohrTickDensity E O g Ω hδ (SixBirdsBH.Evaporation.basisState i) n) ≤ η)
    (memory : I → I → EuclideanSpace ℂ L)
    (hGram : ∀ j i i', ⟪memory j i, memory j i'⟫ =
      ⟪bohrRadiationVector E O g Ω δ n j i, bohrRadiationVector E O g Ω δ n j i'⟫) :
    ∃ (M : KrausFamily I L I) (decoder : KrausFamily L I (Option L)),
      M.op = bohrMemoryBranch memory ∧
      ∀ (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ),
        traceNorm (krausMap (((M.comp decoder).withReference (Fin r)).op) X - X) ≤
          (2 * (1 - Real.sqrt (1 - η)) + η) * traceNorm X := by
  let original := bohrRetainedRadiationChannel E O g Ω hδ n
  have hg (j : I) : (bohrMemoryBranch memory j)ᴴ * bohrMemoryBranch memory j =
      (original.op j)ᴴ * original.op j := bohr_memory_branch_gram E O g Ω δ n memory j (hGram j)
  let M : KrausFamily I L I :=
    ⟨bohrMemoryBranch memory, by simp only [hg]; exact original.complete⟩
  obtain ⟨hlo, hhi⟩ := bohr_retained_ground_gram E O g Ω hδ hs ground n hPop
  have hM : (M.op ground)ᴴ * M.op ground = (original.op ground)ᴴ * original.op ground := hg ground
  have hlo' : (1 - η) • (1 : Matrix I I ℂ) ≤ (M.op ground)ᴴ * M.op ground := by
    rw [hM]
    exact hlo
  have hhi' : (M.op ground)ᴴ * M.op ground ≤ 1 := by rw [hM]; exact hhi
  let hA := (bohr_polar_ground_gram_bounds (M.op ground) hη₀ hη₁ hlo' hhi').1
  refine ⟨M, bohrPolarDecoder (M.op ground) hA ground, rfl, fun _ X => ?_⟩
  exact bohr_polar_decoded_trace_bound ground hη₀ hη₁ M hlo' hhi' X

/-- An exact unitary streaming compressor on the binary packet encoding,
followed by the polar map on (2d) memory qubits. All consumed packets are
returned in zero on the source support, and the complete error estimate
uses the original absorption bound. -/
theorem bohr_streaming_padded_receiver {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω : ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hs : Function.Injective E) (ground : Fin (2 ^ d))
    (n : ℕ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hPop : ∀ i, bohrExcitedPopulation ground
      (bohrTickDensity E O g Ω hδ (SixBirdsBH.Evaporation.basisState i) n) ≤ η) :
    let M := Fin (2 ^ (2 * d))
    let P := Fin (2 ^ bohrPacketWires E)
    let I := Fin (2 ^ d)
    let W := EuclideanSpace ℂ (M × P)
    ∃ (memory : ℕ → I → I → EuclideanSpace ℂ M) (unitary : ℕ → W ≃ₗᵢ[ℂ] W)
      (channel : KrausFamily I M I) (decoder : KrausFamily M I (Option M)),
      (∀ j i, memory 0 j i = EuclideanSpace.single 0 (if j = i then 1 else 0)) ∧
      (∀ (t : ℕ) (j i : I) (b : M) (p : P),
        unitary t (bohrPaddedPacket (bohrPacketEncoding E) (bohrPacketSlice
          (finiteEmissionOperations E O g Ω δ) (memory t) j i)) (b, p) =
          if p = 0 then memory (t + 1) j i b else 0) ∧
      channel.op = bohrMemoryBranch (memory n) ∧
      ∀ (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ),
        traceNorm (krausMap (((channel.comp decoder).withReference (Fin r)).op) X - X) ≤
          (2 * (1 - Real.sqrt (1 - η)) + η) * traceNorm X := by
  have hB : Fintype.card (Fin (2 ^ d)) ^ 2 ≤ 2 ^ (2 * d) := by
    rw [Fintype.card_fin, Nat.mul_comm, pow_mul]
  obtain ⟨memory, unitary, hz, hstep, hGram⟩ :=
    bohr_streaming_sequence E O g Ω δ hB 0 0 (bohrPacketEncoding E)
  obtain ⟨channel, decoder, hOp, hError⟩ :=
    bohr_streaming_memory_polar_error E O g Ω hδ hs ground n hη₀ hη₁ hPop (memory n)
      (fun j i i' => hGram n j i j i')
  exact ⟨memory, unitary, channel, decoder, hz, hstep, hOp, hError⟩

#print axioms bohr_streaming_memory_polar_error
#print axioms bohr_streaming_padded_receiver

end SixBirdsBH.Replica.Gravitational
