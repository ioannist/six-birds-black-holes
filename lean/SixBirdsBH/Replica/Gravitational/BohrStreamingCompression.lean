import SixBirdsBH.Replica.Gravitational.BohrStreamingSupport

/-! One exact streaming compression unitary on the entire padded memory
and incoming packet. The same unitary applies to every source input. -/
noncomputable section
open Matrix Finset
open scoped BigOperators

namespace SixBirdsBH.Replica.Gravitational

/-- Populate named columns of a complete orthonormal basis without
moving the remaining index set. -/
theorem bohr_extend_register_basis {J L : Type*} [Fintype L]
    (e : J ↪ L) (source : J → EuclideanSpace ℂ L) (hsource : Orthonormal ℂ source) :
    ∃ fullBasis : OrthonormalBasis L ℂ (EuclideanSpace ℂ L), ∀ i, fullBasis (e i) = source i := by
  classical
  let targetIndices := Set.range e
  let chart := Equiv.ofInjective e e.injective
  let v (k : L) : EuclideanSpace ℂ L :=
    if hk : k ∈ targetIndices then source (chart.symm ⟨k, hk⟩) else 0
  have hv : Orthonormal ℂ (targetIndices.restrict v) := by
    have he : targetIndices.restrict v = (fun k : targetIndices => source (chart.symm k)) := by
      funext k
      simp [v, Set.restrict, k.property]
    rw [he]
    exact hsource.comp _ chart.symm.injective
  obtain ⟨fullBasis, hfull⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := L))
  refine ⟨fullBasis, fun i => ?_⟩
  rw [hfull _ ⟨i, rfl⟩]
  have hi : e i ∈ targetIndices := ⟨i, rfl⟩
  simp [v, hi, chart, Equiv.ofInjective_symm_apply]

/-- Every subspace that fits in memory can be unitarily placed in the
memory-times-vacuum sector, including when the subspace has rank zero. -/
theorem bohr_streaming_unitary_reset {B P : ℕ} (zeroPacket : Fin P)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin B × Fin P)))
    (hV : Module.finrank ℂ V ≤ B) :
    ∃ U : EuclideanSpace ℂ (Fin B × Fin P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin B × Fin P),
      ∀ v ∈ V, ∀ b p, p ≠ zeroPacket → U v (b, p) = 0 := by
  classical
  let e : Fin (Module.finrank ℂ V) ↪ Fin B × Fin P :=
    ⟨fun i => (Fin.castLE hV i, zeroPacket), fun _ _ h => Fin.ext (congrArg (fun a => a.1.val) h)⟩
  let source := stdOrthonormalBasis ℂ V
  have hsource : Orthonormal ℂ (fun i => (source i).val) := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp source.orthonormal
  obtain ⟨fullBasis, hbasis⟩ := bohr_extend_register_basis e (fun i => (source i).val) hsource
  refine ⟨fullBasis.repr, ?_⟩
  intro x hx b p hp
  let y : V := ⟨x, hx⟩
  have hexpand : x = ∑ i, source.repr y i • (source i).val := by
    have hh := congrArg V.subtype (source.sum_repr y)
    simpa only [map_sum, map_smul] using hh.symm
  rw [hexpand, map_sum]
  simp only [map_smul]
  rw [show (∑ i, source.repr y i • fullBasis.repr (source i).val) =
      ∑ i, source.repr y i • EuclideanSpace.single (e i) (1 : ℂ) by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hbasis, fullBasis.repr_self]]
  change EuclideanSpace.proj (b, p)
    (∑ i, source.repr y i • EuclideanSpace.single (e i) (1 : ℂ)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : (b, p) ≠ e i := fun h => hp (congrArg Prod.snd h)
  change (source.repr y i • EuclideanSpace.single (e i) (1 : ℂ)) (b, p) = 0
  simp [PiLp.smul_apply, hne]

variable {I : Type*} [Fintype I] [DecidableEq I]

def bohrPacketSlice {K : Type*} (T : K → Matrix I I ℂ)
    {L : Type*} [Fintype L] (memory : I → I → EuclideanSpace ℂ L) (j i : I) (k : K) :
    EuclideanSpace ℂ L := ∑ l : I, T k j l • memory l i

def bohrPaddedPacket {K L P : Type*} [Fintype K] [Fintype L] [Fintype P]
    [DecidableEq P] (encode : K ↪ P) (packet : K → EuclideanSpace ℂ L) :
    EuclideanSpace ℂ (L × P) :=
  WithLp.toLp 2 (fun p => ∑ k, if encode k = p.2 then packet k p.1 else 0)

/-- Given the two charged register sizes and the actual packet basis
encoding, this processes all the emitted amplitude vectors at once.
The next memory entries are computed from the preceding memory entries
and the selected physical Kraus operators. -/
theorem bohr_streaming_compression_step (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    {B P : ℕ} (hB : Fintype.card I ^ 2 ≤ B) (zeroPacket : Fin P)
    (encode : Option (EmissionFrequency E) ↪ Fin P)
    (memory : I → I → EuclideanSpace ℂ (Fin B)) :
    let arriving (j i : I) :=
      bohrPaddedPacket encode (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) memory j i)
    ∃ (U : EuclideanSpace ℂ (Fin B × Fin P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin B × Fin P))
      (next : I → I → EuclideanSpace ℂ (Fin B)),
      ∀ (j i : I) (b : Fin B) (p : Fin P),
        U (arriving j i) (b, p) = if p = zeroPacket then next j i b else 0 := by
  let arriving (j i : I) :=
    bohrPaddedPacket encode (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) memory j i)
  change ∃ (U : EuclideanSpace ℂ (Fin B × Fin P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin B × Fin P))
    (next : I → I → EuclideanSpace ℂ (Fin B)),
      ∀ (j i : I) (b : Fin B) (p : Fin P),
        U (arriving j i) (b, p) = if p = zeroPacket then next j i b else 0
  let V := Submodule.span ℂ (Set.range fun p : I × I => arriving p.1 p.2)
  have hrank : Module.finrank ℂ V ≤ B := by
    have h := finrank_range_le_card (R := ℂ) (fun p : I × I => arriving p.1 p.2)
    exact (by simpa [V, Fintype.card_prod, pow_two] using h : Module.finrank ℂ V ≤
      Fintype.card I ^ 2).trans hB
  obtain ⟨U, hU⟩ := bohr_streaming_unitary_reset zeroPacket V hrank
  refine ⟨U, (fun j i => WithLp.toLp 2 (fun b => U (arriving j i) (b, zeroPacket))), ?_⟩
  intro j i b p
  split_ifs with h
  · subst p
    rfl
  · exact hU _ (Submodule.subset_span ⟨(j, i), rfl⟩) b p h

#print axioms bohr_streaming_unitary_reset
#print axioms bohr_streaming_compression_step

end SixBirdsBH.Replica.Gravitational
