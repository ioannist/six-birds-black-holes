import SixBirdsBH.Limits.IslandCriticalSource
import SixBirdsBH.Limits.OrderingSupport
import SixBirdsBH.Limits.IslandCriticalOrbit

/-! The conditioned Bell source's radiation purity from the actual physical
stabilizers. The input labels are precisely Z words on the fixed wires. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.IslandCriticalSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open UniformNormalizerChannels FinalChannelSource UniformPurity
open OrderingSupport IslandCriticalSource IslandCriticalOrbit OrderingIsotropic EarlyClassical

variable {D T R B : Type*} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

private def fixedFlags (z : T → Bool) : D ⊕ T → Bool := Sum.elim (fun _ => false) z

omit [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] in
private theorem fixedFlags_injective : Function.Injective (fixedFlags (D:=D) (T:=T)) := by
  intro z w he
  funext t
  exact congrFun he (.inr t)

private theorem fixedZ_split (z : T → Bool) :
    relocate (sumBasisEquiv D T) (zPauli (fixedFlags (D:=D) z)).matrix =
      (1 : CMatrix (Basis D) (Basis D)) ⊗ₖ (zPauli z).matrix := by
  have hp : zPauli (fixedFlags (D:=D) z) = (identityPauli D).join (zPauli z) := by
    apply Pauli.ext_labels
    · rfl
    · intro w
      cases w <;> rfl
    · intro w
      rfl
  rw [hp, Pauli.join_matrix, identityPauli_matrix]

private theorem input_expansion :
    (wireTensor (maximallyMixed (Basis D)) (basisState (zeroWord T))).matrix =
      (Fintype.card (Basis (D ⊕ T)) : ℂ)⁻¹ •
        ∑ z : T → Bool, (zPauli (fixedFlags (D:=D) z)).matrix := by
  apply relocate_injective (sumBasisEquiv D T)
  have hx : ∀ a b : Basis D × Basis T, relocate (sumBasisEquiv D T)
      (wireTensor (maximallyMixed (Basis D)) (basisState (zeroWord T))).matrix a b =
      (maximallyMixed (Basis D)).matrix a.1 b.1 * (basisState (zeroWord T)).matrix a.2 b.2 := by
    intro a b
    rfl
  ext a b
  rw [hx, relocate_smul, relocate_sum]
  simp_rw [fixedZ_split]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  have hZ := congrArg (fun M : CMatrix (Basis T) (Basis T) => M a.2 b.2)
    (zero_density_z_expansion (W:=T))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hZ
  rw [hZ, basis_sum_card, Nat.cast_mul]
  have hD : (Fintype.card (Basis D) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hT : (Fintype.card (Basis T) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hM : (maximallyMixed (Basis D)).matrix a.1 b.1 =
      (Fintype.card (Basis D) : ℂ)⁻¹ * (1 : CMatrix (Basis D) (Basis D)) a.1 b.1 := by
    by_cases h : a.1 = b.1 <;> simp [maximallyMixed, Matrix.one_apply, h]
  rw [hM]
  field_simp

private def cutFamily (cut : D ⊕ T ≃ R ⊕ B)
    (word : List (CliffordGate (D ⊕ T))) (z : T → Bool) : Pauli (R ⊕ B) :=
  (stabilizerFamily word (fixedFlags z)).relabel cut

private theorem stabilizerFamily_after' {V : Type*} [Fintype V] [DecidableEq V]
    (word : List (CliffordGate V)) (b : V → Bool) :
    stabilizerFamily word b = pauliAfter word (zPauli b) :=
  pauli_matrix_injective ((stabilizerFamily_conjugation word b).symm.trans (pauliAfter_matrix word _))

private theorem cutFamily_eq (cut : D ⊕ T ≃ R ⊕ B)
    (word : List (CliffordGate (D ⊕ T))) (z : T → Bool) :
    cutFamily cut word z = stabilizerFamily (word.map (CliffordGate.map cut.toEmbedding))
      (fixedFlags z ∘ cut.symm) := by
  simp only [cutFamily, stabilizerFamily_after']
  rw [← FrameSynthesis.word_relabel]
  rfl

/-- Coefficients of fixed-wire Z stabilizers that survive at this radiation cut. -/
def radiationZ (cut : D ⊕ T ≃ R ⊕ B) (C : PhysicalNormalizerChannel (D ⊕ T)) : Finset (T → Bool) :=
  Finset.univ.filter (fun z => (cutFamily cut (channelWord C) z).rightPart.TrivialBits)

private theorem radiation_expansion (cut : D ⊕ T ≃ R ⊕ B)
    (C : PhysicalNormalizerChannel (D ⊕ T)) :
    (cutRadiation cut C (wireTensor (maximallyMixed (Basis D)) (basisState (zeroWord T)))).matrix =
      (Fintype.card (Basis R) : ℂ)⁻¹ •
        ∑ z ∈ radiationZ cut C, (cutFamily cut (channelWord C) z).leftPart.matrix := by
  let word := channelWord C
  let U := cliffordCircuitMatrix word
  change partialTraceRight (relocate (cutBasisEquiv cut) (U * _ * Uᴴ)) = _
  rw [input_expansion, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    relocate_smul, relocate_sum, partialTrace_smul, partialTrace_sum]
  simp_rw [show U = cliffordCircuitMatrix word from rfl, stabilizerFamily_conjugation]
  simp only [cutBasisEquiv, ← relocate_trans, ← Pauli.relabel_matrix, pauli_cut_trace]
  change (Fintype.card (Basis (D ⊕ T)) : ℂ)⁻¹ •
    (∑ z : T → Bool, if (cutFamily cut word z).rightPart.TrivialBits then
      (Fintype.card (Basis B) : ℂ) • (cutFamily cut word z).leftPart.matrix else 0) = _
  have hterm (z : T → Bool) :
      (if (cutFamily cut word z).rightPart.TrivialBits then
        (Fintype.card (Basis B) : ℂ) • (cutFamily cut word z).leftPart.matrix else 0) =
      (Fintype.card (Basis B) : ℂ) •
        (if (cutFamily cut word z).rightPart.TrivialBits then
          (cutFamily cut word z).leftPart.matrix else 0) := by split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.smul_sum, smul_smul, Fintype.card_congr (wireBasisEquiv cut), basis_sum_card, Nat.cast_mul]
  have hB : (Fintype.card (Basis B) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : ((Fintype.card (Basis R) : ℂ) * (Fintype.card (Basis B) : ℂ))⁻¹ *
      (Fintype.card (Basis B) : ℂ) = (Fintype.card (Basis R) : ℂ)⁻¹ := by field_simp
  rw [hc]
  simp [radiationZ, Finset.sum_filter, word]

/-- Exact radiation purity for the physical diary mixture and the unchanged
fixed-wire source, through the given physical Clifford. -/
theorem physical_radiation_purity_count (cut : D ⊕ T ≃ R ⊕ B)
    (C : PhysicalNormalizerChannel (D ⊕ T)) :
    purity (cutRadiation cut C (wireTensor (maximallyMixed (Basis D)) (basisState (zeroWord T)))) =
      ((radiationZ cut C).card : ℝ) / Fintype.card (Basis R) := by
  apply purity_of_orthogonal_sum _ _ (fun z => (cutFamily cut (channelWord C) z).leftPart.matrix)
    (radiation_expansion cut C)
  intro z hz z' hz'
  let word := (channelWord C).map (CliffordGate.map cut.toEmbedding)
  have hs (b : T → Bool) (hb : b ∈ radiationZ cut C) :
      fixedFlags b ∘ cut.symm ∈ supportedZ word := by
    rw [radiationZ, Finset.mem_filter] at hb
    simp only [supportedZ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← cutFamily_eq]
    exact hb.2
  rw [cutFamily_eq, cutFamily_eq, supported_radiation_orthogonal word _ (hs z hz) _ (hs z' hz')]
  have he : fixedFlags z ∘ cut.symm = fixedFlags z' ∘ cut.symm ↔ z = z' := by
    constructor
    · intro h
      apply fixedFlags_injective (D:=D)
      funext a
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (cut a)
    · rintro rfl
      rfl
  simp only [he]

private def fixedLabels : (T → ZMod 2) →ₗ[ZMod 2] BinaryLabel (D ⊕ T) where
  toFun z := (0, Sum.elim (fun _ => 0) z)
  map_add' a b := by
    apply Prod.ext
    · simp
    · funext w
      cases w <;> simp
  map_smul' c a := by
    apply Prod.ext
    · simp
    · funext w
      cases w <;> simp

omit [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] in
private theorem fixedLabels_injective : Function.Injective (fixedLabels (D:=D) (T:=T)) := by
  intro z w he
  funext t
  exact congrFun (congrArg Prod.snd he) (.inr t)

/-- The sign-free stabilizer subspace of the physical input. Its dimension
is the full number of fixed wires, with the mixed diary omitted. -/
def fixedInputSpace : IsoSubspace (D ⊕ T) (Fintype.card T) :=
  ⟨(fixedLabels (D:=D)).range, by
    constructor
    · rw [LinearMap.finrank_range_of_inj fixedLabels_injective, Module.finrank_fintype_fun_eq_card]
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      simp [fixedLabels, labelPairing_apply, dotProduct]⟩

private def inputCoordinates (cut : D ⊕ T ≃ R ⊕ B) (z : T → Bool) : (R ⊕ B) → ZMod 2 :=
  fun w => bitValue (fixedFlags z (cut.symm w))

omit [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] in
private theorem inputCoordinates_word (cut : D ⊕ T ≃ R ⊕ B) (z : T → Bool) :
    coefficientEquiv (R ⊕ B) (inputCoordinates cut z) = fixedFlags z ∘ cut.symm := by
  funext w
  change finTwoEquiv (bitValue (fixedFlags z (cut.symm w))) = fixedFlags z (cut.symm w)
  cases fixedFlags z (cut.symm w) <;> rfl

omit [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] in
private theorem fixedLabels_coordinates (cut : D ⊕ T ≃ R ⊕ B) (z : T → Bool) :
    (0, fun w => inputCoordinates cut z (cut w)) = fixedLabels ((coefficientEquiv T).symm z) := by
  apply Prod.ext
  · rfl
  · funext w
    rcases w with d | t
    · simp [inputCoordinates, fixedLabels, fixedFlags, bitValue]
    · simp only [inputCoordinates, Equiv.symm_apply_apply, fixedFlags, Sum.elim_inr]
      change bitValue (z t) = finTwoEquiv.symm (z t)
      cases z t <;> rfl

private theorem radiationZ_iff (cut : D ⊕ T ≃ R ⊕ B)
    (C : PhysicalNormalizerChannel (D ⊕ T)) (z : T → Bool) :
    z ∈ radiationZ cut C ↔
      labelImage C (fixedLabels ((coefficientEquiv T).symm z)) ∈ supportedOn (leftSet cut) := by
  rw [← fixedLabels_coordinates cut z, ← coefficient_support_iff C cut (inputCoordinates cut z),
    coefficientSupport_mem, inputCoordinates_word]
  simp [radiationZ, supportedZ, ← cutFamily_eq]

private def supportedEquiv (cut : D ⊕ T ≃ R ⊕ B) (C : PhysicalNormalizerChannel (D ⊕ T)) :
    ↥(radiationZ cut C) ≃ ↥((subspaceAction C fixedInputSpace).val ⊓ supportedOn (leftSet cut)) :=
  Equiv.ofBijective
    (fun z => ⟨labelImage C (fixedLabels ((coefficientEquiv T).symm z.val)),
      ⟨Submodule.mem_map.mpr ⟨_, ⟨(coefficientEquiv T).symm z.val, rfl⟩, rfl⟩,
        (radiationZ_iff cut C z.val).mp z.property⟩⟩) (by
    constructor
    · intro z w he
      apply Subtype.ext
      exact (coefficientEquiv T).symm.injective
        (fixedLabels_injective ((labelImage C).injective (congrArg Subtype.val he)))
    · intro v
      obtain ⟨p, ⟨z, rfl⟩, hz⟩ := Submodule.mem_map.mp v.property.1
      let u := coefficientEquiv T z
      have hu : labelImage C (fixedLabels ((coefficientEquiv T).symm u)) = v.val := by
        simpa only [u, Equiv.symm_apply_apply] using hz
      refine ⟨⟨u, (radiationZ_iff cut C u).mpr ?_⟩, Subtype.ext hu⟩
      rw [hu]
      exact v.property.2)

/-- Every physical cut of the same Clifford output has the entropy readout
from its radiation-supported subspace. This retains the common group across
all cuts and allows the formation label to be arbitrary. -/
theorem quantum_physical_entropy_rank {F Z : Type*} [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z] (f : F → Bool) (cut : ClassicalWires D F Z ≃ R ⊕ B)
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
    renyiTwoBits (cutRadiation cut C
      (wireTensor (maximallyMixed (Basis D)) (basisState (flagWord (formationFlags (Z:=Z) f))))) =
      (Fintype.card R : ℝ) - Module.finrank (ZMod 2)
        ↥((subspaceAction C fixedInputSpace).val ⊓ supportedOn (leftSet cut)) := by
  classical
  let S := (subspaceAction C fixedInputSpace).val ⊓ supportedOn (leftSet cut)
  have hcard : (radiationZ cut C).card = 2 ^ Module.finrank (ZMod 2) S := by
    rw [← Fintype.card_coe, Fintype.card_congr (supportedEquiv cut C)]
    rw [Module.card_eq_pow_finrank (K:=ZMod 2), ZMod.card]
  rw [quantum_physical_entropy_fixed_zero, renyiTwoBits_eq_purity]
  change -Real.log (purity (cutRadiation cut C
    (wireTensor (maximallyMixed (Basis D)) (basisState (zeroWord (F ⊕ Z)))))) / Real.log 2 = _
  rw [physical_radiation_purity_count, hcard]
  change -Real.log (((2 : ℕ)^Module.finrank (ZMod 2) S : ℕ) / (Fintype.card (Basis R) : ℝ)) /
    Real.log 2 = _
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have hd : Real.log (Fintype.card (Basis R)) / Real.log 2 = Fintype.card R :=
    (maximallyMixed_entropy (Basis R)).symm.trans (maximallyMixed_qubits_entropy R)
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [show -(↑(Module.finrank (ZMod 2) S) * Real.log 2 - Real.log (Fintype.card (Basis R))) /
      Real.log 2 = Real.log (Fintype.card (Basis R)) / Real.log 2 -
        Module.finrank (ZMod 2) S by field_simp [hlog]; ring]
  rw [hd]

#print axioms physical_radiation_purity_count
#print axioms quantum_physical_entropy_rank

end SixBirdsBH.Limits.IslandCriticalSupport
