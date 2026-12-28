import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.Closure.Translation.Access
import SixBirdsBH.Access.Partner.OriginalLudersG0F37
import SixBirdsBH.Access.Quantum.SharedBCompatibility
import SixBirdsBH.Access.Quantum.OriginalCoherentPartner
import SixBirdsBH.Access.Quantum.FlaggedPortBound
import SixBirdsBH.Access.MonogamyNorm
import SixBirdsBH.Limits.NativeBudgetReturn
import SixBirdsBH.Access.Cech.Return

noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix Kronecker ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Closure

namespace SixBirdsBH.AllSixFinite

/-- The state for the late experiment is evaluated after step 3. The old
record is read on C,L,D before the release of B at clock 4. -/
def latePreRelease : Fin 6 := 4

theorem c5_late_clock_word :
    allSixSchedule.compiledStep (3 : Fin 5) = lateWord ∧
    allSixSchedule.compiled latePreRelease.val = initialWord ++ secondWord ++ lateWord ∧
    (order wC).val < 3 ∧ (order wL).val < 3 ∧ (order wD).val < 3 ∧
    (order wB).val = 3 ∧ 3 < (order wA).val := by
  refine ⟨compiledStep_eq 3, compiled_eq 4, ?_⟩
  decide

section RecordBoundary

variable {F₀ : Fin 6 → Type} [∀ t, Fintype (F₀ t)] (cap : ℕ)
  (lim : TemporalProgram.Limits) (Ω : Sigma F₀ → Type)

theorem c5_idle_record_any_cap :
    ∃ r : Translation.Access.Record (order:=order) (cap:=cap) (lim:=lim)
        (A:=Bool) (B:=Bool) Ω,
      r.1 = Contexts.idle order cap F₀ lim ∧
      (Contexts.endClock order cap F₀ lim r.1).val = 0 := by
  exact ⟨⟨Contexts.idle order cap F₀ lim, fun _ => (false,false)⟩, rfl,
    (Contexts.idle_spec order cap F₀ lim).2.2⟩

theorem c5_record_has_no_all_late_clock_preserving_cover
    {L : Type} (clock : L → Fin 6) (hLate : ∀ l, clock l = latePreRelease) :
    ¬ ∃ cover : Translation.Access.Record (order:=order) (cap:=cap) (lim:=lim)
        (A:=Bool) (B:=Bool) Ω → L,
      ∀ r, clock (cover r) = Contexts.endClock order cap F₀ lim r.1 := by
  rintro ⟨cover, hcover⟩
  obtain ⟨r, _, h₀⟩ := c5_idle_record_any_cap cap lim Ω
  have he := congrArg Fin.val (hcover r)
  rw [hLate, h₀] at he
  exact (by decide : latePreRelease.val ≠ 0) he

end RecordBoundary

open SixBirdsBH.Access SixBirdsBH.Instruments
open SixBirdsBH.Limits.NativeBudgetReturn (adjoint_isometry density_encode_adjoint_cancel)

private abbrev CLBA := PairBasis × PairBasis

private def regroupCLBA : SpectatorBasis ≃ CLBA where
  toFun x := (![x.1 0,x.2 0], ![x.1 1,x.2 1])
  invFun x := (![x.1 0,x.2 0], ![x.1 1,x.2 1])
  left_inv x := by apply Prod.ext <;> funext q <;> fin_cases q <;> rfl
  right_inv x := by apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

private def clbaWires : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private theorem clba_chart :
    (wireBasisEquiv clbaWires).trans (spectatorPairs.trans regroupCLBA) =
      sumBasisEquiv (Fin 2) (Fin 2) := by
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

private def baWord : List (CliffordGate (Fin 2)) := [.single .h 1,.single .s 1]
private def baOperator : CMatrix PairBasis PairBasis := cliffordCircuitMatrix baWord

private theorem w_chart :
    relocate regroupCLBA virtualOperator = pairOperator ⊗ₖ (1 : CMatrix PairBasis PairBasis) := by
  unfold virtualOperator pairOperator
  rw [relocate_trans, show virtualWord = (pairWord.map
    (CliffordGate.map Function.Embedding.inl)).map (CliffordGate.map clbaWires.toEmbedding) from rfl,
    cliffordWord_map_equiv, relocate_trans, clba_chart, cliffordWord_map_inl]
  exact relocate_inverse _ _

private theorem a_chart :
    relocate regroupCLBA lateOperator = (1 : CMatrix PairBasis PairBasis) ⊗ₖ baOperator := by
  unfold lateOperator baOperator
  rw [relocate_trans, show spectatorLate = (baWord.map
    (CliffordGate.map Function.Embedding.inr)).map (CliffordGate.map clbaWires.toEmbedding) from rfl,
    cliffordWord_map_equiv, relocate_trans, clba_chart, cliffordWord_map_inr]
  exact relocate_inverse _ _

private theorem post_commute : lateOperator * virtualOperator = virtualOperator * lateOperator := by
  suffices hh : relocate regroupCLBA (lateOperator * virtualOperator) =
      relocate regroupCLBA (virtualOperator * lateOperator) by
    simpa only [relocate_inverse] using congrArg (relocate regroupCLBA.symm) hh
  rw [relocate_mul, relocate_mul, w_chart, a_chart, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp

/-- The coherent W inverse, in C,L,B,A coordinates. Its adjoint is the
chronological H then CX word on the first two wires. -/
def latePartnerDecoder : CMatrix SpectatorBasis SpectatorBasis := virtualOperatorᴴ

private theorem w_isometry : IsEncoding virtualOperator :=
  relocate_isometry _ _ (cliffordCircuit_isClifford virtualWord).1

theorem latePartnerDecoder_isometry : IsEncoding latePartnerDecoder :=
  adjoint_isometry _ w_isometry

private theorem post_decodes :
    latePartnerDecoder * virtualPost 4 = lateOperator := by
  rw [virtualPost_from_four _ (by decide), post_commute]
  unfold latePartnerDecoder
  rw [← Matrix.mul_assoc, show virtualOperatorᴴ * virtualOperator = 1 from w_isometry,
    Matrix.one_mul]

private def pairHSA : CMatrix PairBasis PairBasis := baOperator

private theorem a_chart_la :
    lateOperator = (1 : CMatrix PairBasis PairBasis) ⊗ₖ pairHSA := by
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 :=
    { toFun := Sum.elim ![0,2] ![1,3]
      invFun := ![.inl 0,.inr 0,.inl 1,.inr 1]
      left_inv := by rintro (q|q) <;> fin_cases q <;> rfl
      right_inv := by intro q; fin_cases q <;> rfl }
  have he : (wireBasisEquiv e).trans spectatorPairs = sumBasisEquiv (Fin 2) (Fin 2) := by
    apply Equiv.ext
    intro x
    apply Prod.ext <;> funext q <;> fin_cases q <;> rfl
  unfold lateOperator pairHSA baOperator
  rw [show spectatorLate = (baWord.map
    (CliffordGate.map Function.Embedding.inr)).map (CliffordGate.map e.toEmbedding) from rfl,
    cliffordWord_map_equiv, relocate_trans, he, cliffordWord_map_inr]
  exact relocate_inverse _ _

private def rotatedFormation {T : Type} [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T)) : Density (PairBasis × T) :=
  (formationPair F₀).encode (pairHSA ⊗ₖ (1 : CMatrix T T))
    (local_product_isometry _ _ (cliffordCircuit_isClifford baWord).1 (by simp [IsEncoding]))

private theorem decoded_spectator {T : Type} [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T)) :
    ((virtualSpectator F₀ 4).encode (latePartnerDecoder ⊗ₖ (1 : CMatrix T T))
      (local_product_isometry _ _ latePartnerDecoder_isometry (by simp [IsEncoding]))).reindex
      (Equiv.prodAssoc PairBasis PairBasis T) =
      bellCB.tensor (rotatedFormation F₀) := by
  unfold virtualSpectator
  have he : (latePartnerDecoder ⊗ₖ (1 : CMatrix T T)) *
      (virtualPost 4 ⊗ₖ (1 : CMatrix T T)) = lateOperator ⊗ₖ (1 : CMatrix T T) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, post_decodes]
  have hi : IsEncoding (lateOperator ⊗ₖ (1 : CMatrix T T)) :=
    local_product_isometry _ _ (relocate_isometry _ _
      (cliffordCircuit_isClifford spectatorLate).1) (by simp [IsEncoding])
  rw [density_encode_comp _ _ _ _ _ (he.symm ▸ hi), density_reindex_encode]
  apply density_ext
  change relocate _ (_ * _) * _ * (relocate _ (_ * _))ᴴ = _
  rw [he]
  unfold earlySpectator
  have hs := density_reindex_symm (bellCB.tensor (formationPair F₀))
    (Equiv.prodAssoc PairBasis PairBasis T).symm
  simp only [Equiv.symm_symm] at hs
  rw [hs]
  have hl : relocate (Equiv.prodAssoc PairBasis PairBasis T)
      (lateOperator ⊗ₖ (1 : CMatrix T T)) =
      (1 : CMatrix PairBasis PairBasis) ⊗ₖ (pairHSA ⊗ₖ (1 : CMatrix T T)) := by
    rw [a_chart_la]
    ext x y
    exact mul_assoc _ _ _
  change relocate _ _ * (bellCB.matrix ⊗ₖ (formationPair F₀).matrix) *
      (relocate _ _)ᴴ = _
  rw [hl, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

/-- This is the actual clock-four physical density in the factor chart, after
the coherent exterior decoder. The untouched environment is still present. -/
def decodedLateState {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E)) :
    Density ((SpectatorBasis × T) × (DiaryBasis × R)) :=
  ((ρ.reindex (spectatorChart e)).encode
    ((latePartnerDecoder ⊗ₖ (1 : CMatrix T T)) ⊗ₖ (1 : CMatrix (DiaryBasis × R) _))
    (local_product_isometry _ _
      (local_product_isometry _ _ latePartnerDecoder_isometry (by simp [IsEncoding]))
      (by simp [IsEncoding])))

private theorem decoded_trace_diary {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype T]
    [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (δ : Density (DiaryBasis × R))
    (h : ρ.reindex (spectatorChart e) = (virtualSpectator F₀ 4).tensor δ) :
    (decodedLateState e ρ).marginalRight.reindex (Equiv.prodAssoc PairBasis PairBasis T) =
      bellCB.tensor (rotatedFormation F₀) := by
  unfold decodedLateState
  rw [h]
  have hd : (((virtualSpectator F₀ 4).tensor δ).encode
      ((latePartnerDecoder ⊗ₖ (1 : CMatrix T T)) ⊗ₖ (1 : CMatrix (DiaryBasis × R) _))
      (local_product_isometry _ _
        (local_product_isometry _ _ latePartnerDecoder_isometry (by simp [IsEncoding]))
        (by simp [IsEncoding]))).marginalRight =
      (virtualSpectator F₀ 4).encode (latePartnerDecoder ⊗ₖ (1 : CMatrix T T))
        (local_product_isometry _ _ latePartnerDecoder_isometry (by simp [IsEncoding])) := by
    apply density_ext
    change partialTraceRight (_ * _ * _) = _
    rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])]
    change _ * ((virtualSpectator F₀ 4).tensor δ).marginalRight.matrix * _ = _
    rw [density_tensor_marginal]
    rfl
  rw [hd, decoded_spectator]

/-- View the decoded CB port in B,C order. -/
def decodedPartnerPort {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E)) :
    Density (Qubit × Qubit) :=
  (((decodedLateState e ρ).marginalRight.reindex (Equiv.prodAssoc PairBasis PairBasis T)
    ).marginalRight.reindex pairQubits).reindex (Equiv.prodComm _ _)

private theorem partner_port {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype T]
    [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (δ : Density (DiaryBasis × R))
    (h : ρ.reindex (spectatorChart e) = (virtualSpectator F₀ 4).tensor δ) :
    decodedPartnerPort e ρ = bellDensity Qubit := by
  unfold decodedPartnerPort
  rw [decoded_trace_diary _ _ _ _ h, density_tensor_marginal]
  have hr := density_reindex_symm (bellDensity Qubit) pairQubits.symm
  simp only [Equiv.symm_symm] at hr
  rw [bellCB, hr]
  apply density_ext
  ext ⟨i,j⟩ ⟨k,l⟩
  change (bellDensity Qubit).matrix (j,i) (l,k) = (bellDensity Qubit).matrix (i,j) (k,l)
  simp [bellDensity_matrix, eq_comm]

theorem c5_decoded_partner_all_preparations :
    (∀ d f, decodedPartnerPort classicalEnvironment (classicalState d f 4) = bellDensity Qubit) ∧
    (∀ f, decodedPartnerPort quantumEnvironment (quantumState f 4) = bellDensity Qubit) ∧
    (∀ d, decodedPartnerPort classicalPurifiedEnvironment (classicalPurifiedState d 4) =
      bellDensity Qubit) ∧
    decodedPartnerPort refFormation (quantumPurifiedState 4) = bellDensity Qubit := by
  exact ⟨fun d f => partner_port _ _ _ _ (classical_virtual_factorization d f 4 (by decide)),
    fun f => partner_port _ _ _ _ (quantum_virtual_factorization f 4 (by decide)),
    fun d => partner_port _ _ _ _ (classical_purified_virtual_factorization d 4 (by decide)),
    partner_port _ _ _ _ (quantum_purified_virtual_factorization 4 (by decide))⟩

private def bitPair (a b : Qubit) : PairBasis := pairQubits.symm (a,b)

private theorem bits0 (a b : Qubit) : bitPair a b 0 = a := rfl
private theorem bits1 (a b : Qubit) : bitPair a b 1 = b := rfl

private theorem sum_pair {M : Type*} [AddCommMonoid M] (g : PairBasis → M) :
    (∑ x : PairBasis, g x) = ∑ a : Qubit, ∑ b : Qubit, g (bitPair a b) := by
  rw [← Equiv.sum_comp pairQubits.symm, Fintype.sum_prod_type]
  rfl

private theorem one_pair (a b c d : Qubit) :
    (1 : CMatrix PairBasis PairBasis) (bitPair a b) (bitPair c d) =
      (1 : CMatrix Qubit Qubit) a c * (1 : CMatrix Qubit Qubit) b d := by
  simp only [Matrix.one_apply, bitPair, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : a = c <;> by_cases k : b = d <;> simp [h,k]

private theorem pair_single_left (g : SingleClifford) :
    relocate pairQubits (CliffordGate.single g (0 : Fin 2)).matrix =
      g.matrix hadamardCoefficient ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change _ = _ * (1 : CMatrix Qubit Qubit) b d
  simp only [relocate,Matrix.submatrix_apply,singleGate_matrix_apply,Matrix.one_apply]
  have h : ((fun q : {w : Fin 2 // w ≠ (0 : Fin 2)} => pairQubits.symm (a,b) q.val) =
      (fun q => pairQubits.symm (c,d) q.val)) ↔ b = d := by
    constructor
    · intro he
      exact congrFun he ⟨1,by decide⟩
    · intro he
      funext q
      rcases q with ⟨q,hq⟩
      fin_cases q
      · exact (hq rfl).elim
      · exact he
  rw [show pairQubits.symm (a,b) 0 = a from rfl, show pairQubits.symm (c,d) 0 = c from rfl]
  simp only [h]

private theorem pair_single_right (g : SingleClifford) :
    relocate pairQubits (CliffordGate.single g (1 : Fin 2)).matrix =
      (1 : CMatrix Qubit Qubit) ⊗ₖ g.matrix hadamardCoefficient := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [relocate, Matrix.submatrix_apply, singleGate_matrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  have h : ((fun q : {w : Fin 2 // w ≠ (1 : Fin 2)} => pairQubits.symm (a,b) q.val) =
      (fun q => pairQubits.symm (c,d) q.val)) ↔ a = c := by
    constructor
    · intro he
      exact congrFun he ⟨0,by decide⟩
    · intro he
      funext q
      rcases q with ⟨q,hq⟩
      fin_cases q
      · exact he
      · exact (hq rfl).elim
  rw [show pairQubits.symm (a,b) 1 = b from rfl, show pairQubits.symm (c,d) 1 = d from rfl]
  simp only [h]
  exact mul_comm _ _

private def aRotation : CMatrix Qubit Qubit :=
  SingleClifford.s.matrix hadamardCoefficient * SingleClifford.h.matrix hadamardCoefficient

private theorem aRotation_pair :
    relocate pairQubits pairHSA = (1 : CMatrix Qubit Qubit) ⊗ₖ aRotation := by
  simp only [pairHSA, baOperator, baWord, cliffordCircuitMatrix, Matrix.one_mul,
    relocate_mul, pair_single_right, aRotation]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

private theorem aRotation_isometry : IsEncoding aRotation := by
  have hi := relocate_isometry pairQubits _ (cliffordCircuit_isClifford baWord).1
  change IsEncoding (relocate pairQubits pairHSA) at hi
  rw [aRotation_pair] at hi
  change ((1 : CMatrix Qubit Qubit) ⊗ₖ aRotation)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ aRotation) = 1 at hi
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul] at hi
  ext i j
  have h := congrArg (fun M : CMatrix (Qubit × Qubit) _ => M (0,i) (0,j)) hi
  simpa [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq] using h

private theorem coefficient_is_real : star hadamardCoefficient = hadamardCoefficient := by
  simp [hadamardCoefficient]

private theorem coefficient_star_real : (starRingEnd ℂ) hadamardCoefficient = hadamardCoefficient :=
  coefficient_is_real

private theorem hsq : hadamardCoefficient * hadamardCoefficient = (1/2 : ℂ) := by
  simpa only [coefficient_is_real] using hadamardCoefficient_norm

private theorem conditioned_formation_A (f : FormationFlag) :
    (((formationPair (noReference (formationInput f))).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).marginalRight = maximallyMixed Qubit := by
  apply density_ext
  ext a b
  change (∑ l : Qubit, ∑ _ : PUnit, (formationPair (noReference (formationInput f))).matrix
    (bitPair l a,PUnit.unit) (bitPair l b,PUnit.unit)) = _
  simp only [formation_pair_conditioned_entry, Fintype.sum_unique]
  let flip (u v : Qubit) := if u = 0 then v else if v = 0 then (1 : Qubit) else 0
  have hf (l a : Qubit) :
      formationBellAmplitude f (bitPair l a) =
        if a = flip l (if f.2 then 1 else 0) then
          SingleClifford.h.matrix hadamardCoefficient l (if f.1 then 1 else 0) else 0 := rfl
  simp only [hf]
  rcases f with ⟨u,v⟩
  cases u <;> cases v <;> fin_cases a <;> fin_cases b <;>
    norm_num [SingleClifford.matrix, flip, Qubit, Fin.sum_univ_succ, coefficient_is_real,
      coefficient_star_real, hsq, maximallyMixed, Matrix.diagonal_apply]

private theorem purified_formation_A :
    (((formationPair (bellDensity PairBasis)).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).marginalRight = maximallyMixed Qubit := by
  have hm : (formationPair (bellDensity PairBasis)).marginalRight =
      maximallyMixed PairBasis := by
    apply density_ext
    unfold formationPair
    change partialTraceRight ((pairOperator ⊗ₖ (1 : CMatrix PairBasis _)) *
      _ * (pairOperator ⊗ₖ (1 : CMatrix PairBasis _))ᴴ) = _
    rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])]
    change pairOperator * (bellDensity PairBasis).marginalRight.matrix * pairOperatorᴴ = _
    rw [bellDensity_marginal]
    have h : (maximallyMixed PairBasis).matrix = (1/4 : ℂ) • (1 : CMatrix PairBasis PairBasis) := by
      have hc : Fintype.card PairBasis = 4 := by decide
      ext i j
      simp only [maximallyMixed, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, hc]
      by_cases h : i = j <;> simp [h]
    rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      show pairOperator * pairOperatorᴴ = 1 from mul_eq_one_comm.mp pairOperator_isometry]
  rw [hm]
  apply density_ext
  ext i j
  change (∑ l : Qubit, (maximallyMixed PairBasis).matrix (bitPair l i) (bitPair l j)) = _
  have hc : Fintype.card PairBasis = 4 := by decide
  simp only [maximallyMixed, Matrix.diagonal_apply, hc, Fintype.card_fin, bitPair,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and, Finset.sum_const, Finset.card_univ]
  by_cases h : i = j <;> simp [h, Qubit] <;> ring

private theorem rotated_formation_A {T : Type} [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T))
    (h : (((formationPair F₀).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).marginalRight = maximallyMixed Qubit) :
    ((((rotatedFormation F₀).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).marginalRight) = maximallyMixed Qubit := by
  have he : (((rotatedFormation F₀).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).matrix =
    (aRotation ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      ((((formationPair F₀).marginalRight.reindex pairQubits).reindex
        (Equiv.prodComm _ _)).matrix) *
      (aRotation ⊗ₖ (1 : CMatrix Qubit Qubit))ᴴ := by
    simp only [rotatedFormation, Density.marginalRight]
    change relocate (Equiv.prodComm Qubit Qubit) (relocate pairQubits (partialTraceRight
      ((pairHSA ⊗ₖ (1 : CMatrix T T)) * (formationPair F₀).matrix *
        (pairHSA ⊗ₖ (1 : CMatrix T T))ᴴ))) = _
    rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])]
    simp only [relocate_mul, relocate_adjoint, aRotation_pair]
    have hc : relocate (Equiv.prodComm Qubit Qubit)
        ((1 : CMatrix Qubit Qubit) ⊗ₖ aRotation) =
        aRotation ⊗ₖ (1 : CMatrix Qubit Qubit) := by
      ext i j
      exact mul_comm _ _
    rw [hc]
    rfl
  have hh := congrArg (fun M : CMatrix (Qubit × Qubit) _ => partialTraceRight M) he
  dsimp only at hh
  rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])] at hh
  apply density_ext
  change _ = (maximallyMixed Qubit).matrix
  change _ = aRotation * (((formationPair F₀).marginalRight.reindex pairQubits).reindex
    (Equiv.prodComm _ _)).marginalRight.matrix * aRotationᴴ at hh
  rw [h] at hh
  change partialTraceRight ((((rotatedFormation F₀).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).matrix) = _
  rw [hh]
  have hm : (maximallyMixed Qubit).matrix = (1/2 : ℂ) • (1 : CMatrix Qubit Qubit) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply, Qubit]
  rw [hm,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show aRotation * aRotationᴴ = 1 from mul_eq_one_comm.mp aRotation_isometry]

open SixBirdsBH.P3FlaggedPortOptimum (ABC)
open SixBirdsBH.P3SharedBCompatibility (SharedCompatible)
open SixBirdsBH.P3OriginalLudersG0History (bare)
open SixBirdsBH.P3OriginalCoherentPartner (phaseBell_false)

private def abcChart (T : Type) :
    (PairBasis × (PairBasis × T)) ≃ ABC × (Qubit × T) :=
  ((Equiv.prodCongr pairQubits (Equiv.prodCongr pairQubits (Equiv.refl T)))).trans
    { toFun := fun x => (((x.2.1.2,x.1.2),x.1.1),(x.2.1.1,x.2.2))
      invFun := fun x => ((x.1.2,x.1.1.2),((x.2.1,x.1.1.1),x.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The actual uninserted A,B,C_dec port, with the old L and D and all
references traced out. -/
def lateABC {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
    [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E)) : Density ABC :=
  (((decodedLateState e ρ).marginalRight.reindex (Equiv.prodAssoc PairBasis PairBasis T)
    ).reindex (abcChart T)).marginalRight

private theorem late_abc_return {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (δ : Density (DiaryBasis × R))
    (h : ρ.reindex (spectatorChart e) = (virtualSpectator F₀ 4).tensor δ)
    (hA : (((formationPair F₀).marginalRight.reindex pairQubits).reindex
      (Equiv.prodComm _ _)).marginalRight = maximallyMixed Qubit) :
    (lateABC e ρ).matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false := by
  unfold lateABC
  rw [decoded_trace_diary _ _ _ _ h]
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  change (∑ x : Qubit × T, (bellDensity Qubit).matrix (c,b) (c',b') *
    (rotatedFormation F₀).matrix (bitPair x.1 a,x.2) (bitPair x.1 a',x.2)) = _
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hr := congrArg (fun σ : Density Qubit => σ.matrix a a') (rotated_formation_A F₀ hA)
  change (∑ l : Qubit, ∑ z : T, (rotatedFormation F₀).matrix
    (bitPair l a,z) (bitPair l a',z)) = _ at hr
  rw [hr]
  have hp : (phaseBell false).matrix (b,c) (b',c') = (bellDensity Qubit).matrix (c,b) (c',b') := by
    fin_cases b <;> fin_cases c <;> fin_cases b' <;> fin_cases c' <;>
      norm_num [phaseBell_false, bellDensity_matrix, bellDensity_matrix]
  change _ = (1/2 : ℂ) * ((1 : CMatrix Qubit Qubit) a a' * (phaseBell false).matrix (b,c) (b',c'))
  rw [hp]
  by_cases ha : a = a' <;>
    simp [maximallyMixed, Matrix.one_apply, Qubit, ha] <;> ring

/-- All 15 preparations give the same uninserted decoded A,B,C port. -/
theorem c5_late_abc_all_preparations :
    (∀ d f, (lateABC classicalEnvironment (classicalState d f 4)).matrix =
      (1/2 : ℂ) • P3FlaggedPortOptimum.R false) ∧
    (∀ f, (lateABC quantumEnvironment (quantumState f 4)).matrix =
      (1/2 : ℂ) • P3FlaggedPortOptimum.R false) ∧
    (∀ d, (lateABC classicalPurifiedEnvironment (classicalPurifiedState d 4)).matrix =
      (1/2 : ℂ) • P3FlaggedPortOptimum.R false) ∧
    (lateABC refFormation (quantumPurifiedState 4)).matrix =
      (1/2 : ℂ) • P3FlaggedPortOptimum.R false := by
  exact ⟨fun d f => late_abc_return _ _ _ _ (classical_virtual_factorization d f 4 (by decide))
      (conditioned_formation_A f),
    fun f => late_abc_return _ _ _ _ (quantum_virtual_factorization f 4 (by decide))
      (conditioned_formation_A f),
    fun d => late_abc_return _ _ _ _ (classical_purified_virtual_factorization d 4 (by decide))
      purified_formation_A,
    late_abc_return _ _ _ _ (quantum_purified_virtual_factorization 4 (by decide))
      purified_formation_A⟩

private def decodedAB (σ : Density ABC) : Density (Qubit × Qubit) := σ.marginalRight

private theorem ab_return (σ : Density ABC) (h : σ.matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false) :
    decodedAB σ = maximallyMixed (Qubit × Qubit) := by
  apply density_ext
  ext i j
  change (∑ c : Qubit, σ.matrix (i,c) (j,c)) = _
  rw [h]
  rcases i with ⟨a,b⟩
  rcases j with ⟨a',b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    norm_num [P3FlaggedPortOptimum.R, phaseBell_false, bellDensity_matrix, Qubit, Fin.sum_univ_succ,
      maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply]

def decodedAR (σ : Density ABC) : Density (Qubit × Qubit) :=
  (σ.reindex
    { toFun := fun x => ((x.1.1,x.2),x.1.2)
      invFun := fun x => ((x.1.1,x.2),x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).marginalRight

private theorem ar_return (σ : Density ABC) (h : σ.matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false) :
    decodedAR σ = maximallyMixed (Qubit × Qubit) := by
  apply density_ext
  ext ⟨a,c⟩ ⟨a',c'⟩
  change (∑ b : Qubit, σ.matrix ((a,b),c) ((a',b),c')) = _
  rw [h]
  fin_cases a <;> fin_cases c <;> fin_cases a' <;> fin_cases c' <;>
    norm_num [P3FlaggedPortOptimum.R, phaseBell_false, bellDensity_matrix, Qubit, Fin.sum_univ_succ,
      maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply]

open P3FlaggedPortOptimum P3FlaggedPortBound in
/-- The projectors act on the physical A and B in the decoded chart. The
decoder is confined to old C,L and therefore commutes with the bare arm. -/
theorem c5_flagged_actual_optimum (σ : Density ABC) (h : σ.matrix = (1/2 : ℂ) • R false) :
    let yesBlock := P * σ.matrix * P
    let noBlock := Q * σ.matrix * Q
    yesBlock = yes ∧ noBlock = no false ∧
    (Matrix.trace (R false * yesBlock)).re = 1/16 ∧
    (Matrix.trace (R false * noBlock)).re = 9/16 ∧
    (Matrix.trace (R false * (yesBlock + noBlock))).re = 5/8 ∧
    ∀ y n : CMatrix ABC ABC, y.PosSemidef → n.PosSemidef →
      abBlock y = abBlock yesBlock → abBlock n = abBlock noBlock →
      (Matrix.trace (R false * (y+n))).re ≤ 5/8 := by
  have hy : P * σ.matrix * P = yes := by
    rw [h, Matrix.mul_smul, Matrix.smul_mul, P_R_P, smul_smul, yes]
    norm_num
  have hn : Q * σ.matrix * Q = no false := by
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  dsimp only
  rw [hy, hn]
  refine ⟨rfl,rfl,witness_yes_score false,witness_no_score false,witness_total_score false,?_⟩
  intro y n hp hq ha hb
  obtain ⟨hyAB, hnAB⟩ := witness_ab_blocks false
  exact original_blocks_bound false y n hp hq (ha.trans hyAB) (hb.trans hnAB)

private def xorBit (u v : Qubit) : Qubit := if u = 0 then v else if v = 0 then 1 else 0

private def H : CMatrix Qubit Qubit := SingleClifford.h.matrix hadamardCoefficient

private theorem cx_pair :
    relocate pairQubits (CliffordGate.cx (0 : Fin 2) 1 (by decide)).matrix = cxMatrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [relocate, Matrix.submatrix_apply, cxGate_matrix_apply]
  have h (q : {w : Fin 2 // w ≠ (0 : Fin 2) ∧ w ≠ (1 : Fin 2)}) : False := by
    rcases q with ⟨q,hq⟩
    fin_cases q
    · exact hq.1 rfl
    · exact hq.2 rfl
  rw [if_pos (funext fun q => (h q).elim), mul_one]
  rfl

private theorem pair_entry (c l u v : Qubit) :
    pairOperator (bitPair c l) (bitPair u v) =
      if v = xorBit c l then H c u else 0 := by
  have hp : relocate pairQubits pairOperator = cxMatrix * (H ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
    simp only [pairOperator, pairWord, cliffordCircuitMatrix, Matrix.one_mul,
      relocate_mul, cx_pair, pair_single_left, H]
  have hh := congrArg (fun M : CMatrix (Qubit × Qubit) _ => M (c,l) (u,v)) hp
  change relocate pairQubits pairOperator (c,l) (u,v) =
    (cxMatrix * (H ⊗ₖ (1 : CMatrix Qubit Qubit))) (c,l) (u,v) at hh
  change relocate pairQubits pairOperator (c,l) (u,v) = _
  rw [hh]
  fin_cases c <;> fin_cases l <;> fin_cases v <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      xorBit, cxMatrix, Matrix.one_apply, Qubit]

private theorem w_entry (c l b a u v e j : Qubit) :
    virtualOperator (bitPair c b,bitPair l a) (bitPair u e,bitPair v j) =
      if (b,a) = (e,j) ∧ v = xorBit c l then H c u else 0 := by
  have hw := congrArg (fun M : CMatrix CLBA _ =>
    M (bitPair c l,bitPair b a) (bitPair u v,bitPair e j)) w_chart
  change virtualOperator (bitPair c b,bitPair l a) (bitPair u e,bitPair v j) =
    pairOperator (bitPair c l) (bitPair u v) * (1 : CMatrix PairBasis _) (bitPair b a) (bitPair e j) at hw
  rw [hw, pair_entry]
  simp only [Matrix.one_apply, bitPair, Equiv.apply_eq_iff_eq]
  by_cases h : (b,a) = (e,j) <;> by_cases k : v = xorBit c l <;> simp [h,k]

private theorem decode_on_spectator_trace {T : Type} [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T)) :
    let M := (virtualSpectator F₀ 4).marginalRight.matrix
    M = virtualOperator * (bellCB.matrix ⊗ₖ (rotatedFormation F₀).marginalRight.matrix) *
      virtualOperatorᴴ := by
  dsimp only
  have he := decoded_spectator F₀
  let e : (SpectatorBasis × T) ≃ ((PairBasis × (PairBasis × T))) :=
    Equiv.prodAssoc PairBasis PairBasis T
  have hd : partialTraceRight (((bellCB.tensor (rotatedFormation F₀)).reindex e.symm).matrix) =
      bellCB.matrix ⊗ₖ (rotatedFormation F₀).marginalRight.matrix := by
    ext x y
    change (∑ z : T, bellCB.matrix x.1 y.1 * (rotatedFormation F₀).matrix (x.2,z) (y.2,z)) = _
    rw [← Finset.mul_sum]
    rfl
  have hh := congrArg (fun ρ => (ρ.reindex e.symm).marginalRight.matrix) he
  dsimp only at hh
  rw [density_reindex_symm] at hh
  change partialTraceRight ((latePartnerDecoder ⊗ₖ (1 : CMatrix T T)) *
    (virtualSpectator F₀ 4).matrix * (latePartnerDecoder ⊗ₖ (1 : CMatrix T T))ᴴ) = _ at hh
  rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])] at hh
  change latePartnerDecoder * (virtualSpectator F₀ 4).marginalRight.matrix *
    latePartnerDecoderᴴ = partialTraceRight _ at hh
  rw [hd] at hh
  rw [← hh]
  unfold latePartnerDecoder
  rw [Matrix.conjTranspose_conjTranspose]
  let M := (virtualSpectator F₀ 4).marginalRight.matrix
  have hu : virtualOperator * virtualOperatorᴴ = 1 := mul_eq_one_comm.mp w_isometry
  calc
    M = (virtualOperator * virtualOperatorᴴ) * M * (virtualOperator * virtualOperatorᴴ) := by
      rw [hu, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by noncomm_ring

private def logicalC (t : Qubit) : CMatrix SpectatorBasis SpectatorBasis :=
  Matrix.diagonal (fun x => if x.1 0 = t then 1 else 0)

/-- Z on decoded C transported back by the actual C,L Clifford. Its two
projectors are the Lüders insertions for the old-radiation target. -/
def lateTargetProjector (t : Qubit) : CMatrix SpectatorBasis SpectatorBasis :=
  virtualOperator * logicalC t * virtualOperatorᴴ

private theorem logicalC_hermitian (t : Qubit) : (logicalC t)ᴴ = logicalC t := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [logicalC, Matrix.conjTranspose_apply, apply_ite star]
  · simp [logicalC, Matrix.conjTranspose_apply, h, Ne.symm h]

private def seedWithTarget (k : Option Qubit) (M : CMatrix SpectatorBasis SpectatorBasis) :
    CMatrix SpectatorBasis SpectatorBasis :=
  match k with
  | none => M
  | some t => logicalC t * M * logicalC t

private def measuredSpectator (k : Option Qubit) (M : CMatrix SpectatorBasis SpectatorBasis) :
    CMatrix SpectatorBasis SpectatorBasis :=
  match k with
  | none => M
  | some t => lateTargetProjector t * M * (lateTargetProjector t)ᴴ

private theorem target_transport (k : Option Qubit) (M : CMatrix SpectatorBasis SpectatorBasis) :
    measuredSpectator k (virtualOperator * M * virtualOperatorᴴ) =
      virtualOperator * seedWithTarget k M * virtualOperatorᴴ := by
  cases k with
  | none => rfl
  | some t =>
    simp only [measuredSpectator, lateTargetProjector, seedWithTarget,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, logicalC_hermitian]
    let W := virtualOperator
    calc
      _ = W * logicalC t * (Wᴴ * W) * M * (Wᴴ * W) * logicalC t * Wᴴ := by noncomm_ring
      _ = _ := by
        rw [show Wᴴ * W = 1 from w_isometry]
        simp [W, Matrix.mul_assoc]

private def keepTarget (k : Option Qubit) (b : Qubit) : ℂ :=
  match k with
  | none => 1
  | some t => if b = t then 1 else 0

private theorem seed_entry (k : Option Qubit) (G : CMatrix PairBasis PairBasis)
    (u v b a u' v' b' a' : Qubit) :
    seedWithTarget k (bellCB.matrix ⊗ₖ G)
      (bitPair u b,bitPair v a) (bitPair u' b',bitPair v' a') =
      if u = b ∧ u' = b' then
        (1/2 : ℂ) * keepTarget k b * keepTarget k b' * G (bitPair v a) (bitPair v' a')
      else 0 := by
  have hb : bellCB.matrix (bitPair u b) (bitPair u' b') =
      if u = b ∧ u' = b' then (1/2 : ℂ) else 0 := by
    change (bellDensity Qubit).matrix (u,b) (u',b') = _
    simp [bellDensity_matrix, Qubit]
  cases k with
  | none =>
    change bellCB.matrix _ _ * G _ _ = _
    rw [hb]
    split <;> simp [keepTarget]
  | some t =>
    dsimp only [seedWithTarget, logicalC]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (if u = t then 1 else 0) * (bellCB.matrix _ _ * G _ _) *
      (if u' = t then 1 else 0) = _
    rw [hb]
    by_cases h : u = b ∧ u' = b'
    · obtain ⟨rfl,rfl⟩ := h
      by_cases h₁ : u = t <;> by_cases h₂ : u' = t <;> simp [keepTarget,h₁,h₂]
    · simp [h]

private theorem actual_cl_block (k : Option Qubit)
    (G : CMatrix PairBasis PairBasis) (c l b a b' a' : Qubit) :
    (virtualOperator * seedWithTarget k (bellCB.matrix ⊗ₖ G) * virtualOperatorᴴ)
      (bitPair c b,bitPair l a) (bitPair c b',bitPair l a') =
      ((H c b) * star (H c b')) *
        ((1/2 : ℂ) * keepTarget k b * keepTarget k b') *
        G (bitPair (xorBit c l) a) (bitPair (xorBit c l) a') := by
  let S := seedWithTarget k (bellCB.matrix ⊗ₖ G)
  let v := xorBit c l
  have expand (g : SpectatorBasis → ℂ) :
      ∑ x, g x = ∑ u : Qubit, ∑ e : Qubit, ∑ m : Qubit, ∑ j : Qubit,
        g (bitPair u e,bitPair m j) := by
    rw [Fintype.sum_prod_type, sum_pair]
    simp_rw [sum_pair]
  have hw (u e m j : Qubit) :
      (virtualOperator * S) (bitPair c b,bitPair l a) (bitPair u e,bitPair m j) =
        if u = e then H c b * ((1/2 : ℂ) * keepTarget k b * keepTarget k e *
          G (bitPair v a) (bitPair m j)) else 0 := by
    rw [Matrix.mul_apply, expand]
    simp_rw [w_entry, show ∀ y r p q : Qubit,
      S (bitPair y r,bitPair p q) (bitPair u e,bitPair m j) =
        (if y = r ∧ u = e then (1/2 : ℂ) * keepTarget k r * keepTarget k e *
          G (bitPair p q) (bitPair m j) else 0) from
        fun y r p q => seed_entry k G y p r q u m e j]
    dsimp only [v]
    generalize xorBit c l = c'
    fin_cases b <;> fin_cases a <;> fin_cases c' <;>
      by_cases h : u = e <;> simp [h, Qubit, Fin.sum_univ_succ]
  change ((virtualOperator * S) * virtualOperatorᴴ) _ _ = _
  rw [Matrix.mul_apply, expand]
  simp_rw [Matrix.conjTranspose_apply, hw, w_entry]
  dsimp only [v]
  generalize xorBit c l = c'
  fin_cases b' <;> fin_cases a' <;> fin_cases c' <;>
    simp [Qubit, Fin.sum_univ_succ, apply_ite star] <;> ring

private theorem h_gram (c b b' : Qubit) :
    H c b * star (H c b') = if c = 1 ∧ b ≠ b' then (-1/2 : ℂ) else 1/2 := by
  fin_cases c <;> fin_cases b <;> fin_cases b' <;>
    norm_num [H, SingleClifford.matrix, coefficient_is_real, hsq]

private theorem aRotation_entry (a u : Qubit) :
    aRotation a u = (if a = 0 then 1 else Complex.I) * H a u := by
  fin_cases a <;> fin_cases u <;>
    norm_num [aRotation, H, Matrix.mul_apply, SingleClifford.matrix, Qubit, Fin.sum_univ_succ]

private theorem formation_fixed_l (f : FormationFlag) (l a a' : Qubit) :
    (rotatedFormation (noReference (formationInput f))).marginalRight.matrix
      (bitPair l a) (bitPair l a') =
      (1/2 : ℂ) * aRotation a (xorBit l (if f.2 then 1 else 0)) *
        star (aRotation a' (xorBit l (if f.2 then 1 else 0))) := by
  let G := (formationPair (noReference (formationInput f))).marginalRight.matrix
  have he : relocate pairQubits (rotatedFormation (noReference (formationInput f))).marginalRight.matrix =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ aRotation) * relocate pairQubits G *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ aRotation)ᴴ := by
    change relocate pairQubits (partialTraceRight
      ((pairHSA ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1})) * _ * _)) = _
    rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding]), relocate_mul,
      relocate_mul, relocate_adjoint, aRotation_pair]
    rfl
  have hh := congrArg (fun M : CMatrix (Qubit × Qubit) _ => M (l,a) (l,a')) he
  change _ = _ at hh
  rw [show (rotatedFormation (noReference (formationInput f))).marginalRight.matrix
    (bitPair l a) (bitPair l a') = relocate pairQubits
      (rotatedFormation (noReference (formationInput f))).marginalRight.matrix (l,a) (l,a') from rfl]
  dsimp only at hh
  rw [hh]
  have hg (j j' : Qubit) : G (bitPair l j) (bitPair l j') =
      if j = xorBit l (if f.2 then 1 else 0) ∧ j' = xorBit l (if f.2 then 1 else 0)
      then (1/2 : ℂ) else 0 := by
    change (∑ _ : PUnit.{1}, (formationPair (noReference (formationInput f))).matrix
      (bitPair l j,PUnit.unit) (bitPair l j',PUnit.unit)) = _
    simp only [Fintype.sum_unique, formation_pair_conditioned_entry]
    have hh (i : Qubit) : formationBellAmplitude f (bitPair l i) =
      if i = xorBit l (if f.2 then 1 else 0) then H l (if f.1 then 1 else 0) else 0 := rfl
    simp only [hh, apply_ite star]
    by_cases h : j = xorBit l (if f.2 then 1 else 0) <;>
      by_cases h' : j' = xorBit l (if f.2 then 1 else 0) <;>
      simp [h,h']
    change H l (if f.1 then 1 else 0) * star (H l (if f.1 then 1 else 0)) = _
    rw [h_gram]
    simp
  let V := (1 : CMatrix Qubit Qubit) ⊗ₖ aRotation
  have hl (x : Qubit × Qubit) :
      (V * relocate pairQubits G) (l,a) x =
      ∑ j : Qubit, aRotation a j * G (bitPair l j) (bitPair x.1 x.2) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [V, Matrix.one_apply, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, relocate, bitPair]
  change ((V * relocate pairQubits G) * Vᴴ) _ _ = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hl, Matrix.conjTranspose_apply]
  have hr (m j : Qubit) : V (l,a') (m,j) = if l = m then aRotation a' j else 0 := by
    change (1 : CMatrix Qubit Qubit) l m * aRotation a' j = _
    simp [Matrix.one_apply, ite_mul]
  simp only [hr, apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have hsum : (∑ j : Qubit, (∑ i : Qubit, aRotation a i *
      G (bitPair l i) (bitPair l j)) * star (aRotation a' j)) =
        (1/2 : ℂ) * aRotation a (xorBit l (if f.2 then 1 else 0)) *
          star (aRotation a' (xorBit l (if f.2 then 1 else 0))) := by
    simp_rw [hg]
    generalize xorBit l (if f.2 then 1 else 0) = t
    fin_cases t <;> simp [Qubit, Fin.sum_univ_succ] <;> ring_nf <;> simp
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hsum

abbrev RawLateWord := Fin 3 → Bool

private def qbit (b : Bool) : Qubit := if b then 1 else 0

private def diaryWord (b : Bool) : DiaryBasis := fun _ => qbit b

private def lateCLBlock (M : CMatrix SpectatorBasis SpectatorBasis) (c l : Qubit) :
    CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun i j => M (bitPair c i.2,bitPair l i.1) (bitPair c j.2,bitPair l j.1)

private def bornAtCL (M : CMatrix SpectatorBasis SpectatorBasis) (k : Option Qubit)
    (b : Bool) (c l : Qubit) : ℝ :=
  (Matrix.trace (binaryBellPOVM.effect b * lateCLBlock (measuredSpectator k M) c l)).re

private def lateRawMass (b : Bool) : ℝ := if b then 1/32 else 3/32

private theorem bell_trace (M : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (b : Bool) :
    (Matrix.trace (binaryBellPOVM.effect b * M)).re =
      let yes := ((M (0,0) (0,0) + M (0,0) (1,1) + M (1,1) (0,0) + M (1,1) (1,1)) / 2).re
      if b then yes else (Matrix.trace M).re - yes := by
  have ht : Matrix.trace ((bellDensity Qubit).matrix * M) =
      (M (0,0) (0,0) + M (0,0) (1,1) + M (1,1) (0,0) + M (1,1) (1,1)) / 2 := by
    norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, bellDensity_matrix,
      Fintype.sum_prod_type, Qubit, Fin.sum_univ_succ]
    ring
  cases b
  · change (Matrix.trace ((1 - bellPOVM.effect (0,0)) * M)).re = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, bell_zero_effect, ht, Complex.sub_re]
    rfl
  · change (Matrix.trace (bellPOVM.effect (0,0) * M)).re = _
    rw [bell_zero_effect, ht]
    rfl

private theorem bornAtCL_conditioned (f : FormationFlag) (k : Option Qubit) (b : Bool)
    (c l : Qubit) :
    bornAtCL (virtualSpectator (noReference (formationInput f)) 4).marginalRight.matrix k b c l =
      if k.isSome then lateRawMass b else 2 * lateRawMass b := by
  unfold bornAtCL
  rw [decode_on_spectator_trace, target_transport, bell_trace]
  let M := lateCLBlock (virtualOperator * seedWithTarget k
    (bellCB.matrix ⊗ₖ (rotatedFormation (noReference (formationInput f))).marginalRight.matrix) *
    virtualOperatorᴴ) c l
  let u := xorBit (xorBit c l) (if f.2 then 1 else 0)
  have hg (a a' : Qubit) :
      aRotation a u * star (aRotation a' u) =
      (if a = 0 then 1 else Complex.I) * star (if a' = 0 then 1 else Complex.I) *
        (if u = 1 ∧ a ≠ a' then (-1/2 : ℂ) else 1/2) := by
    have hh (a b : Qubit) : H a b = H b a := by
      fin_cases a <;> fin_cases b <;> rfl
    simp only [aRotation_entry, star_mul, hh a u, hh a' u]
    rw [← h_gram u a a']
    ring
  have hm (i j : Qubit × Qubit) :
      M i j =
      (if c = 1 ∧ i.2 ≠ j.2 then (-1/2 : ℂ) else 1/2) *
        ((1/2 : ℂ) * keepTarget k i.2 * keepTarget k j.2) *
        ((1/2 : ℂ) * ((if i.1 = 0 then 1 else Complex.I) * star
          (if j.1 = 0 then 1 else Complex.I) *
          (if u = 1 ∧ i.1 ≠ j.1 then (-1/2 : ℂ) else 1/2))) := by
    unfold M lateCLBlock
    rw [actual_cl_block, formation_fixed_l, h_gram]
    change _ * _ * ((1/2 : ℂ) * aRotation i.1 u * star (aRotation j.1 u)) = _
    have hh := congrArg (fun z : ℂ => (1/2 : ℂ) * z) (hg i.1 j.1)
    dsimp only at hh
    rw [← mul_assoc] at hh
    rw [hh]
  have htrace : Matrix.trace M = if k.isSome then (1/8 : ℂ) else 1/4 := by
    have hd (x : Qubit × Qubit) : M x x =
        if keepTarget k x.2 = 1 then (1/16 : ℂ) else 0 := by
      rw [hm]
      rcases x with ⟨a,b⟩
      cases k <;> fin_cases a <;> simp [keepTarget] <;>
        (try split_ifs) <;> norm_num
    simp only [Matrix.trace,Matrix.diag,hd]
    cases k with
    | none => norm_num [keepTarget, Fintype.sum_prod_type, Qubit, Fin.sum_univ_succ]
    | some t =>
      fin_cases t <;> norm_num [keepTarget, Fintype.sum_prod_type, Qubit, Fin.sum_univ_succ]
  have hyes : ((M (0,0) (0,0) + M (0,0) (1,1) + M (1,1) (0,0) + M (1,1) (1,1)) / 2).re =
      if k.isSome then (1/32 : ℝ) else 1/16 := by
    unfold u at *
    generalize xorBit (xorBit c l) (if f.2 then 1 else 0) = v at hm
    simp only [hm]
    cases k with
    | none =>
      fin_cases c <;> fin_cases v <;>
        norm_num [keepTarget, Complex.star_def, Complex.add_re, Complex.mul_re,
          Complex.mul_im, Complex.div_re, Complex.div_im]
    | some t =>
      fin_cases t <;> fin_cases c <;> fin_cases v <;>
        norm_num [keepTarget, Complex.star_def, Complex.add_re, Complex.mul_re,
          Complex.mul_im, Complex.div_re, Complex.div_im]
  change (if b then ((M (0,0) (0,0) + M (0,0) (1,1) + M (1,1) (0,0) + M (1,1) (1,1)) / 2).re
    else (Matrix.trace M).re -
      ((M (0,0) (0,0) + M (0,0) (1,1) + M (1,1) (0,0) + M (1,1) (1,1)) / 2).re) = _
  rw [htrace,hyes]
  cases k <;> cases b <;> norm_num [lateRawMass, Complex.div_re, Complex.div_im]

private def bornAtCLLinear (k : Option Qubit) (b : Bool) (c l : Qubit) :
    CMatrix SpectatorBasis SpectatorBasis →ₗ[ℂ] ℂ where
  toFun M := Matrix.trace (binaryBellPOVM.effect b * lateCLBlock (measuredSpectator k M) c l)
  map_add' x y := by
    have hl (M N : CMatrix SpectatorBasis SpectatorBasis) :
        lateCLBlock (M + N) c l = lateCLBlock M c l + lateCLBlock N c l := rfl
    cases k <;> simp only [measuredSpectator, Matrix.mul_add, Matrix.add_mul, hl, Matrix.trace_add]
  map_smul' a M := by
    have hl (X : CMatrix SpectatorBasis SpectatorBasis) :
        lateCLBlock (a • X) c l = a • lateCLBlock X c l := rfl
    cases k <;> simp only [measuredSpectator, Matrix.mul_smul, Matrix.smul_mul, hl,
      Matrix.trace_smul, RingHom.id_apply]

private theorem bornAtCL_purified (k : Option Qubit) (b : Bool) (c l : Qubit) :
    bornAtCL (virtualSpectator (bellDensity PairBasis) 4).marginalRight.matrix k b c l =
      if k.isSome then lateRawMass b else 2 * lateRawMass b := by
  let L := bornAtCLLinear k b c l
  have hh := spectator_formation_average 4
  simp_rw [spectator_virtual_factorization _ 4 (by decide : 2 ≤ (4 : Fin 6).val)] at hh
  change (L (virtualSpectator (bellDensity PairBasis) 4).marginalRight.matrix).re = _
  rw [hh, map_smul, map_sum]
  have hr (f : FormationFlag) :
      (L (virtualSpectator (noReference (formationInput f)) 4).marginalRight.matrix).re =
        if k.isSome then lateRawMass b else 2 * lateRawMass b := bornAtCL_conditioned f k b c l
  simp only [smul_eq_mul, Complex.mul_re, Complex.re_sum, hr]
  split <;> norm_num [FormationFlag, Complex.div_re, Complex.div_im] <;> ring

private theorem diary_operator_entry (i j : DiaryBasis) :
    diaryOperator 4 i j = H (i 0) (j 0) := by
  rw [diaryOperator_positive _ (by decide), singleGate_matrix_apply]
  have he : (fun q : {w : Fin 1 // w ≠ (0 : Fin 1)} => i q.val) = (fun q => j q.val) := by
    funext q
    exact (q.property (Subsingleton.elim _ _)).elim
  rw [if_pos he, mul_one]
  rfl

private theorem diary_conditioned_diagonal (d : Bool) (j : DiaryBasis) :
    (diaryEvolution (noReference (diaryInput d)) 4).marginalRight.matrix j j = 1/2 := by
  change (∑ _ : PUnit.{1}, (diaryEvolution (noReference (diaryInput d)) 4).matrix
    (j,PUnit.unit) (j,PUnit.unit)) = _
  rw [Fintype.sum_unique]
  unfold diaryEvolution noReference diaryInput
  rw [basisState_reindex, SixBirdsBH.Examples.basis_encoded_matrix]
  change ((diaryOperator 4 j (flagWord (diaryFlags d))) *
    (1 : CMatrix PUnit.{1} PUnit.{1}) _ _) * star
      (diaryOperator 4 j (flagWord (diaryFlags d)) * (1 : CMatrix PUnit.{1} PUnit.{1}) _ _) = _
  simp only [Matrix.one_apply_eq, mul_one, diary_operator_entry, h_gram]
  simp

private theorem diary_quantum_diagonal (j : DiaryBasis) :
    (diaryEvolution (bellDensity DiaryBasis) 4).marginalRight.matrix j j = 1/2 := by
  have hm : (maximallyMixed DiaryBasis).matrix = (1/2 : ℂ) • (1 : CMatrix DiaryBasis DiaryBasis) := by
    have hc : Fintype.card DiaryBasis = 2 := by decide
    ext x y
    by_cases h : x = y <;>
      norm_num [maximallyMixed, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, hc, h]
  change partialTraceRight ((diaryOperator 4 ⊗ₖ (1 : CMatrix DiaryBasis DiaryBasis)) *
    (bellDensity DiaryBasis).matrix * (diaryOperator 4 ⊗ₖ (1 : CMatrix DiaryBasis DiaryBasis))ᴴ) j j = _
  rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])]
  change (diaryOperator 4 * (bellDensity DiaryBasis).marginalRight.matrix * (diaryOperator 4)ᴴ) j j = _
  rw [bellDensity_marginal, hm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    show diaryOperator 4 * (diaryOperator 4)ᴴ = 1 from mul_eq_one_comm.mp (diaryOperator_isometry 4)]
  simp

/-- Select the actual raw diary outcome and trace the environment, keeping
all C,L,B,A matrix entries for the next measurement. -/
def lateConditionOnD {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [Fintype T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E)) (d : DiaryBasis) :
    CMatrix SpectatorBasis SpectatorBasis :=
  fun i j => ∑ s : T, ∑ r : R, (ρ.reindex (spectatorChart e)).matrix
    ((i,s),(d,r)) ((j,s),(d,r))

/-- The order on old raw outcomes is C,L,D. The optional target insertion
precedes the raw Z record. The bare Lüders probability is the effect trace. -/
def c5Born {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [Fintype T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (k : Option Qubit) (b : Bool) (z : RawLateWord) : ℝ :=
  bornAtCL (lateConditionOnD e ρ (diaryWord (z 2))) k b (qbit (z 0)) (qbit (z 1))

private theorem born_actual {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (δ : Density (DiaryBasis × R))
    (h : ρ.reindex (spectatorChart e) = (virtualSpectator F₀ 4).tensor δ)
    (hd : ∀ j, δ.marginalRight.matrix j j = 1/2)
    (hs : ∀ k b c l, bornAtCL (virtualSpectator F₀ 4).marginalRight.matrix k b c l =
      if k.isSome then lateRawMass b else 2 * lateRawMass b)
    (k : Option Qubit) (b : Bool) (z : RawLateWord) :
    c5Born e ρ k b z = if k.isSome then (if b then 1/64 else 3/64) else
      (if b then 1/32 else 3/32) := by
  have hp (d : DiaryBasis) : lateConditionOnD e ρ d =
      (1/2 : ℂ) • (virtualSpectator F₀ 4).marginalRight.matrix := by
    unfold lateConditionOnD
    rw [h]
    ext i j
    change (∑ s : T, ∑ r : R, (virtualSpectator F₀ 4).matrix (i,s) (j,s) *
        δ.matrix (d,r) (d,r)) = (1/2 : ℂ) * (∑ s : T, (virtualSpectator F₀ 4).matrix (i,s) (j,s))
    simp_rw [← Finset.mul_sum]
    change (∑ s : T, (virtualSpectator F₀ 4).matrix (i,s) (j,s) * δ.marginalRight.matrix d d) = _
    rw [hd, ← Finset.sum_mul, mul_comm]
  unfold c5Born
  rw [hp]
  let L := bornAtCLLinear k b (qbit (z 0)) (qbit (z 1))
  change (L ((1/2 : ℂ) • _)).re = _
  rw [map_smul]
  change ((1/2 : ℂ) * L _).re = _
  rw [Complex.mul_re]
  have he : (L (virtualSpectator F₀ 4).marginalRight.matrix).re =
      if k.isSome then lateRawMass b else 2 * lateRawMass b := hs _ _ _ _
  rw [he]
  cases k <;> cases b <;> norm_num [lateRawMass, Complex.div_re, Complex.div_im]

/-- Every raw and target-first atom for all 15 preparations. -/
theorem c5_exact_joint_tables (k : Option Qubit) (b : Bool) (z : RawLateWord) :
    let p : ℝ := if k.isSome then (if b then 1/64 else 3/64) else
      (if b then 1/32 else 3/32)
    (∀ d f, c5Born classicalEnvironment (classicalState d f 4) k b z = p) ∧
    (∀ f, c5Born quantumEnvironment (quantumState f 4) k b z = p) ∧
    (∀ d, c5Born classicalPurifiedEnvironment (classicalPurifiedState d 4) k b z = p) ∧
    c5Born refFormation (quantumPurifiedState 4) k b z = p := by
  refine ⟨fun d f => born_actual _ _ _ _ (classical_virtual_factorization d f 4 (by decide))
      (diary_conditioned_diagonal d) (bornAtCL_conditioned f) k b z,
    fun f => born_actual _ _ _ _ (quantum_virtual_factorization f 4 (by decide))
      diary_quantum_diagonal (bornAtCL_conditioned f) k b z,
    fun d => born_actual _ _ _ _ (classical_purified_virtual_factorization d 4 (by decide))
      (diary_conditioned_diagonal d) bornAtCL_purified k b z,
    born_actual _ _ _ _ (quantum_purified_virtual_factorization 4 (by decide))
      diary_quantum_diagonal bornAtCL_purified k b z⟩

private def abChart (T : Type) :
    SpectatorBasis × T ≃ (Qubit × Qubit) × (PairBasis × T) :=
  (Equiv.prodCongr regroupCLBA (Equiv.refl T)).trans
    (((Equiv.prodCongr (Equiv.prodComm PairBasis PairBasis) (Equiv.refl T)).trans
      (Equiv.prodAssoc PairBasis PairBasis T)).trans
      (Equiv.prodCongr (pairQubits.trans (Equiv.prodComm _ _)) (Equiv.refl _)))


/-- Trace the old radiation and environment without any exterior decoder. -/
def latePhysicalAB {E R T : Type} [Fintype E] [DecidableEq E] [Fintype R] [Fintype T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E)) :
    Density (Qubit × Qubit) :=
  (((ρ.reindex (spectatorChart e)).marginalRight).reindex (abChart T)).marginalRight

theorem c5_ab_unchanged_by_exterior_decoder {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E)) :
    decodedAB (lateABC e ρ) = latePhysicalAB e ρ := by
  let M := (ρ.reindex (spectatorChart e)).marginalRight
  let U := latePartnerDecoder ⊗ₖ (1 : CMatrix T T)
  let V := (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ
    (pairOperatorᴴ ⊗ₖ (1 : CMatrix T T))
  have hu : relocate (abChart T) U = V := by
    have hh : relocate regroupCLBA latePartnerDecoder =
        pairOperatorᴴ ⊗ₖ (1 : CMatrix PairBasis PairBasis) := by
      unfold latePartnerDecoder
      rw [relocate_adjoint, w_chart, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    ext ⟨⟨a,b⟩,cl,z⟩ ⟨⟨a',b'⟩,cl',z'⟩
    have h := congrArg (fun N : CMatrix CLBA _ =>
      N (cl,bitPair b a) (cl',bitPair b' a')) hh
    change latePartnerDecoder (regroupCLBA.symm (cl,bitPair b a))
      (regroupCLBA.symm (cl',bitPair b' a')) =
      pairOperatorᴴ cl cl' * (1 : CMatrix PairBasis _) (bitPair b a) (bitPair b' a') at h
    change latePartnerDecoder (regroupCLBA.symm (cl,bitPair b a))
      (regroupCLBA.symm (cl',bitPair b' a')) * (1 : CMatrix T T) z z' =
      (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (a,b) (a',b') *
        (pairOperatorᴴ cl cl' * (1 : CMatrix T T) z z')
    rw [h]
    simp only [Matrix.one_apply, bitPair, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_comm]
    split <;> simp_all
  have hd : (decodedLateState e ρ).marginalRight.matrix = U * M.matrix * Uᴴ := by
    change partialTraceRight (((U ⊗ₖ (1 : CMatrix (DiaryBasis × R) _))) * _ * _) = _
    rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])]
    rfl
  have hr : (((decodedLateState e ρ).marginalRight.reindex (abChart T)).marginalRight).matrix =
      (latePhysicalAB e ρ).matrix := by
    change partialTraceRight (relocate (abChart T) (decodedLateState e ρ).marginalRight.matrix) = _
    rw [hd, relocate_mul, relocate_mul, relocate_adjoint, hu]
    unfold V
    rw [partialTraceRight_local_isometry _ _ (local_product_isometry _ _
      (adjoint_isometry _ pairOperator_isometry) (by simp [IsEncoding])),
      Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    rfl
  apply density_ext
  rw [← hr]
  ext ⟨a,b⟩ ⟨a',b'⟩
  let S := (decodedLateState e ρ).marginalRight.matrix
  change (∑ c : Qubit, ∑ y : Qubit × T,
    S ((bitPair c b,bitPair y.1 a),y.2) ((bitPair c b',bitPair y.1 a'),y.2)) =
    ∑ y : PairBasis × T, S ((bitPair (y.1 0) b,bitPair (y.1 1) a),y.2)
      ((bitPair (y.1 0) b',bitPair (y.1 1) a'),y.2)
  rw [Fintype.sum_prod_type, sum_pair]
  simp_rw [Fintype.sum_prod_type, bits0, bits1]

theorem c5_physical_AB_maximally_mixed {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (h : (lateABC e ρ).matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false) :
    latePhysicalAB e ρ = maximallyMixed (Qubit × Qubit) := by
  rw [← c5_ab_unchanged_by_exterior_decoder]
  exact ab_return _ h

theorem c5_selected_yes_port {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (h : (lateABC e ρ).matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false) :
    let M := bare.branch true (latePhysicalAB e ρ).matrix
    (Matrix.trace M).re = 1/4 ∧ (4 : ℂ) • M = (bellDensity Qubit).matrix := by
  dsimp only
  rw [c5_physical_AB_maximally_mixed _ _ h, P3SharedBCompatibility.bare_yes_block,
    binary_bell_true_effect, Matrix.trace_smul, (bellDensity Qubit).trace_one, smul_smul]
  norm_num

/-- A common physical B cannot reproduce both the selected AB instrument
output and the uninserted coherently decoded BC port. -/
theorem c5_actual_shared_B {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (h : (lateABC e ρ).matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false)
    (hp : decodedPartnerPort e ρ = bellDensity Qubit) :
    let cq := bare.recorded.apply (latePhysicalAB e ρ)
    cq.matrix (true,((0,0):Qubit × Qubit)) (true,((1,1):Qubit × Qubit)) = (1/8:ℂ) ∧
    ¬ SharedCompatible cq (decodedPartnerPort e ρ) := by
  dsimp only
  rw [c5_physical_AB_maximally_mixed _ _ h,hp]
  exact ⟨P3SharedBCompatibility.bare_yes_entry, P3SharedBCompatibility.no_shared_bare_bell⟩

open P3FlaggedPortOptimum in
theorem c5_shared_projector_spectrum :
    spectrum ℂ (relocate ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex)
      (P + R false)) = {(3/2 : ℂ),1/2,0} := by
  have he : relocate ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex) (P + R false) =
      bellSum := by
    change relocate _ (P + R false) = infallProjector + exteriorProjector
    rw [show relocate ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex) (P + R false) =
      relocate ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex) P +
        relocate ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex) (R false) from rfl]
    congr 1
    unfold R exteriorProjector
    rw [← relocate_trans]
    have hp : SixBirdsBH.Access.phaseBell false = bellDensity Qubit := phaseBell_false
    rw [hp]
    rfl
  rw [he]
  exact bell_sum_spectrum

open P3FlaggedPortOptimum in
theorem c5_projector_spectrum_unreindexed :
    spectrum ℂ (P + R false) = {(3/2 : ℂ),1/2,0} := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ ((Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex)
  exact (AlgEquiv.spectrum_eq e (P + R false)).symm.trans c5_shared_projector_spectrum

open CechSupport CechComparison CechComparisonReturn CechPresheaf CechLinearGluing in
theorem c5_actual_cech_selected_yes {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (h : (lateABC e ρ).matrix = (1/2 : ℂ) • P3FlaggedPortOptimum.R false)
    (hp : decodedPartnerPort e ρ = bellDensity Qubit) :
    let AB := (4 : ℂ) • bare.branch true (latePhysicalAB e ρ).matrix
    let BR := (decodedPartnerPort e ρ).matrix
    let AR := (decodedAR (lateABC e ρ)).matrix
    (Matrix.trace (bare.branch true (latePhysicalAB e ρ).matrix)).re = 1/4 ∧
    (∀ a, pairYMass AB a a = 0 ∧ pairYMass BR a a = 0) ∧ pairYMass AR false true = 1/4 ∧
    C1coordinates actualDatum = (1,1,-1) ∧ cycle (C1coordinates actualDatum) = 1 ∧
    (∀ x : C0, cycle (C1coordinates (coboundary x)) = 0) ∧ CechComparisonReturn.actualClass ≠ 0 := by
  dsimp only
  rw [c5_physical_AB_maximally_mixed _ _ h, P3SharedBCompatibility.bare_yes_block,
    hp, ar_return _ h, binary_bell_true_effect, Matrix.trace_smul, (bellDensity Qubit).trace_one,
    smul_smul]
  have hc : ∀ x : C0, cycle (C1coordinates (coboundary x)) = 0 := by
    intro x
    rw [coordinate_differential, cycle_delta_zero]
  have hpairs : ∀ a, pairYMass (bellDensity Qubit).matrix a a = 0 := by
    intro a; simp [actual_bell_Y_mass]
  simp only [hpairs, hc, actual_datum_readout, and_true]
  norm_num [actual_independent_Y_mass, physicalDatum]
  exact ⟨⟨hpairs false,hpairs true⟩,by norm_num [cycle],actual_stalk_class_nonzero⟩

open SixBirdsBH.Decoding SixBirdsBH.Access.BoundedImplementation SixBirdsBH.Recovery
open SixBirdsBH.Exploration.PartnerHistory
open SixBirdsMetaMath.FoundationsIV.SelfReferenceLimits.Complementarity

private theorem w_pair_matrix :
    relocate pairQubits pairOperator = bellBasisUnitary := by
  simp only [pairOperator, pairWord, cliffordCircuitMatrix, Matrix.one_mul,
    relocate_mul, cx_pair, pair_single_left, bellBasisUnitary]
  exact bellWord_matrix.symm

private theorem logicalC_chart (t : Qubit) :
    relocate regroupCLBA (logicalC t) =
      relocate pairQubits.symm ((zPOVM.effect t) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ
        (1 : CMatrix PairBasis PairBasis) := by
  ext ⟨cl,ba⟩ ⟨cl',ba'⟩
  have hb (x : PairBasis) : pairQubits x = (x 0,x 1) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := pairQubits.symm.surjective x
    rw [Equiv.apply_symm_apply]
    rfl
  change (if regroupCLBA.symm (cl,ba) = regroupCLBA.symm (cl',ba') then
    (if cl 0 = t then 1 else 0) else 0) =
    ((zPOVM.effect t) (pairQubits cl).1 (pairQubits cl').1 *
      (1 : CMatrix Qubit Qubit) (pairQubits cl).2 (pairQubits cl').2) *
      (1 : CMatrix PairBasis PairBasis) ba ba'
  have h : cl = cl' ↔ cl 0 = cl' 0 ∧ cl 1 = cl' 1 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · intro he
      funext q; fin_cases q
      · exact he.1
      · exact he.2
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, hb, Matrix.one_apply, h]
  change _ = (basisState t).matrix (cl 0) (cl' 0) * _ * _
  by_cases a : cl 0 = t <;> by_cases b : cl' 0 = t <;>
    by_cases c : cl 1 = cl' 1 <;> by_cases d : ba = ba' <;>
    simp [basisState, Density.pure, Matrix.vecMulVec, a,b,c,d] <;> aesop

/-- The projectors of the two-rail X parity are exactly the transported
logical-C Z projectors used in the target-first probabilities. -/
theorem c5_partner_target_pullback (t : Qubit) :
    relocate regroupCLBA (lateTargetProjector t) =
      relocate pairQubits.symm (partnerPOVM.effect t) ⊗ₖ
        (1 : CMatrix PairBasis PairBasis) := by
  unfold lateTargetProjector
  simp only [relocate_mul, relocate_adjoint, w_chart, logicalC_chart,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h : relocate pairQubits.symm bellBasisUnitary = pairOperator := by
    rw [← w_pair_matrix, relocate_symm]
  change (pairOperator * relocate pairQubits.symm
    (zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit)) * pairOperatorᴴ) ⊗ₖ
      (1 : CMatrix PairBasis PairBasis) = _
  unfold partnerPOVM
  change _ = relocate pairQubits.symm (bellBasisUnitary *
    (zPOVM.effect t ⊗ₖ (1 : CMatrix Qubit Qubit)) * bellBasisUnitaryᴴ) ⊗ₖ
      (1 : CMatrix PairBasis PairBasis)
  rw [relocate_mul, relocate_mul, relocate_adjoint, h]

/-- The named G1/M1/native2 word reads the same sharp partner as the inserted
two-rail target, as an outcome law on any C,L density. -/
theorem c5_separate_partner_depth (cap : ℕ) :
    ∃ c : MultiCode Bool Qubit cap 2,c.1.val = 0 ∧
      multiGateDepth c.2.1.val = 1 ∧ multiMeasurementRounds c.2.1.val = 1 ∧
      multiDepth c.2.1.val = 2 ∧ ∀ (ρ : Density (Qubit × Qubit)) (t : Qubit),
        (codeReadout c (ρ.reindex twoBasisEquiv.symm)).mass t =
          outcomeProbability partnerPOVM t ρ :=
  SixBirdsBH.Access.BoundedReturn.cheap_partner_upper cap

-- This is the common positive target-first history. Its target coordinate
-- is diagnostic. The bare flag and all raw old Z bits are the visible record.
abbrev LateHistory := Bool × (Qubit × RawLateWord)

def lateFlag (h : LateHistory) : Bool := h.1
def latePartner (h : LateHistory) : Qubit := h.2.1

def c5RawMarginal (h : LateHistory) : Bool × RawLateWord := (h.1,h.2.2)

private theorem c5_record_uniform (b : Bool) (k : Option Qubit) :
    (if k.isSome then (if b then (1:ℝ)/64 else 3/64) else (if b then 1/32 else 3/32)) =
      (if k.isSome then (1:ℝ)/2 else 1) * lateRawMass b := by
  cases b <;> cases k <;> norm_num [lateRawMass]

/-- Forgetting the inserted partner gives the raw record probability.
The equality is valid pointwise for each of the four physical source families. -/
theorem c5_raw_equals_target_forgotten {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [Fintype T] (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (h : ∀ k b z, c5Born e ρ k b z =
      if k.isSome then (if b then 1/64 else 3/64) else (if b then 1/32 else 3/32))
    (b : Bool) (z : RawLateWord) :
    (∑ t : Qubit, c5Born e ρ (some t) b z) = c5Born e ρ none b z := by
  simp_rw [h,_root_.SixBirdsBH.AllSixFinite.c5_record_uniform]
  simp [Qubit]

private def appendFresh (a : ℕ) (z : RawLateWord) : Basis (AncillaWires (Fin 3) a) :=
  match a with
  | 0 => fun i => qbit (z i)
  | _+1 => Sum.elim (fun i => qbit (z i)) (fun _ => 0)

def c5CodeRecord {cap : ℕ} (c : CircuitCode (Fin 3) Unit cap 0) (h : LateHistory) :
    Bool × Basis (AncillaWires (Fin 3) c.ancillas.val) :=
  (h.1,appendFresh c.ancillas.val h.2.2)

theorem c5_g0_empty_prefix {J : Type} [Fintype J] [DecidableEq J] {cap : ℕ} (c : CircuitCode (Fin 3) J cap 0) :
    c.layers = [] ∧ c.ancillas.val ≤ cap ∧
      multiGateDepth (compile c).2.1.val = 0 ∧
      multiMeasurementRounds (compile c).2.1.val = 1 ∧ multiDepth (compile c).2.1.val = 1 := by
  have hl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero c.depth_le)
  have hn : Nonempty (AncillaWires (Fin 3) c.ancillas.val) := by
    generalize c.ancillas.val = a
    cases a with
    | zero => exact ⟨(0 : Fin 3)⟩
    | succ a => exact ⟨Sum.inl 0⟩
  refine ⟨hl, Nat.le_of_lt_succ c.ancillas.isLt, ?_⟩
  simpa [hl,hn] using compile_bill c

def c5Admitted {J : Type} (cap : ℕ) (j : LateHistory → J) : Prop :=
  ∃ (c : CircuitCode (Fin 3) Unit cap 0)
    (f : Bool × Basis (AncillaWires (Fin 3) c.ancillas.val) → J), j = f ∘ c5CodeRecord c

/-- For every whole-record function, each positive target-forgotten atom
has equal halves even after fresh zeros, any output selector and processing. -/
theorem c5_all_G0_processed_uniform {E R T J : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [Fintype T] [DecidableEq J] (e : Basis E ≃ R × T)
    (ρ : Density (Basis (Fin 5) × Basis E))
    (h : ∀ k b z, c5Born e ρ k b z =
      if k.isSome then (if b then 1/64 else 3/64) else (if b then 1/32 else 3/32))
    {cap : ℕ} (c : CircuitCode (Fin 3) Unit cap 0)
    (f : Bool × Basis (AncillaWires (Fin 3) c.ancillas.val) → J) (o : J) (t : Qubit) :
    (∑ r : Bool × RawLateWord, if f (c5CodeRecord c (r.1,(t,r.2))) = o
      then c5Born e ρ (some t) r.1 r.2 else 0) =
    (1/2 : ℝ) * (∑ r : Bool × RawLateWord, if f (c5CodeRecord c (r.1,(t,r.2))) = o
      then c5Born e ρ none r.1 r.2 else 0) := by
  simp_rw [h, c5_record_uniform]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp

theorem c5_every_G0_positive_split {E R T J : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [Fintype T] (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (h : ∀ k b z, c5Born e ρ k b z =
      if k.isSome then (if b then 1/64 else 3/64) else (if b then 1/32 else 3/32))
    {cap : ℕ} (j : LateHistory → J) (hj : c5Admitted cap j) :
    ∀ b z, ∃ h₀ h₁, c5RawMarginal h₀ = (b,z) ∧ c5RawMarginal h₁ = (b,z) ∧
      j h₀ = j h₁ ∧ latePartner h₀ ≠ latePartner h₁ ∧
      0 < c5Born e ρ (some (latePartner h₀)) b z ∧
      0 < c5Born e ρ (some (latePartner h₁)) b z := by
  obtain ⟨c,f,rfl⟩ := hj
  intro b z
  refine ⟨(b,(0,z)),(b,(1,z)),rfl,rfl,rfl,by change (0 : Qubit) ≠ 1; decide,?_⟩
  rw [h,h]
  cases b <;> norm_num

theorem c5_matched_G0_F37 (cap : ℕ) (J : Type) :
    ComplementaryAtScope P3UniversalNativeF37.BinaryReadoutEvidence
      P3UniversalNativeF37.PartnerReadoutEvidence lateFlag latePartner lateFlag latePartner
      (c5Admitted (J:=J) cap) := by
  apply (complementarity_split_criterion_without_surjectivity
    (show Nonempty LateHistory from ⟨(true,(0,fun _ => false))⟩)
    P3UniversalNativeF37.BinaryReadoutEvidence P3UniversalNativeF37.PartnerReadoutEvidence
    lateFlag latePartner lateFlag latePartner (c5Admitted (J:=J) cap) ?_ ?_).mpr
  · intro j hj
    have h := fun k b z => (c5_exact_joint_tables k b z).2.2.2
    obtain ⟨h₀,h₁,_,_,he,hne,_,_⟩ :=
      c5_every_G0_positive_split _ _ h j hj true (fun _ => false)
    exact ⟨h₀,h₁,he,Or.inr hne⟩
  · exact ⟨(P3OriginalLudersG0F37.separate_measured_accesses cap).1.1,⟨id,rfl⟩⟩
  · exact ⟨(P3OriginalLudersG0F37.separate_measured_accesses cap).2.1.1,⟨id,rfl⟩⟩

theorem c5_matched_G0_no_joint_access (cap : ℕ) (J : Type) :
    ¬JointAccessExists lateFlag latePartner (c5Admitted (J:=J) cap) :=
  (c5_matched_G0_F37 cap J).2.2

theorem c5_partner_is_XX (t : Qubit) :
    relocate regroupCLBA (lateTargetProjector t) =
      relocate pairQubits.symm ((1/2 : ℂ) •
        ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) +
          (if t = 0 then (1 : ℂ) else -1) • (xMatrix ⊗ₖ xMatrix))) ⊗ₖ
      (1 : CMatrix PairBasis PairBasis) := by
  rw [c5_partner_target_pullback, actual_target_XX]

theorem c5_partner_inverse_word :
    relocate regroupCLBA latePartnerDecoder =
      cliffordCircuitMatrix
        ([.cx (0 : Fin 2) 1 (by decide), .single .h 0] : List (CliffordGate (Fin 2))) ⊗ₖ
      (1 : CMatrix PairBasis PairBasis) := by
  unfold latePartnerDecoder
  rw [relocate_adjoint, w_chart, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have h := congrArg (relocate pairQubits.symm) w_pair_matrix
  rw [relocate_symm] at h
  have hw : relocate pairQubits (cliffordCircuitMatrix
    ([.cx (0 : Fin 2) 1 (by decide), .single .h 0] : List (CliffordGate (Fin 2)))) =
      (H ⊗ₖ (1 : CMatrix Qubit Qubit)) * cxMatrix := by
    simp only [cliffordCircuitMatrix, Matrix.one_mul, relocate_mul, pair_single_left, cx_pair, H]
  congr 1
  apply_fun relocate pairQubits using fun A B hh => by
    simpa only [relocate_symm] using congrArg (relocate pairQubits.symm) hh
  rw [relocate_adjoint, w_pair_matrix, bellBasisUnitary, bellWord_matrix, hw,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hh : Hᴴ = H := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, SingleClifford.matrix,
      Matrix.conjTranspose_apply, coefficient_star_real]
  have hx : cxMatrixᴴ = cxMatrix := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [cxMatrix, Matrix.conjTranspose_apply]
  change ((Hᴴ ⊗ₖ _) * cxMatrixᴴ) = _
  rw [hh,hx]

private def rawWordEquiv : RawLateWord ≃ Basis (Fin 3) where
  toFun z i := qbit (z i)
  invFun x i := decide (x i = 1)
  left_inv z := by
    funext i
    change decide (qbit (z i) = 1) = z i
    cases z i <;> rfl
  right_inv x := by
    funext i
    change qbit (decide (x i = 1)) = x i
    generalize x i = b
    fin_cases b <;> rfl

/-- Either there are no fresh wires, or their computational string is
forced to the all-zero word. The old three-bit record stays intact. -/
theorem c5_append_fresh_diagonal (a : ℕ) (σ : Density (Basis (Fin 3)))
    (y : Basis (AncillaWires (Fin 3) a)) :
    ((ancillaPrepare a).apply σ).matrix y y =
      ∑ z : RawLateWord, if appendFresh a z = y
        then σ.matrix (rawWordEquiv z) (rawWordEquiv z) else 0 := by
  cases a with
  | zero =>
    rw [zero_ancilla_prepare]
    have hy (z : RawLateWord) : appendFresh 0 z = y ↔ z = rawWordEquiv.symm y := by
      change rawWordEquiv z = y ↔ _
      exact rawWordEquiv.apply_eq_iff_eq_symm_apply
    simp only [hy, Finset.sum_ite_eq', Finset.mem_univ, if_true, Equiv.apply_symm_apply]
  | succ a =>
    let e := sumBasisEquiv (Fin 3) (Fin (a+1))
    change (krausMap (appendBasisFamily e (zeroWord (Fin (a+1)))).op σ.matrix) y y = _
    rw [appendBasisFamily_map]
    obtain ⟨⟨old,fresh⟩,rfl⟩ := e.symm.surjective y
    have hc (z : RawLateWord) :
        appendFresh (a+1) z = e.symm (old,fresh) ↔
          z = rawWordEquiv.symm old ∧ fresh = zeroWord (Fin (a+1)) := by
      have hh : appendFresh (a+1) z = e.symm (rawWordEquiv z, zeroWord _) := by
        funext q; rcases q with q | q <;> rfl
      rw [hh]
      simp only [e.symm.apply_eq_iff_eq, Prod.mk.injEq, rawWordEquiv.apply_eq_iff_eq_symm_apply]
      exact and_congr_right (fun _ => eq_comm)
    change (σ.matrix old old * (basisState (zeroWord (Fin (a+1)))).matrix fresh fresh) = _
    simp only [hc]
    by_cases h : fresh = zeroWord (Fin (a+1))
    · simp [h, basisState, Density.pure, Matrix.vecMulVec, Equiv.apply_symm_apply]
    · simp [h, basisState, Density.pure, Matrix.vecMulVec]

/-- The actual native compiler's exterior readout at G0 is the full old
computational diagonal followed by fresh zeros and the code's free handler.
The code's arbitrary output selector is included in `compile c`. -/
theorem c5_g0_native_readout {J : Type} {cap : ℕ} (c : CircuitCode (Fin 3) J cap 0)
    (σ : Density (Basis (Fin 3))) (y : Basis (AncillaWires (Fin 3) c.ancillas.val)) :
    (((ancillaPrepare c.ancillas.val).apply σ).encode
      (layerWordMatrix c.layers) (layer_word_isometry c.layers)).matrix y y =
      ∑ z : RawLateWord, if appendFresh c.ancillas.val z = y
        then σ.matrix (rawWordEquiv z) (rawWordEquiv z) else 0 := by
  have hl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero c.depth_le)
  simp only [show layerWordMatrix c.layers = 1 by rw [hl]; rfl]
  rw [density_encode_identity]
  exact c5_append_fresh_diagonal _ _ _

theorem c5_g0_compiled_law {J : Type} [Fintype J] [DecidableEq J] {cap : ℕ}
    (c : CircuitCode (Fin 3) J cap 0) (σ : Density (Basis (Fin 3))) (o : J) :
    (codeReadout (compile c) σ).mass o =
      (∑ y : Basis (AncillaWires (Fin 3) c.ancillas.val),
        if c.handle y = o then
          (∑ z : RawLateWord, if appendFresh c.ancillas.val z = y
            then σ.matrix (rawWordEquiv z) (rawWordEquiv z) else 0).re
        else 0) := by
  rw [compile_law]
  change (∑ y : Basis (AncillaWires (Fin 3) c.ancillas.val),
    if c.handle y = o then ((((ancillaPrepare c.ancillas.val).apply σ).encode
      (layerWordMatrix c.layers) (layer_word_isometry c.layers)).matrix y y).re else 0) = _
  simp only [c5_g0_native_readout]

/-- The repeated earlier binary calibration is the same flag, even with
an arbitrary complex input and a complete disjoint three-wire instrument. -/
theorem c5_earlier_binary_calibration {I V Y L : Type*}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype Y] [DecidableEq Y] [Fintype L]
    (M : Instrument I V Y L) (tag out : Bool) (y : Y)
    (S : CMatrix ((Qubit × Qubit) × I) ((Qubit × Qubit) × I)) :
    let P (b : Bool) := binaryBellPOVM.effect b ⊗ₖ (1 : CMatrix I I)
    let K (l : L) := (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) ⊗ₖ M.op y l
    (∑ l : L, (K l * P out * P tag) * S * (K l * P out * P tag)ᴴ) =
      if tag = out then (∑ l : L, (K l * P out) * S * (K l * P out)ᴴ) else 0 := by
  dsimp only
  have hh (b c : Bool) : binaryBellPOVM.effect b * binaryBellPOVM.effect c =
      if b = c then binaryBellPOVM.effect b else 0 := by
    cases b <;> cases c <;>
      simp [binaryBellPOVM, Matrix.mul_sub, Matrix.sub_mul, bell_povm_projective]
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hh]
  by_cases h : tag = out
  · subst tag
    simp only [if_true]
  · simp [h, Ne.symm h]

end SixBirdsBH.AllSixFinite
