import SixBirdsBH.Closure.Approximate.SelectedNativeHistory
import SixBirdsBH.Limits.NativeEscapeBudget
import SixBirdsBH.Limits.NativeMomentPurity
import SixBirdsBH.Replica.Scrambling.HaarOrthogonalColumn
import SixBirdsBH.Decoding.Status.SourceWord

/-! The two real single-wire probes of the actual selected source. They
test the computational and Hadamard preparations of the same original diary. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace SixBirdsBH.Closure.Approximate.SelectedExactRecovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.NativeCutPolynomials SixBirdsBH.Limits.NativeAlgebraicLoci
open SixBirdsBH.Limits.NativeEscapeBudget SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Decoding SixBirdsBH.Decoding.Status.Source
open NativeLaw SelectedNativeHistory
open Filter MeasureTheory

abbrev Wires (n : ℕ) := Physical (Fin n)
abbrev StateIndex (n : ℕ) := Basis (Wires n)

/-- Operator tolerance in the original width-indexed selected source. -/
def eta (n : ℕ) : ℝ := 1/(16*2^(n+1))

abbrev Source (n : ℕ) := SelectedNet (Wires n) (eta n)

variable {n : ℕ}
variable (emissionOrder : Wires n ≃ Fin (n+1)) (paddingWire : Wires n)

theorem source_exists (q : Wires n) : Nonempty (Source n) :=
  selected_net_exists q (by unfold eta; positivity)

private def label (b : Bool) : Fin 1 → Bool :=
  if b then oneDiaryBit 0 else zeroFlags _

private def formation : QCatalog := zeroFlags _

/-- Only the original diary basis label is changed. All blanks and the
zero-wire formation are fixed. -/
def diaryInput (b : Bool) : StateIndex n :=
  flagWord (classicalFlags (Z:=Fin n) (label b) formation)

private def qubitSign (i : Qubit) : ℂ := if i = 0 then 1 else -1

private def sign (w : Wires n) (i : StateIndex n) : ℂ := qubitSign (i w)

/-- Physical Pauli Z on one specified wire and identity elsewhere. -/
def wireZ (w : Wires n) : CMatrix (StateIndex n) (StateIndex n) :=
  Matrix.diagonal (sign w)

private theorem wireZ_norm (w : Wires n) : ‖wireZ w‖ ≤ 1 := by
  rw [wireZ,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  simp [sign,qubitSign,apply_ite]

private theorem wireZ_trace (w : Wires n) : (wireZ w).trace = 0 := by
  let e : (StateIndex n) ≃ (StateIndex n) := Equiv.piCongrRight
    (fun q => if q = w then Equiv.swap (0 : Qubit) 1 else Equiv.refl _)
  have he (i : StateIndex n) : sign w (e i) = -sign w i := by
    change qubitSign ((if w = w then Equiv.swap (0 : Qubit) 1 else Equiv.refl _) (i w)) = _
    rw [if_pos rfl]
    unfold sign
    generalize i w = k
    fin_cases k <;> norm_num [qubitSign,Equiv.swap_apply_def]
  have hs := e.sum_comp (sign w)
  simp_rw [he,Finset.sum_neg_distrib] at hs
  rw [wireZ,Matrix.trace_diagonal]
  linear_combination -hs / 2

private theorem wireZ_hermitian (w : Wires n) : (wireZ w).IsHermitian := by
  change (wireZ w)ᴴ = wireZ w
  rw [wireZ,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  unfold sign qubitSign
  split <;> simp_all

private theorem wireZ_sq (w : Wires n) : wireZ w * wireZ w = 1 := by
  rw [wireZ,Matrix.diagonal_mul_diagonal]
  have h (i : StateIndex n) : sign w i * sign w i = 1 := by
    unfold sign qubitSign
    split <;> norm_num
  simp only [h,Matrix.diagonal_one]

private def pullback (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) :
    CMatrix (StateIndex n) (StateIndex n) := Uᴴ * wireZ w * U

private theorem diagonal_pullback_entry {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (d : I → ℂ) (a b : I) :
    (Uᴴ * Matrix.diagonal d * U) a b = ∑ i, d i * (star (U i a) * U i b) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pullback_entry (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) (a b : StateIndex n) :
    pullback U w a b = ∑ i, sign w i * (star (U i a) * U i b) :=
  diagonal_pullback_entry U (sign w) a b

/-- The diagonal contrast for the two original computational inputs. -/
def probeZ (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) : ℝ :=
  (pullback U w (diaryInput false) (diaryInput false)).re -
    (pullback U w (diaryInput true) (diaryInput true)).re

/-- The real contrast for the fixed plus/minus pair of original inputs. -/
def probeX (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) : ℝ :=
  (pullback U w (diaryInput false) (diaryInput true)).re +
    (pullback U w (diaryInput true) (diaryInput false)).re

/-- Pauli Z expectation in the specified physical wire of a pure state. -/
def zExpectation (w : Wires n) (v : StateIndex n → ℂ) : ℝ :=
  (∑ i, sign w i * (star (v i) * v i)).re

private theorem contrast_identity {I : Type*} [Fintype I] (d a b : I → ℂ) :
    (∑ i, d i * (star (a i) * b i)).re + (∑ i, d i * (star (b i) * a i)).re =
      (∑ i, d i * (star (hadamardCoefficient * (a i+b i)) * (hadamardCoefficient * (a i+b i)))).re -
      (∑ i, d i * (star (hadamardCoefficient * (a i-b i)) * (hadamardCoefficient * (a i-b i)))).re := by
  have hh (v : ℂ) : star (hadamardCoefficient * v) * (hadamardCoefficient * v) =
      (1/2 : ℂ) * (star v * v) := by
    rw [← hadamardCoefficient_norm,star_mul]
    ring
  rw [← Complex.add_re,← Complex.sub_re,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [hh,star_add,star_sub]
  ring

/-- This is exactly the difference of Pauli Z expectations for the two
physical outputs from the original diary's normalized Hadamard pair. -/
theorem probeX_hadamard (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) :
    probeX U w =
      zExpectation w (fun i => hadamardCoefficient * (U i (diaryInput false)+U i (diaryInput true))) -
      zExpectation w (fun i => hadamardCoefficient * (U i (diaryInput false)-U i (diaryInput true))) := by
  simp only [probeX,pullback_entry,zExpectation]
  exact contrast_identity _ _ _

private theorem conjugation_perturbation {I : Type*} [Fintype I] [DecidableEq I]
    (T : CMatrix I I) (hT : ‖T‖ ≤ 1) (U V : Matrix.unitaryGroup I ℂ)
    {η : ℝ} (h : phaseClose η V.val U.val) :
    ‖V.valᴴ*T*V.val - U.valᴴ*T*U.val‖ ≤ 2*η := by
  obtain ⟨z,hz,hclose⟩ := h
  let A := z • U.val
  let B := V.val
  have hz1 : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  have hA : ‖A‖ ≤ 1 := by
    rw [show A = z • U.val from rfl,norm_smul,hz,one_mul]
    exact matrix_unitary_norm_le_one U
  have hB : ‖B‖ ≤ 1 := matrix_unitary_norm_le_one V
  have hphase : Aᴴ*T*A = U.valᴴ*T*U.val := by
    dsimp only [A]
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hz1,one_smul]
  have hsplit : Bᴴ*T*B - Aᴴ*T*A = (B-A)ᴴ*T*B + Aᴴ*T*(B-A) := by
    simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have hcontra (S R : CMatrix I I) (hR : ‖R‖ ≤ 1) :
      ‖S*T*R‖ ≤ ‖S‖ := by
    calc
      _ ≤ ‖S*T‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖S*T‖ := mul_le_of_le_one_right (norm_nonneg _) hR
      _ ≤ ‖S‖ := (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  have hA' : ‖Aᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hAT : ‖Aᴴ*T‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hA' (norm_nonneg _) hT)
  rw [← hphase,hsplit]
  calc
    _ ≤ ‖(B-A)ᴴ*T*B‖ + ‖Aᴴ*T*(B-A)‖ := norm_add_le _ _
    _ ≤ ‖B-A‖ + ‖B-A‖ := by
      apply add_le_add
      · simpa only [Matrix.l2_opNorm_conjTranspose] using hcontra (B-A)ᴴ B hB
      · exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hAT)
    _ ≤ _ := by linarith [show ‖B-A‖ < η from hclose]

private theorem matrix_entry_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : CMatrix I I) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.single j (1 : ℂ)
  have h := (PiLp.norm_apply_le (p := 2) ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)) i).trans
    (A.l2_opNorm_mulVec e)
  simpa [e,EuclideanSpace.norm_single,EuclideanSpace.single_apply,Matrix.mulVec,
    dotProduct,Pi.single_apply,mul_ite,Finset.sum_ite_eq'] using h

/-- The same phase-aligned physical approximation controls both probes,
with error at most four times the network's operator-norm tolerance. -/
theorem probes_perturbation (U V : Matrix.unitaryGroup (StateIndex n) ℂ) (w : Wires n)
    {η : ℝ} (h : phaseClose η V.val U.val) :
    |probeZ V.val w - probeZ U.val w| ≤ 4*η ∧
    |probeX V.val w - probeX U.val w| ≤ 4*η := by
  have hnorm := conjugation_perturbation (wireZ w) (wireZ_norm w) U V h
  have he (i j : (StateIndex n)) :
      |(pullback V.val w i j).re - (pullback U.val w i j).re| ≤ 2*η := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      ((matrix_entry_norm (pullback V.val w - pullback U.val w) i j).trans hnorm)
  constructor
  · rw [probeZ,probeZ,sub_sub_sub_comm]
    have h0 := he (diaryInput false) (diaryInput false)
    have h1 := he (diaryInput true) (diaryInput true)
    exact (abs_sub _ _).trans (by linarith)
  · rw [probeX,probeX,add_sub_add_comm]
    have h0 := he (diaryInput false) (diaryInput true)
    have h1 := he (diaryInput true) (diaryInput false)
    exact (abs_add_le _ _).trans (by linarith)

private theorem missing_wire_pullback (U : CMatrix (StateIndex n) (StateIndex n))
    (A : Finset (Wires n)) (w : Wires n) (hw : w ∉ A) (a b : StateIndex n) :
    pullback U w a b =
      ∑ v : Basis (Unselected A), qubitSign (v ⟨w,hw⟩) *
        crossInner (physicalSelectionChart A) U a b v v := by
  rw [pullback_entry]
  let e := physicalSelectionChart A
  let f (i : StateIndex n) := sign w i * (star (U i a) * U i b)
  change ∑ i, f i = _
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [crossInner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp [e,f,sign,physicalSelectionChart,hw]

private theorem accessed_wire_pullback (U : CMatrix (StateIndex n) (StateIndex n))
    (A : Finset (Wires n)) (w : Wires n) (hw : w ∈ A) (a : (StateIndex n)) :
    pullback U w a a =
      ∑ u : Basis (Selected A), qubitSign (u ⟨w,hw⟩) *
        rawReduced (physicalSelectionChart A) U a u u := by
  rw [pullback_entry]
  let e := physicalSelectionChart A
  let f (i : StateIndex n) := sign w i * (star (U i a) * U i a)
  change ∑ i, f i = _
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [rawReduced,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [e,f,sign,physicalSelectionChart,Equiv.coe_fn_symm_mk,dif_pos hw]
  ring

private theorem crossInner_reverse (A : Finset (Wires n)) (U : CMatrix (StateIndex n) (StateIndex n))
    (x y : StateIndex n) (v : Basis (Unselected A)) :
    crossInner (physicalSelectionChart A) U y x v v =
      star (crossInner (physicalSelectionChart A) U x y v v) := by
  simp only [crossInner,star_sum,star_mul,star_star]

/-- A nonzero Hadamard contrast on an omitted wire contradicts the
zero cut overlap necessary for exact classical discrimination. -/
theorem omitted_wire_prevents_overlap_zero (U : CMatrix (StateIndex n) (StateIndex n))
    (A : Finset (Wires n)) (w : Wires n) (hw : w ∉ A) (hX : probeX U w ≠ 0) :
    overlap (physicalSelectionChart A) U (diaryInput false) (diaryInput true) ≠ 0 := by
  intro h
  have hz := (overlap_zero_iff _ _ _ _).mp h
  apply hX
  simp only [probeX,missing_wire_pullback U A w hw,crossInner_reverse A U (diaryInput false) (diaryInput true),
    hz,star_zero,mul_zero,Finset.sum_const_zero,Complex.zero_re,add_zero]

/-- A nonzero computational contrast on an accessed wire separates the
actual reduced density labels. -/
theorem accessed_wire_prevents_collision (U : CMatrix (StateIndex n) (StateIndex n))
    (A : Finset (Wires n)) (w : Wires n) (hw : w ∈ A) (hZ : probeZ U w ≠ 0) :
    rawReduced (physicalSelectionChart A) U (diaryInput false) ≠
      rawReduced (physicalSelectionChart A) U (diaryInput true) := by
  intro h
  apply hZ
  simp only [probeZ,accessed_wire_pullback U A w hw,h,sub_self]

private theorem actual_positive_prefix {L : ℕ} (x : History emissionOrder L) (t : ℕ) (ht : 0 < t) :
    (nativeSampledSchedule emissionOrder x).prefixMatrix t = nativeWordMatrix x.1 := by
  rw [native_sampled_positive_prefix emissionOrder x t ht]
  have he : nativeTailPrefix emissionOrder x.2 t = [] := by
    unfold nativeTailPrefix
    apply List.flatMap_eq_nil_iff.mpr
    intro c _
    simp
  rw [he]
  exact Matrix.one_mul _

private theorem label_cases (d : Fin 1 → Bool) : label (d 0) = d := by
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  cases d 0 <;> simp [label,oneDiaryBit,zeroFlags]

/-- The two tests on one retained word certify the original native recovery
event at every positive clock of that word. -/
theorem exact_probe_good_event {L : ℕ} (x : History emissionOrder L)
    (hZ : ∀ w, probeZ (nativeWordMatrix x.1) w ≠ 0)
    (hX : ∀ w, probeX (nativeWordMatrix x.1) w ≠ 0) :
    SixBirdsBH.Limits.NativeBudgetReturn.GoodEvent x (zeroFlags (Fin 1)) (oneDiaryBit 0) (zeroFlags (Fin 0)) := by
  intro c hc
  constructor
  · intro A hA
    obtain ⟨w,hw⟩ : ∃ w : (Wires n), w ∉ A := by
      by_contra! h
      exact hA (Finset.eq_univ_of_forall h)
    rw [sourceOverlap_actual_prefix _ _ _ hc,eval_overlapPolynomial,actual_positive_prefix emissionOrder x _ hc]
    exact omitted_wire_prevents_overlap_zero _ A w hw (hX w)
  · intro A hA d e f g hne
    obtain ⟨w,hw⟩ := hA
    have hf : f = formation := funext fun i => Fin.elim0 i
    have hg : g = formation := funext fun i => Fin.elim0 i
    rw [sourceCollision_actual_prefix _ _ _ hc,actual_positive_prefix emissionOrder x _ hc,hf,hg,
      ← label_cases d,← label_cases e]
    have hb : d 0 ≠ e 0 := by
      intro h
      apply hne
      rw [← label_cases d,← label_cases e,h]
    cases hd : d 0 <;> cases he : e 0
    · exact (hb (hd.trans he.symm)).elim
    · intro h
      exact accessed_wire_prevents_collision _ A w hw (hZ w) ((eval_collision_zero_iff _ _ _ _).mp h)
    · intro h
      exact accessed_wire_prevents_collision _ A w hw (hZ w) ((eval_collision_zero_iff _ _ _ _).mp h).symm
    · exact (hb (hd.trans he.symm)).elim

/-- Full-access exact recovery and the positive-clock minima on the selected
history with the two source tests satisfied. -/
theorem selected_exact_budgets {L : ℕ} (x : History emissionOrder L)
    (hZ : ∀ w, probeZ (nativeWordMatrix x.1) w ≠ 0)
    (hX : ∀ w, probeX (nativeWordMatrix x.1) w ≠ 0) : PhysicalReturn emissionOrder x :=
  good_physical_return emissionOrder 0 x (exact_probe_good_event emissionOrder x hZ hX)

/-- Index the two real tests with one Boolean to take a single union. -/
def probe (b : Bool) (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) : ℝ :=
  if b then probeX U w else probeZ U w

def exactProbeFailure {L : ℕ} (x : History emissionOrder L) : Prop :=
  ∃ i : Bool × (Wires n), probe i.1 (nativeWordMatrix x.1) i.2 = 0

/-- The two padding stages and the actual positive-clock prefix leave the
original finite selector's probe error unchanged. -/
theorem selected_probe_perturbation (net : Source n) (U : Matrix.unitaryGroup (StateIndex n) ℂ)
    (b : Bool) (w : Wires n) :
    |probe b (nativeWordMatrix (selectedHistory emissionOrder paddingWire net U).1) w -
      probe b U.val w| ≤ 4*(eta n) := by
  let word := net.word (net.select U)
  have hmat : nativeWordMatrix (selectedHistory emissionOrder paddingWire net U).1 = nativeWordMatrix word := by
    rw [← actual_positive_prefix emissionOrder _ 1 (by decide)]
    exact padded_history_matrix emissionOrder paddingWire net.length net.word (net.select U) 1 (by decide)
  let V : Matrix.unitaryGroup (StateIndex n) ℂ :=
    ⟨nativeWordMatrix word,Matrix.mem_unitaryGroup_iff'.mpr (native_word_isometry word)⟩
  have hs := probes_perturbation U V w (net.close U)
  rw [hmat]
  cases b
  · exact hs.1
  · exact hs.2

local instance : MeasurableSpace (CMatrix (StateIndex n) (StateIndex n)) := borel _
local instance : BorelSpace (CMatrix (StateIndex n) (StateIndex n)) := ⟨rfl⟩
local instance : IsProbabilityMeasure (frameHaar (I := StateIndex n)) := isProbabilityMeasure_frameHaar

/-- The exceptional diagonal-bias event in the small-ball calculation is
bounded on each literal wire of the original width-indexed Haar source. -/
theorem selected_haar_large_bias (w : Wires n) (i : StateIndex n) :
    (frameHaar (I := StateIndex n)).real {U | 1/2 < |haarColumnExpectation (wireZ w) i U|} ≤
      4 / ((2 : ℝ)^(n+1) + 1) := by
  have h := haar_column_large_bias (wireZ w) (wireZ_hermitian w) (wireZ_trace w) (wireZ_sq w) i
  have hc : Fintype.card (StateIndex n) = 2^(n+1) := by norm_num [StateIndex,Basis,Qubit,Wires,Physical,ClassicalWires,Nat.add_comm]
  rw [hc] at h
  exact_mod_cast h

private theorem selected_event_haar (net : Source n)
    (P : History emissionOrder (commonLength net.length (n+1)) → Prop) :
    eventMass (selectedLaw emissionOrder paddingWire net) P =
      (frameHaar (I := StateIndex n)).real {U | P (selectedHistory emissionOrder paddingWire net U)} := by
  classical
  have hs : MeasurableSet {U | P (selectedHistory emissionOrder paddingWire net U)} := by
    change MeasurableSet (net.select ⁻¹' {i | P (paddedHistory emissionOrder paddingWire net.length net.word i)})
    exact net.measurable_select (Set.to_countable _).measurableSet
  have hi := selected_law_average emissionOrder paddingWire net (fun x => if P x then (1 : ℝ) else 0)
  unfold eventMass
  simp_rw [mul_ite,mul_one,mul_zero] at hi
  rw [hi,← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards with U
  simp [Set.indicator]

/-- The exact union bound on the actual finite law reduces to one Haar
small-ball estimate per real probe. -/
theorem selected_exact_failure_from_small_ball (net : Source n)
    (r : ℝ) (hr : ∀ (b : Bool) (w : Wires n),
      (frameHaar (I := StateIndex n)).real {U | |probe b U.val w| ≤ 4*(eta n)} ≤ r) :
    eventMass (selectedLaw emissionOrder paddingWire net) (exactProbeFailure emissionOrder) ≤ min 1 (2*((n:ℝ)+1)*r) := by
  classical
  let ν := selectedLaw emissionOrder paddingWire net
  have hb (i : Bool × (Wires n)) : eventMass ν (fun x => probe i.1 (nativeWordMatrix x.1) i.2 = 0) ≤ r := by
    rw [selected_event_haar emissionOrder paddingWire net]
    apply (measureReal_mono ?_).trans (hr i.1 i.2)
    intro U hU
    have h := selected_probe_perturbation emissionOrder paddingWire net U i.1 i.2
    change probe i.1 (nativeWordMatrix (selectedHistory emissionOrder paddingWire net U).1) i.2 = 0 at hU
    rw [hU,zero_sub,abs_neg] at h
    exact h
  apply le_min
  · unfold eventMass
    rw [← ν.total]
    exact Finset.sum_le_sum fun x _ => by split_ifs; exacts [le_rfl,ν.nonneg x]
  · refine (finite_union_bound ν _).trans ((Finset.sum_le_sum fun i _ => hb i).trans_eq ?_)
    norm_num [Wires,Physical,ClassicalWires,nsmul_eq_mul,Nat.add_comm]

private def diarySite : Wires n := .inl 0

private theorem diary_bit (b : Bool) : diaryInput b (diarySite (n:=n)) = if b then 1 else 0 := by
  cases b <;> simp [diaryInput,diarySite,flagWord,classicalFlags,label,zeroFlags,oneDiaryBit]

private theorem diary_rest (b c : Bool) (w : Wires n) (hw : w ≠ (diarySite (n:=n))) :
    diaryInput b w = diaryInput c w := by
  cases b <;> cases c
  · rfl
  · exact canonical_input_agreement (0 : Fin 1) w hw
  · exact (canonical_input_agreement (0 : Fin 1) w hw).symm
  · rfl

private theorem diary_distinct : diaryInput (n:=n) true ≠ diaryInput false := by
  intro h
  have hbit := congrFun h (diarySite (n:=n))
  rw [diary_bit,diary_bit] at hbit
  norm_num at hbit

private theorem diary_rest_iff (b : Bool) (v : StateIndex n) :
    ((fun w : {w : Wires n // w ≠ (diarySite (n:=n))} => v w.val) =
      (fun w : {w : Wires n // w ≠ (diarySite (n:=n))} => diaryInput b w.val)) ↔
    v = diaryInput false ∨ v = diaryInput true := by
  constructor
  · intro h
    have hv (c : Bool) (hbit : v (diarySite (n:=n)) = diaryInput c (diarySite (n:=n))) : v = diaryInput c := by
      funext w
      by_cases hw : w = (diarySite (n:=n))
      · simpa [hw] using hbit
      · exact (congrFun h ⟨w,hw⟩).trans (diary_rest b c w hw)
    have hbit : v (diarySite (n:=n)) = 0 ∨ v (diarySite (n:=n)) = 1 := by
      generalize v (diarySite (n:=n)) = d
      fin_cases d <;> simp
    rcases hbit with h0 | h1
    · exact Or.inl (hv false (h0.trans (by simp [diary_bit])))
    · exact Or.inr (hv true (h1.trans (by simp [diary_bit])))
  · rintro (rfl | rfl) <;> funext w <;> exact diary_rest _ _ w.val w.property

private def diaryGate : PlacedGate (Wires n) := .single .h (diarySite (n:=n))

private def diaryHadamard : Matrix.unitaryGroup (StateIndex n) ℂ :=
  ⟨diaryGate.matrix,Matrix.mem_unitaryGroup_iff'.mpr diaryGate.isometry⟩

private theorem diary_gate_entry (v : StateIndex n) (b : Bool) :
    diaryHadamard.val v (diaryInput b) = OneGate.h.matrix (v (diarySite (n:=n))) (diaryInput b (diarySite (n:=n))) *
      (if v = diaryInput false ∨ v = diaryInput true then 1 else 0) := by
  change (PlacedGate.single .h (diarySite (n:=n))).matrix v (diaryInput b) = _
  rw [placed_single_entry]
  simp only [diary_rest_iff]

private theorem hadamard_column (U : CMatrix (StateIndex n) (StateIndex n)) (b : Bool) (k : StateIndex n) :
    (U*(diaryHadamard (n:=n)).val) k (diaryInput b) =
      hadamardCoefficient * (U k (diaryInput false) + (if b then -1 else 1) * U k (diaryInput true)) := by
  classical
  let T : Finset (StateIndex n) := {diaryInput false,diaryInput true}
  rw [Matrix.mul_apply,← Finset.sum_subset (Finset.subset_univ T) (fun v _ hv => by
    rw [diary_gate_entry,if_neg (by simpa [T] using hv),mul_zero,mul_zero])]
  have hne : diaryInput false ∉ ({diaryInput true} : Finset (StateIndex n)) := by simpa using diary_distinct.symm
  unfold T
  rw [Finset.sum_insert hne,Finset.sum_singleton,diary_gate_entry,diary_gate_entry]
  cases b <;> simp [diary_bit,OneGate.matrix,SingleClifford.matrix] <;> ring

private theorem probeZ_hadamard_action (U : CMatrix (StateIndex n) (StateIndex n)) (w : Wires n) :
    probeZ (U*(diaryHadamard (n:=n)).val) w = probeX U w := by
  rw [probeX_hadamard,probeZ,pullback_entry,pullback_entry]
  simp only [hadamard_column,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,zExpectation,
    sub_eq_add_neg]

private theorem probeX_off_diagonal (U : Matrix.unitaryGroup (StateIndex n) ℂ) (w : Wires n) :
    probeX U.val w = 2*(pullback U.val w (diaryInput false) (diaryInput true)).re := by
  have h : (pullback U.val w).IsHermitian := by
    change (U.valᴴ * wireZ w * U.val)ᴴ = _
    simp [pullback,Matrix.conjTranspose_mul,Matrix.mul_assoc,(wireZ_hermitian w).eq]
  have hre := congrArg Complex.re (h.apply (diaryInput true) (diaryInput false))
  rw [Complex.star_def,Complex.conj_re] at hre
  unfold probeX
  linarith

private theorem continuous_conjugated_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (D : CMatrix I I) (i : I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => ((U.valᴴ * D * U.val) i i).re) := by
  have h : Continuous (fun U : Matrix.unitaryGroup I ℂ => U.valᴴ * D * U.val) :=
    (continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul continuous_subtype_val
  exact Complex.continuous_re.comp (h.matrix_elem i i)

private theorem small_ball_dimension_bound {N K : ℝ} (hN : 0 < N) (hK : K ≤ N) :
    (2*(4*(1/(16*N)))/Real.sqrt 3)*Real.sqrt K ≤ 1/Real.sqrt N := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have h₃ : (1:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have he : 0 ≤ 2*(4*(1/(16*N))) := by positivity
  calc
    _ ≤ (2*(4*(1/(16*N))))*Real.sqrt N :=
      mul_le_mul (div_le_self he h₃) (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg K) he
    _ = 1/(2*Real.sqrt N) := by
      field_simp [hN.ne',hs.ne']
      nlinarith [Real.sq_sqrt hN.le]
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hs (by linarith)

private theorem source_haar_probe_bound (b : Bool) (w : Wires n) :
    (frameHaar (I := StateIndex n)).real {U | |probe b U.val w| ≤ 4*(eta n)} ≤
      1/Real.sqrt ((2:ℝ)^(n+1)) + 4/((2:ℝ)^(n+1)+1) := by
  let μ := frameHaar (I := StateIndex n)
  let D := wireZ w
  let a := diaryInput (n:=n) false
  let j : {i : StateIndex n // i ≠ a} := ⟨diaryInput true,diary_distinct⟩
  let X : Set (Matrix.unitaryGroup (StateIndex n) ℂ) := {U | |probeX U.val w| ≤ 4*(eta n)}
  let Z : Set (Matrix.unitaryGroup (StateIndex n) ℂ) := {U | |probeZ U.val w| ≤ 4*(eta n)}
  have hX := haar_off_diagonal_small_ball D (wireZ_hermitian w) (wireZ_trace w) (wireZ_sq w)
     a j (4*(eta n)) (by unfold eta; positivity)
  have hE : X = {U | |2*(pullback U.val w a j.val).re| ≤ 4*(eta n)} := by
    ext U
    simp only [X,Set.mem_setOf_eq,probeX_off_diagonal,a,j]
  have hdim : Fintype.card (StateIndex n) = 2^(n+1) := by norm_num [StateIndex,Basis,Qubit,Wires,Physical,ClassicalWires,Nat.add_comm]
  have hsub : Fintype.card {i : StateIndex n // i ≠ a} ≤ Fintype.card (StateIndex n) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [hdim] at hX hsub
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hX
  have hX' : μ.real X ≤ 1/Real.sqrt ((2:ℝ)^(n+1)) + 4/((2:ℝ)^(n+1)+1) := by
    rw [hE]
    apply (show μ.real {U | |2*(pullback U.val w a j.val).re| ≤ 4*(eta n)} ≤ _ from hX).trans
    apply add_le_add_left
    have hK := (Nat.cast_le.mpr hsub : (Fintype.card {i : StateIndex n // i ≠ a} : ℝ) ≤ ((2^(n+1) : ℕ) : ℝ))
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hK
    exact small_ball_dimension_bound (pow_pos (by norm_num) _) hK
  have hZ : MeasurableSet Z := by
    have hf (i : StateIndex n) : Continuous (fun U : Matrix.unitaryGroup (StateIndex n) ℂ => (pullback U.val w i i).re) :=
      continuous_conjugated_diagonal D i
    exact measurableSet_le ((hf (diaryInput false)).sub (hf (diaryInput true))).abs.measurable measurable_const
  have hz : μ.real Z = μ.real X := by
    have h := (frameHaar_right_mul (diaryHadamard (n:=n))).measure_preimage hZ.nullMeasurableSet
    have hpre : (fun U : Matrix.unitaryGroup (StateIndex n) ℂ => U*(diaryHadamard (n:=n))) ⁻¹' Z = X := by
      ext U
      change |probeZ (U.val*(diaryHadamard (n:=n)).val) w| ≤ 4*(eta n) ↔ |probeX U.val w| ≤ 4*(eta n)
      rw [probeZ_hadamard_action]
    rw [hpre] at h
    exact congrArg ENNReal.toReal h.symm
  cases b
  · exact hz.trans_le hX'
  · exact hX'

/-- The probability allowance in the exact-recovery test, indexed by the
number of blank wires. -/
def exactFailureBound (n : ℕ) : ℝ :=
  min 1 (2*((n:ℝ)+1)*(1/Real.sqrt ((2:ℝ)^(n+1)) + 4/((2:ℝ)^(n+1)+1)))

/-- The exact-recovery test fails with at most its recorded probability on
the actual native pushforward at every width. -/
theorem selected_exact_recovery_failure (net : Source n) :
    eventMass (selectedLaw emissionOrder paddingWire net) (exactProbeFailure emissionOrder) ≤
      exactFailureBound n :=
  selected_exact_failure_from_small_ball emissionOrder paddingWire net _ source_haar_probe_bound (n:=n)

/-- Bound the failure of the physical minima and collapse times directly on
the selected law. -/
theorem selected_exact_budget_failure (net : Source n) :
    eventMass (selectedLaw emissionOrder paddingWire net) (fun x => ¬PhysicalReturn emissionOrder x) ≤
      exactFailureBound n := by
  refine (eventMass_mono _ _ (exactProbeFailure emissionOrder) ?_).trans (selected_exact_recovery_failure emissionOrder paddingWire net)
  intro x hx
  by_contra hb
  apply hx
  apply selected_exact_budgets emissionOrder x
  · intro w hw
    exact hb ⟨(false,w),hw⟩
  · intro w hw
    exact hb ⟨(true,w),hw⟩

/-- The same failure allowance tends to zero along the width family. -/
theorem exact_failure_bound_limit : Tendsto exactFailureBound atTop (𝓝 0) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two
  have hlim := (tendsto_self_mul_const_pow_of_lt_one hr hr').comp (tendsto_add_atTop_nat 1)
  have htop : Tendsto (fun n : ℕ => 10*((n:ℝ)+1)*r^(n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,mul_assoc,mul_zero] using
      hlim.const_mul (10:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop ?_ ?_
  · intro n
    unfold exactFailureBound
    exact le_min (by norm_num) (by positivity)
  · intro n
    let N := (2:ℝ)^(n+1)
    have hN : 1 ≤ N := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have hNs : Real.sqrt N ≤ N+1 := by
      apply (Real.sqrt_le_left (by linarith)).mpr
      nlinarith
    have hb : 4/(N+1) ≤ 4/Real.sqrt N :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith)) hNs
    have aux (k : ℕ) : Real.sqrt ((2:ℝ)^k) = (Real.sqrt 2)^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg (by norm_num) _),ih,pow_succ]
    have hpow : 1/Real.sqrt N = r^(n+1) := by
      rw [show N = (2:ℝ)^(n+1) from rfl,aux,one_div,inv_pow]
    calc
      exactFailureBound n ≤ 2*((n:ℝ)+1)*(1/Real.sqrt N + 4/(N+1)) := min_le_right _ _
      _ ≤ 2*((n:ℝ)+1)*(1/Real.sqrt N + 4/Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hb _) (by positivity)
      _ = 10*((n:ℝ)+1)*r^(n+1) := by
        rw [← hpow]
        ring

/-- For any sequence of the actual selected sources, the probability of
failure of the exact profile tends to zero as the width grows. -/
theorem selected_exact_budget_failure_limit
    (order : ∀ n, Wires n ≃ Fin (n+1)) (q : ∀ n, Wires n) (net : ∀ n, Source n) :
    Tendsto (fun n => eventMass (selectedLaw (order n) (q n) (net n))
      (fun x => ¬PhysicalReturn (order n) x)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds exact_failure_bound_limit
    (fun _ => eventMass_nonneg _ _) (fun n => selected_exact_budget_failure (order n) (q n) (net n))

#print axioms source_exists
#print axioms probeX_hadamard
#print axioms probes_perturbation
#print axioms selected_exact_budgets
#print axioms selected_probe_perturbation
#print axioms selected_haar_large_bias
#print axioms selected_exact_failure_from_small_ball
#print axioms selected_exact_recovery_failure
#print axioms selected_exact_budget_failure
#print axioms exact_failure_bound_limit
#print axioms selected_exact_budget_failure_limit

end SixBirdsBH.Closure.Approximate.SelectedExactRecovery
