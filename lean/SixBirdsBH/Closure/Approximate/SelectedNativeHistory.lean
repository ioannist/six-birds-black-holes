import SixBirdsBH.Closure.Approximate.NativeLaw
import SixBirdsBH.Replica.Scrambling.NativeDensity

/-! The selected MM word is retained as a native history. Both padding
stages preserve the full physical operator, including its phase. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedNativeHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Decoding
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Replica.Scrambling NativeLaw

variable {W : Type*} [Fintype W] [DecidableEq W]

private def padLetters (q : W) (d : ℕ) : List (NativeLetter W) :=
  if d % 2 = 0 then List.replicate (2 * (d / 2)) (.single .h q)
  else List.replicate (2 * ((d - 5) / 2)) (.single .h q) ++
    (List.replicate 2 (.single .t q) ++ List.replicate 3 (.single .s q))

omit [Fintype W] [DecidableEq W] in
private theorem pad_letters_length (q : W) {d : ℕ} (hd : 4 ≤ d) :
    (padLetters q d).length = d := by
  unfold padLetters
  split <;> simp only [List.length_append, List.length_replicate] <;> omega

private theorem pad_letters_matrix (q : W) (d : ℕ) :
    nativeListMatrix (padLetters q d) = 1 := by
  have hH (a : ℕ) :
      nativeListMatrix (List.replicate (2 * a) (NativeLetter.single .h q)) = 1 := by
    rw [native_replicate_matrix, pow_mul]
    change ((singleLift q OneGate.h.matrix)^2)^a = 1
    rw [← map_pow, native_h_square, map_one, one_pow]
  have hS : ((NativeLetter.single .s q).matrix)^4 = 1 := by
    change (singleLift q OneGate.s.matrix)^4 = 1
    rw [← map_pow, native_s_four, map_one]
  unfold padLetters
  split
  · exact hH _
  · rw [native_list_append, hH, Matrix.mul_one, native_list_append,
        native_replicate_matrix, native_replicate_matrix, native_placed_t_square,
        ← pow_succ]
    exact hS

/-- Append the declared H,H and T,T,S,S,S identity blocks before first release. -/
def padWord (q : W) {a b : ℕ} (h : a + 4 ≤ b) (w : NativeWord W a) : NativeWord W b :=
  (List.ofFn w ++ padLetters q (b-a)).get ∘
    Fin.cast (by simp only [List.length_append, List.length_ofFn,
      pad_letters_length q (by omega : 4 ≤ b-a)]; omega)

theorem pad_word_matrix (q : W) {a b : ℕ} (h : a + 4 ≤ b) (w : NativeWord W a) :
    nativeWordMatrix (padWord q h w) = nativeWordMatrix w := by
  have hList : List.ofFn (padWord q h w) = List.ofFn w ++ padLetters q (b-a) := by
    let p := List.ofFn w ++ padLetters q (b-a)
    have hp : b = p.length := by
      simp only [p,List.length_append,List.length_ofFn,pad_letters_length q (by omega : 4 ≤ b-a)]
      omega
    change List.ofFn (fun j => p.get (Fin.cast hp j)) = p
    exact (List.ofFn_congr hp.symm p.get).symm.trans (List.ofFn_get p)
  simp only [nativeWordMatrix, hList, native_list_append, pad_letters_matrix, Matrix.one_mul]

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n : ℕ}
local instance : Nonempty (Physical Z) := ⟨.inl 0⟩

local instance : MeasurableSpace (CMatrix (Basis W) (Basis W)) := borel _
local instance : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar

/-- The retained finite net and measurable first qualifying selector. The
distance is the calibration accuracy before either stage of identity padding. -/
structure SelectedNet (W : Type*) [Fintype W] [DecidableEq W] (η : ℝ) where
  size : ℕ
  length : Fin size → ℕ
  word : (i : Fin size) → NativeWord W (length i)
  select : Matrix.unitaryGroup (Basis W) ℂ → Fin size
  measurable_select : Measurable select
  close : ∀ U, phaseClose η (nativeWordMatrix (word (select U))) U.val

theorem selected_net_exists (q : W) {η : ℝ} (hη : 0 < η) : Nonempty (SelectedNet W η) := by
  obtain ⟨k, length, word, select, hm, hc⟩ := native_projective_selector q hη
  exact ⟨⟨k, length, word, select, hm, hc⟩⟩

/-- The first common pool length. The extra four letters make padding possible
for every member of the finite net, including a longest member. -/
def poolLength {k : ℕ} (length : Fin k → ℕ) : ℕ :=
  (Finset.univ.sup length) + 4

/-- The enlarged source carrier also accommodates the n+1-letter rainbow word. -/
def commonLength {k : ℕ} (length : Fin k → ℕ) (wireCount : ℕ) : ℕ :=
  max (poolLength length) wireCount + 4

def paddedHistory (order : Physical Z ≃ Fin (n+1)) (q : Physical Z) {k : ℕ}
    (length : Fin k → ℕ) (word : (i : Fin k) → NativeWord (Physical Z) (length i))
    (i : Fin k) : History order (commonLength length (n+1)) :=
  (padWord q (Nat.add_le_add_right (le_max_left _ _) 4)
      (padWord q (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ i)) 4) (word i)),
    fun _ j => Fin.elim0 j)

theorem padded_history_matrix (order : Physical Z ≃ Fin (n+1)) (q : Physical Z) {k : ℕ}
    (length : Fin k → ℕ) (word : (i : Fin k) → NativeWord (Physical Z) (length i))
    (i : Fin k) (t : ℕ) (ht : 0 < t) :
    (nativeSampledSchedule order (paddedHistory order q length word i)).prefixMatrix t =
      nativeWordMatrix (word i) := by
  rw [native_sampled_positive_prefix order _ t ht]
  have hempty : nativeTailPrefix order (paddedHistory order q length word i).2 t = [] := by
    unfold nativeTailPrefix
    apply List.flatMap_eq_nil_iff.mpr
    intro c _
    simp
  have hone : nativeListMatrix ([] : List (NativeLetter (Physical Z))) = 1 := rfl
  rw [hempty, hone, Matrix.one_mul]
  simp only [paddedHistory, pad_word_matrix]

variable (order : Physical Z ≃ Fin (n+1)) (q : Physical Z) {η : ℝ}
variable (net : SelectedNet (Physical Z) η)

local instance {L : ℕ} : MeasurableSpace (History order L) := ⊤
local instance {L : ℕ} : MeasurableSingletonClass (History order L) :=
  ⟨fun _ => trivial⟩

def selectedHistory (U : Matrix.unitaryGroup (Basis (Physical Z)) ℂ) :
    History order (commonLength net.length (n+1)) :=
  paddedHistory order q net.length net.word (net.select U)

private theorem selected_history_measurable : Measurable (selectedHistory order q net) :=
  (measurable_of_countable (paddedHistory order q net.length net.word)).comp net.measurable_select

def selectedHistoryMeasure : Measure (History order (commonLength net.length (n+1))) :=
  frameHaar.map (selectedHistory order q net)

local instance : IsProbabilityMeasure (selectedHistoryMeasure order q net) :=
  Measure.isProbabilityMeasure_map (selected_history_measurable order q net).aemeasurable

/-- Sampling the original two standard complex Gaussian frames and applying
the native selector and padding yields precisely the retained history law. -/
theorem selected_gaussian_history_law :
    let μ := frameGaussian (I := Basis (Physical Z)) 1
    (μ.prod μ).map (fun p =>
      selectedHistory order q net ((framePolar p.1)⁻¹ * framePolar p.2)) =
      selectedHistoryMeasure order q net := by
  exact ((⟨selected_history_measurable order q net, rfl⟩ :
    MeasurePreserving (selectedHistory order q net) frameHaar (selectedHistoryMeasure order q net)).comp
    (measurePreserving_relativeFrame zero_lt_one)).map_eq

/-- The law is the pushforward on word syntax. Coincident padded histories
receive their combined mass; there is no uniform resampling of net atoms. -/
def selectedLaw : FiniteLaw (History order (commonLength net.length (n+1))) where
  mass x := (selectedHistoryMeasure order q net {x}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top (selectedHistoryMeasure order q net) {x}),
      sum_measure_singleton]
    simp

theorem selected_law_average (f : History order (commonLength net.length (n+1)) → ℝ) :
    (∑ x, (selectedLaw order q net).mass x * f x) =
      ∫ U, f (selectedHistory order q net U) ∂(frameHaar (I := Basis (Physical Z))) := by
  rw [← integral_map (selected_history_measurable order q net).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
  change _ = ∫ x, f x ∂(selectedHistoryMeasure order q net)
  rw [integral_fintype f Integrable.of_finite]
  rfl

#print axioms pad_word_matrix
#print axioms padded_history_matrix
#print axioms selected_net_exists
#print axioms selected_law_average
#print axioms selected_gaussian_history_law

end SixBirdsBH.Closure.Approximate.SelectedNativeHistory
