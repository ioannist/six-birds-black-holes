import SixBirdsBH.Replica.Gravitational.BohrClockCoupling

/-! Conditional history weights of the same collective frequency instrument,
with any specified set of levels excluded. -/
noncomputable section
open Matrix Finset
open scoped Matrix BigOperators

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

def admittedBohrOperation (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (admit : Finset I) (k : Option (EmissionFrequency E)) : Matrix I I ℂ :=
  fun j i => if j ∈ admit ∧ i ∈ admit then finiteEmissionOperations E O g Ω δ k j i else 0

def admittedBohrHistory (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (admit : Finset I) : List (Option (EmissionFrequency E)) → Matrix I I ℂ
  | [] => 1
  | k :: ks => admittedBohrHistory E O g Ω δ admit ks * admittedBohrOperation E O g Ω δ admit k

def admittedBohrWeight (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (admit : Finset I) : List (Option (EmissionFrequency E)) → I → I → ℝ
  | [], j, i => if j = i then 1 else 0
  | k :: ks, j, i => ∑ l, admittedBohrWeight E O g Ω δ admit ks j l *
      Complex.normSq (admittedBohrOperation E O g Ω δ admit k l i)

private theorem admitted_bohr_unique_column (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (admit : Finset I) (hs : Set.InjOn E (admit : Set I))
    (k : Option (EmissionFrequency E)) (i : I) {j l : I}
    (hj : admittedBohrOperation E O g Ω δ admit k j i ≠ 0)
    (hl : admittedBohrOperation E O g Ω δ admit k l i ≠ 0) : j = l := by
  have support {a : I} (h : admittedBohrOperation E O g Ω δ admit k a i ≠ 0) :
      a ∈ admit ∧ i ∈ admit ∧ finiteEmissionOperations E O g Ω δ k a i ≠ 0 := by
    by_cases hmem : a ∈ admit ∧ i ∈ admit
    · exact ⟨hmem.1, hmem.2, by simpa [admittedBohrOperation, hmem] using h⟩
    · simp [admittedBohrOperation, hmem] at h
  have h₁ := support hj
  have h₂ := support hl
  have hEj := finite_emission_entry_energy E O g Ω δ k h₁.2.2
  have hEl := finite_emission_entry_energy E O g Ω δ k h₂.2.2
  exact hs h₁.1 h₂.1 (by linarith)

/-- In each allowed column a frequency has at most one possible surviving
destination. For every number of ticks the Born probability of the filled
record is the classical marked-chain weight on the same admitted levels. -/
theorem admitted_bohr_marked_history_law (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (admit : Finset I) (hs : Set.InjOn E (admit : Set I))
    (record : List (Option (EmissionFrequency E))) (j i : I) :
    Complex.normSq (admittedBohrHistory E O g Ω δ admit record j i) =
      admittedBohrWeight E O g Ω δ admit record j i := by
  induction record generalizing j i with
  | nil =>
      simp only [admittedBohrHistory, admittedBohrWeight, Matrix.one_apply]
      split <;> simp
  | cons k ks ih =>
      rw [admittedBohrHistory, Matrix.mul_apply, admittedBohrWeight]
      let K := admittedBohrOperation E O g Ω δ admit k
      let S := admittedBohrHistory E O g Ω δ admit ks
      change Complex.normSq (∑ l, S j l * K l i) =
        ∑ l, admittedBohrWeight E O g Ω δ admit ks j l * Complex.normSq (K l i)
      by_cases h : ∃ l, K l i ≠ 0
      · obtain ⟨l, hl⟩ := h
        have hzero (a : I) (ha : a ≠ l) : K a i = 0 := by
          by_contra hn
          exact ha (admitted_bohr_unique_column E O g Ω δ admit hs k i hn hl)
        rw [Finset.sum_eq_single l, Finset.sum_eq_single l, Complex.normSq_mul, ih]
        · intro a _ ha
          rw [hzero a ha, Complex.normSq_zero, mul_zero]
        · simp
        · intro a _ ha
          rw [hzero a ha, mul_zero]
        · simp
      · push_neg at h
        simp [h]

def bohrRecordCoordinate (E : I → ℝ) :
    (record : List (Option (EmissionFrequency E))) → I → EmissionRetention E record.length
  | [], i => i
  | k :: ks, i => (k, bohrRecordCoordinate E ks i)

theorem retained_bohr_record_prefix (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (n : ℕ) (k : Option (EmissionFrequency E)) (p : EmissionRetention E n) (i : I) :
    retainedEmissionSequence E O g Ω δ (n + 1) (k, p) i =
      ∑ j : I, retainedEmissionSequence E O g Ω δ n p j *
        finiteEmissionOperations E O g Ω δ k j i := by
  induction n with
  | zero =>
      simp [retainedEmissionSequence, retainedEmissionStep, finiteEmissionIsometry,
        Matrix.one_apply]
  | succ n ih =>
      rw [retainedEmissionSequence, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      simp only [retainedEmissionStep, Matrix.kronecker_apply, Matrix.one_apply]
      have hsum (a : Option (EmissionFrequency E)) :
          (∑ q : EmissionRetention E n, ((if k = a then 1 else 0) *
            retainedEmissionStep E O g Ω δ n p q) *
              retainedEmissionSequence E O g Ω δ (n + 1) (a, q) i) =
          if k = a then ∑ q, retainedEmissionStep E O g Ω δ n p q *
            retainedEmissionSequence E O g Ω δ (n + 1) (a, q) i else 0 := by
        by_cases h : k = a <;> simp [h]
      simp_rw [hsum, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      simp_rw [ih]
      change _ = ∑ j, (retainedEmissionStep E O g Ω δ n *
        retainedEmissionSequence E O g Ω δ n) p j * finiteEmissionOperations E O g Ω δ k j i
      simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- Recording the actual outputs of the retained isometry gives the same
ordered product of selected Kraus operators, including their phases. -/
theorem retained_bohr_record_amplitude (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    (record : List (Option (EmissionFrequency E))) (j i : I) :
    retainedEmissionSequence E O g Ω δ record.length (bohrRecordCoordinate E record j) i =
      admittedBohrHistory E O g Ω δ univ record j i := by
  induction record generalizing j i with
  | nil => rfl
  | cons k ks ih =>
      change retainedEmissionSequence E O g Ω δ (ks.length + 1)
        (k, bohrRecordCoordinate E ks j) i = _
      rw [retained_bohr_record_prefix, admittedBohrHistory, Matrix.mul_apply]
      simp_rw [ih, admittedBohrOperation, mem_univ, and_self, if_true]

/-- The first positive-frequency outcome of the retained quantum record
agrees exactly with rounding the continuous exponential waiting time up to
the tick boundary, and drawing the destination with its normalized rate.
The source and destination levels remain inside the admitted simple sector. -/
theorem bohr_first_mark_rounded_law (E : I → ℝ) (O : Matrix I I ℂ)
    {g Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 < δ) (admit : Finset I)
    (hs : Set.InjOn E (admit : Set I)) {i j : I} (hi : i ∈ admit) (hj : j ∈ admit)
    (hsimple : ∀ l, E l = E i → l = i) (hRate : 0 < bohrSimpleRate E O g Ω i)
    (ω : EmissionFrequency E) (hw : E i - E j = ω.val) (n : ℕ) :
    Complex.normSq (admittedBohrHistory E O g Ω δ admit (List.replicate n none ++ [some ω]) j i) =
      (ProbabilityTheory.expMeasure (bohrSimpleRate E O g Ω i)).real
        (Set.Ioc ((n : ℝ) * δ) ((n + 1 : ℝ) * δ)) *
          (bohrSimpleTransitionRate E O g Ω i j / bohrSimpleRate E O g Ω i) := by
  let r := bohrSimpleRate E O g Ω i
  let rate := bohrSimpleTransitionRate E O g Ω i j
  let S := admittedBohrWeight E O g Ω δ admit
  have hv (l : I) : Complex.normSq (admittedBohrOperation E O g Ω δ admit none l i) =
      if l = i then Real.exp (-δ * r) else 0 := by
    by_cases h : l ∈ admit
    · simpa only [admittedBohrOperation, if_pos (And.intro h hi)] using
        finite_bohr_labelled_born_probability E O hΩ hδ.le hsimple l none
    · have hne : l ≠ i := fun hli => h (hli.symm ▸ hi)
      simp [admittedBohrOperation, h, hne]
  have hω : Complex.normSq (admittedBohrOperation E O g Ω δ admit (some ω) j i) =
      emissionTickFactor δ r * rate := by
    simpa only [admittedBohrOperation, if_pos (And.intro hj hi), if_pos hw] using
      finite_bohr_labelled_born_probability E O hΩ hδ.le hsimple j (some ω)
  have hweight (n : ℕ) :
      S (List.replicate n none ++ [some ω]) j i =
        (Real.exp (-δ * r)) ^ n * (emissionTickFactor δ r * rate) := by
    induction n with
    | zero =>
        simp only [List.replicate_zero, List.nil_append, pow_zero, one_mul]
        change (∑ l, (if j = l then 1 else 0) *
          Complex.normSq (admittedBohrOperation E O g Ω δ admit (some ω) l i)) = _
        simp [hω]
    | succ n ih =>
        rw [List.replicate_succ, List.cons_append]
        change (∑ l, S (List.replicate n none ++ [some ω]) j l *
          Complex.normSq (admittedBohrOperation E O g Ω δ admit none l i)) = _
        simp_rw [hv, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, ih, pow_succ]
        ring
  rw [admitted_bohr_marked_history_law E O g Ω δ admit hs]
  change S (List.replicate n none ++ [some ω]) j i = _
  rw [hweight, bohr_rounded_exponential_mark hδ hRate]

#print axioms admitted_bohr_marked_history_law
#print axioms retained_bohr_record_prefix
#print axioms retained_bohr_record_amplitude
#print axioms bohr_first_mark_rounded_law

end SixBirdsBH.Replica.Gravitational
