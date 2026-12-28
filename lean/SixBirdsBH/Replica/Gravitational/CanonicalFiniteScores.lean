import SixBirdsBH.Replica.Scrambling.NativeGramReturn

/-! The finite current observation produces an ordinary approximate matrix.
Only the chosen word is executed as a unitary. Equal rounded scores are
resolved at the first pool index. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CanonicalFiniteScores
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling MeasureTheory
open SixBirdsBH.Limits.NativeWordSource
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem best_phase_exists (X A : CMatrix I I) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ w : ℂ, ‖w‖ = 1 → ‖X-z • A‖ ≤ ‖X-w • A‖ := by
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
    (show (Metric.sphere (0:ℂ) 1).Nonempty from ⟨1,by simp⟩)
    (f:=fun z : ℂ => ‖X-z • A‖) (by fun_prop)
  refine ⟨z,by simpa using hz,fun w hw => isMinOn_iff.mp hmin w (by simpa using hw)⟩

def bestPhase (X A : CMatrix I I) := (best_phase_exists X A).choose
def score (X A : CMatrix I I) := ‖X-bestPhase X A • A‖

theorem bestPhase_norm (X A : CMatrix I I) : ‖bestPhase X A‖ = 1 :=
  (best_phase_exists X A).choose_spec.1

theorem score_lipschitz (X A B : CMatrix I I) :
    score X A ≤ score X B + ‖A-B‖ := by
  let z := bestPhase X B
  have hz : ‖z‖ = 1 := bestPhase_norm _ _
  apply ((best_phase_exists X A).choose_spec.2 z hz).trans
  have eqn : X - z • A = (X-z • B) - z • (A-B) := by rw [smul_sub]; abel
  rw [eqn]
  simpa only [norm_smul,hz,one_mul] using norm_sub_le (X-z • B) (z • (A-B))

private theorem exists_minimum {k : ℕ} [Nonempty (Fin k)] (s : Fin k → ℚ) :
    ∃ i, ∀ j, s i ≤ s j := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image s Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def firstScore {k : ℕ} [Nonempty (Fin k)] (s : Fin k → ℚ) : Fin k :=
  (Finset.univ.filter (fun i => ∀ j, s i ≤ s j)).min'
    (by obtain ⟨i,hi⟩ := exists_minimum s; exact ⟨i,by simpa using hi⟩)

theorem firstScore_min {k : ℕ} [Nonempty (Fin k)] (s : Fin k → ℚ) :
    (∀ j, s (firstScore s) ≤ s j) ∧ (∀ i, (∀ j, s i ≤ s j) → firstScore s ≤ i) := by
  constructor
  · change ∀ j, s (firstScore s) ≤ s j
    exact (Finset.mem_filter.mp (show firstScore s ∈ _ from Finset.min'_mem _ _)).2
  · intro i hi
    apply Finset.min'_le
    simpa using hi

/-- Finite score evaluation on an ordinary (possibly singular) matrix,
with both losses charged before applying the same-source channel theorem. -/
theorem selected_exact_word {k : ℕ} [Nonempty (Fin k)] (X : Fin k → CMatrix I I)
    (A U : CMatrix I I) (s : Fin k → ℚ) (ρ ε τ : ℝ)
    (hc : ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖X i-z • U‖ ≤ ρ)
    (ha : ‖A-U‖ ≤ ε) (hs : ∀ i, |(s i:ℝ)-score (X i) A| ≤ τ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖X (firstScore s)-z • U‖ ≤ ρ+2*ε+2*τ := by
  obtain ⟨i,z,hz,hclose⟩ := hc
  let b := firstScore s
  refine ⟨bestPhase (X b) U,bestPhase_norm _ _,?_⟩
  change score (X b) U ≤ _
  have hi := ((best_phase_exists (X i) U).choose_spec.2 z hz).trans hclose
  change score (X i) U ≤ ρ at hi
  have hmin : (s b:ℝ) ≤ s i := by exact_mod_cast (firstScore_min s).1 i
  have h₁ := score_lipschitz (X i) A U
  have h₂ := score_lipschitz (X b) U A
  rw [norm_sub_rev U A] at h₂
  have hb := (abs_le.mp (hs b)).1
  have hj := (abs_le.mp (hs i)).2
  linarith

section
variable {Ω O : Type*} [MeasurableSpace Ω] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O]
local instance gramMeas (K : Type*) : MeasurableSpace (CMatrix K K) := borel _
local instance gramBorel (K : Type*) : BorelSpace (CMatrix K K) := ⟨rfl⟩

/-- Apply with X = nativeGramWordUnitary L word. All measured coordinates
are functions of the same bin, fixed before the input and both copies. -/
theorem deterministic_current_word_return (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} [Nonempty (Fin k)] (X : Fin k → Matrix.unitaryGroup I ℂ)
    (U : Ω → Matrix.unitaryGroup I ℂ) (hU : Measurable U)
    (bin : Ω → O) (hb : Measurable bin) (A : O → CMatrix I I)
    (s : O → Fin k → ℚ) (ρ χ : ℝ) (hρ : 0 ≤ ρ) (hχ : 0 < χ)
    (hbudget : ρ+χ = 1/(16*(Fintype.card I:ℝ)))
    (cover : ∀ ω, ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(X i).val-z • (U ω).val‖ ≤ ρ)
    (ha : ∀ ω, ‖A (bin ω)-(U ω).val‖ ≤ χ/16)
    (hs : ∀ o i, |(s o i:ℝ)-score (X i).val (A o)| ≤ χ/16) :
    momentChannelDiamondDistance μ 2 U (fun ω => X (firstScore (s (bin ω)))) <
      1/(4*(Fintype.card I:ℝ)) := by
  let pick (o : O) := X (firstScore (s o))
  have hm : Measurable (pick ∘ bin) := (measurable_of_countable pick).comp hb
  have he (ω : Ω) : ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖((pick ∘ bin) ω).val - z • (U ω).val‖ ≤ ρ+2*(χ/16)+2*(χ/16) :=
    selected_exact_word (fun i => (X i).val) (A (bin ω)) (U ω).val (s (bin ω))
      ρ (χ/16) (χ/16) (cover ω) (ha ω) (hs (bin ω))
  have hh := momentChannelAverage_diamond_bound μ 2 U (pick ∘ bin) hU hm
    (show 0 ≤ ρ+2*(χ/16)+2*(χ/16) by positivity) he
  apply lt_of_le_of_lt (hh.trans (min_le_right _ _))
  have hscale : 1/(4*(Fintype.card I:ℝ)) = 4*(ρ+χ) := by rw [hbudget]; ring
  rw [hscale]
  norm_num
  linarith
end

#print axioms score_lipschitz
#print axioms firstScore_min
#print axioms selected_exact_word
#print axioms deterministic_current_word_return
end SixBirdsBH.Replica.Gravitational.CanonicalFiniteScores
