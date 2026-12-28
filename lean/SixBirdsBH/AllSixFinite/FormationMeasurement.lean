import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.Access.MonogamyBound
import SixBirdsBH.Recovery.MeasurePrepare

noncomputable section
open SixBirdsBH.Evaporation SixBirdsBH.Recovery

namespace SixBirdsBH.AllSixFinite

private theorem extreme_uniform_mean {F : Type*} [Fintype F] [Nonempty F]
    (p : F → ℝ) (hp : ∀ f, p f ∈ Set.Icc (0:ℝ) 1) (q : Bool) :
    (Fintype.card F : ℝ)⁻¹ * ∑ f, p f = (if q then 1 else 0) ↔
      ∀ f, p f = (if q then 1 else 0) := by
  classical
  have hcard : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases q with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      rw [mul_eq_zero, or_iff_right (inv_ne_zero hcard),
        Finset.sum_eq_zero_iff_of_nonneg (fun f _ => (hp f).1)]
      simp
  | true =>
      simp only [if_true]
      constructor
      · intro h
        have hSum : ∑ f, p f = (Fintype.card F : ℝ) := by
          simpa [hcard, ← mul_assoc] using congrArg (fun x : ℝ => (Fintype.card F : ℝ)*x) h
        have hZero : (∑ f, (1 - p f)) = 0 := by
          rw [Finset.sum_sub_distrib, hSum]
          simp
        intro f
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => sub_nonneg.mpr (hp f).2)).mp
          hZero f (Finset.mem_univ _)
        linarith
      · intro h
        simp [h, hcard]

/-- At any cut of the five-qubit circuit, a fixed effect on the accessible
physical state reaches an extreme readout on the formation-purified branch
exactly when that same effect gives it on each original formation input. -/
theorem classical_formation_certain_outcome {I E D : Type*}
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype D]
    (split : (SpectatorBasis × (DiaryBasis × PUnit)) ≃ I × E)
    (M : FinitePOVM I D) (label : D) (target : Bool) (d : Bool) (t : Fin 6) :
    let rows (f : FormationFlag) :=
      ((classicalState d f t).reindex (traceFormationChart classicalEnvironment)).marginalRight
    let mixed :=
      ((classicalPurifiedState d t).reindex (traceFormationChart classicalPurifiedEnvironment)).marginalRight
    outcomeProbability M label (mixed.reindex split).marginalRight = (if target then 1 else 0) ↔
      ∀ f : FormationFlag, outcomeProbability M label ((rows f).reindex split).marginalRight =
        (if target then 1 else 0) := by
  classical
  intro rows mixed
  let observed (f : FormationFlag) := ((rows f).reindex split).marginalRight
  have havg : mixed.matrix=(Fintype.card FormationFlag : ℂ)⁻¹ • ∑ f, (rows f).matrix := by
    have hcard : Fintype.card FormationFlag = 4 := by decide
    simpa [hcard,mixed,rows,one_div] using classical_formation_trace d t
  have hObs : (mixed.reindex split).marginalRight.matrix =
      (Fintype.card FormationFlag : ℂ)⁻¹ • ∑ f, (observed f).matrix := by
    ext i j
    change (∑ e : E, mixed.matrix (split.symm (i,e)) (split.symm (j,e))) = _
    simp only [havg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    change (∑ e : E, (Fintype.card FormationFlag : ℂ)⁻¹ *
      ∑ f, (rows f).matrix (split.symm (i,e)) (split.symm (j,e))) =
      (Fintype.card FormationFlag : ℂ)⁻¹ *
        ∑ f, ∑ e : E, (rows f).matrix (split.symm (i,e)) (split.symm (j,e))
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [outcomeProbability_uniform_mixture M label (mixed.reindex split).marginalRight observed hObs]
  apply extreme_uniform_mean
  intro f
  have hnonneg (k : D) : 0 ≤ outcomeProbability M k (observed f) :=
    Access.positive_trace_pairing _ _ (M.positive k) (observed f).positive
  exact ⟨hnonneg label, (Finset.single_le_sum (fun k _ => hnonneg k)
    (Finset.mem_univ label)).trans_eq (outcomeProbability_sum M (observed f))⟩

#print axioms classical_formation_certain_outcome

end SixBirdsBH.AllSixFinite
