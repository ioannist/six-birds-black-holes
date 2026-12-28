import SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory
import SixBirdsBH.Closure.Smoothness.FilteredPortSource
import SixBirdsBH.Recovery.DecouplingNecessary
import SixBirdsBH.Closure.Smoothness.ThreePhysicalRealizations
import SixBirdsBH.Access.BellRecords

/-! The completed flag-gated event on the matched preparation. All Kraus
records, including failed filters, are retained in each accuracy comparison. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder MatrixOrder
namespace SixBirdsBH.Closure.Smoothness.CompletedFlaggedBell
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access.TerminalField FilteredPortSource UnifiedFourD

def nominalEffect : Matrix Ports Ports ℂ :=
  (bellDensity Qubit).matrix ⊗ₖ (basisState ((0,0) : Flags)).matrix

theorem nominal_yes : (nominalEffect * source.matrix).trace.re = 64/81 := by
  norm_num [nominalEffect, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, source_entry,
    bell_density_entry, basisState, Density.pure, Matrix.vecMulVec_apply,
    successZero, successOne, FilteredPortSource.failure, Qubit]

variable {I O C : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype C] [DecidableEq C]

def yesEffect (K : KrausFamily I O C) (Y : Finset C) : Matrix I I ℂ :=
  ∑ c ∈ Y, (K.op c)ᴴ * K.op c

def history (K : KrausFamily I O C) (ρ : Density I) (c : C) : Matrix O O ℂ :=
  K.op c * ρ.matrix * (K.op c)ᴴ

def mass (Y : Finset C) (p : C → Matrix O O ℂ) : ℝ := ∑ c ∈ Y, (p c).trace.re

omit [DecidableEq O] in
theorem event_effect_bounds (K : KrausFamily I O C) (Y : Finset C) :
    (yesEffect K Y).PosSemidef ∧ (1-yesEffect K Y).PosSemidef := by
  have hp (A : Finset C) : (yesEffect K A).PosSemidef :=
    Matrix.posSemidef_sum A (fun c _ => Matrix.posSemidef_conjTranspose_mul_self _)
  have he := Finset.sum_add_sum_compl Y (fun c => (K.op c)ᴴ * K.op c)
  rw [K.complete] at he
  change yesEffect K Y + yesEffect K Yᶜ = 1 at he
  exact ⟨hp Y, by rw [← he, add_sub_cancel_left]; exact hp _⟩

omit [DecidableEq O] [DecidableEq C] in
theorem history_mass (K : KrausFamily I O C) (ρ : Density I) (Y : Finset C) :
    mass Y (history K ρ) = (yesEffect K Y * ρ.matrix).trace.re := by
  unfold mass history yesEffect
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]

omit [DecidableEq O] [DecidableEq C] in
theorem history_trace (K : KrausFamily I O C) (ρ : Density I) :
    ∑ c, ((history K ρ c).trace).re = 1 := by
  change mass Finset.univ (history K ρ) = _
  rw [history_mass, yesEffect, K.complete, Matrix.one_mul, ρ.trace_one, Complex.one_re]

def halfDistance (p q : C → Matrix O O ℂ) : ℝ :=
  (1/2:ℝ) * ∑ c, traceNorm (p c - q c)

theorem mass_stability (Y : Finset C) (p q : C → Matrix O O ℂ)
    (ht : ∑ c, (p c).trace.re = ∑ c, (q c).trace.re) :
    |mass Y p - mass Y q| ≤ halfDistance p q := by
  let E (c : C) : Matrix O O ℂ := if c ∈ Y then 1 else 0
  have hE (c : C) : (E c).PosSemidef ∧ (1-E c).PosSemidef := by
    by_cases hc : c ∈ Y <;> simp [E,hc,Matrix.PosSemidef.one,Matrix.PosSemidef.zero]
  have h := terminal_cq_effect_expectation_bound E p q (fun c => (hE c).1) (fun c => (hE c).2) ht
  have he (c : C) : (E c * (p c - q c)).trace.re =
      if c ∈ Y then (p c).trace.re - (q c).trace.re else 0 := by
    by_cases hc : c ∈ Y <;> simp [E,hc,Matrix.trace_sub]
  simpa only [he, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib,
    mass, halfDistance] using h

/-- Subnormalized record blocks for the same designated completed test are
compared at the three stages of the physical proof. A failed trial stays in
the complement of Y at all stages. -/
theorem matched_completed_yes {R A D : Type*} [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (ρ : Density (R × (Fin 16 × (A × D)))) (actual : KrausFamily (R × Fin 16) O C)
    (nominal : KrausFamily Ports O C) (Y : Finset C)
    (hnom : yesEffect nominal Y = nominalEffect)
    (src cap : C → Matrix O O ℂ)
    (hs : ∑ c, (src c).trace.re = 1) (hc : ∑ c, (cap c).trace.re = 1)
    (eCap eImpl : ℝ) (hsrc : halfDistance (history nominal source) src < 1/20)
    (hcap : halfDistance src cap ≤ eCap)
    (himpl : halfDistance cap (history actual (prepPortDensity ρ)) ≤ eImpl) :
    (yesEffect actual Y).PosSemidef ∧ (1-yesEffect actual Y).PosSemidef ∧
    1199/1620-eCap-eImpl < (yesEffect actual Y * (prepPortDensity ρ).matrix).trace.re := by
  have h1 := (abs_le.mp (mass_stability Y _ _ ((history_trace nominal source).trans hs.symm))).2
  have h2 := (abs_le.mp (mass_stability Y _ _ (hs.trans hc.symm))).2
  have h3 := (abs_le.mp (mass_stability Y _ _ (hc.trans (history_trace actual (prepPortDensity ρ)).symm))).2
  rw [history_mass, hnom, nominal_yes] at h1
  rw [← history_mass]
  refine ⟨(event_effect_bounds actual Y).1, (event_effect_bounds actual Y).2, ?_⟩
  linarith

open ThreeRealizations SixBirdsBH.Access

abbrev Fine := (AB × AB) × Flags

/-- Two parity bits, two bank bits and both filter flags. -/
def fineOp (c : Fine) : Matrix Ports Ports ℂ :=
  privateBankParityKraus c.1 ⊗ₖ (basisState c.2).matrix

private theorem fine_square (c : Fine) : (fineOp c)ᴴ * fineOp c =
    ((privateBankParityKraus c.1)ᴴ * privateBankParityKraus c.1) ⊗ₖ (basisState c.2).matrix := by
  rw [fineOp, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    (basisState c.2).positive.isHermitian.eq, (basisState_hasPureKet _).idempotent]

def fineInstrument : KrausFamily Ports Ports Fine where
  op := fineOp
  complete := by
    have hpar := realization1_pauli_parity_kraus_complete.2.2.2.2.2.2.1
    have hflag : ∑ f : Flags, (basisState f).matrix = 1 := (basisPOVM Flags).complete
    calc
      _ = (∑ sr, (privateBankParityKraus sr)ᴴ * privateBankParityKraus sr) ⊗ₖ
          (∑ f : Flags, (basisState f).matrix) := by
        ext x y
        simp only [fine_square, Matrix.sum_apply, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = 1 := by rw [hpar, hflag, Matrix.one_kronecker_one]

def completedRecords : Finset Fine :=
  Finset.univ.filter fun c => c.1.1 = (0,0) ∧ c.2 = (0,0)

theorem fine_nominal_effect : yesEffect fineInstrument completedRecords = nominalEffect := by
  obtain ⟨hHer,hprod,_,hBell,_,_,_,_⟩ := realization1_pauli_parity_kraus_complete
  have term (r : AB) :
      (privateBankParityKraus ((0,0),r))ᴴ * privateBankParityKraus ((0,0),r) =
        (1/4:ℂ) • (bellDensity Qubit).matrix := by
    simp only [privateBankParityKraus, Matrix.conjTranspose_smul, hHer, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hprod]
    rw [hBell]
    norm_num
  change (∑ c ∈ Finset.univ.filter _, (fineOp c)ᴴ * fineOp c) = _
  rw [Finset.sum_filter]
  simp only [fine_square, Fintype.sum_prod_type, Prod.mk.injEq]
  ext x y
  norm_num [Fin.sum_univ_two, Fintype.sum_prod_type, Qubit, term, nominalEffect,
    Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The selected 64-record realization, with its finite nominal effect paid. -/
theorem matched_fine_yes {R A D : Type*} [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (ρ : Density (R × (Fin 16 × (A × D)))) (actual : KrausFamily (R × Fin 16) Ports Fine)
    (src cap : Fine → Matrix Ports Ports ℂ)
    (hs : ∑ c, (src c).trace.re = 1) (hc : ∑ c, (cap c).trace.re = 1)
    (eCap eImpl : ℝ) (hsrc : halfDistance (history fineInstrument source) src < 1/20)
    (hcap : halfDistance src cap ≤ eCap)
    (himpl : halfDistance cap (history actual (prepPortDensity ρ)) ≤ eImpl) :
    (yesEffect actual completedRecords).PosSemidef ∧
    (1-yesEffect actual completedRecords).PosSemidef ∧
    1199/1620-eCap-eImpl <
      (yesEffect actual completedRecords * (prepPortDensity ρ).matrix).trace.re :=
  matched_completed_yes ρ actual fineInstrument completedRecords fine_nominal_effect
    src cap hs hc eCap eImpl hsrc hcap himpl

/-- The selected source charges capture to this event. Only the subsequent
implementation comparison uses the distance of the complete histories. -/
theorem matched_event_loss_return {R A D : Type*} [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (ρ : Density (R × (Fin 16 × (A × D)))) (actual : KrausFamily (R × Fin 16) Ports Fine)
    (src cap : Fine → Matrix Ports Ports ℂ)
    (hc : ∑ c, (cap c).trace.re = 1)
    (hsrc : mass completedRecords (history fineInstrument source) - mass completedRecords src < 1/20)
    (hcap : mass completedRecords src - mass completedRecords cap ≤ 7/250)
    (himpl : halfDistance cap (history actual (prepPortDensity ρ)) ≤ 33/64000) :
    (yesEffect actual completedRecords).PosSemidef ∧
    (1-yesEffect actual completedRecords).PosSemidef ∧
    7/10+2407/207360 <
      (yesEffect actual completedRecords * (prepPortDensity ρ).matrix).trace.re := by
  have h := (abs_le.mp (mass_stability completedRecords cap _
    (hc.trans (history_trace actual (prepPortDensity ρ)).symm))).2
  rw [history_mass, fine_nominal_effect, nominal_yes] at hsrc
  refine ⟨(event_effect_bounds actual _).1, (event_effect_bounds actual _).2, ?_⟩
  rw [← history_mass]
  linarith

#print axioms matched_event_loss_return
#print axioms matched_fine_yes
#print axioms fine_nominal_effect
#print axioms nominal_yes
#print axioms event_effect_bounds
#print axioms matched_completed_yes
end SixBirdsBH.Closure.Smoothness.CompletedFlaggedBell
