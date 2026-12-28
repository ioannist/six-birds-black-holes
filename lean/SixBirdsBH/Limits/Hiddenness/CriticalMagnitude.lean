import SixBirdsBH.Limits.Hiddenness.NativeBinTails

/-!
Original hiddenness magnitude from source-derived catalogue bad mass.

This does not require every catalogue member to lie in one bin. All clocks
use the SAME retained native history. The full clock-tagged original alphabet,
actual conditional rows, conditional Shannon term and nonzero comparison
baseline are retained. Independent purity variance and bin-gap estimates
must supply the per-input tails; this file does not assume a small CD.
-/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.CriticalMagnitude

attribute [local instance] Classical.propDecidable
open SixBirdsBH.Information SixBirdsBH.Evaporation
open FiniteMagnitude PurityProfileBound UniformPurity
open NativeWordSource NativeRows

/-- An auxiliary regularized point law bounds the original entropy. -/
def entropyAllowance (M : ℕ) (η : ℝ) : ℝ :=
  2*η + η*Real.log ((M : ℝ)/η)

theorem matchCost_le_twice (M : ℕ) (hM : 0<M) (η : ℝ)
    (hη : 0<η) (hηhalf : η≤1/2) : matchCost M η ≤ 2*η := by
  let x : ℝ := 1-η+η/M
  have hMR : (0 : ℝ)<M := by exact_mod_cast hM
  have hdiv : 0≤η/M := (div_pos hη hMR).le
  have hxhalf : (1 : ℝ)/2≤x := by dsimp [x]; linarith
  have hx : 0<x := by linarith
  have hgap : 1-x≤η := by dsimp [x]; linarith
  have hprod : η≤2*η*x := by
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hxhalf)]
  calc
    matchCost M η = -Real.log x := rfl
    _ ≤ x⁻¹-1 := by have h := Real.one_sub_inv_le_log_of_pos hx; linarith
    _ = (1-x)/x := by field_simp
    _ ≤ 2*η := (div_le_iff₀ hx).mpr (by linarith)

theorem costGap_le_log (M : ℕ) (hM : 0<M) (η : ℝ)
    (hη : 0<η) (hηhalf : η≤1/2) :
    mismatchCost M η-matchCost M η ≤ Real.log ((M : ℝ)/η) := by
  have hMR : (0 : ℝ)<M := by exact_mod_cast hM
  have hM1 : (1 : ℝ)≤M := by exact_mod_cast hM
  have hη1 : η<1 := by linarith
  have hden : 0<η/M := div_pos hη hMR
  have hx : 0<1-η+η/M := by linarith
  have hx1 : 1-η+η/M≤1 := by
    have h := div_le_self hη.le hM1
    linarith
  rw [regularization_gap M hM η hη hη1]
  calc
    Real.log ((1-η+η/M)/(η/M)) ≤ Real.log (1/(η/M)) :=
      Real.log_le_log (div_pos hx hden)
        (div_le_div_of_nonneg_right hx1 hden.le)
    _ = Real.log ((M : ℝ)/η) := by congr 1; field_simp

theorem cost_le_allowance (M : ℕ) (hM : 0<M) (η e : ℝ)
    (hη : 0<η) (hηhalf : η≤1/2) (he : e≤η) :
    matchCost M η+e*(mismatchCost M η-matchCost M η) ≤ entropyAllowance M η := by
  have hη1 : η<1 := by linarith
  have hg := (regularization_gap_pos M hM η hη hη1).le
  calc
    _ ≤ matchCost M η+η*(mismatchCost M η-matchCost M η) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right he hg)
    _ ≤ entropyAllowance M η :=
      add_le_add (matchCost_le_twice M hM η hη hηhalf)
        (mul_le_mul_of_nonneg_left (costGap_le_log M hM η hη hηhalf) hη.le)

variable {X Y Z S T : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Nonempty Z] [Fintype S] [Fintype T]

theorem intrinsicDeficit_le_allowance (μ : FiniteLaw X) (current : X→Y)
    (next : X→Z) (target : Z) (η : ℝ) (hη : 0<η) (hηhalf : η≤1/2)
    (he : readoutError μ next target≤η) :
    intrinsicDeficit μ current (fun x=>FiniteLaw.point (next x)) ≤
      ENNReal.ofReal (entropyAllowance (Fintype.card Z) η) := by
  have hη1 : η<1 := by linarith
  exact (intrinsicDeficit_le_error_bound μ current next target η η hη hη1 he).trans
    (ENNReal.ofReal_le_ofReal (cost_le_allowance _ Fintype.card_pos η η hη hηhalf le_rfl))

/-- Only positive catalogue inputs need a source tail. Clock-tagged priors
can therefore vary with the observation clock without charging zero mass. -/
theorem mean_error_le_of_supported (μ : FiniteLaw X) (ν : FiniteLaw S)
    (readout : S→X→Z) (target : Z) (e : ℝ)
    (hsource : ∀ x, 0<μ.mass x → eventMass ν (fun s=>readout s x≠target)≤e) :
    (∑ s, ν.mass s*readoutError μ (readout s) target)≤e := by
  rw [mean_readoutError]
  calc
    _ ≤ ∑ x, μ.mass x*e := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : μ.mass x=0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left
          (hsource x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))) (μ.nonneg x)
    _ = e := by rw [← Finset.sum_mul, μ.total, one_mul]

/-- A union over clocks, never over an exponentially large catalogue.
The failure is measured on one actual source law and each CD is the
original conditional law for that same source realization. -/
theorem source_uniform_deficit_tail (μ : T→FiniteLaw X) (ν : FiniteLaw S)
    (current : T→S→X→Y) (next : T→S→X→Z) (target : T→Z) (e : T→ℝ)
    (hsource : ∀ t x, 0<(μ t).mass x →
      eventMass ν (fun s=>next t s x≠target t)≤e t)
    (η : ℝ) (hη : 0<η) (hηhalf : η≤1/2) :
    eventMass ν (fun s=>∃ t,
      ENNReal.ofReal (entropyAllowance (Fintype.card Z) η) <
        intrinsicDeficit (μ t) (current t s) (fun x=>FiniteLaw.point (next t s x))) ≤
      (∑ t, e t)/η := by
  have hm := finite_union_markov ν
    (fun s t=>readoutError (μ t) (next t s) (target t)) e
    (fun s t=>(readoutError_bounds (μ t) (next t s) (target t)).1)
    (fun t=>mean_error_le_of_supported (μ t) ν (next t) (target t) (e t) (hsource t))
    η hη
  apply (finite_event_mass_mono ν _ _ ?_).trans hm
  intro s hs
  rcases hs with ⟨t,ht⟩
  refine ⟨t,?_⟩
  by_contra hn
  have he : readoutError (μ t) (next t s) (target t)≤η := (lt_of_not_ge hn).le
  exact (not_lt_of_ge (intrinsicDeficit_le_allowance (μ t) (current t s)
    (next t s) (target t) η hη hηhalf he)) ht

section OriginalNative

variable {D F B : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype B] [DecidableEq B]
  [Nonempty (ClassicalWires D F B)] {n : ℕ}

/-- Literal original conditioned classical CD at every clock, including the
critical window. The independently earned source input is a bin tail, not
a desired good-history or entropy-loss event. -/
theorem classical_original_magnitude_tail (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F B ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (target : EvaporationClock (n+1)→Fin ((n+1)*j+1)) (e : ℝ)
    (hsource : ∀ c l, eventMass (nativeHistoryLaw order L depth) (fun h=>
      classicalIndex j hj order h (nextClock c) l≠target (nextClock c))≤e)
    (η : ℝ) (hη : 0<η) (hηhalf : η≤1/2) :
    eventMass (nativeHistoryLaw order L depth) (fun h=>∃ c,
      ENNReal.ofReal (entropyAllowance ((n+2)*((n+1)*j+1)) η) <
        classicalCD j hj order h c) ≤ (n+2 : ℝ)*e/η := by
  have hb := source_uniform_deficit_tail
    (fun c=>classicalLaw (D:=D) (F:=F) c) (nativeHistoryLaw order L depth)
    (fun _ h=>classicalLens j hj order h)
    (fun _ h x=>classicalLens j hj order h (scheduleMicroNext x))
    (fun c=>(nextClock c,target (nextClock c))) (fun _=>e) ?_ η hη hηhalf
  · simpa [classicalCD,classicalFuture,Macro,add_assoc] using hb
  · intro c x hx
    rcases x with ⟨t,l⟩
    have ht := (classicalPrior (D:=D) (F:=F)).atClock_support c (t,l) hx
    change t=c at ht
    subst t
    change eventMass (nativeHistoryLaw order L depth) (fun h=>
      (nextClock c,classicalIndex j hj order h (nextClock c) l)≠
        (nextClock c,target (nextClock c)))≤e
    simpa only [ne_eq,Prod.mk.injEq,eq_self_iff_true,true_and] using hsource c l

/-- The quantum catalogue remains formation-conditioned with the original
Ref-bearing entropy semantics and SAME retained history. -/
theorem quantum_original_magnitude_tail (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F B ≃ Fin (n+1)) (L : ℕ) (depth : Fin n→ℕ)
    (target : EvaporationClock (n+1)→Fin ((n+1)*j+1)) (e : ℝ)
    (hsource : ∀ c f, eventMass (nativeHistoryLaw order L depth) (fun h=>
      quantumIndex j hj order h (nextClock c) f≠target (nextClock c))≤e)
    (η : ℝ) (hη : 0<η) (hηhalf : η≤1/2) :
    eventMass (nativeHistoryLaw order L depth) (fun h=>∃ c,
      ENNReal.ofReal (entropyAllowance ((n+2)*((n+1)*j+1)) η) <
        quantumCD j hj order h c) ≤ (n+2 : ℝ)*e/η := by
  have hb := source_uniform_deficit_tail
    (fun c=>quantumLaw (F:=F) c) (nativeHistoryLaw order L depth)
    (fun _ h=>quantumLens j hj order h)
    (fun _ h x=>quantumLens j hj order h (scheduleMicroNext x))
    (fun c=>(nextClock c,target (nextClock c))) (fun _=>e) ?_ η hη hηhalf
  · simpa [quantumCD,quantumFuture,Macro,add_assoc] using hb
  · intro c x hx
    rcases x with ⟨t,f⟩
    have ht := (quantumPrior (F:=F)).atClock_support c (t,f) hx
    change t=c at ht
    subst t
    change eventMass (nativeHistoryLaw order L depth) (fun h=>
      (nextClock c,quantumIndex j hj order h (nextClock c) f)≠
        (nextClock c,target (nextClock c)))≤e
    simpa only [ne_eq,Prod.mk.injEq,eq_self_iff_true,true_and] using hsource c f

end OriginalNative

#print axioms matchCost_le_twice
#print axioms costGap_le_log
#print axioms cost_le_allowance
#print axioms intrinsicDeficit_le_allowance
#print axioms mean_error_le_of_supported
#print axioms source_uniform_deficit_tail
#print axioms classical_original_magnitude_tail
#print axioms quantum_original_magnitude_tail

end SixBirdsBH.Limits.Hiddenness.CriticalMagnitude
