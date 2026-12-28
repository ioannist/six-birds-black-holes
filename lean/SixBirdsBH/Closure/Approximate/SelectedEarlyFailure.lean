import SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
import Mathlib.Data.Fintype.Powerset

/-! Programme-specific application of the one-group Meckes–Meckes
concentration inequality to the actual Haar-to-word selection. -/
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator ENNReal

namespace SixBirdsBH.Closure.Approximate.SelectedEarlyFailure
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Limits.NativePurityLower
open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.NativeMomentPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.RecoveryFailure SixBirdsBH.Limits.UniformPurity
open SixBirdsBH.Limits.NativeEscapeBudget (zeroFlags)
open NativeLaw SelectedNativeHistory SelectedReferencePurity SelectedReferenceDefect SelectedEarlyEstimate
open MeasureTheory

variable {Z R H : Type} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
  [Fintype H] [DecidableEq H]

local instance : Nonempty (Physical Z) := ⟨.inl 0⟩
local instance : MeasurableSpace (CMatrix (Basis (Physical Z)) (Basis (Physical Z))) := borel _
local instance : BorelSpace (CMatrix (Basis (Physical Z)) (Basis (Physical Z))) := ⟨rfl⟩
local instance : CompactSpace (SourceUnitary Z) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I:=Basis (Physical Z))) := isProbabilityMeasure_frameHaar

/-- Meckes–Meckes, arXiv:1210.2681v3, Corollary 17 with one unitary group
and Lipschitz bound two. The normalization is the unnormalized Euclidean
norm on complex matrix entries and probability Haar measure. -/
def HaarConcentration (Z : Type) [Fintype Z] [DecidableEq Z] : Prop :=
  let μ := frameHaar (I:=Basis (Physical Z))
  ∀ (F : SourceUnitary Z → ℝ), Continuous F →
    (∀ U V, |F V-F U| ≤ 2*hsNorm (V.val-U.val)) →
    ∀ x : ℝ, 0 < x →
      (μ {U | (∫ V, F V ∂μ) + x ≤ F U}).toReal ≤
        Real.exp (-(Fintype.card (Basis (Physical Z)) : ℝ) * x^2/48)

private theorem access_purity_mean (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) :
    (∫ U, purity (rawAccess cut f U) ∂(frameHaar (I:=Basis (Physical Z)))) =
      invariantPurity (Fintype.card (Basis H)) (Fintype.card (Basis R)) 2 := by
  let ρ := quantumScheduleInitial (D:=Fin 1) (Z:=Z) f
  have hρ : purity ρ.marginalRight = 1/(2:ℝ) := by
    simpa [ρ,Basis,Qubit] using quantum_original_physical_purity (D:=Fin 1) (Z:=Z) f
  have he (U : SourceUnitary Z) : purity (rawAccess cut f U) =
      encodedCutPurity (cut.trans (Equiv.sumComm R H)) ρ.marginalRight U :=
    reference_cut_purity cut ρ (quantumScheduleInitial_pure f) U
  simp_rw [he]
  exact haar_cut_rankr_purity_mean _ _ 2 (by norm_num) hρ

private theorem access_purity_integrable (cut : Physical Z ≃ R ⊕ H) (f : QCatalog) :
    Integrable (fun U => purity (rawAccess cut f U)) (frameHaar (I:=Basis (Physical Z))) := by
  let ρ := quantumScheduleInitial (D:=Fin 1) (Z:=Z) f
  let e := referenceCut (E:=Basis (Fin 1)) cut
  let A (U : SourceUnitary Z) := U.val ⊗ₖ (1 : CMatrix (Basis (Fin 1)) (Basis (Fin 1)))
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_subtype_val.matrix_elem i.1 j.1).mul continuous_const
  have hU : Continuous (fun U => (rawAccess cut f U).matrix) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun U => ∑ z : Basis H,
      (A U*ρ.matrix*(A U)ᴴ) (e.symm (i,z)) (e.symm (j,z)))
    exact continuous_finset_sum _ (fun z _ =>
      ((hA.mul continuous_const).mul hA.matrix_conjTranspose).matrix_elem _ _)
  let trace := (Matrix.traceLinearMap (Basis (Fin 1) × Basis R) ℝ ℂ).toContinuousLinearMap
  have hc : Continuous (fun U => purity (rawAccess cut f U)) :=
    Complex.continuous_re.comp (trace.continuous.comp (hU.mul hU))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem mean_purity_excess (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : 1 < a*b) :
    invariantPurity b a 2 - 1/(2*a) ≤ 1/b := by
  have hd : 0 < a^2*b^2-1 := by nlinarith [sq_nonneg (a*b-1)]
  have he : invariantPurity b a 2 - 1/(2*a) =
      (a^2-1)*(b-1/(2*a))/(a^2*b^2-1) := by
    unfold invariantPurity
    rw [mul_comm (b^2) (a^2)]
    apply (eq_div_iff hd.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hd.ne']
    field_simp [show a ≠ 0 by linarith]
    ring
  rw [he]
  calc
    _ ≤ (a^2-1)*b/(a^2*b^2-1) := by
      apply div_le_div_of_nonneg_right _ hd.le
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by nlinarith)
    _ ≤ _ := by
      rw [div_le_div_iff₀ hd (by linarith : 0 < b)]
      nlinarith [sq_nonneg (b-1)]

/-- The measured Haar mean of the exact access statistic is at most 1/32
whenever the physical cut satisfies the original dimension-ratio test. -/
theorem haar_access_mean (cut : Physical Z ≃ R ⊕ H) (f : QCatalog)
    (hsmall : 2*(Fintype.card (Basis R) : ℝ)/(Fintype.card (Basis H) : ℝ) ≤ (1/32)^2) :
    (∫ U, accessDefect cut f U ∂(frameHaar (I:=Basis (Physical Z)))) ≤ 1/32 := by
  let μ := frameHaar (I:=Basis (Physical Z))
  let a : ℝ := Fintype.card (Basis R)
  let b : ℝ := Fintype.card (Basis H)
  have hc : (Fintype.card (Basis (Fin 1) × Basis R) : ℝ) = 2*a := by
    simp [a,Fintype.card_prod,Basis,Qubit]
  have ha : 1 ≤ a := by
    have hn : 1 ≤ Fintype.card (Basis R) := Fintype.card_pos
    change (1:ℝ) ≤ (Fintype.card (Basis R) : ℝ)
    exact_mod_cast hn
  have hb : 1 ≤ b := by
    have hn : 1 ≤ Fintype.card (Basis H) := Fintype.card_pos
    change (1:ℝ) ≤ (Fintype.card (Basis H) : ℝ)
    exact_mod_cast hn
  have hN : 1 < a*b := by
    change 1 < (Fintype.card (Basis R) : ℝ)*(Fintype.card (Basis H) : ℝ)
    rw [← cut_dimension_mul cut]
    exact_mod_cast Fintype.one_lt_card (α:=Basis (Physical Z))
  have hp : Integrable (fun U => purity (rawAccess cut f U)) μ :=
    access_purity_integrable cut f
  have hD : Integrable (accessDefect cut f) μ :=
    (access_defect_continuous cut f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let m := 1/(2*a)
  let B (U : SourceUnitary Z) := (1/64 : ℝ) + (16*(2*a))*(purity (rawAccess cut f U)-m)
  have hB : Integrable B μ :=
    (integrable_const _).add ((hp.sub (integrable_const m)).const_mul _)
  have hpoint (U : SourceUnitary Z) : accessDefect cut f U ≤ B U := by
    have hh := mixed_defect_traceNorm_sq_le (rawAccess cut f U)
    rw [hc] at hh
    change accessDefect cut f U ^ 2 ≤ 2*a*(purity (rawAccess cut f U)-m) at hh
    dsimp only [B]
    nlinarith [sq_nonneg (accessDefect cut f U-1/32)]
  calc
    _ ≤ ∫ U, B U ∂μ := integral_mono hD hB hpoint
    _ = 1/64+(16*(2*a))*(invariantPurity b a 2-m) := by
      have hG : Integrable (fun U => purity (rawAccess cut f U)-m) μ :=
        hp.sub (integrable_const m)
      have hCG : Integrable (fun U => (16*(2*a))*(purity (rawAccess cut f U)-m)) μ :=
        hG.const_mul _
      have hC : Integrable (fun _ : SourceUnitary Z => (1/64:ℝ)) μ := integrable_const _
      have hGI : (∫ U, purity (rawAccess cut f U)-m ∂μ) = invariantPurity b a 2-m := by
        rw [integral_sub hp (integrable_const m),integral_const,probReal_univ,one_smul,
          access_purity_mean]
      dsimp only [B]
      rw [integral_add hC hCG,integral_const_mul,integral_const,probReal_univ,one_smul,hGI]
    _ ≤ 1/64+(16*(2*a))*(1/b) := by
      have hfactor : 0 ≤ (16*(2*a) : ℝ) := by linarith
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (mean_purity_excess a b ha hb hN) hfactor)
    _ ≤ _ := by
      change 2*a/b ≤ _ at hsmall
      rw [show (16*(2*a))*(1/b) = 16*(2*a/b) by ring]
      linarith

variable {n : ℕ}

private theorem selected_one_early_tail (order : Physical Z ≃ Fin (n+1)) (q : Physical Z)
    {η : ℝ} (net : SelectedNet (Physical Z) η) (hη : η ≤ 1/64)
    (concentration : HaarConcentration Z) (cut : Physical Z ≃ R ⊕ H) (f : QCatalog)
    (hsmall : 2*(Fintype.card (Basis R) : ℝ)/(Fintype.card (Basis H) : ℝ) ≤ (1/32)^2) :
    eventMass (selectedLaw order q net) (fun x => (1/8:ℝ) < referenceTraceDefect order x 1 cut f) ≤
      Real.exp (-(Fintype.card (Basis (Physical Z)) : ℝ)/12288) := by
  classical
  let F := accessDefect cut f
  let μ := frameHaar (I:=Basis (Physical Z))
  let P (x : History order (commonLength net.length (n+1))) :=
    (1/8:ℝ) < referenceTraceDefect order x 1 cut f
  let T : Set (SourceUnitary Z) := {U | (∫ V, F V ∂μ) + 1/16 ≤ F U}
  have hT : MeasurableSet T :=
    measurableSet_le measurable_const (access_defect_continuous cut f).measurable
  have ht := concentration F (access_defect_continuous cut f) (access_defect_hs_lipschitz cut f) (1/16) (by norm_num)
  have hm := haar_access_mean cut f hsmall
  have hpush : eventMass (selectedLaw order q net) P =
      ∫ U, (if P (selectedHistory order q net U) then (1:ℝ) else 0) ∂μ := by
    rw [← selected_law_average order q net (fun x => if P x then (1:ℝ) else 0)]
    unfold eventMass
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]
  have hevent : MeasurableSet {U | P (selectedHistory order q net U)} :=
    net.measurable_select
      (Set.to_countable {i | P (paddedHistory order q net.length net.word i)}).measurableSet
  have hP (U : SourceUnitary Z) (hp : P (selectedHistory order q net U)) : U ∈ T := by
    have hl := selected_access_defect order q net U cut f 1 (by decide)
    change (1/8:ℝ) < _ at hp
    change (∫ V, F V ∂μ) + 1/16 ≤ F U
    dsimp only [F,μ] at *
    linarith
  have hbound : (∫ U, (if P (selectedHistory order q net U) then (1:ℝ) else 0) ∂μ) ≤
      (μ T).toReal := by
    have h1 : (∫ U, T.indicator (fun _ => (1:ℝ)) U ∂μ) = (μ T).toReal := by
      rw [integral_indicator hT,integral_const,Measure.real_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    rw [← h1]
    have hInt : Integrable (fun U => if P (selectedHistory order q net U) then (1:ℝ) else 0) μ := by
      change Integrable (({U | P (selectedHistory order q net U)} : Set (SourceUnitary Z)).indicator
        (fun _ => (1:ℝ))) μ
      exact (integrable_const _).indicator hevent
    apply integral_mono hInt ((integrable_const _).indicator hT)
    intro U
    by_cases h : P (selectedHistory order q net U)
    · simp [Set.indicator_of_mem (hP U h),h]
    · simp only [if_neg h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [hpush]
  refine hbound.trans (ht.trans_eq ?_)
  congr 1
  ring

variable {h : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))

/-- The chart for an arbitrary set of physical wires, with the original
physical names retained on each side. -/
def subsetCut (A : Finset (Physical (Fin (2*h)))) :
    Physical (Fin (2*h)) ≃ Selected A ⊕ Unselected A :=
  (Equiv.sumCompl (fun p => p ∈ A)).symm

/-- Every admissible early access on the same word is tested. Using
`A.card + w ≤ h` leaves the range empty if the requested margin exceeds h. -/
def earlyDefectFailure {L : ℕ} (w : ℕ) (x : History order L) : Prop :=
  ∃ A : Finset (Physical (Fin (2*h))), A.card+w ≤ h ∧
    (1/8:ℝ) < referenceTraceDefect order x 1 (subsetCut A) (zeroFlags _)

/-- On the good early event the entire simultaneous trace bound holds at
every positive clock, on the one retained word. -/
theorem selected_early_good_all_clocks {L : ℕ} (x : History order L) (w : ℕ)
    (hg : ¬earlyDefectFailure order w x) (A : Finset (Physical (Fin (2*h))))
    (hA : A.card+w ≤ h) (t : ℕ) (ht : 0 < t) :
    referenceTraceDefect order x t (subsetCut A) (zeroFlags _) ≤ 1/8 := by
  have hp (u : ℕ) (hu : 0 < u) : (nativeSampledSchedule order x).prefixMatrix u = nativeWordMatrix x.1 := by
    rw [native_sampled_positive_prefix order x u hu]
    have hn : nativeTailPrefix order x.2 u = [] := by
      unfold nativeTailPrefix
      exact List.flatMap_eq_nil_iff.mpr (fun c _ => by simp)
    rw [hn]
    exact Matrix.one_mul _
  have he : referenceMarginal order x t (subsetCut A) (zeroFlags _) =
      referenceMarginal order x 1 (subsetCut A) (zeroFlags _) := by
    unfold referenceMarginal
    congr 2
    apply SixBirdsBH.Evaporation.density_ext
    simp only [physicalEvolution,Density.encode,hp t ht,hp 1 (by decide)]
  rw [referenceTraceDefect,he]
  exact le_of_not_gt (fun hn => hg ⟨A,hA,hn⟩)

private theorem width_card : Fintype.card (Physical (Fin (2*h))) = 2*h+1 := by
  simp [Physical,ClassicalWires,Nat.add_comm]

private theorem small_cut_ratio (A : Finset (Physical (Fin (2*h)))) (w : ℕ)
    (hw : 5 ≤ w) (hA : A.card+w ≤ h) :
    2*(Fintype.card (Basis (Selected A)) : ℝ)/(Fintype.card (Basis (Unselected A)) : ℝ) ≤
      (1/32)^2 := by
  have ha : Fintype.card (Basis (Selected A)) = 2^A.card := by
    simp [Basis,Qubit]
  have hb : Fintype.card (Basis (Unselected A)) = 2^(2*h+1-A.card) := by
    simp only [Basis,Qubit,Fintype.card_fun,Fintype.card_fin,Unselected,
      Fintype.card_subtype_compl,Fintype.card_coe,width_card]
  simp only [ha,hb,Nat.cast_pow,Nat.cast_ofNat]
  have he : 2*h+1-A.card = (1+A.card)+(2*(h-A.card)) := by omega
  rw [he,pow_add (2:ℝ) (1+A.card),pow_add (2:ℝ) 1 A.card,pow_one]
  have hc : (2:ℝ)^10 ≤ 2^(2*(h-A.card)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hr : (2*(2:ℝ)^A.card)/((2*2^A.card)*2^(2*(h-A.card))) =
      1/2^(2*(h-A.card)) := by field_simp
  rw [hr]
  calc
    _ ≤ 1/(2:ℝ)^10 := one_div_le_one_div_of_le (by positivity) hc
    _ = _ := by norm_num

/-- The written concentration input is applied to the original Bell/access
statistic and the exact native-law pushforward. The finite union covers all
physical subsets of the declared size on one sampled word. -/
theorem selected_early_defect_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) (hw : 5 ≤ w)
    (concentration : HaarConcentration (Fin (2*h))) :
    eventMass (selectedLaw order q net) (earlyDefectFailure order w) ≤
      min 1 ((2:ℝ)^(2*h+1) * Real.exp (-(2:ℝ)^(2*h+1)/12288)) := by
  let ν := selectedLaw order q net
  let B := Real.exp (-(2:ℝ)^(2*h+1)/12288)
  let E (x : History order (commonLength net.length (2*h+1))) (A : Finset (Physical (Fin (2*h)))) :=
    A.card+w ≤ h ∧ (1/8:ℝ) < referenceTraceDefect order x 1 (subsetCut A) (zeroFlags _)
  have hN : Fintype.card (Basis (Physical (Fin (2*h)))) = 2^(2*h+1) := by
    simp [Basis,Qubit,Nat.add_comm]
  have he (A : Finset (Physical (Fin (2*h)))) : eventMass ν (fun x => E x A) ≤ B := by
    by_cases hA : A.card+w ≤ h
    · have hη : SelectedExactRecovery.eta (2*h) ≤ 1/64 := by
        unfold SelectedExactRecovery.eta
        apply one_div_le_one_div_of_le (by norm_num)
        have hp : (2:ℝ)^2 ≤ 2^(2*h+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at hp
        linarith
      have ht := selected_one_early_tail order q net hη concentration (subsetCut A) (zeroFlags _)
        (small_cut_ratio A w hw hA)
      simpa [ν,E,B,hA,hN] using ht
    · simp [eventMass,E,hA,B,(Real.exp_pos _).le]
  apply le_min (eventMass_le_one _ _)
  calc
    _ ≤ ∑ A : Finset (Physical (Fin (2*h))), eventMass ν (fun x => E x A) := finite_union_bound ν E
    _ ≤ ∑ _A : Finset (Physical (Fin (2*h))), B := Finset.sum_le_sum (fun A _ => he A)
    _ = _ := by
      simp [B,Fintype.card_finset,Nat.add_comm]

/-- A rational upper bound sufficient for the six-check 127-wire budget. -/
theorem selected_early_failure_127 (net : SelectedEntropy127.Source)
    (concentration : HaarConcentration (Fin 126)) :
    eventMass (selectedLaw SelectedEntropy127.emissionOrder SelectedEntropy127.paddingWire net)
      (earlyDefectFailure (h:=63) SelectedEntropy127.emissionOrder 11) ≤ 1/4096 := by
  let N := (2:ℝ)^127
  let x := N/12288
  have hx : 0 < x := by dsimp [x,N]; positivity
  have he : x^2/2 ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx.le]
  have hInv : (Real.exp x)⁻¹ ≤ (x^2/2)⁻¹ := inv_anti₀ (by positivity) he
  have hb : N * Real.exp (-N/12288) ≤ 1/4096 := by
    change N * Real.exp (-N/12288) ≤ _
    rw [show -N/12288 = -x by simp [x,neg_div],Real.exp_neg]
    exact (mul_le_mul_of_nonneg_left hInv (by dsimp [N]; positivity)).trans (by norm_num [x,N])
  exact (selected_early_defect_failure (h:=63) SelectedEntropy127.emissionOrder
    SelectedEntropy127.paddingWire net 11 (by decide) concentration).trans ((min_le_right _ _).trans hb)

#print axioms haar_access_mean
#print axioms selected_early_good_all_clocks
#print axioms selected_early_defect_failure
#print axioms selected_early_failure_127

end SixBirdsBH.Closure.Approximate.SelectedEarlyFailure
