import SixBirdsBH.Closure.Approximate.SelectedEarlyFailure
import SixBirdsBH.Closure.Approximate.SelectedLateClassical
import SixBirdsBH.Decoding.Status.Readout
import SixBirdsBH.Recovery.MeasurePrepare

/-! Operational exclusions on the original early accessible subset.
The bounds are uniform over complete decoder channels and measurements. -/
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.SelectedEarlyOperational
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Decoding.Status.Readout
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.NativeEscapeBudget (zeroFlags)
open NativeLaw SelectedReferencePurity SelectedReferenceDefect SelectedEarlyFailure
open SelectedLateClassical SelectedLateDefect SelectedNativeHistory

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem mixed_scalar [Nonempty I] :
    (maximallyMixed I).matrix = (Fintype.card I : ℂ)⁻¹ • (1 : CMatrix I I) := by
  rw [Matrix.smul_one_eq_diagonal]
  rfl

private theorem effect_gap (E : CMatrix I I) (hE : E.PosSemidef)
    (hEc : (1-E).PosSemidef) (ρ σ : Density I) :
    (Matrix.trace (E*ρ.matrix)).re ≤ (Matrix.trace (E*σ.matrix)).re +
      traceNorm (ρ.matrix-σ.matrix) := by
  letI : CStarAlgebra (CMatrix I I) := {}
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg E hE.nonneg).mpr (sub_nonneg.mp hEc.nonneg)
  have ht := (trace_pair_le_traceNorm E (ρ.matrix-σ.matrix)).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all _) hn)
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at ht
  linarith

private theorem effect_complement {O : Type} [Fintype O] (M : FinitePOVM I O) (o : O) :
    (1-M.effect o).PosSemidef := by
  classical
  have he : (∑ t ∈ Finset.univ.erase o, M.effect t) = 1-M.effect o := by
    exact eq_sub_of_add_eq ((Finset.sum_erase_add _ _ (Finset.mem_univ o)).trans M.complete)
  rw [← he]
  exact Matrix.posSemidef_sum _ (fun t _ => M.positive t)

private def bellTest : FinitePOVM (BitBasis × BitBasis) Bool where
  effect b := if b then (bellDensity BitBasis).matrix else 1-(bellDensity BitBasis).matrix
  positive b := by
    cases b
    · let P := (bellDensity BitBasis).matrix
      have hh := (bellDensity BitBasis).positive.isHermitian.eq
      have hp := (show HasPureKet (bellDensity BitBasis) from ⟨_,rfl⟩).idempotent
      have he : (1-P)ᴴ*(1-P) = 1-P := by
        change (1-P)ᴴ*(1-P) = _
        rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,show Pᴴ=P from hh]
        calc
          _ = 1-P-P+P*P := by noncomm_ring
          _ = _ := by rw [show P*P=P from hp]; noncomm_ring
      change (1-P).PosSemidef
      rw [← he]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact (bellDensity BitBasis).positive
  complete := by simp

private theorem card_bit : Fintype.card BitBasis = 2 := by simp [BitBasis,Basis,Qubit]

private theorem mixed_reference_tensor :
    maximallyMixed (BitBasis × A) = (maximallyMixed BitBasis).tensor (maximallyMixed A) := by
  apply SixBirdsBH.Evaporation.density_ext
  change _ = (maximallyMixed BitBasis).matrix ⊗ₖ (maximallyMixed A).matrix
  rw [mixed_scalar,mixed_scalar,mixed_scalar,Matrix.smul_kronecker,Matrix.kronecker_smul,
    smul_smul,Matrix.one_kronecker_one,Fintype.card_prod,Nat.cast_mul,mul_inv]

private theorem channel_mixed_reference {K : Type} [Fintype K]
    (M : KrausFamily A BitBasis K) :
    (M.withReference BitBasis).apply (maximallyMixed (BitBasis × A)) =
      (maximallyMixed BitBasis).tensor (M.apply (maximallyMixed A)) := by
  rw [mixed_reference_tensor]
  apply SixBirdsBH.Evaporation.density_ext
  change (∑ k, (((1 : CMatrix BitBasis BitBasis) ⊗ₖ M.op k) *
    ((maximallyMixed BitBasis).matrix ⊗ₖ (maximallyMixed A).matrix) *
    ((1 : CMatrix BitBasis BitBasis) ⊗ₖ M.op k)ᴴ)) = _
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]
  ext ⟨r,a⟩ ⟨s,b⟩
  simp [Density.tensor,KrausFamily.apply,krausMap,
    Matrix.sum_apply,Finset.mul_sum]

private theorem bell_mixed_reference (σ : Density BitBasis) :
    quantumBellFidelity ((maximallyMixed BitBasis).tensor σ) = 1/4 := by
  have ht : Matrix.trace ((bellDensity BitBasis).matrix *
      ((maximallyMixed BitBasis).matrix ⊗ₖ σ.matrix)) =
      ((Fintype.card BitBasis : ℂ)⁻¹)^2 * σ.matrix.trace := by
    simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,bell_density_entry,
      mixed_scalar,Matrix.one_apply,mul_ite,ite_mul,ite_and,eq_comm,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,pow_two,mul_assoc]
  unfold quantumBellFidelity
  change (Matrix.trace ((bellDensity BitBasis).matrix *
      ((maximallyMixed BitBasis).matrix ⊗ₖ σ.matrix))).re = _
  rw [ht,σ.trace_one,card_bit]
  norm_num [Complex.div_re,Complex.div_im]

/-- Every coherent decoder on an early access with trace defect at most
one eighth has Bell fidelity at most three eighths. -/
theorem early_coherent_score {K : Type} [Fintype K]
    (ρ : Density (BitBasis × A)) (M : KrausFamily A BitBasis K)
    (hρ : traceNorm (ρ.matrix-(maximallyMixed (BitBasis × A)).matrix) ≤ 1/8) :
    quantumBellFidelity ((M.withReference BitBasis).apply ρ) ≤ 3/8 := by
  let test := pullbackPOVM (M.withReference BitBasis) bellTest
  have h := (effect_gap (test.effect true) (test.positive true) (effect_complement test true)
    ρ (maximallyMixed (BitBasis × A))).trans (add_le_add (le_refl _) hρ)
  change outcomeProbability test true ρ ≤ outcomeProbability test true (maximallyMixed (BitBasis × A)) + 1/8 at h
  simp only [test,pullback_probability] at h
  change quantumBellFidelity ((M.withReference BitBasis).apply ρ) ≤
    quantumBellFidelity ((M.withReference BitBasis).apply (maximallyMixed (BitBasis × A))) + 1/8 at h
  rw [channel_mixed_reference,bell_mixed_reference] at h
  linarith

omit [DecidableEq A] [Nonempty A] in
private theorem basis_tensor_pair (r : BitBasis) (E : CMatrix A A) (ρ : Density (BitBasis × A)) :
    Matrix.trace (((basisState r).matrix ⊗ₖ E)*ρ.matrix) =
      Matrix.trace (E*referenceBlock ρ r r) := by
  simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
    basisState,Density.pure,Matrix.vecMulVec,ite_mul,mul_ite,referenceBlock,eq_comm]

private theorem average_classical_bound (ρ : Density (BitBasis × A)) (σ : BitBasis → Density A)
    (hdiag : ∀ r, referenceBlock ρ r r = (1/2 : ℂ) • (σ r).matrix)
    (M : FinitePOVM A (Option BitBasis))
    (hρ : traceNorm (ρ.matrix-(maximallyMixed (BitBasis × A)).matrix) ≤ 1/8) :
    (1/2:ℝ)*(∑ r, outcomeProbability M (some r) (σ r)) ≤ 5/8 := by
  let P (r : BitBasis) := (basisState r).matrix
  let E := ∑ r, P r ⊗ₖ M.effect (some r)
  have hE : E.PosSemidef := Matrix.posSemidef_sum _ (fun r _ => (basisState r).positive.kronecker (M.positive _))
  have hI : (∑ r, P r ⊗ₖ (1 : CMatrix A A)) = 1 := by
    have hP : (∑ r, P r) = 1 := (SixBirdsBH.Access.basisPOVM BitBasis).complete
    calc
      _ = (∑ r, P r) ⊗ₖ (1 : CMatrix A A) := by
        ext ⟨r,a⟩ ⟨s,b⟩
        simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
      _ = _ := by rw [hP,Matrix.one_kronecker_one]
  have hEc : (1-E).PosSemidef := by
    have hc : (∑ r, P r ⊗ₖ (1-M.effect (some r))).PosSemidef :=
      Matrix.posSemidef_sum _ (fun r _ => (basisState r).positive.kronecker (effect_complement M _))
    have hsub (r : BitBasis) : P r ⊗ₖ (1-M.effect (some r)) =
        P r ⊗ₖ (1 : CMatrix A A) - P r ⊗ₖ M.effect (some r) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [Matrix.sub_apply,Matrix.kronecker_apply,mul_sub]
    simp_rw [hsub] at hc
    rw [Finset.sum_sub_distrib,hI] at hc
    exact hc
  have hstat (γ : Density (BitBasis × A)) (τ : BitBasis → Density A)
      (hg : ∀ r, referenceBlock γ r r = (1/2 : ℂ) • (τ r).matrix) :
      (Matrix.trace (E*γ.matrix)).re = (1/2:ℝ) * ∑ r, outcomeProbability M (some r) (τ r) := by
    unfold E
    rw [Matrix.sum_mul,Matrix.trace_sum]
    simp_rw [P,basis_tensor_pair,hg,Matrix.mul_smul,Matrix.trace_smul,Complex.re_sum,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    norm_num [outcomeProbability,Complex.mul_re,Complex.div_re,Complex.div_im]
  have hmix (r : BitBasis) : referenceBlock (maximallyMixed (BitBasis × A)) r r =
      (1/2 : ℂ) • (maximallyMixed A).matrix := by
    rw [mixed_reference_tensor]
    ext a b
    change (maximallyMixed BitBasis).matrix r r * (maximallyMixed A).matrix a b = _
    simp [maximallyMixed]
  have hnone : 0 ≤ outcomeProbability M none (maximallyMixed A) := by
    unfold outcomeProbability
    rw [mixed_scalar,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul]
    have hn := (Complex.le_def.mp (M.positive none).trace_nonneg).1
    simp only [smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (by positivity) hn
  have hsum := outcomeProbability_sum M (maximallyMixed A)
  rw [Fintype.sum_option] at hsum
  have ht := effect_gap E hE hEc ρ (maximallyMixed (BitBasis × A))
  rw [hstat ρ σ hdiag,hstat _ _ hmix] at ht
  linarith

variable {h : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))

/-- The actual classical preparation and physical marginal under the
original retained circuit, with any computational diary input. -/
def classicalSubset {L : ℕ} (x : History order L) (t : ℕ)
    (S : Finset (Physical (Fin (2*h)))) (d : Fin 1 → Bool) : Density (Basis (Selected S)) :=
  SixBirdsBH.Limits.NativeCoherentClassical.classicalCut ((nativeSampledSchedule order x).prefixMatrix t)
    ((nativeSampledSchedule order x).prefix_isometry t) S d (zeroFlags (Fin 0))

private theorem original_subset_diagonal {L : ℕ} (x : History order L) (t : ℕ)
    (S : Finset (Physical (Fin (2*h)))) (r : BitBasis) :
    referenceBlock (referenceMarginal order x t (subsetCut S) (zeroFlags _)) r r =
      (1/2 : ℂ) • (classicalSubset order x t S ((flagWordEquiv (Fin 1)).symm r)).matrix := by
  let d := (flagWordEquiv (Fin 1)).symm r
  have hr : flagWord d = r := by
    simpa only [flagWordEquiv_apply] using (flagWordEquiv (Fin 1)).apply_symm_apply r
  have he : referenceCut (E:=BitBasis) (subsetCut S) = referenceAccessChart S := by
    apply Equiv.ext
    intro p
    rfl
  rw [referenceMarginal,he]
  let σ := SixBirdsBH.Limits.NativeCoherentClassical.conditionedBellAccess
    ((nativeSampledSchedule order x).prefixMatrix t) ((nativeSampledSchedule order x).prefix_isometry t)
      S (zeroFlags (Fin 0))
  change referenceBlock σ r r = (1/2 : ℂ) • (classicalSubset order x t S d).matrix
  calc
    _ = referenceBlock σ (flagWord d) (flagWord d) := by rw [hr]
    _ = _ := by
      dsimp only [σ]
      rw [SixBirdsBH.Limits.NativeCoherentClassical.conditioned_reference_diagonal,card_bit]
      norm_num [classicalSubset]

/-- No measurement on a small accessible subset recovers both original
diary inputs at tolerance π/10. The argument allows a failure outcome. -/
theorem selected_early_classical_excluded {L : ℕ} (x : History order L) (w t : ℕ)
    (hg : ¬earlyDefectFailure order w x) (ht : 0 < t)
    (S : Finset (Physical (Fin (2*h)))) (hs : S.card+w ≤ h)
    (M : FinitePOVM (Basis (Selected S)) (Option BitBasis)) :
    ¬∀ d, 1-Real.pi/10 ≤ outcomeProbability M (some (flagWord d)) (classicalSubset order x t S d) := by
  intro hall
  let σ r := classicalSubset order x t S ((flagWordEquiv (Fin 1)).symm r)
  have hb := average_classical_bound _ σ (original_subset_diagonal order x t S) M
    (selected_early_good_all_clocks order x w hg S hs t ht)
  have hpoint (r : BitBasis) : 1-Real.pi/10 ≤ outcomeProbability M (some r) (σ r) := by
    simpa only [σ,← flagWordEquiv_apply,Equiv.apply_symm_apply] using
      hall ((flagWordEquiv (Fin 1)).symm r)
  have hsum : (∑ _r : BitBasis, (1-Real.pi/10)) ≤ ∑ r, outcomeProbability M (some r) (σ r) :=
    Finset.sum_le_sum (fun r _ => hpoint r)
  rw [Finset.sum_const,Finset.card_univ,card_bit,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  linarith [Real.pi_lt_d2]

private theorem quantum_runner_score {W : Type} [Fintype W] [DecidableEq W] {a depth : ℕ}
    (c : QuantumCode W (Fin 1) a depth) (ρ : Density (BitBasis × Basis W))
    (hρ : traceNorm (ρ.matrix-(maximallyMixed (BitBasis × Basis W)).matrix) ≤ 1/8) :
    quantumBellFidelity (quantumCodeRun c ρ) ≤ 3/8 := by
  rw [← quantumCodeFamily_run c ρ]
  exact early_coherent_score ρ (quantumCodeFamily c) hρ

/-- Every allowed native quantum code inherits the all-channel early bound. -/
theorem selected_early_coherent_excluded {L : ℕ} (x : History order L) (w t : ℕ)
    (hg : ¬earlyDefectFailure order w x) (ht : 0 < t)
    (S : Finset (Physical (Fin (2*h)))) (hs : S.card+w ≤ h) (a depth : ℕ) :
    ¬QuantumApproxAt (referenceMarginal order x t (subsetCut S) (zeroFlags _)) a depth (Real.pi/10) := by
  rintro ⟨c,_,_,hc⟩
  let ρ := referenceMarginal order x t (subsetCut S) (zeroFlags _)
  have h := quantum_runner_score c ρ (selected_early_good_all_clocks order x w hg S hs t ht)
  linarith [Real.pi_lt_d2]

private theorem code_measurement {W : Type} [Fintype W] [DecidableEq W] {cap depth : ℕ}
    (k : MultiCode W (Option BitBasis) cap depth) :
    ∃ M : FinitePOVM (Basis W) (Option BitBasis),
      ∀ σ r, outcomeProbability M r σ = (codeReadout k σ).mass r := by
  refine ⟨pullbackPOVM (nativeReadoutFamily k) (SixBirdsBH.Access.basisPOVM (Option BitBasis)),?_⟩
  intro σ r
  rw [pullback_probability,native_readout_probability]

/-- The native classical syntax returns exactly the probabilities of a
complete physical measurement, so the early bound covers every finite bill. -/
theorem selected_early_classical_code_excluded {L : ℕ} (x : History order L) (w t : ℕ)
    (hg : ¬earlyDefectFailure order w x) (ht : 0 < t)
    (S : Finset (Physical (Fin (2*h)))) (hs : S.card+w ≤ h) {cap depth : ℕ}
    (k : MultiCode (Selected S) (Option BitBasis) cap depth) :
    ¬∀ d, 1-Real.pi/10 ≤ (codeReadout k (classicalSubset order x t S d)).mass (some (flagWord d)) := by
  intro hk
  obtain ⟨M,hM⟩ := code_measurement k
  apply selected_early_classical_excluded order x w t hg ht S hs M
  intro d
  rw [hM]
  exact hk d

/-- Success by either operational criterion at the stated tolerance on a
particular original set of accessible wires. Every finite cap is allowed. -/
def eitherRecovery {L : ℕ} (x : History order L) (t : ℕ)
    (S : Finset (Physical (Fin (2*h)))) : Prop :=
  (∃ (a depth : ℕ) (k : MultiCode (Selected S) (Option BitBasis) a depth),
    ∀ d, 1-Real.pi/10 ≤ (codeReadout k (classicalSubset order x t S d)).mass (some (flagWord d))) ∨
  (∃ a depth : ℕ, QuantumApproxAt
    (referenceMarginal order x t (subsetCut S) (zeroFlags _)) a depth (Real.pi/10))

/-- The emitted wires carry no interior charge. Every successful legal
access pays the lower budget, regardless of which extra wires it selects. -/
theorem selected_early_budget_floor {L : ℕ} (x : History order L) (w : ℕ)
    (hg : ¬earlyDefectFailure order w x) (c : EvaporationClock (2*h+1)) (ht : 0 < c.val)
    (J : Finset (Physical (Fin (2*h)))) (hJ : LegalInterior (order:=order) c J)
    (success : eitherRecovery order x c.val (accessSet (order:=order) c J)) :
    h+1-(c.val+w) ≤ J.card := by
  by_contra hb
  let S := accessSet (order:=order) c J
  have hs : S.card+w ≤ h := by
    change (accessSet (order:=order) c J).card+w ≤ h
    rw [access_card (order:=order) c J hJ]
    omega
  rcases success with ⟨_,_,k,hk⟩ | ⟨a,depth,hq⟩
  · exact selected_early_classical_code_excluded order x w c.val hg ht S hs k hk
  · exact selected_early_coherent_excluded order x w c.val hg ht S hs a depth hq

/-- At each positive clock, all successful accesses satisfy the lower
bound, and both charged upper-bound witnesses act on the canonical prefix. -/
def operationalBudgetBracket {L : ℕ} (x : History order L) (w : ℕ) : Prop :=
  ∀ c : EvaporationClock (2*h+1), 0 < c.val →
    (∀ J : Finset (Physical (Fin (2*h))), LegalInterior (order:=order) c J →
      eitherRecovery order x c.val (accessSet (order:=order) c J) →
        h+1-(c.val+w) ≤ J.card) ∧ legalLateTargets order x w c

theorem selected_operational_budget_bracket {L : ℕ} (x : History order L) (w : ℕ)
    (hEarly : ¬earlyDefectFailure order w x) (hLate : ¬lateDefectFailure order w x) :
    operationalBudgetBracket order x w := by
  intro c ht
  exact ⟨fun J hJ hs => selected_early_budget_floor order x w hEarly c ht J hJ hs,
    selected_late_schedule order x w c ht hLate⟩

/-- One probability bound for the complete finite-clock budget bracket on
the original word. The only imported premise is the one-group Haar tail. -/
theorem selected_operational_budget_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) (hw : 5 ≤ w)
    (concentration : HaarConcentration (Fin (2*h))) :
    eventMass (selectedLaw order q net) (fun x => ¬operationalBudgetBracket order x w) ≤
      min 1 ((2:ℝ)^(2*h+1) * Real.exp (-(2:ℝ)^(2*h+1)/12288)) +
      min 1 (256/(4:ℝ)^w + 192/(2:ℝ)^(h+1+w)) := by
  let ν := selectedLaw order q net
  let E (x : History order (commonLength net.length (2*h+1))) (b : Bool) :=
    if b then lateDefectFailure order w x else earlyDefectFailure order w x
  have hE : eventMass ν (fun x => ¬operationalBudgetBracket order x w) ≤
      eventMass ν (fun x => ∃ b, E x b) := by
    apply eventMass_mono
    intro x hbad
    by_contra hn
    apply hbad
    exact selected_operational_budget_bracket order x w
      (fun he => hn ⟨false,he⟩) (fun hl => hn ⟨true,hl⟩)
  refine hE.trans ((finite_union_bound ν E).trans ?_)
  rw [Fintype.sum_bool,add_comm]
  exact add_le_add (selected_early_defect_failure order q net w hw concentration)
    (selected_late_defect_failure order q net w)

#print axioms early_coherent_score
#print axioms selected_early_classical_excluded
#print axioms selected_early_coherent_excluded
#print axioms selected_early_classical_code_excluded
#print axioms selected_early_budget_floor
#print axioms selected_operational_budget_failure

end SixBirdsBH.Closure.Approximate.SelectedEarlyOperational
