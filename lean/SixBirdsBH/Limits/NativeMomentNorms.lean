import SixBirdsBH.Limits.NativeMomentPurity
import SixBirdsBH.Limits.NativeMomentWordReturn

/-! Exact owned Hilbert--Schmidt norm bills and finite native purity errors.
The observable, input tensor-square, scalar readout, source expectation and
projected mean are actual constructions. Every positive prefix uses the same
retained native-history sample. -/
noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace ComplexOrder
namespace SixBirdsBH.Limits.NativeMomentNorms
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Prediction
open NativeWordSource NativeMomentRepresentation NativeMomentWordReturn NativeMomentPurity
open UniformPurity

section HSNorms
variable {W R H : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

private theorem local_pauli_trace (a b : Fin 4) :
    Matrix.trace (localPauli a*localPauli b)=if a=b then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [localPauli,yMatrix,xMatrix,zMatrix,Matrix.trace,Matrix.mul_apply,
      Matrix.one_apply,Fin.sum_univ_succ]

private theorem tensor_pauli_trace (s t : R→Fin 4) :
    Matrix.trace (pauliTensor s*pauliTensor t)=
      if s=t then (Fintype.card (Basis R) : ℂ) else 0 := by
  rw [pauliTensor,pauliTensor,←FiniteTensor.matrix_mul,FiniteTensor.trace_matrix]
  simp_rw [local_pauli_trace]
  by_cases h : s=t
  · subst t
    simp [Basis,Qubit]
  · rw [if_neg h]
    obtain ⟨q,hq⟩ : ∃q,s q≠t q := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

private theorem cut_pauli_trace (cut : W ≃ R ⊕ H) (s t : R→Fin 4) :
    Matrix.trace ((cutObservablePauli cut s).matrix*(cutObservablePauli cut t).matrix)=
      if s=t then (Fintype.card (Basis W) : ℂ) else 0 := by
  have hd : (Fintype.card (Basis W) : ℂ)=
      (Fintype.card (Basis R) : ℂ)*(Fintype.card (Basis H) : ℂ) := by
    have hc := Fintype.card_congr (cutBasisEquiv cut)
    simp only [Fintype.card_prod] at hc
    exact_mod_cast hc
  calc
    _ = Matrix.trace (relocate (cutBasisEquiv cut)
        ((cutObservablePauli cut s).matrix*(cutObservablePauli cut t).matrix)) :=
      (relocate_trace _ _).symm
    _ = Matrix.trace ((pauliTensor s ⊗ₖ (1 : CMatrix (Basis H) _))*
        (pauliTensor t ⊗ₖ (1 : CMatrix (Basis H) _))) := by
      rw [relocate_mul,cutObservable_matrix,cutObservable_matrix]
    _ = Matrix.trace (pauliTensor s*pauliTensor t)*(Fintype.card (Basis H) : ℂ) := by
      rw [←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.trace_one]
    _ = _ := by
      rw [tensor_pauli_trace]
      by_cases h : s=t
      · simpa only [if_pos h] using hd.symm
      · simp only [if_neg h,zero_mul]

private theorem cut_pair_inner (cut : W ≃ R ⊕ H) (s t : R→Fin 4) :
    inner ℝ (pairObservable (cutObservablePauli cut s).matrix (cutObservable_hermitian cut s))
      (pairObservable (cutObservablePauli cut t).matrix (cutObservable_hermitian cut t))=
        if s=t then (Fintype.card (Basis W) : ℝ)^2 else 0 := by
  rw [pairObservable_inner,cut_pauli_trace]
  by_cases h : s=t
  · simp only [if_pos h,Complex.natCast_re]
  · norm_num only [if_neg h,Complex.zero_re]

/-- Exact HS self-pairing of the actual finite Pauli-expanded partial swap. -/
theorem partialSwapObservable_inner_self (cut : W ≃ R ⊕ H) :
    inner ℝ (partialSwapObservable cut) (partialSwapObservable cut)=
      (Fintype.card (Basis W) : ℝ)^2 := by
  have ha : (Fintype.card (Basis R) : ℝ)≠0 := by
    exact_mod_cast Fintype.card_ne_zero (α:=Basis R)
  simp only [partialSwapObservable,real_inner_smul_left,real_inner_smul_right,
    sum_inner,inner_sum]
  simp_rw [cut_pair_inner]
  simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [tensor_label_card,Nat.cast_pow]
  field_simp [ha]
  <;> ring

/-- Exact norm D, on the owned HS carrier rather than a matrix norm instance. -/
theorem partialSwapObservable_norm (cut : W ≃ R ⊕ H) :
    ‖partialSwapObservable cut‖=(Fintype.card (Basis W) : ℝ) := by
  have hsq : ‖partialSwapObservable cut‖^2=(Fintype.card (Basis W) : ℝ)^2 := by
    rw [←real_inner_self_eq_norm_sq,partialSwapObservable_inner_self]
  have hn := norm_nonneg (partialSwapObservable cut)
  have hd : (0 : ℝ)≤Fintype.card (Basis W) := Nat.cast_nonneg _
  nlinarith

/-- The actual two-copy physical input, conditioning on a preparation before
tracing its inaccessible reference. -/
def densityPair (ρ : Density (Basis W)) : MomentSpace W :=
  pairObservable ρ.matrix ρ.positive.isHermitian.eq

/-- The exact input norm equals physical purity; there is no supplied norm bill. -/
theorem densityPair_norm (ρ : Density (Basis W)) : ‖densityPair ρ‖=purity ρ := by
  have hsq : ‖densityPair ρ‖^2=(purity ρ)^2 := by
    rw [←real_inner_self_eq_norm_sq,densityPair,pairObservable_inner]
    rfl
  have hn := norm_nonneg (densityPair ρ)
  have hp := purity_pos ρ
  nlinarith

/-- Continuous scalar marginal-purity readout. -/
def purityReadout (cut : W ≃ R ⊕ H) : MomentSpace W →L[ℝ] ℝ :=
  innerSL ℝ (partialSwapObservable cut)

@[simp] theorem purityReadout_apply (cut : W ≃ R ⊕ H) (v : MomentSpace W) :
    purityReadout cut v=inner ℝ (partialSwapObservable cut) v := rfl

/-- Exact readout norm D, stronger than the required upper bound. -/
theorem purityReadout_norm (cut : W ≃ R ⊕ H) :
    ‖purityReadout cut‖=(Fintype.card (Basis W) : ℝ) := by
  rw [purityReadout,innerSL_apply_norm,partialSwapObservable_norm]

/-- Actual two-copy conjugation of a density tensor square. -/
theorem twoCopyAction_densityPair (U : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (ρ : Density (Basis W)) :
    twoCopyAction U hU (densityPair ρ)=densityPair (ρ.encode U hU) := by
  apply HS.toMatrix_injective
  simp only [toMatrix_twoCopyAction,densityPair,toMatrix_pairObservable,Density.encode]
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul]

end HSNorms

section NativeReturn
variable {W R H : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H] {n : ℕ}

/-- Actual physical state after the retained native prefix. -/
def nativePrefixDensity (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n→ℕ}
    (x : NativeHistory order L depth) (t : ℕ) (ρ : Density (Basis W)) : Density (Basis W) :=
  ρ.encode ((nativeSampledSchedule order x).prefixMatrix t)
    ((nativeSampledSchedule order x).prefix_isometry t)

/-- Original physical marginal purity at the declared cut. -/
def nativePrefixPurity (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n→ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (ρ : Density (Basis W)) : ℝ :=
  purity (((nativePrefixDensity order x t ρ).reindex (cutBasisEquiv cut)).marginalRight)

/-- Pointwise return of the actual HS source/readout to actual marginal purity. -/
theorem purityReadout_native_prefix (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    {L : ℕ} {depth : Fin n→ℕ} (x : NativeHistory order L depth) (t : ℕ)
    (ρ : Density (Basis W)) :
    purityReadout cut (nativeSampledAction order x t (densityPair ρ))=
      nativePrefixPurity cut order x t ρ := by
  unfold nativeSampledAction
  rw [twoCopyAction_densityPair,purityReadout_apply]
  exact partialSwapObservable_density_pair cut (nativePrefixDensity order x t ρ)

/-- Uniform conditional native purity error, for every ONE retained suffix.
The only state parameter is its actual physical purity 1/r. -/
theorem native_fixed_suffix_purity_error (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) {depth : Fin n→ℕ} (s : NativeSuffix order depth) (t : ℕ) (ht : 0<t)
    (ρ : Density (Basis W)) (r : ℝ) (hr : 0<r) (hρ : purity ρ=1/r) :
    |(∑ u : NativeWord W L,(nativeWordLaw W L).mass u*nativePrefixPurity cut order (u,s) t ρ)-
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r|≤
        ((Fintype.card (Basis W) : ℝ)/r)*nativeRate (W:=W)^L := by
  have hmean : purityReadout cut (nativeProjection (W:=W) (densityPair ρ))=
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r :=
    native_projected_rankr_mean cut ρ r hr hρ
  have h := native_fixed_suffix_readout_error order L s t ht (densityPair ρ) (purityReadout cut)
  simp_rw [purityReadout_native_prefix] at h
  rw [hmean,purityReadout_norm,densityPair_norm,hρ] at h
  convert h using 1 <;> ring

/-- Native marginal-purity error under the unchanged actual history law.
No independently resampled circuit at each cut is substituted. -/
theorem native_history_purity_error (cut : W ≃ R ⊕ H) (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n→ℕ) (t : ℕ) (ht : 0<t)
    (ρ : Density (Basis W)) (r : ℝ) (hr : 0<r) (hρ : purity ρ=1/r) :
    |(∑ x : NativeHistory order L depth,(nativeHistoryLaw order L depth).mass x*
      nativePrefixPurity cut order x t ρ)-
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r|≤
        ((Fintype.card (Basis W) : ℝ)/r)*nativeRate (W:=W)^L := by
  have hmean : purityReadout cut (nativeProjection (W:=W) (densityPair ρ))=
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r :=
    native_projected_rankr_mean cut ρ r hr hρ
  have h := native_history_readout_error order L depth t ht (densityPair ρ) (purityReadout cut)
  simp_rw [purityReadout_native_prefix] at h
  rw [hmean,purityReadout_norm,densityPair_norm,hρ] at h
  convert h using 1 <;> ring

end NativeReturn

section ActualConditionedPreparation
variable {D F Z R H : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

/-- Classical conditioned history: the original preparation discharges r=1. -/
theorem native_classical_conditioned_error
    (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n→ℕ) (t : ℕ) (ht : 0<t)
    (d : D→Bool) (f : F→Bool) :
    |(∑ x : NativeHistory order L depth,(nativeHistoryLaw order L depth).mass x*
      nativePrefixPurity cut order x t (classicalScheduleInitial (Z:=Z) d f).marginalRight)-
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) 1|≤
        (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)*
          nativeRate (W:=ClassicalWires D F Z)^L := by
  simpa only [div_one] using native_history_purity_error cut order L depth t ht
    (classicalScheduleInitial (Z:=Z) d f).marginalRight 1 (by norm_num)
    (by simpa using classical_original_physical_purity (Z:=Z) d f)

/-- Conditioned quantum history: the original reference purification earns
r=card(Basis D), without first averaging formation inputs. -/
theorem native_quantum_conditioned_error
    (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n→ℕ) (t : ℕ) (ht : 0<t) (f : F→Bool) :
    |(∑ x : NativeHistory order L depth,(nativeHistoryLaw order L depth).mass x*
      nativePrefixPurity cut order x t (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight)-
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H))
        (Fintype.card (Basis D))|≤
          ((Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)/
            (Fintype.card (Basis D) : ℝ))*nativeRate (W:=ClassicalWires D F Z)^L := by
  apply native_history_purity_error cut order L depth t ht
    (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight (Fintype.card (Basis D))
  · exact_mod_cast Fintype.card_pos (α:=Basis D)
  · simpa only [one_div] using quantum_original_physical_purity (D:=D) (Z:=Z) f

/-- The classical conditioned estimate holds on every retained suffix slice. -/
theorem native_classical_conditioned_fixed_suffix_error
    (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) {depth : Fin n→ℕ} (s : NativeSuffix order depth)
    (t : ℕ) (ht : 0<t) (d : D→Bool) (f : F→Bool) :
    |(∑ u : NativeWord (ClassicalWires D F Z) L,(nativeWordLaw _ L).mass u*
      nativePrefixPurity cut order (u,s) t (classicalScheduleInitial (Z:=Z) d f).marginalRight)-
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) 1|≤
        (Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)*
          nativeRate (W:=ClassicalWires D F Z)^L := by
  simpa only [div_one] using native_fixed_suffix_purity_error cut order L s t ht
    (classicalScheduleInitial (Z:=Z) d f).marginalRight 1 (by norm_num)
    (by simpa using classical_original_physical_purity (Z:=Z) d f)

/-- The conditioned quantum estimate is uniform over the same retained suffix. -/
theorem native_quantum_conditioned_fixed_suffix_error
    (cut : ClassicalWires D F Z ≃ R ⊕ H)
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) {depth : Fin n→ℕ} (s : NativeSuffix order depth)
    (t : ℕ) (ht : 0<t) (f : F→Bool) :
    |(∑ u : NativeWord (ClassicalWires D F Z) L,(nativeWordLaw _ L).mass u*
      nativePrefixPurity cut order (u,s) t (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight)-
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H))
        (Fintype.card (Basis D))|≤
          ((Fintype.card (Basis (ClassicalWires D F Z)) : ℝ)/
            (Fintype.card (Basis D) : ℝ))*nativeRate (W:=ClassicalWires D F Z)^L := by
  apply native_fixed_suffix_purity_error cut order L s t ht
    (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight (Fintype.card (Basis D))
  · exact_mod_cast Fintype.card_pos (α:=Basis D)
  · simpa only [one_div] using quantum_original_physical_purity (D:=D) (Z:=Z) f

end ActualConditionedPreparation

#print axioms partialSwapObservable_inner_self
#print axioms partialSwapObservable_norm
#print axioms densityPair_norm
#print axioms purityReadout_apply
#print axioms purityReadout_norm
#print axioms twoCopyAction_densityPair
#print axioms purityReadout_native_prefix
#print axioms native_fixed_suffix_purity_error
#print axioms native_history_purity_error
#print axioms native_classical_conditioned_error
#print axioms native_quantum_conditioned_error
#print axioms native_classical_conditioned_fixed_suffix_error
#print axioms native_quantum_conditioned_fixed_suffix_error
end SixBirdsBH.Limits.NativeMomentNorms
