import SixBirdsBH.Limits.UniformPurity.Scalar
import SixBirdsBH.Limits.UniformPurity.Event
import SixBirdsBH.Limits.PurityProfileBound

/-! Pending focused receipt. ORIGINAL whole-path profile bound. All source
excess/nonnegativity/mean inputs of the generic finite union-Markov law are
DERIVED here from actual original source semantics. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.PurityProfileBound
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

theorem original_mean_excess_bound (ρ : Density (Basis P × Basis E))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (t : Fin (n+2)) :
    (∑ x : PhysicalNormalizerChannel P × SuffixChannels order,(scheduleLaw (order:=order)).mass x*
      originalExcess (sampledSchedule x.1 x.2) ρ t)≤
      (1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card E) := by
  have hm := original_qubit_source_mean (order:=order) ρ (Fintype.card E) hq hp t
  have he : (∑ x : PhysicalNormalizerChannel P × SuffixChannels order,
      (scheduleLaw (order:=order)).mass x*originalExcess (sampledSchedule x.1 x.2) ρ t)=
      (2 : ℝ)^(min t.val (n+1-t.val+Fintype.card E))*
        (∑ x : PhysicalNormalizerChannel P × SuffixChannels order,(scheduleLaw (order:=order)).mass x*
          purity (((sampledSchedule x.1 x.2).atCut ρ t.val).marginalRight))-1 := by
    unfold originalExcess originalPurityAt
    calc
      _=∑ x : PhysicalNormalizerChannel P × SuffixChannels order,
          ((2 : ℝ)^(min t.val (n+1-t.val+Fintype.card E))*
            ((scheduleLaw (order:=order)).mass x*
              purity (((sampledSchedule x.1 x.2).atCut ρ t.val).marginalRight))-
            (scheduleLaw (order:=order)).mass x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _=_ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,(scheduleLaw (order:=order)).total]
  rw [he,hm]
  exact source_mean_excess_envelope (n+1) (Fintype.card E) t.val (by omega) hq (by have := t.isLt; omega)

theorem finite_event_mass_mono {A : Type*} [Fintype A] (μ : FiniteLaw A)
    (a b : A→Prop) (hab:∀x,a x→b x) : eventMass μ a≤eventMass μ b := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases ha:a x
  · simp [ha,hab x ha]
  · simp only [if_neg ha]
    split_ifs
    · exact μ.nonneg x
    · exact le_rfl

/-- Whole ORIGINAL sampled-once entropy path, with ANY inaccessible-correlated
pure source whose physical purity is1/dim(E). Named primary instances below
EARN that source property; no radiation/profile moment is a premise. -/
theorem original_source_profile_bound (ρ : Density (Basis P × Basis E)) (hρ:HasPureKet ρ)
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹)
    (L : ℝ) (hL:0<L) :
    eventMass (scheduleLaw (order:=order)) (fun x=>∃t : Fin (n+2),
      L≤(min t.val (n+1-t.val+Fintype.card E) : ℕ)-(sampledSchedule x.1 x.2).entropy ρ t.val)≤
        5/(3*(Real.rpow 2 L-1)) := by
  classical
  let X : (PhysicalNormalizerChannel P × SuffixChannels order)→Fin (n+2)→ℝ :=
    fun x t=>originalExcess (sampledSchedule x.1 x.2) ρ t
  let B : Fin (n+2)→ℝ := fun t=>(1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card E)
  let threshold : ℝ := Real.exp (L*Real.log 2)-1
  have hthreshold : 0<threshold := profile_threshold_positive L hL
  have hX : ∀x t,0≤X x t := fun x t=>original_excess_nonneg _ ρ hρ t
  have hmean : ∀t,∑x,(scheduleLaw (order:=order)).mass x*X x t≤B t :=
    fun t=>original_mean_excess_bound (order:=order) ρ hq hp t
  have hMarkov := finite_union_markov (A:=PhysicalNormalizerChannel P × SuffixChannels order)
    (T:=Fin (n+2)) (scheduleLaw (order:=order)) X B hX hmean threshold hthreshold
  have hgeom : (∑t : Fin (n+2),B t)≤5/3 := by
    change (∑t : Fin (n+2),(1/2 : ℝ)^Nat.dist (2*t.val) (n+1+Fintype.card E))≤5/3
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>(1/2 : ℝ)^Nat.dist (2*j) (n+1+Fintype.card E)) (n+2)]
    exact dyadic_window_le_five_thirds (n+1+Fintype.card E) (n+2)
  have hsubset (x : PhysicalNormalizerChannel P × SuffixChannels order)
      (h:∃t : Fin (n+2),L≤(min t.val (n+1-t.val+Fintype.card E) : ℕ)-
        (sampledSchedule x.1 x.2).entropy ρ t.val) : ∃t,threshold≤X x t := by
    obtain ⟨t,ht⟩ := h
    exact ⟨t,entropy_gap_excess _ ρ t _ L ht⟩
  calc
    _≤eventMass (scheduleLaw (order:=order)) (fun x=>∃t,threshold≤X x t) :=
      finite_event_mass_mono _ _ _ hsubset
    _≤(∑t,B t)/threshold := hMarkov
    _≤(5/3)/threshold := div_le_div_of_nonneg_right hgeom (le_of_lt hthreshold)
    _=5/(3*(Real.rpow 2 L-1)) := by
      rw [← profile_threshold_rpow L]
      change (5/3)/threshold=5/(3*threshold)
      field_simp [ne_of_gt hthreshold] <;> ring

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {physicalOrder : ClassicalWires D F Z ≃ Fin (n+1)}

/-- ORIGINAL primary classical all-size WHOLE-PATH profile estimate. -/
theorem classical_original_profile_bound (d : D→Bool) (f : F→Bool) (L : ℝ) (hL:0<L) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>∃t : Fin (n+2),
      L≤(min t.val (n+1-t.val) : ℕ)-(sampledSchedule x.1 x.2).entropy
        (classicalScheduleInitial d f) t.val)≤5/(3*(Real.rpow 2 L-1)) := by
  have h := original_source_profile_bound (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f)
    (classicalScheduleInitial_pure d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) L hL
  simpa using h

/-- ORIGINAL conditioned quantum q=m WHOLE-PATH estimate, every f. It does
not identify conditioned q=m with the formation-averaged q=m+k diagnostic. -/
theorem quantum_original_profile_bound (f : F→Bool) (L : ℝ) (hL:0<L) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x=>∃t : Fin (n+2),
      L≤(min t.val (n+1-t.val+Fintype.card D) : ℕ)-(sampledSchedule x.1 x.2).entropy
        (quantumScheduleInitial f) t.val)≤5/(3*(Real.rpow 2 L-1)) := by
  have hcard : Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_source_profile_bound (order:=physicalOrder) (quantumScheduleInitial f)
    (quantumScheduleInitial_pure (D:=D) (Z:=Z) f) hcard
    (by simpa [Basis,Qubit] using quantum_original_physical_purity (D:=D) (Z:=Z) f) L hL

/-- n=0 ORIGINAL source has only clock0 and no draw; failure at a positive
level is impossible. This is not a totalized zero-denominator profile formula. -/
theorem zero_source_no_profile_failure {P E : Type*} [Fintype P] [DecidableEq P]
    [Fintype E] [DecidableEq E] (order : P ≃ Fin 0) (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (L : ℝ) (hL:0<L) :
    ¬∃t : Fin 1,L≤(min t.val (0-t.val+Fintype.card E) : ℕ)-S.entropy ρ t.val := by
  rintro ⟨t,ht⟩
  have hz : t.val=0 := by have := t.isLt; omega
  rw [hz,S.entropy_initial_zero] at ht
  simp only [Nat.zero_min,Nat.cast_zero,sub_zero] at ht
  linarith

#print axioms original_mean_excess_bound
#print axioms finite_event_mass_mono
#print axioms original_source_profile_bound
#print axioms classical_original_profile_bound
#print axioms quantum_original_profile_bound
#print axioms zero_source_no_profile_failure
end SixBirdsBH.Limits.UniformPurity
