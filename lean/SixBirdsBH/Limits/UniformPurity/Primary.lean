import SixBirdsBH.Limits.UniformPurity.Original

/-! Pending focused receipt. Named ORIGINAL conditioned classical/quantum
source moments and their actual pure-source tropical entropy ceilings. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

theorem square_two_pow (k : ℕ) : ((2 : ℝ)^k)^2=(4 : ℝ)^k := by
  calc
    _=(2 : ℝ)^(k*2) := (pow_mul _ _ _).symm
    _=(2 : ℝ)^(2*k) := by rw [Nat.mul_comm]
    _=((2 : ℝ)^2)^k := pow_mul _ _ _
    _=_ := by norm_num

theorem two_pow_ratio (N q : ℕ) (hq:q≤N) :
    (2 : ℝ)^N*((2 : ℝ)^q)⁻¹=(2 : ℝ)^(N-q) := by
  calc
    _=((2 : ℝ)^(N-q)*(2 : ℝ)^q)*((2 : ℝ)^q)⁻¹ := by
      rw [← pow_add,Nat.sub_add_cancel hq]
    _=_ := by rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero q (by norm_num)),mul_one]

/-- Generic source preparation interface. The ONLY source condition is its
physical purity, instantiated below from actual named original constructors. -/
theorem original_qubit_source_mean (ρ : Density (Basis P × Basis E)) (q : ℕ) (hq:q≤n+1)
    (hpurity:purity ρ.marginalRight=((2 : ℝ)^q)⁻¹) (t : Fin (n+2)) :
    (∑ x : PhysicalNormalizerChannel P × SuffixChannels order,(scheduleLaw (order:=order)).mass x*
      purity (((sampledSchedule x.1 x.2).atCut ρ t.val).marginalRight))=
      ((2 : ℝ)^t.val)⁻¹ *
        (1+((4 : ℝ)^t.val-1)*(((2 : ℝ)^(n+1-q)-1)/((4 : ℝ)^(n+1)-1))) := by
  have h := original_source_mean_purity (order:=order) ρ t
  have hp : Fintype.card P=n+1 := by simpa using Fintype.card_congr order
  have hN : Fintype.card (Basis P)=2^(n+1) := by simp [Basis,Qubit,hp]
  have hR : Fintype.card (Basis (Radiation order t.val))=2^t.val := by
    simp [Basis,Qubit,radiation_card order t.val (by have := t.isLt; omega)]
  rw [hN,hR,hpurity] at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [two_pow_ratio (n+1) q hq] at h
  simp only [square_two_pow] at h
  exact h

/-- Pointwise source ceiling from ACTUAL full-source purity, untouched E,
physical hole cardinal and original entropy semantics; no entropy field. -/
theorem original_pure_entropy_ceiling (S : LegalSchedule order)
    (ρ : Density (Basis P × Basis E)) (hρ:HasPureKet ρ) (t : Fin (n+2)) :
    S.entropy ρ t.val≤(min t.val (n+1-t.val+Fintype.card E) : ℕ) := by
  rw [Nat.cast_min]
  apply le_min
  · exact S.entropy_le_radiation ρ t.val (by have := t.isLt; omega)
  · have ht : t.val≤n+1 := by have := t.isLt; omega
    have h := S.entropy_le_complement ρ hρ t.val ht
    simpa only [Nat.cast_add,Nat.cast_sub ht] using h

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {physicalOrder : ClassicalWires D F Z ≃ Fin (n+1)}

/-- The literal primary classical q=0 all-size mean, for every diary and
conditioned formation input, on the actual sampled-once schedule carrier. -/
theorem classical_original_mean (d : D→Bool) (f : F→Bool) (t : Fin (n+2)) :
    (∑ x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels physicalOrder,
      (scheduleLaw (order:=physicalOrder)).mass x*
        purity (((sampledSchedule x.1 x.2).atCut (classicalScheduleInitial d f) t.val).marginalRight))=
      ((2 : ℝ)^t.val)⁻¹ *
        (1+((4 : ℝ)^t.val-1)*(((2 : ℝ)^(n+1)-1)/((4 : ℝ)^(n+1)-1))) := by
  have h := original_qubit_source_mean (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) 0 (by omega)
    (by simpa using classical_original_physical_purity (Z:=Z) d f) t
  simpa using h

/-- The literal primary quantum q=m mean. Ref is the actual inaccessible diary
reference. No formation average or m+k diagnostic is identified with it. -/
theorem quantum_original_mean (f : F→Bool) (t : Fin (n+2)) :
    (∑ x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels physicalOrder,
      (scheduleLaw (order:=physicalOrder)).mass x*
        purity (((sampledSchedule x.1 x.2).atCut (quantumScheduleInitial f) t.val).marginalRight))=
      ((2 : ℝ)^t.val)⁻¹ *
        (1+((4 : ℝ)^t.val-1)*(((2 : ℝ)^(n+1-Fintype.card D)-1)/((4 : ℝ)^(n+1)-1))) := by
  have hcard : Fintype.card D≤n+1 := by
    have h : Fintype.card (ClassicalWires D F Z)=n+1 := by
      simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact original_qubit_source_mean (order:=physicalOrder) (quantumScheduleInitial f)
    (Fintype.card D) hcard (by simpa [Basis,Qubit] using quantum_original_physical_purity (D:=D) (Z:=Z) f) t

theorem classical_original_entropy_ceiling (S : LegalSchedule physicalOrder)
    (d : D→Bool) (f : F→Bool) (t : Fin (n+2)) :
    S.entropy (classicalScheduleInitial d f) t.val≤(min t.val (n+1-t.val) : ℕ) := by
  simpa using original_pure_entropy_ceiling S _ (classicalScheduleInitial_pure (Z:=Z) d f) t

theorem quantum_original_entropy_ceiling (S : LegalSchedule physicalOrder)
    (f : F→Bool) (t : Fin (n+2)) :
    S.entropy (quantumScheduleInitial f) t.val≤(min t.val (n+1-t.val+Fintype.card D) : ℕ) :=
  original_pure_entropy_ceiling S _ (quantumScheduleInitial_pure (D:=D) (Z:=Z) f) t

#print axioms square_two_pow
#print axioms two_pow_ratio
#print axioms original_qubit_source_mean
#print axioms original_pure_entropy_ceiling
#print axioms classical_original_mean
#print axioms quantum_original_mean
#print axioms classical_original_entropy_ceiling
#print axioms quantum_original_entropy_ceiling
end SixBirdsBH.Limits.UniformPurity
