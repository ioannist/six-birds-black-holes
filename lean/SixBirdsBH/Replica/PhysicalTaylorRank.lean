import SixBirdsBH.Replica.PhysicalSYKSource

/-! Rank on the vectorized physical bank cut. The Taylor bound uses the
literal products of paired factors and does not change the Gibbs trace. -/
noncomputable section
open Matrix Finset SixBirdsBH.Evaporation
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Replica

private theorem physical_kron_sum_rank {A B I : Type*} [Fintype I] [Fintype B]
    (a : I → Matrix A A ℂ) (b : I → Matrix B B ℂ) :
    (physicalVectorizedCut (∑ i, a i ⊗ₖ b i)).rank ≤ Fintype.card I := by
  let L : Matrix (A × A) I ℂ := fun u i => a i u.1 u.2
  let R : Matrix I (B × B) ℂ := fun i v => b i v.1 v.2
  have h : physicalVectorizedCut (∑ i, a i ⊗ₖ b i) = L * R := by
    ext u v
    simp [physicalVectorizedCut, Matrix.sum_apply, Matrix.mul_apply, L, R]
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private abbrev KronFactors (A B : Type*) := Matrix A A ℂ × Matrix B B ℂ

private def sumKroneckers (l : List (KronFactors A B)) : Matrix (A × B) (A × B) ℂ :=
  (l.map fun p => p.1 ⊗ₖ p.2).sum

private theorem sumKroneckers_rank (l : List (KronFactors A B)) :
    (physicalVectorizedCut (sumKroneckers l)).rank ≤ l.length := by
  have h : sumKroneckers l = ∑ i : Fin l.length, (l.get i).1 ⊗ₖ (l.get i).2 := by
    unfold sumKroneckers
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h]
  exact (physical_kron_sum_rank (fun i => (l.get i).1) (fun i => (l.get i).2)).trans_eq (Fintype.card_fin _)

private def timesKroneckers (l r : List (KronFactors A B)) : List (KronFactors A B) :=
  l.flatMap fun p => r.map fun q => (p.1 * q.1, p.2 * q.2)

private theorem sumKroneckers_times (l r : List (KronFactors A B)) :
    sumKroneckers (timesKroneckers l r) = sumKroneckers l * sumKroneckers r := by
  have h (p : KronFactors A B) :
      sumKroneckers (r.map (fun q => (p.1 * q.1, p.2 * q.2))) = (p.1 ⊗ₖ p.2) * sumKroneckers r := by
    induction r with
    | nil => simp [sumKroneckers]
    | cons q r ih =>
      change (p.1*q.1) ⊗ₖ (p.2*q.2) + sumKroneckers (r.map fun q => (p.1*q.1,p.2*q.2)) =
        (p.1 ⊗ₖ p.2) * (q.1 ⊗ₖ q.2 + sumKroneckers r)
      rw [Matrix.mul_kronecker_mul, ih, ← Matrix.mul_add]
  induction l with
  | nil => simp [timesKroneckers, sumKroneckers]
  | cons p l ih =>
    change sumKroneckers ((r.map fun q => (p.1*q.1,p.2*q.2)) ++ timesKroneckers l r) =
      (p.1 ⊗ₖ p.2 + sumKroneckers l) * sumKroneckers r
    have ha (l r : List (KronFactors A B)) :
        sumKroneckers (l ++ r) = sumKroneckers l + sumKroneckers r := by
      simp [sumKroneckers]
    rw [ha, h, ih, add_mul]

private theorem timesKroneckers_length (l r : List (KronFactors A B)) :
    (timesKroneckers l r).length = l.length * r.length := by
  induction l with
  | nil => simp [timesKroneckers]
  | cons p l ih =>
    change ((r.map fun q => (p.1*q.1,p.2*q.2)) ++ timesKroneckers l r).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private def polynomialKroneckers (h : List (KronFactors A B)) (c : ℕ → ℂ) :
    ℕ → List (KronFactors A B)
  | 0 => [(c 0 • 1, 1)]
  | L+1 => (c 0 • 1, 1) :: timesKroneckers h (polynomialKroneckers h (fun k => c (k+1)) L)

private theorem sumKroneckers_polynomial (h : List (KronFactors A B)) (c : ℕ → ℂ) (L : ℕ) :
    sumKroneckers (polynomialKroneckers h c L) = ∑ k ∈ Finset.range (L+1), c k • (sumKroneckers h)^k := by
  induction L generalizing c with
  | zero => simp [polynomialKroneckers, sumKroneckers, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  | succ L ih =>
    change (c 0 • 1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ) +
      sumKroneckers (timesKroneckers h (polynomialKroneckers h (fun k => c (k+1)) L)) = _
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, sumKroneckers_times, ih,
      Matrix.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero]
    rw [add_comm]
    apply congrArg (· + c 0 • (1 : Matrix (A × B) (A × B) ℂ))
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_smul, pow_succ']

private theorem polynomialKroneckers_length (h : List (KronFactors A B)) (c : ℕ → ℂ) (L : ℕ) :
    (polynomialKroneckers h c L).length ≤ (h.length+1)^L := by
  induction L generalizing c with
  | zero => simp [polynomialKroneckers]
  | succ L ih =>
    simp only [polynomialKroneckers, List.length_cons, timesKroneckers_length]
    have hp : 1 ≤ (h.length+1)^L := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ h.length * (h.length+1)^L + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _
      _ ≤ h.length * (h.length+1)^L + (h.length+1)^L := Nat.add_le_add_left hp _
      _ = _ := by rw [pow_succ', Nat.add_mul, one_mul]

theorem physical_taylor_rank_of_kron_factors (h : List (KronFactors A B)) (c : ℕ → ℂ) (L : ℕ) :
    (physicalVectorizedCut (∑ k ∈ Finset.range (L+1), c k • (sumKroneckers h)^k)).rank ≤ (h.length+1)^L := by
  rw [← sumKroneckers_polynomial]
  exact (sumKroneckers_rank _).trans (polynomialKroneckers_length _ _ _)

#print axioms physical_taylor_rank_of_kron_factors

private theorem sumKroneckers_indexed {I : Type*} [Fintype I] (p : I → KronFactors A B) :
    ∃ l : List (KronFactors A B), l.length = Fintype.card I ∧
      sumKroneckers l = ∑ i, (p i).1 ⊗ₖ (p i).2 := by
  let e := (Fintype.equivFin I).symm
  refine ⟨List.ofFn (p ∘ e), by simp, ?_⟩
  rw [sumKroneckers, List.map_ofFn, List.sum_ofFn]
  exact e.sum_comp (fun i => (p i).1 ⊗ₖ (p i).2)

private theorem physical_syk_kron_factors {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) :
    ∃ l : List (KronFactors (Basis (Fin n)) (Basis (Fin m))),
      l.length ≤ 2 + min ((2*n).choose 2) ((2*m).choose 2) ∧
        sumKroneckers l = physicalSYKHamiltonian J Jhat g := by
  classical
  let c (w : physicalSYKLabels n m) := Real.sqrt (physicalSYKVariance J Jhat w) * g w
  let left : Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ := ∑ s, c (.inl s) • majoranaSupportMatrix s
  let right : Matrix (Basis (Fin m)) (Basis (Fin m)) ℂ := ∑ t, c (.inr (.inl t)) • majoranaSupportMatrix t
  have hleft : left ⊗ₖ (1 : Matrix (Basis (Fin m)) (Basis (Fin m)) ℂ) =
      ∑ s, c (.inl s) • physicalSYKOperator (.inl s) := by
    ext i j
    change (∑ s, c (.inl s) • majoranaSupportMatrix s) i.1 j.1 * (1 : Matrix (Basis (Fin m)) _ ℂ) i.2 j.2 = _
    simp [physicalSYKOperator, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_mul, mul_assoc]
  have hright : (1 : Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ) ⊗ₖ right =
      ∑ t, c (.inr (.inl t)) • physicalSYKOperator (.inr (.inl t)) := by
    ext i j
    change (1 : Matrix (Basis (Fin n)) _ ℂ) i.1 j.1 * (∑ t, c (.inr (.inl t)) • majoranaSupportMatrix t) i.2 j.2 = _
    simp [physicalSYKOperator, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Finset.mul_sum, mul_assoc, mul_left_comm]
  have combine (l : List (KronFactors (Basis (Fin n)) (Basis (Fin m))))
      (hl : sumKroneckers l = ∑ w : MajoranaSupport n 2 × MajoranaSupport m 2,
        c (.inr (.inr w)) • physicalSYKOperator (.inr (.inr w))) :
      sumKroneckers ((left,1) :: (1,right) :: l) = physicalSYKHamiltonian J Jhat g := by
    change left ⊗ₖ 1 + (1 ⊗ₖ right + sumKroneckers l) = _
    rw [hleft, hright, hl]
    unfold physicalSYKHamiltonian
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  by_cases h : ((2*n).choose 2) ≤ ((2*m).choose 2)
  · let factors (s : MajoranaSupport n 2) : KronFactors (Basis (Fin n)) (Basis (Fin m)) :=
      (majoranaSupportMatrix s, ∑ t, c (.inr (.inr (s,t))) • majoranaSupportMatrix t)
    obtain ⟨l, hcard, hl⟩ := sumKroneckers_indexed factors
    refine ⟨(left,1) :: (1,right) :: l, ?_, combine l ?_⟩
    · simp only [List.length_cons, hcard, majorana_support_card, min_eq_left h]
      omega
    · rw [hl, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      ext i j
      simp [factors, physicalSYKOperator, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, Finset.mul_sum, mul_assoc, mul_left_comm]
  · let factors (t : MajoranaSupport m 2) : KronFactors (Basis (Fin n)) (Basis (Fin m)) :=
      (∑ s, c (.inr (.inr (s,t))) • majoranaSupportMatrix s, majoranaSupportMatrix t)
    obtain ⟨l, hcard, hl⟩ := sumKroneckers_indexed factors
    refine ⟨(left,1) :: (1,right) :: l, ?_, combine l ?_⟩
    · simp only [List.length_cons, hcard, majorana_support_card, min_eq_right (le_of_not_ge h)]
      omega
    · rw [hl, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro t _
      ext i j
      simp [factors, physicalSYKOperator, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul, Finset.sum_mul, mul_assoc]

/-- Every polynomial of degree at most L in the same drawn Hamiltonian
has the asserted Taylor rank, with the smaller support count. -/
theorem physical_syk_taylor_rank {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (c : ℕ → ℂ) (L : ℕ) :
    (physicalVectorizedCut (∑ k ∈ Finset.range (L+1), c k • (physicalSYKHamiltonian J Jhat g)^k)).rank ≤
      (2 + min ((2*n).choose 2) ((2*m).choose 2) + 1)^L := by
  obtain ⟨l, hl, hh⟩ := physical_syk_kron_factors J Jhat g
  rw [← hh]
  exact (physical_taylor_rank_of_kron_factors l c L).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hl) L)

#print axioms physical_syk_taylor_rank

def physicalSYKTaylor {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (β t : ℝ) (L : ℕ) : Matrix (PhysicalSYKBasis n m) (PhysicalSYKBasis n m) ℂ :=
  let z := Complex.ofReal (-β/2) - Complex.I * (t : ℂ)
  ∑ k ∈ Finset.range (L+1), (z^k / (k.factorial : ℂ)) • (physicalSYKHamiltonian J Jhat g)^k

open SixBirdsQGGR in
/-- The finite pathwise entropy ceiling for the actual Taylor polynomial.
The error term uses the Hilbert–Schmidt norm divided by the carrier
dimension, using the lower bound for the same interacting Gibbs trace. -/
theorem physical_syk_taylor_entropy {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (β t : ℝ) (L : ℕ) :
    vonNeumannEntropy (physicalSYKThermalDensity J Jhat g β t).matrix ≤
      Real.log (((2 + min ((2*n).choose 2) ((2*m).choose 2) + 1)^L : ℕ) : ℝ) + Real.log 2 +
      (physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β t -
        physicalSYKTaylor J Jhat g β t L) / (2 : ℝ)^(n+m)) *
        Real.log (min (Fintype.card (Basis (Fin n) × Basis (Fin n)))
          (Fintype.card (Basis (Fin m) × Basis (Fin m))) : ℕ) := by
  let K := physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β t
  let P := physicalSYKTaylor J Jhat g β t L
  let R := (2 + min ((2*n).choose 2) ((2*m).choose 2) + 1)^L
  have hdim := physical_syk_thermal_normalization J Jhat g β t
  have hK : 0 < physicalTFDNormSq K := (by positivity : 0 < (2 : ℝ)^(n+m)).trans_le hdim
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have hrank : (physicalVectorizedCut P).rank ≤ R := physical_syk_taylor_rank J Jhat g _ L
  refine (physical_tfd_rank_smaller_entropy K P hK R hR hrank).trans ?_
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_right
  · have hn : 0 ≤ physicalTFDNormSq (K-P) := by
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    exact div_le_div_of_nonneg_left hn (by positivity) hdim
  · apply Real.log_nonneg
    exact_mod_cast le_min Fintype.card_pos Fintype.card_pos

#print axioms physical_syk_taylor_entropy

end SixBirdsBH.Replica
