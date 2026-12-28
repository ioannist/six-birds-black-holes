import SixBirdsBH.Replica.MajoranaSource
import SixBirdsBH.Replica.PhysicalThermofield
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! The finite two-bank source with local degree four and interaction
degree two in each bank. One draw feeds all times and replicas. -/
noncomputable section
open Matrix Finset SixBirdsBH.Evaporation MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Replica

private def majoranaOrdinal {n : ℕ} (a : MajoranaLabel n) : ℕ :=
  2 * a.1.val + a.2.toNat

private theorem majorana_ordinal_injective (n : ℕ) :
    Function.Injective (@majoranaOrdinal n) := by
  intro ⟨i,b⟩ ⟨j,c⟩ h
  have hij : i = j := by
    apply Fin.ext
    cases b <;> cases c <;> simp [majoranaOrdinal] at h <;> omega
  subst j
  cases b <;> cases c <;> simp_all [majoranaOrdinal]

private def majoranaInOrder {n : ℕ} (a b : MajoranaLabel n) : Prop :=
  majoranaOrdinal a ≤ majoranaOrdinal b

local instance (n : ℕ) : DecidableRel (@majoranaInOrder n) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ _))

local instance (n : ℕ) : IsTrans (MajoranaLabel n) majoranaInOrder :=
  ⟨fun _ _ _ hab hbc => Nat.le_trans hab hbc⟩

local instance (n : ℕ) : Std.Antisymm (@majoranaInOrder n) :=
  ⟨fun _ _ hab hba => majorana_ordinal_injective n (Nat.le_antisymm hab hba)⟩

local instance (n : ℕ) : Std.Total (@majoranaInOrder n) :=
  ⟨fun a b => Nat.le_total (majoranaOrdinal a) (majoranaOrdinal b)⟩

abbrev MajoranaSupport (n k : ℕ) := {s : Finset (MajoranaLabel n) // s.card = k}

theorem majorana_support_card (n k : ℕ) :
    Fintype.card (MajoranaSupport n k) = (2 * n).choose k := by
  have h : (Finset.univ.filter (fun s : Finset (MajoranaLabel n) => s.card = k)) =
      (Finset.univ : Finset (MajoranaLabel n)).powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, h, Finset.card_powersetCard]
  simp [MajoranaLabel, mul_comm]

def majoranaSupportWord {n k : ℕ} (s : MajoranaSupport n k) : List (MajoranaLabel n) :=
  s.val.sort majoranaInOrder

def majoranaSupportMatrix {n k : ℕ} (s : MajoranaSupport n k) :
    Matrix (Basis (Fin n)) (Basis (Fin n)) ℂ := majoranaWord (majoranaSupportWord s)

theorem majorana_support_word_length {n k : ℕ} (s : MajoranaSupport n k) :
    (majoranaSupportWord s).length = k := (Finset.length_sort ..).trans s.property

theorem majorana_support_word_nodup {n k : ℕ} (s : MajoranaSupport n k) :
    (majoranaSupportWord s).Nodup := Finset.sort_nodup _ _

theorem majorana_support_trace_zero {n k : ℕ} (s : MajoranaSupport n k)
    (hk : k ≠ 0) (he : Even k) : (majoranaSupportMatrix s).trace = 0 := by
  have hl : (s.val.sort majoranaInOrder).length = k := (Finset.length_sort ..).trans s.property
  exact majorana_distinct_even_trace_zero _ (Finset.sort_nodup _ majoranaInOrder)
    (fun h => hk (hl.symm.trans (congrArg List.length h))) (hl.symm ▸ he)

abbrev physicalSYKLabels (n m : ℕ) :=
  MajoranaSupport n 4 ⊕ MajoranaSupport m 4 ⊕ (MajoranaSupport n 2 × MajoranaSupport m 2)

abbrev PhysicalSYKBasis (n m : ℕ) := Basis (Fin n) × Basis (Fin m)

/-- The phase-free ordered convention for the physical Hamiltonian.
Jordan–Wigner strings cancel across banks because every support is even.
The individual bilinear factors are skew-adjoint, and the full interaction
is Hermitian without inserting a local phase. -/
def physicalSYKOperator {n m : ℕ} :
    physicalSYKLabels n m → Matrix (PhysicalSYKBasis n m) (PhysicalSYKBasis n m) ℂ
  | .inl s => majoranaSupportMatrix s ⊗ₖ 1
  | .inr (.inl s) => 1 ⊗ₖ majoranaSupportMatrix s
  | .inr (.inr (s,t)) => majoranaSupportMatrix s ⊗ₖ majoranaSupportMatrix t

private theorem majorana_support_quartic_hermitian {n : ℕ} (s : MajoranaSupport n 4) :
    (majoranaSupportMatrix s).IsHermitian :=
  majorana_quartic_hermitian _ (Finset.sort_nodup _ majoranaInOrder) ((Finset.length_sort ..).trans s.property)

private theorem majorana_support_bilinear_skew {n : ℕ} (s : MajoranaSupport n 2) :
    (majoranaSupportMatrix s)ᴴ = -(majoranaSupportMatrix s) :=
  majorana_bilinear_skew _ (Finset.sort_nodup _ majoranaInOrder) ((Finset.length_sort ..).trans s.property)

theorem physical_syk_operator_hermitian {n m : ℕ} (w : physicalSYKLabels n m) :
    (physicalSYKOperator w).IsHermitian := by
  unfold Matrix.IsHermitian
  rcases w with s | s | ⟨s,t⟩
  · simp only [physicalSYKOperator, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (majorana_support_quartic_hermitian s).eq]
  · simp only [physicalSYKOperator, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (majorana_support_quartic_hermitian s).eq]
  · rw [physicalSYKOperator, Matrix.conjTranspose_kronecker,
      majorana_support_bilinear_skew, majorana_support_bilinear_skew]
    ext i j
    simp

theorem physical_syk_operator_traceless {n m : ℕ} (w : physicalSYKLabels n m) :
    (physicalSYKOperator w).trace = 0 := by
  rcases w with s | s | ⟨s,t⟩
  · rw [physicalSYKOperator, Matrix.trace_kronecker, majorana_support_trace_zero s (by decide) (by decide), zero_mul]
  · rw [physicalSYKOperator, Matrix.trace_kronecker, majorana_support_trace_zero s (by decide) (by decide), mul_zero]
  · rw [physicalSYKOperator, Matrix.trace_kronecker, majorana_support_trace_zero s (by decide) (by decide), zero_mul]

private theorem majorana_support_isometry {n k : ℕ} (s : MajoranaSupport n k) :
    (majoranaSupportMatrix s)ᴴ * majoranaSupportMatrix s = 1 :=
  majorana_word_isometry _

private theorem majorana_support_inner_zero {n k j : ℕ}
    (s : MajoranaSupport n k) (t : MajoranaSupport n j)
    (hk : Even k) (hj : Even j) (hne : s.val ≠ t.val) :
    ((majoranaSupportMatrix s)ᴴ * majoranaSupportMatrix t).trace = 0 := by
  let l := s.val.sort majoranaInOrder
  let r := t.val.sort majoranaInOrder
  have hl : l.length = k := (Finset.length_sort ..).trans s.property
  have hr : r.length = j := (Finset.length_sort ..).trans t.property
  have he : Even (l ++ r).length := by simpa [List.length_append, hl, hr] using hk.add hj
  obtain ⟨a, ha⟩ : ∃ a, (a ∈ l ∧ a ∉ r) ∨ (a ∈ r ∧ a ∉ l) := by
    by_contra! h
    apply hne
    ext a
    simpa [l, r] using (show a ∈ l ↔ a ∈ r from ⟨(h a).1, (h a).2⟩)
  have hodd : Odd ((l ++ r).count a) := by
    rw [List.count_append]
    have hld : l.Nodup := Finset.sort_nodup _ _
    have hrd : r.Nodup := Finset.sort_nodup _ _
    rcases ha with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · rw [List.count_eq_one_of_mem hld hl, List.count_eq_zero_of_not_mem hr]
      decide
    · rw [List.count_eq_one_of_mem hrd hr, List.count_eq_zero_of_not_mem hl]
      decide
  change ((majoranaWord l)ᴴ * majoranaWord r).trace = 0
  rw [majorana_distinct_word_adjoint _ (Finset.sort_nodup _ _), Matrix.smul_mul, Matrix.trace_smul,
    ← majorana_word_append, majorana_even_word_trace_zero_of_odd_count _ a he hodd, smul_zero]

theorem majorana_support_trace_orthogonal {n k : ℕ} (s t : MajoranaSupport n k) (hk : Even k) :
    ((majoranaSupportMatrix s)ᴴ * majoranaSupportMatrix t).trace =
      if s = t then (Fintype.card (Basis (Fin n)) : ℂ) else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl, majorana_support_isometry, Matrix.trace_one]
  · rw [if_neg h, majorana_support_inner_zero s t hk hk (fun he => h (Subtype.ext he))]

theorem physical_syk_operator_square {n m : ℕ} (w : physicalSYKLabels n m) :
    physicalSYKOperator w * physicalSYKOperator w = 1 := by
  nth_rw 1 [← (physical_syk_operator_hermitian w).eq]
  rcases w with s | s | ⟨s,t⟩ <;>
    simp only [physicalSYKOperator, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, majorana_support_isometry, one_mul, Matrix.one_kronecker_one]

local instance (n m : ℕ) : DecidableEq (physicalSYKLabels n m) := Classical.decEq _

set_option maxHeartbeats 1300000 in
/-- The source monomials form an orthonormal bank for the dimension-
normalized full trace, including between the three kinds of coupling. -/
theorem physical_syk_operator_trace_pair {n m : ℕ} (u v : physicalSYKLabels n m) :
    (physicalSYKOperator u * physicalSYKOperator v).trace =
      if u = v then (Fintype.card (PhysicalSYKBasis n m) : ℂ) else 0 := by
  classical
  have h2 : Even (2 : ℕ) := by decide
  have h4 : Even (4 : ℕ) := by decide
  have ht2 {a : ℕ} (s : MajoranaSupport a 2) := majorana_support_trace_zero s (by decide) h2
  have ht4 {a : ℕ} (s : MajoranaSupport a 4) := majorana_support_trace_zero s (by decide) h4
  have ht2' {a : ℕ} (s : MajoranaSupport a 2) : (majoranaSupportMatrix s)ᴴ.trace = 0 := by
    rw [Matrix.trace_conjTranspose, ht2, star_zero]
  have ht4' {a : ℕ} (s : MajoranaSupport a 4) : (majoranaSupportMatrix s)ᴴ.trace = 0 := by
    rw [Matrix.trace_conjTranspose, ht4, star_zero]
  nth_rw 1 [← (physical_syk_operator_hermitian u).eq]
  rcases u with a | a | ⟨a,b⟩ <;> rcases v with c | c | ⟨c,d⟩ <;>
    simp only [physicalSYKOperator, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Matrix.conjTranspose_one, one_mul, mul_one, ht2, ht4, ht2', ht4',
      mul_zero, zero_mul, Matrix.trace_one, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, if_false, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul,
      majorana_support_trace_orthogonal _ _ h2, majorana_support_trace_orthogonal _ _ h4]
  all_goals (try split_ifs) <;> simp_all

/-- Per-word variances, with (N_1=2n,N_2=2m), in the physical
probability-trace normalization. -/
def physicalSYKVariance {n m : ℕ} (J Jhat : ℝ) : physicalSYKLabels n m → ℝ
  | .inl _ => J^2 * 6 / (16 * ((2 * n : ℕ) : ℝ)^4)
  | .inr (.inl _) => J^2 * 6 / (16 * ((2 * m : ℕ) : ℝ)^4)
  | .inr (.inr _) => Jhat^2 * 4 / (64 * (((2 * n : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ))^2)

/-- The exact Gaussian head uses the manuscript's total variance price,
uniformly for positive bank sizes. -/
theorem physical_syk_total_variance {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (J Jhat : ℝ) :
    (∑ w : physicalSYKLabels n m, physicalSYKVariance J Jhat w) ≤ J^2/32 + Jhat^2/64 := by
  have hnp : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hn
  have hmp : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hm
  have h4 (k : ℕ) (hk : (0 : ℝ) < ((2*k : ℕ) : ℝ)) :
      ((2*k).choose 4 : ℝ) * (J^2 * 6 / (16 * ((2*k : ℕ) : ℝ)^4)) ≤ J^2 / 64 := by
    have hc := Nat.choose_le_pow_div (α := ℝ) 4 (2*k)
    norm_num [Nat.factorial] at hc
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    push_cast at hk ⊢
    have hk' : (k : ℝ) ≠ 0 := by intro hz; rw [hz, mul_zero] at hk; exact (lt_irrefl 0 hk)
    field_simp [hk']
    <;> ring
  have h2 (k : ℕ) :
      ((2*k).choose 2 : ℝ) ≤ ((2*k : ℕ) : ℝ)^2 / 2 := by
    simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 2 (2*k)
  have hv : ((2*n).choose 2 : ℝ) * ((2*m).choose 2 : ℝ) *
      (Jhat^2 * 4 / (64 * (((2*n : ℕ) : ℝ) * ((2*m : ℕ) : ℝ))^2)) ≤ Jhat^2 / 64 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (h2 n) (h2 m) (by positivity) (by positivity))
      (by positivity)).trans_eq ?_
    field_simp [hnp.ne', hmp.ne']
    <;> ring
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [physicalSYKVariance, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_prod, majorana_support_card]
  push_cast at *
  linarith [h4 n hnp, h4 m hmp]

def physicalSYKDraw (n m : ℕ) : Measure (physicalSYKLabels n m → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

theorem physical_syk_gaussian_draw (n m : ℕ) :
    (∀ w, (physicalSYKDraw n m).map (fun g => g w) = gaussianReal 0 1) ∧
      iIndepFun (fun w : physicalSYKLabels n m => fun g : physicalSYKLabels n m → ℝ => g w)
        (physicalSYKDraw n m) := by
  constructor
  · intro w
    exact (measurePreserving_eval (fun _ => gaussianReal 0 1) w).map_eq
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

def physicalSYKHamiltonian {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) :
    Matrix (PhysicalSYKBasis n m) (PhysicalSYKBasis n m) ℂ :=
  ∑ w, (Real.sqrt (physicalSYKVariance J Jhat w) * g w) • physicalSYKOperator w

theorem physical_syk_hermitian {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) :
    (physicalSYKHamiltonian J Jhat g).IsHermitian := by
  unfold Matrix.IsHermitian physicalSYKHamiltonian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
    fun w => (physical_syk_operator_hermitian w).eq]

theorem physical_syk_traceless {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) :
    (physicalSYKHamiltonian J Jhat g).trace = 0 := by
  simp [physicalSYKHamiltonian, Matrix.trace_sum, Matrix.trace_smul, physical_syk_operator_traceless]

def physicalSYKThermalDensity {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) (β t : ℝ) :
    SixBirdsQGGR.Density (Basis (Fin n) × Basis (Fin n)) :=
  physicalThermalDensity (physicalSYKHamiltonian J Jhat g) (physical_syk_hermitian J Jhat g)
    (physical_syk_traceless J Jhat g) β t

theorem physical_syk_thermal_normalization {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (β t : ℝ) : (2 : ℝ)^(n+m) ≤ physicalTFDNormSq (physicalThermalAmplitude (physicalSYKHamiltonian J Jhat g) β t) := by
  have h := physical_thermal_normalization_ge_dimension (physicalSYKHamiltonian J Jhat g)
    (physical_syk_hermitian J Jhat g) (physical_syk_traceless J Jhat g) β t
  simpa [PhysicalSYKBasis, Basis, Qubit, Fintype.card_pi, pow_add] using h

#print axioms majorana_support_trace_zero
#print axioms majorana_support_card
#print axioms majorana_support_trace_orthogonal
#print axioms physical_syk_operator_hermitian
#print axioms physical_syk_operator_traceless
#print axioms physical_syk_operator_square
#print axioms physical_syk_operator_trace_pair
#print axioms physical_syk_gaussian_draw
#print axioms physical_syk_total_variance
#print axioms physical_syk_hermitian
#print axioms physical_syk_traceless
#print axioms physicalSYKThermalDensity
#print axioms physical_syk_thermal_normalization

end SixBirdsBH.Replica
