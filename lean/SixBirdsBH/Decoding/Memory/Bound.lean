import SixBirdsBH.Decoding.Memory.Rank

/-! Exact all-N charged-memory bound. The same normalized reached state μ_x
on ONE common public-stage carrier H is used for every later address. Every
future response channel acts on H alone; any future-accessible correlated
partner, classical history/controller, saved input port or early-output
buffer must be included in H. The target is produced after the mandatory
post-data address/marker operation, including N=1. No gate/time/geometric,
approximate-recovery, per-input allocation or fresh-ancilla lower bound follows.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.Memory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {H : Type*} [Fintype H] [DecidableEq H]

def bitValue (b : Bool) : ℝ := if b then 1 else 0

theorem exact_response_pairwise_orthogonal {A : Type*}
    (μ : (A → Bool) → Density H) (E : A → CMatrix H H)
    (hp : ∀a,(E a).PosSemidef) (hc : ∀a,(1-E a).PosSemidef)
    (hr : ∀x a,(Matrix.trace (E a*(μ x).matrix)).re=bitValue (x a)) :
    ∀x y,x≠y → (μ x).matrix*(μ y).matrix=0 := by
  intro x y hxy
  have he : ∃a,x a≠y a := by
    by_contra hh
    push_neg at hh
    exact hxy (funext hh)
  obtain ⟨a,ha⟩ := he
  cases hx : x a <;> cases hy : y a
  · exact (ha (hx.trans hy.symm)).elim
  · exact exact_binary_effect_separation (E a) (hp a) (hc a) (μ x) (μ y)
      (by simpa [bitValue,hx] using hr x a) (by simpa [bitValue,hy] using hr y a)
  · have hh := exact_binary_effect_separation (E a) (hp a) (hc a) (μ y) (μ x)
      (by simpa [bitValue,hy] using hr y a) (by simpa [bitValue,hx] using hr x a)
    have ht := congrArg Matrix.conjTranspose hh
    simpa only [Matrix.conjTranspose_mul,(μ x).positive.isHermitian.eq,
      (μ y).positive.isHermitian.eq,Matrix.conjTranspose_zero] using ht
  · exact (ha (hx.trans hy.symm)).elim

/-- Actual finite effect probabilities, positivity and normalization earn the
exponential Hilbert-dimension bound. No support/dimension field is assumed. -/
theorem all_words_effect_memory_dimension (N : Nat)
    (μ : (Fin N → Bool) → Density H) (E : Fin N → CMatrix H H)
    (hp : ∀a,(E a).PosSemidef) (hc : ∀a,(1-E a).PosSemidef)
    (hr : ∀x a,(Matrix.trace (E a*(μ x).matrix)).re=bitValue (x a)) :
    2^N≤Fintype.card H := by
  have hh := orthogonal_density_cardinality μ (exact_response_pairwise_orthogonal μ E hp hc hr)
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hh

/-- Ordinary complete continuation channels supply the address effects by
actual Heisenberg pullback. The hidden Kraus index is not a free record. -/
theorem actual_CPTP_future_memory_dimension (N : Nat)
    {O : Type*} [Fintype O] [DecidableEq O]
    {K : Fin N → Type*} [∀a,Fintype (K a)]
    (μ : (Fin N → Bool) → Density H)
    (D : ∀a,KrausFamily H O (K a)) (M : Fin N → FinitePOVM O Bool)
    (hr : ∀x a,outcomeProbability (M a) true ((D a).apply (μ x))=bitValue (x a)) :
    2^N≤Fintype.card H := by
  apply all_words_effect_memory_dimension N μ
    (fun a => (pullbackPOVM (D a) (M a)).effect true)
    (fun a => (pullbackPOVM (D a) (M a)).positive true)
    (fun a => binary_complement_positive (pullbackPOVM (D a) (M a)))
  intro x a
  exact (pullback_probability (D a) (M a) true (μ x)).trans (hr x a)

/-- An actual fixed complete data-processing channel constructs the reached
memory states. It receives no future address argument or source-dependent advice. -/
theorem reachable_CPTP_memory_dimension (N : Nat)
    {PIndex O : Type*} [Fintype PIndex] [Fintype O] [DecidableEq O]
    {K : Fin N → Type*} [∀a,Fintype (K a)]
    (P : KrausFamily (Fin N → Bool) H PIndex)
    (D : ∀a,KrausFamily H O (K a)) (M : Fin N → FinitePOVM O Bool)
    (hr : ∀x a,outcomeProbability (M a) true
      ((D a).apply (P.apply (basisState x)))=bitValue (x a)) :
    2^N≤Fintype.card H :=
  actual_CPTP_future_memory_dimension N (fun x => P.apply (basisState x)) D M hr

/-- Public fixed q-qubit capacity. This is not a bound on fresh ancillas or
on the rank-one densities individually. -/
theorem qubit_capacity_lower_bound (N q : Nat)
    (μ : (Fin N → Bool) → Density (Fin q → Bool)) (E : Fin N → CMatrix (Fin q → Bool) (Fin q → Bool))
    (hp : ∀a,(E a).PosSemidef) (hc : ∀a,(1-E a).PosSemidef)
    (hr : ∀x a,(Matrix.trace (E a*(μ x).matrix)).re=bitValue (x a)) : N≤q := by
  have hh := all_words_effect_memory_dimension N μ E hp hc hr
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp hh

/-- Every classical branch/controller/history label is charged through its
own quantum summand; input-dependent layouts cannot use max branch size alone. -/
theorem hybrid_direct_sum_capacity (N : Nat) {C : Type*} [Fintype C] [DecidableEq C]
    (d : C → Nat)
    (μ : (Fin N → Bool) → Density (Σc,Fin (d c)))
    (E : Fin N → CMatrix (Σc,Fin (d c)) (Σc,Fin (d c)))
    (hp : ∀a,(E a).PosSemidef) (hc : ∀a,(1-E a).PosSemidef)
    (hr : ∀x a,(Matrix.trace (E a*(μ x).matrix)).re=bitValue (x a)) :
    2^N≤∑c,d c := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using
    all_words_effect_memory_dimension N μ E hp hc hr

#print axioms exact_response_pairwise_orthogonal
#print axioms all_words_effect_memory_dimension
#print axioms actual_CPTP_future_memory_dimension
#print axioms reachable_CPTP_memory_dimension
#print axioms qubit_capacity_lower_bound
#print axioms hybrid_direct_sum_capacity
end SixBirdsBH.Decoding.Memory
