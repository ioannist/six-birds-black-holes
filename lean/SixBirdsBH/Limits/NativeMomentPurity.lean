import SixBirdsBH.Limits.NativeMomentRepresentation
import SixBirdsBH.Limits.UniformPurity.Observable
import SixBirdsBH.Limits.UniformPurity.Cut
import SixBirdsBH.Limits.NativeCliffordFixed
import SixBirdsBH.Limits.UniformPurity.Original

/-!
Source candidate only; no compiler receipt is asserted.

The actual all-complex Pauli moment can be polarized before evaluating matrix
units. This earns its full operator-valued diagonal tensor average directly,
without a full fixed-space classification or a supplied twirl identity.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker RealInnerProductSpace ComplexOrder

namespace SixBirdsBH.Limits.NativeMomentPurity

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open NativeMomentRepresentation UniformPurity
open SixBirdsBH.Recovery SixBirdsBH.Prediction

section Swap

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Literal copy swap on the two physical copies. -/
def fullSwapMatrix : CMatrix (I × I) (I × I) :=
  fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

theorem fullSwapMatrix_hermitian :
    (fullSwapMatrix (I := I))ᴴ = fullSwapMatrix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [fullSwapMatrix, Matrix.conjTranspose_apply, and_comm, eq_comm]

def fullSwap : HS.HermitianSpace (I × I) :=
  ofMatrix fullSwapMatrix fullSwapMatrix_hermitian

def identityObservable : HS.HermitianSpace (I × I) :=
  ofMatrix 1 (by simp)

@[simp] theorem toMatrix_fullSwap :
    HS.toMatrix (fullSwap (I := I)) = fullSwapMatrix := rfl

@[simp] theorem toMatrix_identityObservable :
    HS.toMatrix (identityObservable (I := I)) = 1 := rfl

theorem toMatrix_sub (v w : HS.HermitianSpace I) :
    HS.toMatrix (v - w) = HS.toMatrix v - HS.toMatrix w := rfl

theorem toMatrix_sum {α : Type*} (s : Finset α) (f : α → HS.HermitianSpace I) :
    HS.toMatrix (∑ a ∈ s, f a) = ∑ a ∈ s, HS.toMatrix (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp only [Finset.sum_insert ha, HS.toMatrix_add, ih]

theorem fullSwapMatrix_mul_apply (M : CMatrix (I × I) (I × I))
    (i j k l : I) : (fullSwapMatrix (I := I) * M) (i,j) (k,l) = M (j,i) (k,l) := by
  simp [Matrix.mul_apply, fullSwapMatrix, Fintype.sum_prod_type, ite_and]

theorem mul_fullSwapMatrix_apply (M : CMatrix (I × I) (I × I))
    (i j k l : I) : (M * fullSwapMatrix (I := I)) (i,j) (k,l) = M (i,j) (l,k) := by
  simp [Matrix.mul_apply, fullSwapMatrix, Fintype.sum_prod_type, ite_and]

theorem fullSwapMatrix_commutes (U : CMatrix I I) :
    fullSwapMatrix * (U ⊗ₖ U) = (U ⊗ₖ U) * fullSwapMatrix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [fullSwapMatrix_mul_apply, mul_fullSwapMatrix_apply]
  simp only [Matrix.kronecker_apply]
  ring

theorem twoCopyAction_identity (U : CMatrix I I) (hU : IsEncoding U) :
    twoCopyAction U hU identityObservable = identityObservable := by
  apply HS.toMatrix_injective
  rw [toMatrix_twoCopyAction, toMatrix_identityObservable, Matrix.mul_one]
  have hi := square_isometry_adjoint (U ⊗ₖ U) (local_product_isometry U U hU hU)
  simpa only [IsEncoding, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose] using hi

theorem twoCopyAction_fullSwap (U : CMatrix I I) (hU : IsEncoding U) :
    twoCopyAction U hU fullSwap = fullSwap := by
  apply HS.toMatrix_injective
  rw [toMatrix_twoCopyAction, toMatrix_fullSwap, ← fullSwapMatrix_commutes,
    Matrix.mul_assoc]
  have hi : (U ⊗ₖ U) * (Uᴴ ⊗ₖ Uᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp hU,
      Matrix.one_kronecker_one]
  rw [hi, Matrix.mul_one]

end Swap

section ActualFiniteCliffordAverage

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The existing actual Clifford representative, fixed independently of input. -/
def channelUnitary (C : PhysicalNormalizerChannel W) : CMatrix (Basis W) (Basis W) :=
  cliffordCircuitMatrix (channelWord C)

theorem channelUnitary_isometry (C : PhysicalNormalizerChannel W) :
    IsEncoding (channelUnitary C) := (cliffordCircuit_isClifford _).1

theorem channelUnitary_apply (C : PhysicalNormalizerChannel W)
    (M : CMatrix (Basis W) (Basis W)) :
    C.val M = channelUnitary C * M * (channelUnitary C)ᴴ := by
  have h := congrArg (fun D : PhysicalNormalizerChannel W => D.val M) (channelWord_channel C)
  exact h.symm

theorem channel_add (C : PhysicalNormalizerChannel W)
    (M N : CMatrix (Basis W) (Basis W)) : C.val (M + N) = C.val M + C.val N := by
  simp only [channelUnitary_apply, Matrix.mul_add, Matrix.add_mul]

def crossMoment (M N P : CMatrix (Basis W) (Basis W)) : ℂ :=
  ∑ C : PhysicalNormalizerChannel W, ((uniformChannelLaw (W := W)).mass C : ℂ) *
    Matrix.trace (P * C.val M) * Matrix.trace (P * C.val N)

theorem squaredMoment_add (M N P : CMatrix (Basis W) (Basis W)) :
    squaredMoment (M + N) P = squaredMoment M P + 2 * crossMoment M N P +
      squaredMoment N P := by
  have hlinear (C : PhysicalNormalizerChannel W) :
      Matrix.trace (P * C.val (M + N)) =
        Matrix.trace (P * C.val M) + Matrix.trace (P * C.val N) := by
    rw [channel_add, Matrix.mul_add, Matrix.trace_add]
  unfold squaredMoment crossMoment
  simp_rw [hlinear]
  calc
    _ = ∑ C : PhysicalNormalizerChannel W,
        ((((uniformChannelLaw (W := W)).mass C : ℂ) * Matrix.trace (P * C.val M) ^ 2 +
          2 * (((uniformChannelLaw (W := W)).mass C : ℂ) *
            Matrix.trace (P * C.val M) * Matrix.trace (P * C.val N))) +
          ((uniformChannelLaw (W := W)).mass C : ℂ) * Matrix.trace (P * C.val N) ^ 2) := by
      apply Finset.sum_congr rfl
      intro C _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Polarize the OWNED all-complex moment theorem. No new moment is supplied. -/
theorem complex_actual_pauli_crossMoment
    (M N : CMatrix (Basis W) (Basis W)) (p : Pauli W)
    (hp : p.matrixᴴ = p.matrix) (hn : p.binary ≠ 0) :
    crossMoment M N p.matrix =
      ((Fintype.card (Basis W) : ℂ) * Matrix.trace (M * N) -
        Matrix.trace M * Matrix.trace N) / ((Fintype.card (Basis W) : ℂ) ^ 2 - 1) := by
  have h := squaredMoment_add M N p.matrix
  rw [complex_actual_pauli_coefficient (M + N) p hp hn,
    complex_actual_pauli_coefficient M p hp hn,
    complex_actual_pauli_coefficient N p hp hn] at h
  have htrace : Matrix.trace ((M + N) * (M + N)) =
      Matrix.trace (M * M) + 2 * Matrix.trace (M * N) + Matrix.trace (N * N) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    rw [Matrix.trace_mul_comm N M]
    ring
  rw [htrace, Matrix.trace_add] at h
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination -h / 2

/-- Actual inverse-conjugated observable, with its representative paid above. -/
def pulledObservable (C : PhysicalNormalizerChannel W)
    (P : CMatrix (Basis W) (Basis W)) : CMatrix (Basis W) (Basis W) :=
  (channelUnitary C)ᴴ * P * channelUnitary C

theorem pulledObservable_pairing (C : PhysicalNormalizerChannel W)
    (P M : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (P * C.val M) = Matrix.trace (pulledObservable C P * M) := by
  rw [channelUnitary_apply]
  calc
    _ = Matrix.trace ((P * channelUnitary C * M) * (channelUnitary C)ᴴ) := by
      congr 1
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((channelUnitary C)ᴴ * (P * channelUnitary C * M)) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [pulledObservable, Matrix.mul_assoc]

theorem pulledObservable_single (C : PhysicalNormalizerChannel W)
    (P : CMatrix (Basis W) (Basis W)) (i k : Basis W) :
    Matrix.trace (P * C.val (Matrix.single k i 1)) = pulledObservable C P i k := by
  rw [pulledObservable_pairing, Matrix.trace_mul_comm, Matrix.trace_single_mul]
  simp

/-- Finite operator average under the actual uniform physical channel law. -/
def cliffordPairMatrix (P : CMatrix (Basis W) (Basis W)) :
    CMatrix (Basis W × Basis W) (Basis W × Basis W) :=
  ∑ C : PhysicalNormalizerChannel W, ((uniformChannelLaw (W := W)).mass C : ℂ) •
    (pulledObservable C P ⊗ₖ pulledObservable C P)

theorem cliffordPairMatrix_entry (P : CMatrix (Basis W) (Basis W))
    (i j k l : Basis W) :
    cliffordPairMatrix P (i,j) (k,l) =
      crossMoment (Matrix.single k i 1) (Matrix.single l j 1) P := by
  simp only [cliffordPairMatrix, crossMoment, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, smul_eq_mul, pulledObservable_single]
  apply Finset.sum_congr rfl
  intro C _
  ring

theorem trace_single (i k : Basis W) :
    Matrix.trace (Matrix.single k i (1 : ℂ)) = if k = i then 1 else 0 := by
  by_cases h : k = i
  · subst k
    simp
  · simp [h]

/-- The missing operator-valued hinge: an ACTUAL finite average is computed
from accepted scalar moments, using matrix-unit polarization. -/
theorem cliffordPairMatrix_noncentral (p : Pauli W)
    (hp : p.matrixᴴ = p.matrix) (hn : p.binary ≠ 0) :
    cliffordPairMatrix p.matrix =
      ((Fintype.card (Basis W) : ℂ) ^ 2 - 1)⁻¹ •
        ((Fintype.card (Basis W) : ℂ) • fullSwapMatrix - 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [cliffordPairMatrix_entry, complex_actual_pauli_crossMoment _ _ p hp hn]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    fullSwapMatrix, Matrix.one_apply, Prod.mk.injEq]
  rw [Matrix.trace_single_mul, trace_single, trace_single]
  simp only [one_smul, Matrix.single_apply]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;>
    by_cases h3 : i = k <;> by_cases h4 : j = l <;>
    simp [h1, h2, h3, h4, eq_comm, div_eq_mul_inv, mul_comm]

/-- Exact Hermitian tensor-square input; no density/rank assumption is used. -/
def pairObservable (P : CMatrix (Basis W) (Basis W)) (hP : Pᴴ = P) : MomentSpace W :=
  ofMatrix (P ⊗ₖ P) (by rw [Matrix.conjTranspose_kronecker, hP])

@[simp] theorem toMatrix_pairObservable (P : CMatrix (Basis W) (Basis W))
    (hP : Pᴴ = P) : HS.toMatrix (pairObservable P hP) = P ⊗ₖ P := rfl

/-- The same finite average on the actual HS Hermitian carrier. -/
def cliffordPullbackAverage (v : MomentSpace W) : MomentSpace W :=
  ∑ C : PhysicalNormalizerChannel W, (uniformChannelLaw (W := W)).mass C •
    (twoCopyAction (channelUnitary C) (channelUnitary_isometry C)).symm v

theorem toMatrix_cliffordPullbackAverage_pair
    (P : CMatrix (Basis W) (Basis W)) (hP : Pᴴ = P) :
    HS.toMatrix (cliffordPullbackAverage (pairObservable P hP)) = cliffordPairMatrix P := by
  rw [cliffordPullbackAverage, toMatrix_sum]
  unfold cliffordPairMatrix
  apply Finset.sum_congr rfl
  intro C _
  rw [HS.toMatrix_smul, twoCopyAction_symm, toMatrix_twoCopyAction,
    toMatrix_pairObservable, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext x y
  simp only [Matrix.smul_apply, pulledObservable, Complex.real_smul, smul_eq_mul]

/-- Explicit invariant vector computed by the actual finite operator average. -/
def pairInvariant : MomentSpace W :=
  ((Fintype.card (Basis W) : ℝ) ^ 2 - 1)⁻¹ •
    ((Fintype.card (Basis W) : ℝ) • fullSwap - identityObservable)

theorem toMatrix_pairInvariant :
    HS.toMatrix (pairInvariant (W := W)) =
      ((Fintype.card (Basis W) : ℂ) ^ 2 - 1)⁻¹ •
        ((Fintype.card (Basis W) : ℂ) • fullSwapMatrix - 1) := by
  simp only [pairInvariant, HS.toMatrix_smul, toMatrix_sub,
    toMatrix_fullSwap, toMatrix_identityObservable]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  rfl

/-- HS readout of the earned operator-valued average, ready for the native
projection characterization. -/
theorem cliffordPullbackAverage_noncentral (p : Pauli W)
    (hp : p.matrixᴴ = p.matrix) (hn : p.binary ≠ 0) :
    cliffordPullbackAverage (pairObservable p.matrix hp) = pairInvariant (W := W) := by
  apply HS.toMatrix_injective
  rw [toMatrix_cliffordPullbackAverage_pair, cliffordPairMatrix_noncentral p hp hn,
    toMatrix_pairInvariant]

theorem pairInvariant_fixed (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U) :
    twoCopyAction U hU (pairInvariant (W := W)) = pairInvariant := by
  simp only [pairInvariant, map_smul, map_sub, twoCopyAction_fullSwap,
    twoCopyAction_identity]

/-- Physical swap readout, proved entrywise on the literal copy permutation. -/
theorem fullSwap_trace_pair (M N : CMatrix (Basis W) (Basis W)) :
    Matrix.trace (fullSwapMatrix * (M ⊗ₖ N)) = Matrix.trace (M * N) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    fullSwapMatrix_mul_apply]
  simp only [Matrix.kronecker_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

theorem pairObservable_inner (P M : CMatrix (Basis W) (Basis W))
    (hP : Pᴴ = P) (hM : Mᴴ = M) :
    inner ℝ (pairObservable P hP) (pairObservable M hM) =
      (Matrix.trace (P * M)).re ^ 2 := by
  rw [HS.inner_eq_trace, toMatrix_pairObservable, toMatrix_pairObservable,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  rw [← hermitian_trace_product_real P M hP hM]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

theorem identityObservable_density_pair (ρ : Density (Basis W)) :
    inner ℝ identityObservable
      (pairObservable ρ.matrix ρ.positive.isHermitian.eq) = 1 := by
  rw [HS.inner_eq_trace, toMatrix_identityObservable, toMatrix_pairObservable,
    Matrix.one_mul, Matrix.trace_kronecker, ρ.trace_one]
  norm_num

theorem fullSwap_density_pair (ρ : Density (Basis W)) :
    inner ℝ fullSwap
      (pairObservable ρ.matrix ρ.positive.isHermitian.eq) = purity ρ := by
  rw [HS.inner_eq_trace, toMatrix_fullSwap, toMatrix_pairObservable,
    fullSwap_trace_pair]
  rfl

theorem pairInvariant_density_pair (ρ : Density (Basis W)) :
    inner ℝ (pairInvariant (W := W))
      (pairObservable ρ.matrix ρ.positive.isHermitian.eq) =
      ((Fintype.card (Basis W) : ℝ) * purity ρ - 1) /
        ((Fintype.card (Basis W) : ℝ) ^ 2 - 1) := by
  rw [pairInvariant, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, fullSwap_density_pair, identityObservable_density_pair]
  exact (div_eq_inv_mul _ _).symm

theorem cliffordPullbackAverage_smul (c : ℝ) (v : MomentSpace W) :
    cliffordPullbackAverage (c • v) = c • cliffordPullbackAverage v := by
  unfold cliffordPullbackAverage
  simp only [map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro C _
  exact smul_comm _ _ _

theorem cliffordPullbackAverage_sum {α : Type*} (s : Finset α)
    (f : α → MomentSpace W) :
    cliffordPullbackAverage (∑ a ∈ s, f a) =
      ∑ a ∈ s, cliffordPullbackAverage (f a) := by
  unfold cliffordPullbackAverage
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem cliffordPullbackAverage_identity :
    cliffordPullbackAverage (identityObservable (I := Basis W)) = identityObservable := by
  simp only [cliffordPullbackAverage, twoCopyAction_symm, twoCopyAction_identity]
  rw [← Finset.sum_smul, (uniformChannelLaw (W := W)).total, one_smul]

end ActualFiniteCliffordAverage

section ActualCutObservable

variable {W R H : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- Actual partial-swap observable in its finite Pauli expansion. Its physical
purity readout is proved below through the actual cut marginal. -/
def partialSwapObservable (cut : W ≃ R ⊕ H) : MomentSpace W :=
  (Fintype.card (Basis R) : ℝ)⁻¹ •
    ∑ s : R → Fin 4, pairObservable (cutObservablePauli cut s).matrix
      (cutObservable_hermitian cut s)

def cutInvariant (cut : W ≃ R ⊕ H) : MomentSpace W :=
  (Fintype.card (Basis R) : ℝ)⁻¹ •
    (identityObservable + ((Fintype.card (Basis R) : ℝ) ^ 2 - 1) • pairInvariant)

theorem cutObservable_zero (cut : W ≃ R ⊕ H) :
    (cutObservablePauli cut (fun _ => 0)).matrix = 1 := by
  apply relocate_injective (cutBasisEquiv cut)
  rw [cutObservable_matrix, pauli_tensor_zero, Matrix.one_kronecker_one, relocate_one]

theorem pairObservable_cut_zero (cut : W ≃ R ⊕ H) :
    pairObservable (cutObservablePauli cut (fun _ => 0)).matrix
      (cutObservable_hermitian cut _) = identityObservable := by
  apply HS.toMatrix_injective
  rw [toMatrix_pairObservable, cutObservable_zero, Matrix.one_kronecker_one,
    toMatrix_identityObservable]

/-- Exact computed finite Clifford average of the actual cut observable.
No full operator twirl or fixed-space identity is a premise. -/
theorem cliffordPullbackAverage_partialSwap (cut : W ≃ R ⊕ H) :
    cliffordPullbackAverage (partialSwapObservable cut) = cutInvariant cut := by
  classical
  have hpoint (s : R → Fin 4) :
      cliffordPullbackAverage (pairObservable (cutObservablePauli cut s).matrix
        (cutObservable_hermitian cut s)) =
      if s = (fun _ => 0) then identityObservable else pairInvariant := by
    by_cases hs : s = (fun _ => 0)
    · subst s
      rw [pairObservable_cut_zero, cliffordPullbackAverage_identity, if_pos rfl]
    · rw [if_neg hs]
      exact cliffordPullbackAverage_noncentral _ (cutObservable_hermitian cut s)
        (cutObservable_noncentral cut s hs)
  rw [partialSwapObservable, cliffordPullbackAverage_smul,
    cliffordPullbackAverage_sum]
  simp_rw [hpoint]
  unfold cutInvariant
  congr 1
  have hsplit (s : R → Fin 4) :
      (if s = (fun _ => 0) then (identityObservable : MomentSpace W) else pairInvariant) =
      pairInvariant + (if s = (fun _ => 0) then identityObservable - pairInvariant else 0) := by
    by_cases hs : s = (fun _ => 0) <;> simp [hs]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Nat.cast_smul_eq_nsmul ℝ, tensor_label_card, Nat.cast_pow]
  module

theorem cut_trace_return (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) (s : R → Fin 4) :
    Matrix.trace (pauliTensor s * ((ρ.reindex (cutBasisEquiv cut)).marginalRight).matrix) =
      Matrix.trace ((cutObservablePauli cut s).matrix * ρ.matrix) := by
  rw [← left_effect_trace, ← cutObservable_matrix cut s]
  change Matrix.trace (relocate (cutBasisEquiv cut) (cutObservablePauli cut s).matrix *
    relocate (cutBasisEquiv cut) ρ.matrix) = _
  rw [← relocate_mul, relocate_trace]

/-- Exact original marginal-purity readout of the constructed HS partial swap. -/
theorem partialSwapObservable_density_pair (cut : W ≃ R ⊕ H)
    (ρ : Density (Basis W)) :
    inner ℝ (partialSwapObservable cut)
      (pairObservable ρ.matrix ρ.positive.isHermitian.eq) =
      purity ((ρ.reindex (cutBasisEquiv cut)).marginalRight) := by
  rw [partialSwapObservable, real_inner_smul_left, sum_inner]
  simp_rw [pairObservable_inner, ← cut_trace_return cut ρ]
  rw [density_pauli_parseval]
  rw [← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero (α := Basis R)

theorem cutInvariant_density_pair (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) :
    inner ℝ (cutInvariant cut) (pairObservable ρ.matrix ρ.positive.isHermitian.eq) =
      (Fintype.card (Basis R) : ℝ)⁻¹ *
        (1 + ((Fintype.card (Basis R) : ℝ) ^ 2 - 1) *
          (((Fintype.card (Basis W) : ℝ) * purity ρ - 1) /
            ((Fintype.card (Basis W) : ℝ) ^ 2 - 1))) := by
  rw [cutInvariant, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    identityObservable_density_pair, pairInvariant_density_pair]

theorem cutInvariant_fixed (cut : W ≃ R ⊕ H)
    (U : CMatrix (Basis W) (Basis W)) (hU : IsEncoding U) :
    twoCopyAction U hU (cutInvariant cut) = cutInvariant cut := by
  simp only [cutInvariant, map_smul, map_add, twoCopyAction_identity, pairInvariant_fixed]

/-- Exact dimension product, retaining the physical cut chart. -/
theorem cut_dimension_mul (cut : W ≃ R ⊕ H) :
    (Fintype.card (Basis W) : ℝ) =
      (Fintype.card (Basis R) : ℝ) * (Fintype.card (Basis H) : ℝ) := by
  have h := Fintype.card_congr (cutBasisEquiv cut)
  simp only [Fintype.card_prod] at h
  exact_mod_cast h

end ActualCutObservable

section PurityArithmetic

/-- The actual projected/averaged purity expression at input purity 1/r.
Only physical dimensions and input purity enter this arithmetic function. -/
def invariantPurity (a b r : ℝ) : ℝ :=
  (a * (b ^ 2 - 1) + (b / r) * (a ^ 2 - 1)) / (a ^ 2 * b ^ 2 - 1)

theorem invariantPurity_eq_coefficient (a b r : ℝ) (ha : a ≠ 0)
    (hr : r ≠ 0) (hd : a ^ 2 * b ^ 2 - 1 ≠ 0) :
    a⁻¹ * (1 + (a ^ 2 - 1) * ((a * b / r - 1) / ((a * b) ^ 2 - 1))) =
      invariantPurity a b r := by
  unfold invariantPurity
  have hd' : (a * b) ^ 2 - 1 ≠ 0 := by simpa only [mul_pow] using hd
  field_simp [ha, hr, hd, hd']
  ring

theorem invariantPurity_sub_baseline (a b r : ℝ) (hb : b ≠ 0)
    (hr : r ≠ 0) (hd : a ^ 2 * b ^ 2 - 1 ≠ 0) :
    invariantPurity a b r - 1 / (b * r) =
      (b ^ 2 - 1) * (a - 1 / (b * r)) / (a ^ 2 * b ^ 2 - 1) := by
  unfold invariantPurity
  field_simp [hb, hr, hd]
  ring

/-- Baseline subtraction is earned by algebra; b=1 is included without
dividing by b^2-1. -/
theorem invariantPurity_excess_bounds (a b r : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r) (hd : 1 < a * b) :
    0 ≤ invariantPurity a b r - 1 / (b * r) ∧
      invariantPurity a b r - 1 / (b * r) ≤ 1 / a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hbr : 1 ≤ b * r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr)]
  have hden : 0 < a ^ 2 * b ^ 2 - 1 := by nlinarith [sq_nonneg (a * b - 1)]
  have hbase : 0 ≤ 1 / (b * r) := le_of_lt (one_div_pos.mpr (mul_pos hb0 hr0))
  have hbase1 : 1 / (b * r) ≤ 1 := (div_le_one (mul_pos hb0 hr0)).mpr hbr
  have hb2 : 0 ≤ b ^ 2 - 1 := by nlinarith
  have ha2 : 1 ≤ a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  rw [invariantPurity_sub_baseline a b r (ne_of_gt hb0) (ne_of_gt hr0) (ne_of_gt hden)]
  constructor
  · exact div_nonneg (mul_nonneg hb2 (by linarith)) hden.le
  · apply (div_le_iff₀ hden).mpr
    apply (mul_le_mul_iff_right₀ ha0).mp
    have hcancel : a * (1 / a * (a ^ 2 * b ^ 2 - 1)) = a ^ 2 * b ^ 2 - 1 := by
      field_simp [ne_of_gt ha0]
    rw [hcancel]
    nlinarith [mul_nonneg (mul_nonneg ha0.le hbase) hb2]

end PurityArithmetic

section RankRReadout

variable {W R H : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- Rank-r input preparation is the only state specialization. The value is
computed from the actual finite Clifford operator average above. -/
theorem cutInvariant_rankr_mean (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (r : ℝ) (hr : 0 < r) (hρ : purity ρ = 1 / r) :
    inner ℝ (cutInvariant cut) (pairObservable ρ.matrix ρ.positive.isHermitian.eq) =
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r := by
  have ha : (Fintype.card (Basis R) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hD : 1 < (Fintype.card (Basis W) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Basis W)
  rw [cut_dimension_mul cut] at hD
  have hden : (Fintype.card (Basis R) : ℝ) ^ 2 *
      (Fintype.card (Basis H) : ℝ) ^ 2 - 1 ≠ 0 := by
    nlinarith [sq_nonneg ((Fintype.card (Basis R) : ℝ) *
      (Fintype.card (Basis H) : ℝ) - 1)]
  rw [cutInvariant_density_pair, hρ, cut_dimension_mul cut]
  simpa only [mul_one_div] using invariantPurity_eq_coefficient
    (Fintype.card (Basis R)) (Fintype.card (Basis H)) r ha (ne_of_gt hr) hden

theorem cutInvariant_rankr_excess (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (r : ℝ) (hr : 1 ≤ r) (hρ : purity ρ = 1 / r) :
    0 ≤ inner ℝ (cutInvariant cut) (pairObservable ρ.matrix ρ.positive.isHermitian.eq) -
        1 / ((Fintype.card (Basis H) : ℝ) * r) ∧
      inner ℝ (cutInvariant cut) (pairObservable ρ.matrix ρ.positive.isHermitian.eq) -
        1 / ((Fintype.card (Basis H) : ℝ) * r) ≤ 1 / (Fintype.card (Basis R) : ℝ) := by
  rw [cutInvariant_rankr_mean cut ρ r (lt_of_lt_of_le zero_lt_one hr) hρ]
  have ha : 1 ≤ (Fintype.card (Basis R) : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := Basis R)))
  have hb : 1 ≤ (Fintype.card (Basis H) : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := Basis H)))
  have hD : 1 < (Fintype.card (Basis W) : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := Basis W)
  rw [cut_dimension_mul cut] at hD
  exact invariantPurity_excess_bounds _ _ _ ha hb hr hD

end RankRReadout

section NativeProjection

variable {W R H : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]

/-- Finite actual Clifford averaging leaves every native-fixed test pairing
unchanged. Clifford invariance is DERIVED by the exact native-word compiler. -/
theorem cliffordPullbackAverage_inner_fixed (v : MomentSpace W) {z : MomentSpace W}
    (hz : z ∈ nativeFixed (W := W)) :
    inner ℝ (cliffordPullbackAverage v) z = inner ℝ v z := by
  have hpoint (C : PhysicalNormalizerChannel W) :
      inner ℝ ((twoCopyAction (channelUnitary C) (channelUnitary_isometry C)).symm v) z =
        inner ℝ v z := by
    rw [(twoCopyAction (channelUnitary C) (channelUnitary_isometry C)).symm.inner_map_eq_flip]
    simp only [LinearIsometryEquiv.symm_symm]
    rw [show twoCopyAction (channelUnitary C) (channelUnitary_isometry C) z = z from
      NativeCliffordFixed.nativeFixed_channelUnitary_fixed hz C]
  rw [cliffordPullbackAverage, sum_inner]
  simp_rw [real_inner_smul_left, hpoint]
  rw [← Finset.sum_mul, (uniformChannelLaw (W := W)).total, one_mul]

/-- Exact native projection of each noncentral Hermitian Pauli tensor square.
No full invariant-space identification is used. -/
theorem nativeProjection_noncentral (p : Pauli W)
    (hp : p.matrixᴴ = p.matrix) (hn : p.binary ≠ 0) :
    nativeProjection (pairObservable p.matrix hp) = pairInvariant (W := W) := by
  change (nativeFixed (W := W)).starProjection (pairObservable p.matrix hp) = _
  apply (nativeFixed (W := W)).eq_starProjection_of_mem_of_inner_eq_zero
  · change ∀ g, letterAction g (pairInvariant (W := W)) = pairInvariant
    intro g
    exact pairInvariant_fixed g.matrix g.isometry
  · intro z hz
    rw [inner_sub_left, ← cliffordPullbackAverage_noncentral p hp hn]
    exact sub_eq_zero.mpr (cliffordPullbackAverage_inner_fixed _ hz).symm

/-- Exact ACTUAL native projection of the physical cut partial swap. -/
theorem nativeProjection_partialSwap (cut : W ≃ R ⊕ H) :
    nativeProjection (partialSwapObservable cut) = cutInvariant cut := by
  change (nativeFixed (W := W)).starProjection (partialSwapObservable cut) = _
  apply (nativeFixed (W := W)).eq_starProjection_of_mem_of_inner_eq_zero
  · change ∀ g, letterAction g (cutInvariant cut) = cutInvariant cut
    intro g
    exact cutInvariant_fixed cut g.matrix g.isometry
  · intro z hz
    rw [inner_sub_left, ← cliffordPullbackAverage_partialSwap cut]
    exact sub_eq_zero.mpr (cliffordPullbackAverage_inner_fixed _ hz).symm

/-- Return the projected source to the ORIGINAL marginal-purity observable. -/
theorem native_projected_cut_pair (cut : W ≃ R ⊕ H) (ρ : Density (Basis W)) :
    inner ℝ (partialSwapObservable cut)
      (nativeProjection (pairObservable ρ.matrix ρ.positive.isHermitian.eq)) =
      inner ℝ (cutInvariant cut) (pairObservable ρ.matrix ρ.positive.isHermitian.eq) := by
  calc
    _ = inner ℝ (nativeProjection (partialSwapObservable cut))
        (pairObservable ρ.matrix ρ.positive.isHermitian.eq) :=
      ((nativeFixed (W := W)).inner_starProjection_left_eq_right _ _).symm
    _ = _ := by rw [nativeProjection_partialSwap]

/-- Exact native invariant rank-r purity value, with the actual native
projector constructed from the literal H/S/T/CX letters. -/
theorem native_projected_rankr_mean (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (r : ℝ) (hr : 0 < r) (hρ : purity ρ = 1 / r) :
    inner ℝ (partialSwapObservable cut)
      (nativeProjection (pairObservable ρ.matrix ρ.positive.isHermitian.eq)) =
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) r := by
  rw [native_projected_cut_pair]
  exact cutInvariant_rankr_mean cut ρ r hr hρ

/-- The baseline-subtracted invariant source value lies between zero and 1/a.
The state preparation identity is an explicit physical purity, not a supplied
moment, mixing, or projected-value premise. -/
theorem native_projected_rankr_excess (cut : W ≃ R ⊕ H) (ρ : Density (Basis W))
    (r : ℝ) (hr : 1 ≤ r) (hρ : purity ρ = 1 / r) :
    0 ≤ inner ℝ (partialSwapObservable cut)
        (nativeProjection (pairObservable ρ.matrix ρ.positive.isHermitian.eq)) -
        1 / ((Fintype.card (Basis H) : ℝ) * r) ∧
      inner ℝ (partialSwapObservable cut)
        (nativeProjection (pairObservable ρ.matrix ρ.positive.isHermitian.eq)) -
        1 / ((Fintype.card (Basis H) : ℝ) * r) ≤ 1 / (Fintype.card (Basis R) : ℝ) := by
  rw [native_projected_cut_pair]
  exact cutInvariant_rankr_excess cut ρ r hr hρ

end NativeProjection

section ActualConditionedPreparation

variable {D F Z R H : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Nonempty (ClassicalWires D F Z)]

/-- Original conditioned classical preparation: r=1 is DERIVED from its
actual pure source constructor, with no purity premise. -/
theorem native_classical_conditioned_mean
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (d : D → Bool) (f : F → Bool) :
    inner ℝ (partialSwapObservable cut)
      (nativeProjection (pairObservable
        (classicalScheduleInitial (Z := Z) d f).marginalRight.matrix
        (classicalScheduleInitial (Z := Z) d f).marginalRight.positive.isHermitian.eq)) =
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H)) 1 := by
  apply native_projected_rankr_mean cut _ 1 (by norm_num)
  simpa using classical_original_physical_purity (Z := Z) d f

/-- Original conditioned quantum preparation: r=2^m is DERIVED while the
actual diary reference remains the inaccessible purification. -/
theorem native_quantum_conditioned_mean
    (cut : ClassicalWires D F Z ≃ R ⊕ H) (f : F → Bool) :
    inner ℝ (partialSwapObservable cut)
      (nativeProjection (pairObservable
        (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight.matrix
        (quantumScheduleInitial (D := D) (Z := Z) f).marginalRight.positive.isHermitian.eq)) =
      invariantPurity (Fintype.card (Basis R)) (Fintype.card (Basis H))
        (Fintype.card (Basis D)) := by
  apply native_projected_rankr_mean cut _ (Fintype.card (Basis D))
  · exact_mod_cast Fintype.card_pos (α := Basis D)
  · simpa only [one_div] using quantum_original_physical_purity (D := D) (Z := Z) f

end ActualConditionedPreparation

#print axioms fullSwapMatrix_hermitian
#print axioms toMatrix_fullSwap
#print axioms toMatrix_identityObservable
#print axioms toMatrix_sub
#print axioms toMatrix_sum
#print axioms fullSwapMatrix_mul_apply
#print axioms mul_fullSwapMatrix_apply
#print axioms fullSwapMatrix_commutes
#print axioms twoCopyAction_identity
#print axioms twoCopyAction_fullSwap
#print axioms channelUnitary_isometry
#print axioms channelUnitary_apply
#print axioms channel_add
#print axioms squaredMoment_add
#print axioms complex_actual_pauli_crossMoment
#print axioms pulledObservable_pairing
#print axioms pulledObservable_single
#print axioms cliffordPairMatrix_entry
#print axioms trace_single
#print axioms cliffordPairMatrix_noncentral
#print axioms toMatrix_pairObservable
#print axioms toMatrix_cliffordPullbackAverage_pair
#print axioms toMatrix_pairInvariant
#print axioms cliffordPullbackAverage_noncentral
#print axioms pairInvariant_fixed
#print axioms fullSwap_trace_pair
#print axioms pairObservable_inner
#print axioms identityObservable_density_pair
#print axioms fullSwap_density_pair
#print axioms pairInvariant_density_pair
#print axioms cliffordPullbackAverage_smul
#print axioms cliffordPullbackAverage_sum
#print axioms cliffordPullbackAverage_identity
#print axioms cutObservable_zero
#print axioms pairObservable_cut_zero
#print axioms cliffordPullbackAverage_partialSwap
#print axioms cut_trace_return
#print axioms partialSwapObservable_density_pair
#print axioms cutInvariant_density_pair
#print axioms cutInvariant_fixed
#print axioms cut_dimension_mul
#print axioms invariantPurity_eq_coefficient
#print axioms invariantPurity_sub_baseline
#print axioms invariantPurity_excess_bounds
#print axioms cutInvariant_rankr_mean
#print axioms cutInvariant_rankr_excess
#print axioms cliffordPullbackAverage_inner_fixed
#print axioms nativeProjection_noncentral
#print axioms nativeProjection_partialSwap
#print axioms native_projected_cut_pair
#print axioms native_projected_rankr_mean
#print axioms native_projected_rankr_excess
#print axioms native_classical_conditioned_mean
#print axioms native_quantum_conditioned_mean

end SixBirdsBH.Limits.NativeMomentPurity
