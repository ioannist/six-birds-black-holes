import SixBirdsBH.Limits.NativeMomentRepresentation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
Quantitative transfer from an independent comparison energy gap to the actual
nonsymmetric finite uniform average. Source construction only; no compiler
receipt is asserted.

The inputs are orthogonal letter actions, their exact S=T^2 relation, a
comparison alphabet whose letters are original letters/inverses/identity,
and an independently meaningful comparison Dirichlet gap. The native
singular gap, exponential power bound, and ambient projector return are
conclusions. No purity tail, good event, desired source mixing, or probability
limit is an input.

The main carrier is real Hilbert space; `realify` admits complex unitary
actions on their underlying real Hilbert space. The literal checked native
two-copy HS action is specialized at the end. Actual higher balanced tensor
representations and the BHH literature gap remain separate applicability
obligations, not fields asserted by this module.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace SixBirdsBH.Limits.Hiddenness.NativeHighMomentCoercivity

open NativeMomentContraction

section FiniteEnergy

variable {ι E : Type*} [Fintype ι] [Nonempty ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : ι → E ≃ₗᵢ[ℝ] E)

/-- Ordered-pair energy, retaining all alphabet multiplicities. -/
def pairEnergy (v : E) : ℝ := ∑ i, ∑ j, ‖A i v - A j v‖ ^ 2

theorem pairEnergy_nonneg (v : E) : 0 ≤ pairEnergy A v := by
  exact Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg _))

/-- Exact singular-variance identity, without reversibility or laziness. -/
theorem pairEnergy_eq (v : E) :
    pairEnergy A v = 2 * (Fintype.card ι : ℝ)^2 *
      (‖v‖^2 - ‖average A v‖^2) := by
  have hinner : (∑ i, ∑ j, inner ℝ (A i v) (A j v)) =
      (Fintype.card ι : ℝ)^2 * ‖average A v‖^2 := by
    simp_rw [← inner_sum]
    rw [← sum_inner, sum_eq_card_smul_average A v,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  unfold pairEnergy
  simp only [norm_sub_sq_real, LinearIsometryEquiv.norm_map,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hinner]
  ring

/-- Both orientations of a pair occur. This avoids losing an extra factor
two when controlling arbitrary native letters through the T anchor. -/
theorem twice_pair_sq_le (i j : ι) (v : E) :
    2 * ‖A i v - A j v‖^2 ≤ pairEnergy A v := by
  classical
  by_cases hij : i = j
  · simpa [hij] using pairEnergy_nonneg A v
  have hrowi : ‖A i v - A j v‖^2 ≤ ∑ k, ‖A i v - A k v‖^2 :=
    Finset.single_le_sum (f := fun k => ‖A i v - A k v‖^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have hrowj : ‖A j v - A i v‖^2 ≤ ∑ k, ‖A j v - A k v‖^2 :=
    Finset.single_le_sum (f := fun k => ‖A j v - A k v‖^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hrows : (∑ k, ‖A i v - A k v‖^2) +
      (∑ k, ‖A j v - A k v‖^2) ≤ pairEnergy A v := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l => ∑ k, ‖A l v - A k v‖^2)
      (Finset.subset_univ ({i,j} : Finset ι))
      (fun l _ _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
    simpa [pairEnergy, hij] using h
  rw [norm_sub_rev (A j v) (A i v)] at hrowj
  linarith

/-- The exact algebraic relation supplies a displacement from pair energy. -/
theorem square_anchor_displacement (t s : ι)
    (hs : ∀ v, A s v = A t (A t v)) (v : E) :
    ‖A t v - v‖ = ‖A s v - A t v‖ := by
  have h : A s v - A t v = A t (A t v - v) := by
    rw [map_sub, hs]
  rw [h, LinearIsometryEquiv.norm_map]

/-- Every original letter is controlled; the distinguished labels need not
be distinct. A coincident S/T label simply forces that anchor to be fixed. -/
theorem letter_displacement_le_pairEnergy (t s : ι)
    (hs : ∀ v, A s v = A t (A t v)) (i : ι) (v : E) :
    ‖A i v - v‖^2 ≤ 2 * pairEnergy A v := by
  have htri : ‖A i v-v‖ ≤ ‖A i v-A t v‖+‖A t v-v‖ := by
    calc
      ‖A i v-v‖ = ‖(A i v-A t v)+(A t v-v)‖ := by congr 1; abel
      _ ≤ ‖A i v-A t v‖+‖A t v-v‖ := norm_add_le _ _
  have ht := square_anchor_displacement A t s hs v
  have hi := twice_pair_sq_le A i t v
  have hst := twice_pair_sq_le A s t v
  have hsum : ‖A i v - v‖ ≤ ‖A i v - A t v‖ + ‖A s v - A t v‖ := by
    simpa only [ht] using htri
  have hsq : ‖A i v - v‖^2 ≤
      2 * (‖A i v - A t v‖^2 + ‖A s v - A t v‖^2) := by
    have hsquared := pow_le_pow_left₀ (norm_nonneg (A i v-v)) hsum 2
    nlinarith [sq_nonneg (‖A i v - A t v‖ - ‖A s v - A t v‖)]
  linarith

theorem inverse_displacement_eq (i : ι) (v : E) :
    ‖(A i).symm v - v‖ = ‖A i v - v‖ := by
  calc
    ‖(A i).symm v - v‖ = ‖A i ((A i).symm v - v)‖ :=
      (LinearIsometryEquiv.norm_map (A i) _).symm
    _ = ‖v - A i v‖ := by rw [map_sub, (A i).apply_symm_apply]
    _ = ‖A i v - v‖ := norm_sub_rev _ _

/-- Comparison generators are literally original actions, inverses, or
identity. This is weaker than replacing the actual native sampling law. -/
def ComparisonLetters {J : Type*} (B : J → E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ j, B j = LinearIsometryEquiv.refl ℝ E ∨
    (∃ i, B j = A i) ∨ (∃ i, B j = (A i).symm)

theorem comparison_displacement_le_pairEnergy {J : Type*}
    (B : J → E ≃ₗᵢ[ℝ] E) (t s : ι)
    (hs : ∀ v, A s v = A t (A t v))
    (hletters : ComparisonLetters A B) (j : J) (v : E) :
    ‖B j v - v‖^2 ≤ 2 * pairEnergy A v := by
  rcases hletters j with h | ⟨i,h⟩ | ⟨i,h⟩
  · rw [h]
    simpa only [LinearIsometryEquiv.coe_refl, id_eq, sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pairEnergy_nonneg A v))
  · rw [h]
    exact letter_displacement_le_pairEnergy A t s hs i v
  · rw [h, inverse_displacement_eq]
    exact letter_displacement_le_pairEnergy A t s hs i v

end FiniteEnergy

section ComparisonGap

variable {ι J E : Type*} [Fintype ι] [Nonempty ι]
variable [Fintype J] [Nonempty J]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : ι → E ≃ₗᵢ[ℝ] E) (B : J → E ≃ₗᵢ[ℝ] E)

/-- Actual comparison Dirichlet energy. For a symmetric walk this is its
usual spectral-gap quadratic form. -/
def comparisonEnergy (v : E) : ℝ :=
  (Fintype.card J : ℝ)⁻¹ / 2 * ∑ j, ‖B j v - v‖^2

theorem comparisonEnergy_eq_inner (v : E) :
    comparisonEnergy B v = inner ℝ v (v - average B v) := by
  have hc : (Fintype.card J : ℝ) ≠ 0 := ne_of_gt (card_pos (ι := J))
  have hi : (∑ j, inner ℝ (B j v) v) =
      (Fintype.card J : ℝ) * inner ℝ (average B v) v := by
    rw [← sum_inner, sum_eq_card_smul_average B v, real_inner_smul_left]
  have he : (∑ j, ‖B j v-v‖^2) =
      2 * (Fintype.card J : ℝ) *
        (‖v‖^2 - inner ℝ (average B v) v) := by
    simp only [norm_sub_sq_real, LinearIsometryEquiv.norm_map,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hi]
    ring
  rw [comparisonEnergy, he, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v (average B v)]
  field_simp [hc]
  <;> ring

theorem comparisonEnergy_le_pairEnergy
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v) (v : E) :
    comparisonEnergy B v ≤ pairEnergy A v := by
  have hs : (∑ j, ‖B j v-v‖^2) ≤
      (Fintype.card J : ℝ) * (2 * pairEnergy A v) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun j _ => hcontrol j v))
  have hc : 0 < (Fintype.card J : ℝ) := card_pos (ι := J)
  have hm := mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (Fintype.card J : ℝ)⁻¹ / 2)
  calc
    comparisonEnergy B v ≤ (Fintype.card J : ℝ)⁻¹ / 2 *
        ((Fintype.card J : ℝ) * (2 * pairEnergy A v)) := hm
    _ = pairEnergy A v := by field_simp [ne_of_gt hc] <;> ring

/-- Quantitative singular bound constructed from the comparison gap. The
real square root also handles a zero residual space and oversized gaps. -/
def singularBound (_A : ι → E ≃ₗᵢ[ℝ] E) (γ : ℝ) : ℝ :=
  Real.sqrt (1 - γ / (2 * (Fintype.card ι : ℝ)^2))

theorem singularBound_nonneg (γ : ℝ) : 0 ≤ singularBound A γ :=
  Real.sqrt_nonneg _

theorem singularBound_lt_one {γ : ℝ} (hγ : 0 < γ) : singularBound A γ < 1 := by
  apply (Real.sqrt_lt' zero_lt_one).mpr
  have hd : 0 < 2 * (Fintype.card ι : ℝ)^2 := by
    positivity
  have hpos := div_pos hγ hd
  change 1 - γ / (2 * (Fintype.card ι : ℝ)^2) < 1^2
  nlinarith

/-- Native singular contraction earned from an independently supplied
comparison energy gap, with no native contraction supplied. -/
theorem norm_average_le_singularBound (F : Submodule ℝ E) (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ * ‖v‖^2 ≤ comparisonEnergy B v)
    (v : E) (hv : v ∈ Fᗮ) :
    ‖average A v‖ ≤ singularBound A γ * ‖v‖ := by
  have he := (hgap v hv).trans (comparisonEnergy_le_pairEnergy A B hcontrol v)
  rw [pairEnergy_eq A v] at he
  have hd : 0 < 2 * (Fintype.card ι : ℝ)^2 := by positivity
  have hsq : ‖average A v‖^2 ≤
      (1 - γ/(2*(Fintype.card ι : ℝ)^2)) * ‖v‖^2 := by
    have hr : (1 - γ/(2*(Fintype.card ι : ℝ)^2))*‖v‖^2 =
        ((2*(Fintype.card ι : ℝ)^2-γ)*‖v‖^2) /
          (2*(Fintype.card ι : ℝ)^2) := by
      field_simp [ne_of_gt hd]
      <;> ring
    rw [hr]
    apply (le_div_iff₀ hd).mpr
    nlinarith
  have hsqrt := Real.sq_sqrt' (x := 1 - γ/(2*(Fintype.card ι : ℝ)^2))
  have hmax := le_max_left (1 - γ/(2*(Fintype.card ι : ℝ)^2)) (0 : ℝ)
  have hmul := mul_le_mul_of_nonneg_right hmax (sq_nonneg ‖v‖)
  have hq := singularBound_nonneg A γ
  have hprod : 0 ≤ singularBound A γ * ‖v‖ := mul_nonneg hq (norm_nonneg v)
  have hsq' : ‖average A v‖^2 ≤ (singularBound A γ * ‖v‖)^2 := by
    calc
      ‖average A v‖^2 ≤
          (1 - γ/(2*(Fintype.card ι : ℝ)^2))*‖v‖^2 := hsq
      _ ≤ max (1 - γ/(2*(Fintype.card ι : ℝ)^2)) 0 * ‖v‖^2 := hmul
      _ = (singularBound A γ * ‖v‖)^2 := by
        dsimp only [singularBound]
        rw [mul_pow, hsqrt]
  exact (sq_le_sq₀ (norm_nonneg (average A v)) hprod).mp hsq'

theorem singularBound_le_exp (γ : ℝ) :
    singularBound A γ ≤ Real.exp (-γ / (4*(Fintype.card ι : ℝ)^2)) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le, ?_⟩
  have hexp : Real.exp (-γ/(4*(Fintype.card ι : ℝ)^2))^2 =
      Real.exp (-γ/(2*(Fintype.card ι : ℝ)^2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  have h := Real.add_one_le_exp (-γ/(2*(Fintype.card ι : ℝ)^2))
  simp only [neg_div] at *
  linarith

end ComparisonGap

section AmbientPowers

variable {ι J E : Type*} [Fintype ι] [Nonempty ι]
variable [Fintype J] [Nonempty J]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : ι → E ≃ₗᵢ[ℝ] E) (B : J → E ≃ₗᵢ[ℝ] E)
variable (F : Submodule ℝ E)
variable (hfix : ∀ i w, w ∈ F → A i w = w)
include hfix

theorem letter_mem_orthogonal {v : E} (hv : v ∈ Fᗮ) (i : ι) : A i v ∈ Fᗮ := by
  apply (F.mem_orthogonal' _).mpr
  intro w hw
  have hinv : (A i).symm w = w := by
    apply (A i).injective
    simpa using (hfix i w hw).symm
  rw [(A i).inner_map_eq_flip, hinv]
  exact (F.mem_orthogonal' v).mp hv w hw

theorem average_mem_orthogonal {v : E} (hv : v ∈ Fᗮ) : average A v ∈ Fᗮ := by
  rw [average_apply]
  exact Fᗮ.smul_mem _ (Fᗮ.sum_mem (fun i _ =>
    letter_mem_orthogonal A F hfix hv i))

def restrictedAverage : Fᗮ →L[ℝ] Fᗮ :=
  ((average A).comp Fᗮ.subtypeL).codRestrict Fᗮ
    (fun v => average_mem_orthogonal A F hfix v.property)

@[simp] theorem coe_restrictedAverage (v : Fᗮ) :
    (restrictedAverage A F hfix v : E) = average A (v : E) := rfl

theorem restrictedAverage_norm_le (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v) :
    ‖restrictedAverage A F hfix‖ ≤ singularBound A γ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (singularBound_nonneg A γ)
  intro v
  exact norm_average_le_singularBound A B F γ hcontrol hgap (v : E) v.property

theorem average_pow_mem_orthogonal (L : ℕ) {v : E} (hv : v ∈ Fᗮ) :
    (average A ^ L) v ∈ Fᗮ := by
  induction L with
  | zero => simpa using hv
  | succ L ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact average_mem_orthogonal A F hfix ih

theorem average_pow_eq_self (L : ℕ) {v : E} (hv : v ∈ F) :
    (average A ^ L) v = v := by
  have hav : average A v = v :=
    NativeMomentContraction.average_eq_self A (fun i => hfix i v hv)
  induction L with
  | zero => simp
  | succ L ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hav]

theorem average_pow_apply_le (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v)
    (L : ℕ) (v : E) (hv : v ∈ Fᗮ) :
    ‖(average A ^ L) v‖ ≤ singularBound A γ ^ L * ‖v‖ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    calc
      ‖average A ((average A ^ L) v)‖ ≤
          singularBound A γ * ‖(average A ^ L) v‖ :=
        norm_average_le_singularBound A B F γ hcontrol hgap _
          (average_pow_mem_orthogonal A F hfix L hv)
      _ ≤ singularBound A γ * (singularBound A γ ^ L * ‖v‖) :=
        mul_le_mul_of_nonneg_left ih (singularBound_nonneg A γ)
      _ = singularBound A γ ^ (L+1) * ‖v‖ := by rw [pow_succ']; ring

variable [FiniteDimensional ℝ E]

theorem power_sub_projection_apply_le (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v)
    (L : ℕ) (v : E) :
    ‖(average A ^ L) v - F.starProjection v‖ ≤ singularBound A γ ^ L * ‖v‖ := by
  have hdecomp : (average A ^ L) v - F.starProjection v =
      (average A ^ L) (v-F.starProjection v) := by
    rw [map_sub, average_pow_eq_self A F hfix L (F.starProjection_apply_mem v)]
  have hnorm : ‖v-F.starProjection v‖ ≤ ‖v‖ := by
    have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection v F
    rw [F.starProjection_orthogonal_val v] at hp
    nlinarith [sq_nonneg ‖F.starProjection v‖, norm_nonneg v,
      norm_nonneg (v-F.starProjection v)]
  rw [hdecomp]
  exact (average_pow_apply_le A B F hfix γ hcontrol hgap L _
    (F.sub_starProjection_mem_orthogonal v)).trans
      (mul_le_mul_of_nonneg_left hnorm (pow_nonneg (singularBound_nonneg A γ) L))

theorem power_sub_projection_norm_le (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v)
    (L : ℕ) : ‖average A ^ L-F.starProjection‖ ≤ singularBound A γ ^ L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (singularBound_nonneg A γ) L)
  exact power_sub_projection_apply_le A B F hfix γ hcontrol hgap L

theorem power_sub_projection_norm_le_exp (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v)
    (L : ℕ) : ‖average A ^ L-F.starProjection‖ ≤
      Real.exp (-γ * (L : ℝ)/(4*(Fintype.card ι : ℝ)^2)) := by
  calc
    ‖average A ^ L-F.starProjection‖ ≤ singularBound A γ ^ L :=
      power_sub_projection_norm_le A B F hfix γ hcontrol hgap L
    _ ≤ Real.exp (-γ/(4*(Fintype.card ι : ℝ)^2)) ^ L :=
      pow_le_pow_left₀ (singularBound_nonneg A γ) (singularBound_le_exp A γ) L
    _ = Real.exp (-γ * (L : ℝ)/(4*(Fintype.card ι : ℝ)^2)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Numeric depth condition, rather than a supplied desired mixing bound. -/
theorem power_sub_projection_norm_le_of_depth (γ : ℝ)
    (hcontrol : ∀ j v, ‖B j v-v‖^2 ≤ 2 * pairEnergy A v)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v)
    (L : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hdepth : Real.log (1/ε) ≤ γ*(L : ℝ)/(4*(Fintype.card ι : ℝ)^2)) :
    ‖average A ^ L-F.starProjection‖ ≤ ε := by
  have hlog : Real.log (1/ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  rw [hlog] at hdepth
  calc
    ‖average A ^ L-F.starProjection‖ ≤
        Real.exp (-γ*(L : ℝ)/(4*(Fintype.card ι : ℝ)^2)) :=
      power_sub_projection_norm_le_exp A B F hfix γ hcontrol hgap L
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by
      simp only [neg_mul, neg_div]
      linarith)
    _ = ε := Real.exp_log hε

/-- Source-transfer endpoint: a literal generator comparison and an
independent comparison Dirichlet gap yield native exponential mixing. -/
theorem native_high_moment_coercivity (t s : ι)
    (hs : ∀ v, A s v = A t (A t v))
    (hletters : ComparisonLetters A B) (γ : ℝ) (hγ : 0 < γ)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v) :
    0 ≤ singularBound A γ ∧ singularBound A γ < 1 ∧
      ‖restrictedAverage A F hfix‖ ≤ singularBound A γ ∧
      ∀ L : ℕ, ‖average A ^ L-F.starProjection‖ ≤
        Real.exp (-γ*(L : ℝ)/(4*(Fintype.card ι : ℝ)^2)) := by
  have hcontrol := comparison_displacement_le_pairEnergy A B t s hs hletters
  exact ⟨singularBound_nonneg A γ, singularBound_lt_one A hγ,
    restrictedAverage_norm_le A B F hfix γ hcontrol hgap,
    power_sub_projection_norm_le_exp A B F hfix γ hcontrol hgap⟩

end AmbientPowers

section ComplexRealification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Actual unitary action restricted to real scalars, preserving its norm.
This admits every independently constructed complex balanced tensor action. -/
def realify (U : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv :=
    { toEquiv := U.toEquiv
      map_add' := U.map_add
      map_smul' := by
        intro c v
        change U ((c : ℂ) • v) = (c : ℂ) • U v
        exact U.map_smul (c : ℂ) v }
  norm_map' := U.norm_map

@[simp] theorem realify_apply (U : E ≃ₗᵢ[ℂ] E) (v : E) : realify U v = U v := rfl

end ComplexRealification

section ActualNative

open NativeWordSource NativeMomentRepresentation

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact native syntax specialization, for any constructed moment action.
The hypothesis is only the matrix/representation identity S=T^2. -/
theorem native_letter_displacement_bound
    (A : NativeLetter W → E ≃ₗᵢ[ℝ] E)
    (hsquare : ∀ q v, A (.single .s q) v = A (.single .t q) (A (.single .t q) v))
    (g : NativeLetter W) (v : E) : ‖A g v-v‖^2 ≤ 2*pairEnergy A v := by
  let q : W := Classical.choice ‹Nonempty W›
  exact letter_displacement_le_pairEnergy A (.single .t q) (.single .s q)
    (hsquare q) g v

/-- No S/T representation premise is left for the actual checked HS action. -/
theorem actual_two_copy_comparison_bound {J : Type*}
    (B : J → MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W)
    (hletters : ComparisonLetters (letterAction (W := W)) B) (j : J) (v : MomentSpace W) :
    ‖B j v-v‖^2 ≤ 2*pairEnergy (letterAction (W := W)) v := by
  let q : W := Classical.choice ‹Nonempty W›
  have hs : ∀ z : MomentSpace W,
      letterAction (.single .s q) z = letterAction (.single .t q) (letterAction (.single .t q) z) :=
    fun z => letterAction_t_square q z
  exact comparison_displacement_le_pairEnergy (E := MomentSpace W)
    (letterAction (W := W)) B (.single .t q) (.single .s q) hs hletters j v

/-- Literal actual-action endpoint. Higher orders use the same generic
theorem once their balanced tensor action and independent BHH gap are paid. -/
theorem actual_two_copy_coercivity {J : Type*} [Fintype J] [Nonempty J]
    (B : J → MomentSpace W ≃ₗᵢ[ℝ] MomentSpace W)
    (F : Submodule ℝ (MomentSpace W))
    (hfix : ∀ g v, v ∈ F → letterAction g v = v)
    (hletters : ComparisonLetters (letterAction (W := W)) B)
    (γ : ℝ) (hγ : 0 < γ)
    (hgap : ∀ v, v ∈ Fᗮ → γ*‖v‖^2 ≤ comparisonEnergy B v) :
    0 ≤ singularBound (letterAction (W := W)) γ ∧
      singularBound (letterAction (W := W)) γ < 1 ∧
      ∀ L : ℕ, ‖nativeAverage (W := W)^L-F.starProjection‖ ≤
        Real.exp (-γ*(L : ℝ)/(4*(Fintype.card (NativeLetter W) : ℝ)^2)) := by
  have hcontrol := actual_two_copy_comparison_bound (W := W) B hletters
  refine ⟨singularBound_nonneg _ γ, singularBound_lt_one _ hγ, ?_⟩
  intro L
  change ‖average (letterAction (W := W))^L-F.starProjection‖ ≤ _
  exact power_sub_projection_norm_le_exp (letterAction (W := W)) B F hfix γ hcontrol hgap L

end ActualNative

#print axioms pairEnergy
#print axioms pairEnergy_nonneg
#print axioms pairEnergy_eq
#print axioms twice_pair_sq_le
#print axioms square_anchor_displacement
#print axioms letter_displacement_le_pairEnergy
#print axioms inverse_displacement_eq
#print axioms ComparisonLetters
#print axioms comparison_displacement_le_pairEnergy
#print axioms comparisonEnergy
#print axioms comparisonEnergy_eq_inner
#print axioms comparisonEnergy_le_pairEnergy
#print axioms singularBound
#print axioms singularBound_nonneg
#print axioms singularBound_lt_one
#print axioms norm_average_le_singularBound
#print axioms singularBound_le_exp
#print axioms letter_mem_orthogonal
#print axioms average_mem_orthogonal
#print axioms restrictedAverage
#print axioms coe_restrictedAverage
#print axioms restrictedAverage_norm_le
#print axioms average_pow_mem_orthogonal
#print axioms average_pow_eq_self
#print axioms average_pow_apply_le
#print axioms power_sub_projection_apply_le
#print axioms power_sub_projection_norm_le
#print axioms power_sub_projection_norm_le_exp
#print axioms power_sub_projection_norm_le_of_depth
#print axioms native_high_moment_coercivity
#print axioms realify
#print axioms realify_apply
#print axioms native_letter_displacement_bound
#print axioms actual_two_copy_comparison_bound
#print axioms actual_two_copy_coercivity

end SixBirdsBH.Limits.Hiddenness.NativeHighMomentCoercivity
