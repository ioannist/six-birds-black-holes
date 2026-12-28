import SixBirdsBH.Replica.Gravitational.PacketNativePath
import SixBirdsBH.Replica.Gravitational.WallArcWall
import SixBirdsBH.Replica.Gravitational.BohrBeyPotential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Symmetric Full-Box vs Ordered Law Transport and Physical BG Hypotheses

Establishes the finite-size physical specialization for the fixed-`ℓ` native hard-wall gas:
1. Pointwise identity `tiltedDensity q M 0 x = bohrRawDensityWeight (bohrRawPotential q) x`
   and permutation-chamber partition (with measure-zero collision set) proving exact equality
   of expectations of every permutation-invariant integrable observable under the full-box law
   `CanonicalPacketTilt.nativeWallLaw` and the ordered-chamber law `WallInverse.law`.
2. Genuine entire holomorphic extension `bohrRawPotentialComplex q` of the native potential
   `bohrRawPotential q` on all of `ℂ` from its rapidly decaying Chebyshev series (never
   substituting the real `C^4` extension).
3. Complete public proof of Borot–Guionnet Hypothesis 1.1 on the original hard wall `[-b, b]`
   (soft support edges `[-a, a] ⊂ (-b, b)`, one-cut variational equality, strict exterior
   gap, unique wall equilibrium restricted from `selected_unique_equilibrium`, wall-wide
   offcritical positive profile, square-root edge shape, and entire holomorphic extension).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketBG

open Matrix MeasureTheory Set Filter Real Polynomial Polynomial.Chebyshev
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium
open SixBirdsBH.Replica.Gravitational.BohrBeyPotential
open SixBirdsBH.Replica.Gravitational.BohrBandEquilibrium
open SixBirdsBH.Replica.Gravitational.LogEnergyOverlap
open scoped ENNReal Topology Matrix BigOperators

set_option maxHeartbeats 1500000

/-! ### Section 1: Symmetric Full-Box vs Ordered-Chamber Law Equality -/

section SymmetricLaw

/-- On all of `Fin M → ℝ` (not only ordered tuples), `tiltedDensity q M 0` equals
`bohrRawDensityWeight (bohrRawPotential q)` identically. -/
theorem tiltedDensity_eq_bohrRawDensityWeight (q : ℝ) (M : ℕ) (x : Fin M → ℝ) :
    tiltedDensity q M 0 x = bohrRawDensityWeight (bohrRawPotential q) x := by
  unfold tiltedDensity bohrRawDensityWeight tiltedWeight packetTest
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Real.exp_sum,
    ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  rw [Matrix.det_vandermonde, ← Finset.prod_pow]
  let a := (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2)
  let b := (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.2 < p.1)
  have hU : (Finset.univ : Finset (Fin M)).offDiag = a ∪ b := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_union, a, b, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt ne_of_gt⟩
  have hdisj : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.le) (Finset.mem_filter.mp hq).2
  have hswap : (∏ p ∈ b, |x p.2 - x p.1|) = ∏ p ∈ a, |x p.2 - x p.1| :=
    Finset.prod_bij' (fun p _ => p.swap) (fun p _ => p.swap)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun p _ => abs_sub_comm (x p.2) (x p.1))
  have hvd : bohrRawVandermonde x = ∏ p ∈ a, (x p.2 - x p.1) ^ 2 := by
    unfold bohrRawVandermonde
    rw [hU, Finset.prod_union hdisj, hswap, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← sq, sq_abs]
  rw [hvd]
  rw [Finset.prod_filter]
  conv_rhs =>
    rw [← Finset.univ_product_univ, Finset.prod_product' _ _
      (fun i j : Fin M => if i < j then (x j - x i) ^ 2 else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow, ← Finset.prod_filter]
  congr 1; ext j; simp

/-- `bohrRawDensityWeight` is invariant under every coordinate permutation. -/
theorem bohrRawDensityWeight_perm {M : ℕ} (V : ℝ → ℝ) (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    bohrRawDensityWeight V (x ∘ σ) = bohrRawDensityWeight V x := by
  unfold bohrRawDensityWeight bohrRawVandermonde
  congr 1
  · congr 2
    exact Fintype.sum_equiv σ (fun i => V (x (σ i))) (fun i => V (x i)) (fun _ => rfl)
  · refine Finset.prod_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hp.2.2 (σ.injective h)⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
    · intro q hq
      rw [Finset.mem_offDiag] at hq
      refine ⟨(σ.symm q.1, σ.symm q.2), ?_, by simp⟩
      rw [Finset.mem_offDiag]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hq.2.2 (σ.symm.injective h)⟩
    · intro p _; rfl

/-- The diagonal collision set `{x : Fin M → ℝ | ¬ Function.Injective x}` has Lebesgue measure `0`. -/
theorem collisionSet_volume_zero (M : ℕ) :
    volume {x : Fin M → ℝ | ¬ Function.Injective x} = 0 := by
  have hsub : {x : Fin M → ℝ | ¬ Function.Injective x} ⊆
      ⋃ p ∈ ((Finset.univ : Finset (Fin M)).offDiag : Set (Fin M × Fin M)),
        {x : Fin M → ℝ | x p.1 = x p.2} := by
    intro x hx
    have hx' : ∃ i j : Fin M, x i = x j ∧ i ≠ j := by
      by_contra h
      push_neg at h
      exact hx fun i j hij => h i j hij
    obtain ⟨i, j, heq, hne⟩ := hx'
    exact Set.mem_iUnion₂.mpr
      ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩), heq⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun p hp => ?_)
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_coe.mp hp)).2.2
  let H : Submodule ℝ (Fin M → ℝ) :=
    { carrier := {x : Fin M → ℝ | x p.1 = x p.2}
      add_mem' := fun hx hy => by simp only [mem_setOf_eq, Pi.add_apply] at *; rw [hx, hy]
      zero_mem' := rfl
      smul_mem' := fun c _ hx => by simp only [mem_setOf_eq, Pi.smul_apply] at *; rw [hx] }
  have hlt : H ≠ ⊤ := by
    intro htop
    let e : Fin M → ℝ := fun k => if k = p.1 then 1 else 0
    have he : e ∈ H := by rw [htop]; trivial
    have h10 : (1 : ℝ) = 0 := by simp [H, e, hne.symm] at he
    norm_num at h10
  exact MeasureTheory.Measure.addHaar_submodule volume H hlt

/-- Every injective tuple `x : Fin M → ℝ` admits a unique sorting permutation `σ` with `StrictMono (x ∘ σ)`. -/
private theorem existsUnique_strictMono_perm {M : ℕ} {x : Fin M → ℝ} (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin M), StrictMono (x ∘ σ) := by
  let σ : Equiv.Perm (Fin M) := Tuple.sort x
  have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
  have hstrict : StrictMono (x ∘ σ) := hmono.strictMono_of_injective (hx.comp σ.injective)
  refine ⟨σ, hstrict, fun τ hτ => ?_⟩
  have hcmp : ∀ a b : Fin M, (x ∘ τ) a < (x ∘ τ) b ↔ a < b := fun a b => hτ.lt_iff_lt
  -- Both `σ` and `τ` sort the same injective tuple into strictly increasing order, hence `τ = σ`
  have himg : ∀ i : Fin M, (Finset.univ.filter fun j => x j < x (τ i)).card = i.val := fun i => by
    have hbij : (Finset.univ.filter fun j => x j < x (τ i)) =
        (Finset.univ.filter fun k : Fin M => k < i).image τ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
        exact (hcmp (τ.symm j) i).mp (by simpa using hj)
      · rintro ⟨k, hk, rfl⟩; exact hτ hk
    rw [hbij, Finset.card_image_of_injective _ τ.injective]
    have hlt : (Finset.univ.filter fun k : Fin M => k < i).card = i.val := by
      have heq : (Finset.univ.filter fun k : Fin M => k < i) = Finset.Iio i := by ext k; simp
      rw [heq, Fin.card_Iio]
    exact hlt
  have himg' : ∀ i : Fin M, (Finset.univ.filter fun j => x j < x (σ i)).card = i.val := fun i => by
    have hbij : (Finset.univ.filter fun j => x j < x (σ i)) =
        (Finset.univ.filter fun k : Fin M => k < i).image σ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        exact hstrict.lt_iff_lt.mp (by simpa using hj)
      · rintro ⟨k, hk, rfl⟩; exact hstrict hk
    rw [hbij, Finset.card_image_of_injective _ σ.injective]
    have heq : (Finset.univ.filter fun k : Fin M => k < i) = Finset.Iio i := by ext k; simp
    rw [heq, Fin.card_Iio]
  ext i
  have hcard : (Finset.univ.filter fun j => x j < x (τ i)).card =
      (Finset.univ.filter fun j => x j < x (σ i)).card := (himg i).trans (himg' i).symm
  have hval : x (τ i) = x (σ i) := by
    rcases lt_trichotomy (x (τ i)) (x (σ i)) with hlt | heq | hgt
    · have hss : (Finset.univ.filter fun j => x j < x (τ i)) ⊂
          (Finset.univ.filter fun j => x j < x (σ i)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hlt⟩, ?_⟩
        intro hEq
        have hmem : τ i ∈ Finset.univ.filter fun j => x j < x (σ i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [← hEq, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
      exact absurd hcard (Finset.card_lt_card hss).ne
    · exact heq
    · have hss : (Finset.univ.filter fun j => x j < x (σ i)) ⊂
          (Finset.univ.filter fun j => x j < x (τ i)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hgt⟩, ?_⟩
        intro hEq
        have hmem : σ i ∈ Finset.univ.filter fun j => x j < x (τ i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [← hEq, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
      exact absurd hcard.symm (Finset.card_lt_card hss).ne
  exact congrArg Fin.val (hx hval)

/-- Permutation-chamber decomposition for symmetric integrable functions on a full cube `[-b, b]^M`
into `M!` times the integral over the ordered chamber `bohrOrderedSpectrum M (-b) b`. -/
theorem symmetric_box_integral_eq_factorial_mul_ordered {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : ℝ) {F : (Fin M → ℝ) → E}
    (hF_int : IntegrableOn F (Set.univ.pi fun _ : Fin M => Icc (-b) b) volume)
    (hF_sym : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ), F (x ∘ σ) = F x) :
    (∫ x in Set.univ.pi (fun _ : Fin M => Icc (-b) b), F x) =
      (M.factorial : ℝ) • ∫ x in bohrOrderedSpectrum M (-b) b, F x := by
  let B : Set (Fin M → ℝ) := Set.univ.pi fun _ : Fin M => Icc (-b) b
  let S : Set (Fin M → ℝ) := bohrOrderedSpectrum M (-b) b
  let permMap (σ : Equiv.Perm (Fin M)) : (Fin M → ℝ) ≃ᵐ (Fin M → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin M => ℝ) σ.symm
  have hperm_apply : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ), permMap σ x = x ∘ σ := fun σ x => by
    ext i
    change Equiv.piCongrLeft (fun _ : Fin M => ℝ) σ.symm x i = x (σ i)
    simp [Equiv.piCongrLeft]
  have hmp : ∀ σ : Equiv.Perm (Fin M), MeasurePreserving (permMap σ) volume volume := fun σ => by
    simpa [permMap, volume_pi] using
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin M => (volume : Measure ℝ)) σ.symm
  let chamber (σ : Equiv.Perm (Fin M)) : Set (Fin M → ℝ) := (permMap σ) ⁻¹' S
  have hch_meas : ∀ σ, MeasurableSet (chamber σ) := fun σ =>
    (permMap σ).measurable (bohrOrderedSpectrum_measurable M (-b) b)
  have hch_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Equiv.Perm (Fin M))) chamber := by
    intro σ _ τ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hσ hτ
    have hσ' : StrictMono (x ∘ σ) := by simpa [chamber, S, bohrOrderedSpectrum, hperm_apply] using hσ.1
    have hτ' : StrictMono (x ∘ τ) := by simpa [chamber, S, bohrOrderedSpectrum, hperm_apply] using hτ.1
    have hinj : Function.Injective x := fun i j hij => by
      have := hσ'.injective (show (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) by simpa using hij)
      exact σ.symm.injective this
    obtain ⟨ρ, _, huniq⟩ := existsUnique_strictMono_perm hinj
    exact hne ((huniq σ hσ').trans (huniq τ hτ').symm)
  have hch_sub : ∀ σ, chamber σ ⊆ B := fun σ x hx => by
    intro i _
    have h2 := hx.2 (σ.symm i)
    simpa [hperm_apply] using h2
  have hunion_ae : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), chamber σ) =ᵐ[volume] B := by
    have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), chamber σ) ⊆ B :=
      iUnion₂_subset fun σ _ => hch_sub σ
    have hdiff_sub : B \ (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), chamber σ) ⊆
        {x : Fin M → ℝ | ¬ Function.Injective x} := by
      rintro x ⟨hxB, hxU⟩ hinj
      obtain ⟨σ, hσ, _⟩ := existsUnique_strictMono_perm hinj
      apply hxU
      refine mem_biUnion (Finset.mem_univ σ) ?_
      change permMap σ x ∈ S
      rw [hperm_apply]
      exact ⟨hσ, fun i => hxB (σ i) (Set.mem_univ _)⟩
    have hnull : volume (B \ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), chamber σ) = 0 :=
      measure_mono_null hdiff_sub (collisionSet_volume_zero M)
    exact ae_eq_set.mpr ⟨by rw [diff_eq_empty.mpr hsub1]; exact measure_empty, hnull⟩
  rw [← setIntegral_congr_set hunion_ae]
  rw [integral_biUnion_finset Finset.univ (fun σ _ => hch_meas σ) hch_disj
    (fun σ _ => hF_int.mono_set (hch_sub σ))]
  have heach : ∀ σ : Equiv.Perm (Fin M), (∫ x in chamber σ, F x) = ∫ y in S, F y := fun σ => by
    have h1 := (hmp σ).setIntegral_preimage_emb (permMap σ).measurableEmbedding F S
    have hrew : (fun x => F (permMap σ x)) = F := funext fun x => by rw [hperm_apply, hF_sym]
    rw [hrew] at h1
    exact h1
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]

/-- Exact partition-function ratio between the full box `[-b, b]^M` and ordered chamber `bohrOrderedSpectrum`. -/
theorem native_wall_mass_eq_factorial_mul_ordered {lam : ℝ} (hl : 0 < lam) (M : ℕ) :
    let q := canonicalHeatQ lam
    let b := WallInverse.wall lam
    (∫ x in Set.univ.pi (fun _ : Fin M => wall q), tiltedDensity q M 0 x) =
      (M.factorial : ℝ) * (bohrRawPartition M (WallInverse.potential lam) (-b) b).toReal := by
  intro q b
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hcont : Continuous (tiltedDensity q M 0) := by
    have hv : Continuous (bohrRawPotential q) := (bohr_raw_potential_contDiff_four hq0 hq1).continuous
    have hw : Continuous (tiltedWeight q M 0) := by
      unfold tiltedWeight packetTest
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact Real.continuous_exp.comp (continuous_const.mul hv)
    have hdet : Continuous (fun x : Fin M → ℝ => (Matrix.vandermonde x).det) :=
      Continuous.matrix_det (continuous_matrix fun i j => (continuous_apply i).pow j.val)
    exact (hdet.pow 2).mul (continuous_finset_prod _ fun i _ => hw.comp (continuous_apply i))
  have hbox_comp : IsCompact (Set.univ.pi fun _ : Fin M => Icc (-b) b) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hint : IntegrableOn (tiltedDensity q M 0) (Set.univ.pi fun _ : Fin M => Icc (-b) b) volume :=
    hcont.continuousOn.integrableOn_compact hbox_comp
  have hsym : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ),
      tiltedDensity q M 0 (x ∘ σ) = tiltedDensity q M 0 x := fun σ x => by
    rw [tiltedDensity_eq_bohrRawDensityWeight, tiltedDensity_eq_bohrRawDensityWeight,
      bohrRawDensityWeight_perm]
  have hsplit := symmetric_box_integral_eq_factorial_mul_ordered b hint hsym
  have hwall_eq : (Set.univ.pi fun _ : Fin M => wall q) = Set.univ.pi fun _ : Fin M => Icc (-b) b := rfl
  rw [hwall_eq, hsplit, smul_eq_mul]
  congr 1
  have hnn : ∀ x : Fin M → ℝ, 0 ≤ bohrRawDensityWeight (WallInverse.potential lam) x := fun x => by
    unfold bohrRawDensityWeight bohrRawVandermonde
    exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hint_ord : IntegrableOn (bohrRawDensityWeight (WallInverse.potential lam))
      (bohrOrderedSpectrum M (-b) b) volume := by
    have heq : tiltedDensity q M 0 = bohrRawDensityWeight (WallInverse.potential lam) :=
      funext (tiltedDensity_eq_bohrRawDensityWeight q M)
    rw [← heq]
    exact hint.mono_set (fun x hx i _ => hx.2 i)
  have hrew : (∫ x in bohrOrderedSpectrum M (-b) b, tiltedDensity q M 0 x) =
      ∫ x in bohrOrderedSpectrum M (-b) b, bohrRawDensityWeight (WallInverse.potential lam) x :=
    setIntegral_congr_fun (bohrOrderedSpectrum_measurable M (-b) b) fun x _ =>
      tiltedDensity_eq_bohrRawDensityWeight q M x
  rw [hrew, bohrRawPartition,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hint_ord.aestronglyMeasurable]

/-- **Exact Full-Box vs Ordered-Chamber Expectation Equality.**
For any `lam > 0`, `M > 0`, any Banach space `E` (in particular `ℝ` or `ℂ`), and any continuous
permutation-invariant observable `F : (Fin M → ℝ) → E`, expectations under
`CanonicalPacketTilt.nativeWallLaw (canonicalHeatQ lam) M` and `WallInverse.law lam M` are
literally identical. -/
theorem nativeWallLaw_integral_eq_ordered {lam : ℝ} (hl : 0 < lam) {M : ℕ} (hM : 0 < M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (Fin M → ℝ) → E} (hF_cont : Continuous F)
    (hF_sym : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ), F (x ∘ σ) = F x) :
    (∫ x, F x ∂(nativeWallLaw (canonicalHeatQ lam) M)) =
      ∫ x, F x ∂(WallInverse.law lam M) := by
  let q := canonicalHeatQ lam
  let b := WallInverse.wall lam
  let V := WallInverse.potential lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hb_pos : 0 < b := WallInverse.wall_pos hl
  have hZord_pos : 0 < bohrRawPartition M V (-b) b := by
    refine (ENNReal.ofReal_pos.mpr ?_).trans_le (bohr_raw_partition_lower hM V (by linarith)
      fun x hx => (abs_le.mp (bohr_raw_potential_wall_bound hq0 hq1 (abs_le.mpr hx))).2)
    have hlen : 0 < b - -b := by linarith
    positivity
  have hZord_fin : bohrRawPartition M V (-b) b < ∞ := by
    haveI : IsProbabilityMeasure (WallInverse.law lam M) :=
      bohr_raw_spectrum_probability hM V (by linarith)
        (fun x hx => bohr_raw_potential_wall_bound hq0 hq1 (abs_le.mpr hx))
    have h1 := bohr_raw_spectrum_law_apply (D := M) V (-b) b MeasurableSet.univ
    rw [measure_univ, inter_univ] at h1
    exact lt_top_iff_ne_top.mpr fun htop => by
      rw [htop, ENNReal.div_top] at h1
      exact one_ne_zero h1
  have hZord_toReal_pos : 0 < (bohrRawPartition M V (-b) b).toReal :=
    ENNReal.toReal_pos hZord_pos.ne' hZord_fin.ne
  have hZbox_eq := native_wall_mass_eq_factorial_mul_ordered hl M
  have hZbox_pos : 0 < ∫ x in Set.univ.pi (fun _ : Fin M => wall q), tiltedDensity q M 0 x := by
    rw [hZbox_eq]; positivity
  have hdens_cont : Continuous (tiltedDensity q M 0) := by
    have hv : Continuous (bohrRawPotential q) := (bohr_raw_potential_contDiff_four hq0 hq1).continuous
    have hw : Continuous (tiltedWeight q M 0) := by
      unfold tiltedWeight packetTest
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact Real.continuous_exp.comp (continuous_const.mul hv)
    have hdet : Continuous (fun x : Fin M → ℝ => (Matrix.vandermonde x).det) :=
      Continuous.matrix_det (continuous_matrix fun i j => (continuous_apply i).pow j.val)
    exact (hdet.pow 2).mul (continuous_finset_prod _ fun i _ => hw.comp (continuous_apply i))
  have hdens_nn : ∀ x, 0 ≤ tiltedDensity q M 0 x := fun x => by
    unfold tiltedDensity tiltedWeight; positivity
  -- Unfold LHS (`nativeWallLaw`)
  have hLHS : (∫ x, F x ∂(nativeWallLaw q M)) =
      (∫ x in Set.univ.pi (fun _ : Fin M => wall q), tiltedDensity q M 0 x)⁻¹ •
        ∫ x in Set.univ.pi (fun _ : Fin M => wall q), tiltedDensity q M 0 x • F x := by
    rw [nativeWallLaw, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul (hdens_cont.measurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ENNReal.toReal_inv]
    change (ENNReal.ofReal (∫ x in Set.univ.pi (fun _ : Fin M => wall q), tiltedDensity q M 0 x)).toReal⁻¹ •
        (∫ x in Set.univ.pi (fun _ : Fin M => wall q),
          (ENNReal.ofReal (tiltedDensity q M 0 x)).toReal • F x) = _
    rw [ENNReal.toReal_ofReal hZbox_pos.le]
    congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun x _ => ?_
    rw [ENNReal.toReal_ofReal (hdens_nn x)]
  -- Unfold RHS (`WallInverse.law`)
  have hRHS : (∫ x, F x ∂(WallInverse.law lam M)) =
      (bohrRawPartition M V (-b) b).toReal⁻¹ •
        ∫ x in bohrOrderedSpectrum M (-b) b, tiltedDensity q M 0 x • F x := by
    have hdw_eq : bohrRawDensityWeight V = tiltedDensity q M 0 :=
      (funext (tiltedDensity_eq_bohrRawDensityWeight q M)).symm
    rw [WallInverse.law, bohrRawSpectrumLaw, integral_smul_measure,
      integral_withDensity_eq_integral_toReal_smul
        (by rw [hdw_eq]; exact hdens_cont.measurable.ennreal_ofReal)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ENNReal.toReal_inv]
    congr 1
    refine setIntegral_congr_fun (bohrOrderedSpectrum_measurable M (-b) b) fun x _ => ?_
    rw [hdw_eq, ENNReal.toReal_ofReal (hdens_nn x)]
  -- Apply permutation-chamber decomposition to `x ↦ tiltedDensity q M 0 x • F x`
  have hG_int : IntegrableOn (fun x => tiltedDensity q M 0 x • F x)
      (Set.univ.pi fun _ : Fin M => Icc (-b) b) volume :=
    (hdens_cont.smul hF_cont).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hG_sym : ∀ (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ),
      tiltedDensity q M 0 (x ∘ σ) • F (x ∘ σ) = tiltedDensity q M 0 x • F x := fun σ x => by
    rw [tiltedDensity_eq_bohrRawDensityWeight, tiltedDensity_eq_bohrRawDensityWeight,
      bohrRawDensityWeight_perm, hF_sym]
  have hnum := symmetric_box_integral_eq_factorial_mul_ordered b hG_int hG_sym
  rw [hLHS, hRHS, show (Set.univ.pi fun _ : Fin M => wall q) = Set.univ.pi fun _ : Fin M => Icc (-b) b from rfl,
    hnum, show (∫ x in Set.univ.pi (fun _ : Fin M => Icc (-b) b), tiltedDensity q M 0 x) =
      (M.factorial : ℝ) * (bohrRawPartition M V (-b) b).toReal from hZbox_eq,
    smul_smul]
  have hfac_ne : (M.factorial : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp [hfac_ne, hZord_toReal_pos.ne']

end SymmetricLaw

/-! ### Section 2: Entire Holomorphic Extension of `bohrRawPotential` -/

section HolomorphicPotential

/-- Elementary universal complex Chebyshev envelope `‖T_m(w)‖ ≤ (1 + 2‖w‖)^m` for all `m : ℕ`
and `w : ℂ`, proved by induction on the two-term recurrence. -/
theorem chebyshev_T_complex_norm_le (m : ℕ) (w : ℂ) :
    ‖(T ℂ (m : ℤ)).eval w‖ ≤ (1 + 2 * ‖w‖) ^ m := by
  induction m using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, T_one, eval_X, pow_one]
      linarith [norm_nonneg w]
    | k + 2 =>
      have hrec : T ℂ ((k + 2 : ℕ) : ℤ) = 2 * X * T ℂ ((k + 1 : ℕ) : ℤ) - T ℂ (k : ℤ) := by
        have h := T_add_two ℂ (k : ℤ)
        push_cast at h ⊢
        simp [h]
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hb : 1 ≤ 1 + 2 * ‖w‖ := by linarith [norm_nonneg w]
      have h0' : (1 + 2 * ‖w‖) ^ k ≤ (1 + 2 * ‖w‖) ^ (k + 1) :=
        pow_le_pow_right₀ hb (Nat.le_succ k)
      calc ‖(2 : ℂ) * w * (T ℂ ((k + 1 : ℕ) : ℤ)).eval w - (T ℂ (k : ℤ)).eval w‖
          ≤ ‖(2 : ℂ) * w * (T ℂ ((k + 1 : ℕ) : ℤ)).eval w‖ + ‖(T ℂ (k : ℤ)).eval w‖ := norm_sub_le _ _
        _ = 2 * ‖w‖ * ‖(T ℂ ((k + 1 : ℕ) : ℤ)).eval w‖ + ‖(T ℂ (k : ℤ)).eval w‖ := by simp
        _ ≤ 2 * ‖w‖ * (1 + 2 * ‖w‖) ^ (k + 1) + (1 + 2 * ‖w‖) ^ (k + 1) := by
            nlinarith [norm_nonneg w]
        _ = (1 + 2 * ‖w‖) ^ (k + 2) := by rw [pow_succ]; ring

/-- Complex extension of the `n`-th Chebyshev term of `bohrRawPotential`. -/
def bohrRawPotentialComplexTerm (q : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) * (q : ℂ) ^ Nat.choose (n + 1) 2 *
    ((1 + (q : ℂ) ^ (n + 1)) / ((n : ℂ) + 1)) *
    (T ℂ (2 * ((n : ℤ) + 1))).eval (z / (bohrRawWallScale q : ℂ))

/-- Entire complex extension of the actual native potential `bohrRawPotential q`. -/
def bohrRawPotentialComplex (q : ℝ) (z : ℂ) : ℂ :=
  - ∑' n : ℕ, bohrRawPotentialComplexTerm q z n

private theorem bohrRawPotentialComplexTerm_ofReal (q x : ℝ) (n : ℕ) :
    bohrRawPotentialComplexTerm q (x : ℂ) n = (bohrRawPotentialTerm q x n : ℂ) := by
  unfold bohrRawPotentialComplexTerm bohrRawPotentialTerm
  have hT : (T ℂ (2 * ((n : ℤ) + 1))).eval ((x : ℂ) / (bohrRawWallScale q : ℂ)) =
      (((T ℝ (2 * ((n : ℤ) + 1))).eval (x / bohrRawWallScale q) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    have hmap : Polynomial.map (Complex.ofRealHom) (T ℝ (2 * ((n : ℤ) + 1))) =
        T ℂ (2 * ((n : ℤ) + 1)) := Polynomial.Chebyshev.map_T Complex.ofRealHom _
    rw [← hmap]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (x := x / bohrRawWallScale q)
      (p := T ℝ (2 * ((n : ℤ) + 1)))
  rw [hT]
  push_cast
  rfl

private theorem bohrRawPotentialComplex_majorant_summable {q R : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hR : 0 ≤ R) :
    Summable (fun n : ℕ => q ^ Nat.choose (n + 1) 2 * 2 * (1 + 2 * (R / bohrRawWallScale q)) ^ (2 * (n + 1))) := by
  have ha : 0 < bohrRawWallScale q := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  let B : ℝ := (1 + 2 * (R / bohrRawWallScale q)) ^ 2
  have hB : 0 < B := by positivity
  let w (n : ℕ) : ℝ := q ^ Nat.choose (n + 1) 2 * 2 * (1 + 2 * (R / bohrRawWallScale q)) ^ (2 * (n + 1))
  have hnon (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hratio (n : ℕ) : w (n + 1) ≤ q ^ (n + 1) * B * w n := by
    have hChoose : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    dsimp only [w, B]
    rw [hChoose, pow_add, show 2 * (n + 1 + 1) = 2 * (n + 1) + 2 by ring, pow_add]
    exact le_of_eq (by ring)
  have hlim : Tendsto (fun n : ℕ => q ^ (n + 1) * B) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁
    simpa [pow_succ, mul_assoc] using ht.mul_const (q * B)
  have hev : ∀ᶠ n : ℕ in atTop, q ^ (n + 1) * B < 1 / 2 := (tendsto_order.mp hlim).2 _ (by norm_num)
  refine summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num) ?_
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (hnon _), Real.norm_of_nonneg (hnon _)]
  exact (hratio n).trans (mul_le_mul_of_nonneg_right hn.le (hnon n))

private theorem bohrRawPotentialComplexTerm_norm_le {q R : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖bohrRawPotentialComplexTerm q z n‖ ≤
      q ^ Nat.choose (n + 1) 2 * 2 * (1 + 2 * (R / bohrRawWallScale q)) ^ (2 * (n + 1)) := by
  have ha : 0 < bohrRawWallScale q := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  unfold bohrRawPotentialComplexTerm
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le, norm_div]
  have hnum : ‖(1 : ℂ) + (q : ℂ) ^ (n + 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
    linarith [pow_le_one₀ hq₀.le hq₁.le (n := n + 1)]
  have hden : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfrac : ‖(1 : ℂ) + (q : ℂ) ^ (n + 1)‖ / ‖(n : ℂ) + 1‖ ≤ 2 :=
    (div_le_self (norm_nonneg _) hden).trans hnum
  have hT : ‖(T ℂ (2 * ((n : ℤ) + 1))).eval (z / (bohrRawWallScale q : ℂ))‖ ≤
      (1 + 2 * (R / bohrRawWallScale q)) ^ (2 * (n + 1)) := by
    have h1 := chebyshev_T_complex_norm_le (2 * (n + 1)) (z / (bohrRawWallScale q : ℂ))
    have hzdiv : ‖z / (bohrRawWallScale q : ℂ)‖ ≤ R / bohrRawWallScale q := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
      exact div_le_div_of_nonneg_right hz ha.le
    have h1' : ‖(T ℂ (2 * ((n : ℤ) + 1))).eval (z / (bohrRawWallScale q : ℂ))‖ ≤
        (1 + 2 * ‖z / (bohrRawWallScale q : ℂ)‖) ^ (2 * (n + 1)) := by
      simpa using h1
    exact h1'.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hqnn : 0 ≤ q ^ Nat.choose (n + 1) 2 := pow_nonneg hq₀.le _
  have hmul := mul_le_mul hfrac hT (norm_nonneg _) (by norm_num)
  have hmul2 := mul_le_mul_of_nonneg_left hmul hqnn
  simpa only [mul_assoc] using hmul2

/-- The actual native potential `bohrRawPotential q` extends to an **entire** holomorphic function
`bohrRawPotentialComplex q` on all of `ℂ` (never substituting the real `C^4` continuation). -/
theorem bohrRawPotentialComplex_differentiable {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Differentiable ℂ (bohrRawPotentialComplex q) := by
  have hloc : HasSumLocallyUniformlyOn (fun n z => bohrRawPotentialComplexTerm q z n)
      (fun z => ∑' n, bohrRawPotentialComplexTerm q z n) univ := by
    refine hasSumLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
    obtain ⟨R, hR, hKbd⟩ := hK.isBounded.exists_pos_norm_le
    exact hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
      (tendstoUniformlyOn_tsum (bohrRawPotentialComplex_majorant_summable hq₀ hq₁ hR.le)
        (fun n z hz => bohrRawPotentialComplexTerm_norm_le hq₀ hq₁ (hKbd z hz) n))
  have hdiff_sum : Differentiable ℂ (fun z => ∑' n, bohrRawPotentialComplexTerm q z n) := by
    rw [← differentiableOn_univ]
    refine (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc).differentiableOn
      (Eventually.of_forall fun s => ?_) isOpen_univ
    refine Differentiable.differentiableOn (Differentiable.fun_sum fun n _ => ?_)
    unfold bohrRawPotentialComplexTerm
    exact differentiable_const _ |>.mul
      (((T ℂ (2 * ((n : ℤ) + 1))).differentiable).comp (differentiable_id.div_const _))
  exact hdiff_sum.neg

theorem bohrRawPotentialComplex_ofReal {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (x : ℝ) :
    bohrRawPotentialComplex q (x : ℂ) = (bohrRawPotential q x : ℂ) := by
  have hsum : Summable (bohrRawPotentialTerm q x) := by
    refine Summable.of_norm_bounded (bohrRawPotentialComplex_majorant_summable hq₀ hq₁ (abs_nonneg x)) fun n => ?_
    have h1 := bohrRawPotentialComplexTerm_norm_le hq₀ hq₁ (z := (x : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs]) n
    rwa [bohrRawPotentialComplexTerm_ofReal, Complex.norm_real] at h1
  unfold bohrRawPotentialComplex bohrRawPotential
  simp_rw [bohrRawPotentialComplexTerm_ofReal]
  rw [Complex.ofReal_neg, Complex.ofReal_tsum]

end HolomorphicPotential

/-! ### Section 3: Complete Public Proof of Borot–Guionnet Hypothesis 1.1 on the Hard Wall -/

section BGHypotheses

/-- Exact Borot–Guionnet Hypothesis 1.1 bundle on the original hard wall `[-b, b]`
(`b = WallInverse.wall lam`) with soft equilibrium support `[-a, a]` (`a = bohrRawRadius lam`),
original `M`-independent potential `V = bohrRawPotential (canonicalHeatQ lam)`, equilibrium
probability measure `qLaw hl`, offcritical positive profile, and entire holomorphic extension. -/
structure BGOneCutHyp (lam : ℝ) (hl : 0 < lam) where
  soft_edges : 0 < bohrRawRadius lam ∧ bohrRawRadius lam < WallInverse.wall lam
  potential_cont : ContinuousOn (WallInverse.potential lam) (Icc (-WallInverse.wall lam) (WallInverse.wall lam))
  potential_holomorphic : ∃ Vc : ℂ → ℂ, Differentiable ℂ Vc ∧
    ∀ x : ℝ, Vc (x : ℂ) = (WallInverse.potential lam x : ℂ)
  one_cut_band : ∀ x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam),
    2 * BohrExteriorEquilibrium.logPotential lam x - WallInverse.potential lam x =
      2 * Real.log (bohrRawRadius lam / 2)
  strict_exterior_gap : ∀ x ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam),
    bohrRawRadius lam < |x| →
    2 * BohrExteriorEquilibrium.logPotential lam x - WallInverse.potential lam x <
      2 * Real.log (bohrRawRadius lam / 2)
  unique_wall_equilibrium : ∀ ν : ProbabilityMeasure ℝ,
    (∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam)) →
    FiniteLogInteraction ν ν → ν ≠ qLaw hl →
    energy (WallInverse.potential lam) (qLaw hl) < energy (WallInverse.potential lam) ν
  offcritical_profile : ∀ x ∈ Icc (-WallInverse.wall lam) (WallInverse.wall lam),
    0 < bohrRawQProfile lam x
  soft_edge_shape :
    let a := bohrRawRadius lam
    let C := bohrRawQEdgeCoefficient lam
    0 < C ∧ ∃ R : ℝ → ℝ,
      (fun h => R h - 1) =O[𝓝 (0 : ℝ)] (fun h => h) ∧
      ∀ h ∈ Icc 0 (2 * a),
        bohrRawQDensity lam (a - h) = C * Real.sqrt h * R h ∧
        bohrRawQDensity lam (-a + h) = C * Real.sqrt h * R h

/-- Complete public verification of Borot–Guionnet Hypothesis 1.1 on the original hard wall
`[-WallInverse.wall lam, WallInverse.wall lam]` for every `lam > 0`. -/
theorem native_wall_bg_hyp {lam : ℝ} (hl : 0 < lam) : BGOneCutHyp lam hl := by
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let b := WallInverse.wall lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have hsoft : 0 < a ∧ a < b := ⟨(bohr_raw_radius_lt_wall hl).1, (bohr_raw_radius_lt_wall hl).2.1⟩
  refine
    { soft_edges := hsoft
      potential_cont := (WallInverse.regular hl).continuous.continuousOn
      potential_holomorphic := ⟨bohrRawPotentialComplex q,
        bohrRawPotentialComplex_differentiable hq0 hq1,
        bohrRawPotentialComplex_ofReal hq0 hq1⟩
      one_cut_band := fun x hx => BohrBandEquilibrium.on_band hl (abs_le.mpr hx)
      strict_exterior_gap := fun x hx hax =>
        BohrBandEquilibrium.hard_wall_gap hl hax (abs_le.mpr hx)
      unique_wall_equilibrium := ?_
      offcritical_profile := ?_
      soft_edge_shape := bey_raw_edge_shape hl }
  · -- Restrict `selected_unique_equilibrium` from `bohrC4GlobalPotential q c` back to original `bohrRawPotential q` on `[-b, b]`
    intro ν hν_supp hν_log hne
    obtain ⟨c, hc, _, _, M, hM, hμfin, huniq⟩ := selected_unique_equilibrium hl
    let Vext := bohrC4GlobalPotential q c
    have hprops := bohr_c4_global_potential_properties hl hc
    have hVext_cont : Continuous Vext := hprops.1.continuous
    have hVext_eq : ∀ x ∈ Icc (-b) b, Vext x = WallInverse.potential lam x := fun x hx =>
      hprops.2.2.1 hx
    have hV_cont : Continuous (WallInverse.potential lam) := (WallInverse.regular hl).continuous
    have hν_Vext_eq : (fun x => Vext x) =ᵐ[(ν : Measure ℝ)] WallInverse.potential lam :=
      hν_supp.mono fun x hx => hVext_eq x hx
    have hq_supp : ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ∈ Icc (-b) b := by
      have hq_band : ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ∈ Icc (-a) a := by
        change ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)), _
        rw [ae_withDensity_iff ((density_cont hl).measurable.ennreal_ofReal)]
        exact .of_forall fun x hn => abs_le.mp (le_of_not_gt fun hx =>
          hn (by rw [(bohr_raw_q_density_support hl).2 hx.le, ENNReal.ofReal_zero]))
      exact hq_band.mono fun x hx => ⟨by linarith [hx.1, hsoft.2], by linarith [hx.2, hsoft.2]⟩
    have hq_Vext_eq : (fun x => Vext x) =ᵐ[(qLaw hl : Measure ℝ)] WallInverse.potential lam :=
      hq_supp.mono fun x hx => hVext_eq x hx
    -- Boundedness of `V` on compact `[-b, b]` gives integrability of `Vext` under `ν`
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont.continuousOn
    have hν_V_int : Integrable (WallInverse.potential lam) (ν : Measure ℝ) :=
      Integrable.of_bound hV_cont.aestronglyMeasurable B (hν_supp.mono fun x hx => hB x hx)
    have hν_Vext_int : Integrable Vext (ν : Measure ℝ) :=
      hν_V_int.congr hν_Vext_eq.symm
    have hμ_info := finite_extended_energy hVext_cont hM (qLaw hl)
    have hν_info := finite_extended_energy hVext_cont hM ν
    obtain ⟨hμ_Vext_int, hμ_log⟩ := hμ_info.1.mp hμfin
    obtain ⟨hμ_ext_eq, hμ_nn⟩ := hμ_info.2 hμ_Vext_int hμ_log
    obtain ⟨hν_ext_eq, _⟩ := hν_info.2 hν_Vext_int hν_log
    have hlt := huniq ν hne
    rw [hμ_ext_eq, hν_ext_eq] at hlt
    have hlt_real : energy Vext (qLaw hl) + (M + 1) < energy Vext ν + (M + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hμ_nn).mp hlt
    have hE_q : energy Vext (qLaw hl) = energy (WallInverse.potential lam) (qLaw hl) := by
      unfold energy
      rw [integral_congr_ae hq_Vext_eq]
    have hE_ν : energy Vext ν = energy (WallInverse.potential lam) ν := by
      unfold energy
      rw [integral_congr_ae hν_Vext_eq]
    linarith
  · -- Offcriticality: `bohrRawQProfile lam x > 0` on all of `[-b, b]` since `b < a * cosh(lam/2)`
    intro x hx
    refine bohr_raw_q_profile_positive_before_root hl ?_
    have hbx : |x| ≤ b := abs_le.mpr hx
    have hlt_cosh : bohrRawWallFactor q < Real.cosh (lam / 2) := by
      have h1 := Real.one_lt_cosh.mpr (div_pos hl two_pos).ne'
      unfold bohrRawWallFactor q canonicalHeatQ
      rw [Real.log_exp, neg_neg]
      linarith [min_le_left ((Real.cosh (lam / 2) - 1) / 4) (lam ^ 2 / 32)]
    have ha_pos : 0 < a := hsoft.1
    have hba : b = a * bohrRawWallFactor q := rfl
    calc |x| ≤ b := hbx
      _ = a * bohrRawWallFactor q := hba
      _ < a * Real.cosh (lam / 2) := mul_lt_mul_of_pos_left hlt_cosh ha_pos

end BGHypotheses

end SixBirdsBH.Replica.Gravitational.PacketBG
