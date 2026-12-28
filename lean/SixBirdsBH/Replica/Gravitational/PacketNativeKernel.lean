import SixBirdsBH.Replica.Gravitational.PacketNativePath

/-!
# Finite Physical OP Kernel, Exact Fredholm Determinant, and Limiting DPP Transfer

Establishes the finite determinant-to-limiting-kernel identification:
1. Canonical basis-independent finite OP projection kernel `finiteRawKernel d x y` on
   the full hard wall `wall d.q` (via `(hankel d.q d.M 0)⁻¹` and `roots d.q d.M`), and its
   exact energy-coordinate pullback `finitePhysicalKernel d E F` carrying the physical
   Jacobian `bohrRawWallScale d.q * (-Real.log d.q)^2`.
2. Exact finite-rank Fredholm determinant identity (`native_wall_general_laplace_eq_fredholm`):
   for every `d : Gas` with `-Real.log d.q ≤ 1` and every continuous nonnegative test
   `φ : ℝ → ℝ` supported in `Icc 1 2`,
     `∫ x, exp(-∑ a, φ (physicalEnergy d.q (x a))) ∂d.law = fredholmDet (finitePhysicalKernel d) (1 - exp(-φ))`.
3. PSD Hadamard bound `0 ≤ det A ≤ B ^ r` (via `PacketSpread.det_price`) and uniform-convergence
   continuity `fredholmDet_tendsto_of_uniform` (via dominated convergence on `tsum` with
   summable majorant `B ^ r / r!`).
4. Packet-family-agnostic §1 continuum DPP interface `NativeLimitingDpp` (uniform kernel
   convergence on `[1, 2]²` plus the limiting DPP Fredholm Laplace functional), yielding
   joint Laplace convergence for arbitrary finite families of compactly supported nonnegative
   packet weights and in particular for the eight-packet law `full` → `packet`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketNative

open Matrix MeasureTheory Set Filter Real
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.PacketSpread
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.CanonicalPacketTilt
open SixBirdsBH.Replica.Gravitational.SourceEightPackets
open SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology Matrix BigOperators

set_option maxHeartbeats 1500000

/-! ### Section 1: Canonical Finite OP Kernel and Basis Independence -/

section FiniteKernel

theorem hankel_zero_eq_mass (d : Gas) :
    (nativeBand d.q).mass (roots d.q d.M) = hankel d.q d.M 0 := by
  ext i j
  simp only [Band.mass, Band.moments, Band.μ, nativeBand, hankel, Matrix.of_apply,
    roots, tiltedWeight, packetTest, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_one]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [pow_add]
  have hexp : Real.exp (-(d.M : ℝ) * bohrRawPotential d.q x / 2) *
      Real.exp (-(d.M : ℝ) * bohrRawPotential d.q x / 2) =
      Real.exp (-(d.M : ℝ) * bohrRawPotential d.q x) := by
    rw [← Real.exp_add, add_halves]
  linear_combination (x ^ i.val * x ^ j.val) * hexp

theorem hankel_zero_det_ne_zero (d : Gas) : (hankel d.q d.M 0).det ≠ 0 := by
  haveI : IsProbabilityMeasure ((nativeBand d.q).gas (roots d.q d.M)) := by
    rw [whole_box]; exact native_wall_probability d.h0 d.h1 d.hm
  have hZ : (nativeBand d.q).Z (roots d.q d.M) ≠ 0 :=
    (nativeBand d.q).nonzero (roots_cont d.h0 d.h1 d.M)
  intro h0
  apply hZ
  rw [Band.Z, normalization (nativeBand d.q) (roots_cont d.h0 d.h1 d.M),
    hankel_zero_eq_mass d, h0, mul_zero]

/-- Canonical basis-independent finite OP projection kernel on the full native wall `wall d.q`. -/
def finiteRawKernel (d : Gas) (x y : ℝ) : ℝ :=
  ∑ i : Fin d.M, ∑ j : Fin d.M,
    roots d.q d.M i x * (hankel d.q d.M 0)⁻¹ i j * roots d.q d.M j y

/-- Basis independence (C1): any orthonormal polynomial frame `Band.mix (roots d.q d.M) C` on
`wall d.q` reproduces `finiteRawKernel d x y` identically. -/
theorem finiteRawKernel_eq_of_orthonormal (d : Gas) (C : Matrix (Fin d.M) (Fin d.M) ℝ)
    (h0 : (nativeBand d.q).mass (Band.mix (roots d.q d.M) C) = 1) (x y : ℝ) :
    (∑ k : Fin d.M, Band.mix (roots d.q d.M) C k x * Band.mix (roots d.q d.M) C k y) =
      finiteRawKernel d x y := by
  set H := hankel d.q d.M 0
  have hCHC : Cᵀ * H * C = 1 := by
    dsimp only [H]
    rw [← hankel_zero_eq_mass d, Band.mass,
      ← (nativeBand d.q).change_frame (roots_cont d.h0 d.h1 d.M) continuous_const C]
    exact h0
  have hHCC : H * (C * Cᵀ) = 1 := by
    have h1 : Cᵀ * (H * C) = 1 := by simpa only [Matrix.mul_assoc] using hCHC
    have h2 : (H * C) * Cᵀ = 1 := mul_eq_one_comm.mp h1
    simpa only [Matrix.mul_assoc] using h2
  have hCCT : C * Cᵀ = H⁻¹ := by
    have hHunit : IsUnit H.det := isUnit_iff_ne_zero.mpr (hankel_zero_det_ne_zero d)
    calc C * Cᵀ = 1 * (C * Cᵀ) := (Matrix.one_mul _).symm
      _ = (H⁻¹ * H) * (C * Cᵀ) := by rw [Matrix.nonsing_inv_mul H hHunit]
      _ = H⁻¹ * (H * (C * Cᵀ)) := Matrix.mul_assoc _ _ _
      _ = H⁻¹ * 1 := by rw [hHCC]
      _ = H⁻¹ := Matrix.mul_one _
  calc ∑ k : Fin d.M, Band.mix (roots d.q d.M) C k x * Band.mix (roots d.q d.M) C k y
      = ∑ k : Fin d.M, ∑ i : Fin d.M, ∑ j : Fin d.M,
          roots d.q d.M i x * (C i k * C j k) * roots d.q d.M j y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold Band.mix
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin d.M, ∑ j : Fin d.M,
          roots d.q d.M i x * (∑ k : Fin d.M, C i k * C j k) * roots d.q d.M j y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = finiteRawKernel d x y := by
        unfold finiteRawKernel
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hent : (∑ k : Fin d.M, C i k * C j k) = H⁻¹ i j := by
          rw [← hCCT, Matrix.mul_apply]; rfl
        rw [hent]

/-- Exact finite physical energy-coordinate OP kernel on `[1, 2]²` with the physical Jacobian
`a_q (-log q)²`. -/
def finitePhysicalKernel (d : Gas) (E F : ℝ) : ℝ :=
  bohrRawWallScale d.q * (-Real.log d.q) ^ 2 *
    finiteRawKernel d (physicalCoord d.q E) (physicalCoord d.q F)

theorem finitePhysicalKernel_eq_of_orthonormal (d : Gas) (C : Matrix (Fin d.M) (Fin d.M) ℝ)
    (h0 : (nativeBand d.q).mass (Band.mix (roots d.q d.M) C) = 1) (E F : ℝ) :
    let J := bohrRawWallScale d.q * (-Real.log d.q) ^ 2
    let ψ (k : Fin d.M) (e : ℝ) := Real.sqrt J * Band.mix (roots d.q d.M) C k (physicalCoord d.q e)
    (∑ k : Fin d.M, ψ k E * ψ k F) = finitePhysicalKernel d E F := by
  intro J ψ
  have hJ : 0 < J := physicalJacobian_pos d.h0 d.h1
  calc ∑ k : Fin d.M, ψ k E * ψ k F
      = (Real.sqrt J * Real.sqrt J) *
          ∑ k : Fin d.M, Band.mix (roots d.q d.M) C k (physicalCoord d.q E) *
            Band.mix (roots d.q d.M) C k (physicalCoord d.q F) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [ψ]; ring
    _ = J * finiteRawKernel d (physicalCoord d.q E) (physicalCoord d.q F) := by
        rw [Real.mul_self_sqrt hJ.le, finiteRawKernel_eq_of_orthonormal d C h0]
    _ = finitePhysicalKernel d E F := rfl

theorem finitePhysicalKernel_continuous (d : Gas) :
    Continuous (fun p : ℝ × ℝ => finitePhysicalKernel d p.1 p.2) := by
  unfold finitePhysicalKernel finiteRawKernel physicalCoord
  have hrc : ∀ i : Fin d.M, Continuous (roots d.q d.M i) := roots_cont d.h0 d.h1 d.M
  refine continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
  exact (((hrc i).comp (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_fst)))).mul
    continuous_const).mul
    ((hrc j).comp (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_snd))))

theorem finitePhysicalKernel_posSemidef (d : Gas) {r : ℕ} (E : Fin r → ℝ) :
    (Matrix.of fun a b : Fin r => finitePhysicalKernel d (E a) (E b)).PosSemidef := by
  obtain ⟨C, _, h0, _⟩ := (nativeBand d.q).normalized (roots_cont d.h0 d.h1 d.M)
    (by rw [hankel_zero_eq_mass]; exact hankel_zero_det_ne_zero d) (f := fun _ => 0) continuous_const
  let J := bohrRawWallScale d.q * (-Real.log d.q) ^ 2
  let ψ (k : Fin d.M) (e : ℝ) := Real.sqrt J * Band.mix (roots d.q d.M) C k (physicalCoord d.q e)
  have hrep : ∀ a b : Fin r, finitePhysicalKernel d (E a) (E b) = ∑ k : Fin d.M, ψ k (E a) * ψ k (E b) :=
    fun a b => (finitePhysicalKernel_eq_of_orthonormal d C h0 (E a) (E b)).symm
  have hsym : (Matrix.of fun a b : Fin r => finitePhysicalKernel d (E a) (E b)).IsHermitian := by
    ext a b; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hrep]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v => ?_
  have hval : star v ⬝ᵥ (Matrix.of fun a b : Fin r => finitePhysicalKernel d (E a) (E b)).mulVec v =
      ∑ k : Fin d.M, (∑ a : Fin r, v a * ψ k (E a)) ^ 2 := by
    simp only [dotProduct, mulVec, star_trivial, Matrix.of_apply, hrep]
    calc ∑ a : Fin r, v a * ∑ b : Fin r, (∑ k : Fin d.M, ψ k (E a) * ψ k (E b)) * v b
        = ∑ a : Fin r, ∑ b : Fin r, ∑ k : Fin d.M, (v a * ψ k (E a)) * (v b * ψ k (E b)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin d.M, (∑ a : Fin r, v a * ψ k (E a)) * (∑ b : Fin r, v b * ψ k (E b)) := by
          rw [Finset.sum_comm]
          trans ∑ b : Fin r, ∑ k : Fin d.M, ∑ a : Fin r, (v a * ψ k (E a)) * (v b * ψ k (E b))
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ = ∑ k : Fin d.M, (∑ a : Fin r, v a * ψ k (E a)) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [hval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end FiniteKernel

/-! ### Section 2: Exact Finite-Rank Fredholm Determinant Expansion -/

section FredholmExpansion

/-- The `r`-th Fredholm determinant series term on the packet band `[1, 2]`. -/
def fredholmTerm (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (r : ℕ) : ℝ :=
  ((-1 : ℝ) ^ r / (r.factorial : ℝ)) *
    ∫ E : Fin r → ℝ in Set.univ.pi (fun _ => Icc (1 : ℝ) 2),
      (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K (E a) (E b)).det

/-- Fredholm determinant series on `[1, 2]` for kernel `K` and test weight `g`. -/
def fredholmDet (K : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑' r : ℕ, fredholmTerm K g r

private theorem finite_rank_gram_det_expand {M r : ℕ} (ψ : Fin M → ℝ → ℝ) (E : Fin r → ℝ) :
    (Matrix.of fun a b : Fin r => ∑ k : Fin M, ψ k (E a) * ψ k (E b)).det =
      ∑ τ : Fin r → Fin M,
        (∏ a : Fin r, ψ (τ a) (E a)) * (Matrix.of fun a b : Fin r => ψ (τ a) (E b)).det := by
  rw [Matrix.det_apply']
  have h1 : ∀ σ : Equiv.Perm (Fin r),
      ∏ a : Fin r, (∑ k : Fin M, ψ k (E (σ a)) * ψ k (E a)) =
        ∑ τ : Fin r → Fin M, ∏ a : Fin r, (ψ (τ a) (E (σ a)) * ψ (τ a) (E a)) := fun σ =>
    Fintype.prod_sum fun a k => ψ k (E (σ a)) * ψ k (E a)
  simp only [Matrix.of_apply]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Matrix.det_transpose (Matrix.of fun a b : Fin r => ψ (τ a) (E b)), Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
  ring

private theorem finite_rank_gram_det_eq_zero_of_gt {M r : ℕ} (hr : M < r)
    (ψ : Fin M → ℝ → ℝ) (E : Fin r → ℝ) :
    (Matrix.of fun a b : Fin r => ∑ k : Fin M, ψ k (E a) * ψ k (E b)).det = 0 := by
  rw [finite_rank_gram_det_expand]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hni : ¬ Function.Injective τ := fun hinj => by
    have := Fintype.card_le_of_injective τ hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin r, τ a = τ b ∧ a ≠ b := by
    by_contra hall; push_neg at hall; exact hni fun a b h => by_contra fun hne => hne (hall a b h)
  have hzero : (Matrix.of fun i j : Fin r => ψ (τ i) (E j)).det = 0 :=
    Matrix.det_zero_of_row_eq hne (funext fun j => by simp only [Matrix.of_apply, hab])
  rw [hzero, mul_zero]

private theorem sum_injective_tuples_eq_factorial_mul_powersetCard {M r : ℕ} (m : Fin M → ℝ) :
    (∑ τ ∈ (Finset.univ : Finset (Fin r → Fin M)).filter Function.Injective, ∏ a : Fin r, m (τ a)) =
      (r.factorial : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard r, ∏ k ∈ S, m k := by
  let img : (Fin r → Fin M) → Finset (Fin M) := fun τ => Finset.univ.image τ
  have hmaps : ∀ τ ∈ (Finset.univ : Finset (Fin r → Fin M)).filter Function.Injective,
      img τ ∈ (Finset.univ : Finset (Fin M)).powersetCard r := fun τ hτ => by
    have hinj : Function.Injective τ := (Finset.mem_filter.mp hτ).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
  have hval : ∀ τ ∈ ((Finset.univ : Finset (Fin r → Fin M)).filter Function.Injective).filter (fun τ => img τ = S),
      (∏ a : Fin r, m (τ a)) = ∏ k ∈ S, m k := fun τ hτ => by
    have hτ' := Finset.mem_filter.mp hτ
    have hinj : Function.Injective τ := (Finset.mem_filter.mp hτ'.1).2
    rw [← hτ'.2, Finset.prod_image (fun a _ b _ hab => hinj hab)]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Count injective maps `Fin r → Fin M` with image `S` (`S.card = r`) via bijection with `Perm (Fin r)`
  let eS : Fin r ≃ S := (S.equivFinOfCardEq hScard).symm
  let fib := ((Finset.univ : Finset (Fin r → Fin M)).filter Function.Injective).filter (fun τ => img τ = S)
  have hcard : fib.card = Fintype.card (Equiv.Perm (Fin r)) := by
    refine Finset.card_bij (fun (τ : Fin r → Fin M) (hτ : τ ∈ fib) =>
      Equiv.ofBijective (fun a : Fin r => eS.symm ⟨τ a, by
        have hEq := (Finset.mem_filter.mp hτ).2
        rw [← hEq]; exact Finset.mem_image_of_mem τ (Finset.mem_univ a)⟩)
      ((Finite.injective_iff_bijective).mp fun a b hab => by
        have hinj : Function.Injective τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
        have h1 := eS.symm.injective hab
        exact hinj (congrArg Subtype.val h1))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro τ₁ h₁ τ₂ h₂ hEq
      funext a
      have h2 := congrFun (congrArg DFunLike.coe hEq) a
      have h3 := eS.symm.injective h2
      exact congrArg Subtype.val h3
    · intro σ _
      let τ : Fin r → Fin M := fun a => (eS (σ a)).val
      have hinj : Function.Injective τ := fun a b hab =>
        σ.injective (eS.injective (Subtype.ext hab))
      have himg : img τ = S := by
        ext k
        simp only [img, Finset.mem_image, Finset.mem_univ, true_and, τ]
        constructor
        · rintro ⟨a, rfl⟩; exact (eS (σ a)).prop
        · intro hk; refine ⟨σ.symm (eS.symm ⟨k, hk⟩), ?_⟩
          simp
      refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, himg⟩, ?_⟩
      ext a
      change (eS.symm ⟨(eS (σ a)).val, _⟩).val = (σ a).val
      simp
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

private theorem finite_rank_integral_eq {M r : ℕ} (ψ : Fin M → ℝ → ℝ) (hψ : ∀ k, Continuous (ψ k))
    (g : ℝ → ℝ) (hg : Continuous g) (m : Fin M → ℝ)
    (hdiag : ∀ k l : Fin M, (∫ e in Icc (1 : ℝ) 2, ψ k e * ψ l e * g e) = if k = l then m k else 0) :
    (∫ E : Fin r → ℝ in Set.univ.pi (fun _ => Icc (1 : ℝ) 2),
        (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => ∑ k : Fin M, ψ k (E a) * ψ k (E b)).det) =
      (r.factorial : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard r, ∏ k ∈ S, m k := by
  let μ1 : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)
  have hpi : (volume.restrict (Set.univ.pi fun _ : Fin r => Icc (1 : ℝ) 2)) = Measure.pi (fun _ : Fin r => μ1) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hpi]
  have hterm_int : ∀ (τ : Fin r → Fin M) (σ : Equiv.Perm (Fin r)),
      Integrable (fun E : Fin r → ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ a : Fin r, (ψ (τ a) (E a) * ψ (τ (σ a)) (E a) * g (E a))) (Measure.pi fun _ : Fin r => μ1) := by
    intro τ σ
    refine (Integrable.fintype_prod (μ := fun _ : Fin r => μ1)
      (f := fun a e => ψ (τ a) e * ψ (τ (σ a)) e * g e) fun a : Fin r => ?_).const_mul _
    exact (((hψ (τ a)).mul (hψ (τ (σ a)))).mul hg).continuousOn.integrableOn_Icc
  have hexp : ∀ E : Fin r → ℝ,
      (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => ∑ k : Fin M, ψ k (E a) * ψ k (E b)).det =
        ∑ τ : Fin r → Fin M, ∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin r, (ψ (τ a) (E a) * ψ (τ (σ a)) (E a) * g (E a)) := fun E => by
    rw [finite_rank_gram_det_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.det_apply', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [integral_finset_sum _ fun τ _ => integrable_finset_sum _ fun σ _ => hterm_int τ σ]
  have htau : ∀ τ : Fin r → Fin M,
      (∫ E : Fin r → ℝ, ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin r, (ψ (τ a) (E a) * ψ (τ (σ a)) (E a) * g (E a))
        ∂Measure.pi fun _ : Fin r => μ1) =
        if Function.Injective τ then ∏ a : Fin r, m (τ a) else 0 := fun τ => by
    rw [integral_finset_sum _ fun σ _ => hterm_int τ σ]
    have hσ : ∀ σ : Equiv.Perm (Fin r),
        (∫ E : Fin r → ℝ, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ a : Fin r, (ψ (τ a) (E a) * ψ (τ (σ a)) (E a) * g (E a)) ∂Measure.pi fun _ : Fin r => μ1) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin r, (if τ a = τ (σ a) then m (τ a) else 0) := fun σ => by
      rw [integral_const_mul]
      congr 1
      refine (MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin r => μ1)
        (f := fun a e => ψ (τ a) e * ψ (τ (σ a)) e * g e)).trans ?_
      exact Finset.prod_congr rfl fun a _ => hdiag (τ a) (τ (σ a))
    simp_rw [hσ]
    by_cases hinj : Function.Injective τ
    · rw [if_pos hinj, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
      · simp
      · intro σ _ hne
        obtain ⟨a, ha⟩ : ∃ a : Fin r, σ a ≠ a := by
          by_contra hall; push_neg at hall; exact hne (Equiv.ext hall)
        have hzero : ∏ b : Fin r, (if τ b = τ (σ b) then m (τ b) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (if_neg fun h => ha (hinj h).symm)
        rw [hzero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hinj]
      obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin r, τ a = τ b ∧ a ≠ b := by
        by_contra hall; push_neg at hall; exact hinj fun a b h => by_contra fun hne => hne (hall a b h)
      have hM0 : (Matrix.of fun i j : Fin r => if τ j = τ i then m (τ j) else 0).det = 0 :=
        Matrix.det_zero_of_row_eq hne (funext fun j => by simp only [Matrix.of_apply, hab])
      rw [Matrix.det_apply'] at hM0
      simpa only [Matrix.of_apply] using hM0
  simp_rw [htau]
  rw [← Finset.sum_filter]
  exact sum_injective_tuples_eq_factorial_mul_powersetCard m

/-- Exact finite-rank Fredholm determinant identity for a diagonalized kernel `∑ k, ψ k E * ψ k F`. -/
theorem finite_rank_det_eq_fredholm {M : ℕ} (ψ : Fin M → ℝ → ℝ) (hψ : ∀ k, Continuous (ψ k))
    (g : ℝ → ℝ) (hg : Continuous g) (m : Fin M → ℝ)
    (hdiag : ∀ k l : Fin M, (∫ e in Icc (1 : ℝ) 2, ψ k e * ψ l e * g e) = if k = l then m k else 0) :
    (∏ k : Fin M, (1 - m k)) = fredholmDet (fun E F => ∑ k : Fin M, ψ k E * ψ k F) g := by
  unfold fredholmDet
  rw [tsum_eq_sum (s := Finset.range (M + 1))]
  · have hterm : ∀ r ∈ Finset.range (M + 1),
        fredholmTerm (fun E F => ∑ k : Fin M, ψ k E * ψ k F) g r =
          (-1 : ℝ) ^ r * ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard r, ∏ k ∈ S, m k := fun r _ => by
      unfold fredholmTerm
      rw [finite_rank_integral_eq ψ hψ g hg m hdiag]
      have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    rw [Finset.sum_congr rfl hterm]
    have hprod : (∏ k : Fin M, (1 - m k)) =
        ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset, (-1 : ℝ) ^ S.card * ∏ k ∈ S, m k := by
      have h1 := Finset.prod_add (fun k : Fin M => -m k) (fun _ : Fin M => (1 : ℝ)) Finset.univ
      have hsub : (∏ k : Fin M, (1 - m k)) = ∏ k : Fin M, (-m k + 1) :=
        Finset.prod_congr rfl fun k _ => by ring
      rw [hsub, h1]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
    rw [hprod]
    have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin M)).powerset, S.card ∈ Finset.range (M + 1) := fun S _ => by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin M))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    have hfilt : (Finset.univ : Finset (Fin M)).powerset.filter (fun S => S.card = r) =
        (Finset.univ : Finset (Fin M)).powersetCard r := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
  · intro r hr
    have hgt : M < r := by rw [Finset.mem_range] at hr; omega
    unfold fredholmTerm
    simp_rw [finite_rank_gram_det_eq_zero_of_gt hgt ψ, mul_zero, integral_zero, mul_zero]

end FredholmExpansion

/-! ### Section 3: Exact Finite Native-Wall Laplace = Fredholm Determinant (Checkpoint 1) -/

section NativeWallFredholm

/-- Linear change of variables `x = physicalCoord d.q E` from `wall d.q` to `Icc 1 2` for any
continuous function supported inside `Icc 1 2`. -/
theorem setIntegral_wall_physicalEnergy (d : Gas) (hℓ1 : -Real.log d.q ≤ 1)
    {h : ℝ → ℝ} (hsupp : ∀ E ∉ Icc (1 : ℝ) 2, h E = 0) :
    (∫ x in wall d.q, h (physicalEnergy d.q x)) =
      (bohrRawWallScale d.q * (-Real.log d.q) ^ 2) * ∫ E in Icc (1 : ℝ) 2, h E := by
  have hJ : 0 < bohrRawWallScale d.q * (-Real.log d.q) ^ 2 := physicalJacobian_pos d.h0 d.h1
  have hwall_eq : (∫ x in wall d.q, h (physicalEnergy d.q x)) = ∫ x : ℝ, h (physicalEnergy d.q x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    refine hsupp (physicalEnergy d.q x) fun hmem => hx ?_
    rw [← physicalCoord_physicalEnergy d.h0 d.h1 x]
    exact physicalCoord_mem_wall d.h0 d.h1 hℓ1 hmem
  have hIcc_eq : (∫ E in Icc (1 : ℝ) 2, h E) = ∫ E : ℝ, h E :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun E hE => hsupp E hE
  rw [hwall_eq, hIcc_eq]
  have hpe : (fun x : ℝ => h (physicalEnergy d.q x)) =
      fun x => (fun y => h (y / (bohrRawWallScale d.q * (-Real.log d.q) ^ 2))) (bohrRawWallScale d.q - x) := rfl
  rw [hpe, MeasureTheory.integral_sub_left_eq_self
      (fun y => h (y / (bohrRawWallScale d.q * (-Real.log d.q) ^ 2))) volume,
    Measure.integral_comp_div (fun E => h E) (bohrRawWallScale d.q * (-Real.log d.q) ^ 2),
    abs_of_pos hJ, smul_eq_mul]

/-- **First Discriminating Checkpoint:** Exact finite native-wall joint Laplace transform equals
the exact Fredholm determinant of `finitePhysicalKernel d` for EVERY continuous nonnegative
compactly supported test `φ` on `[1, 2]` (no restriction of the gas to `(1, 2)` beforehand). -/
theorem native_wall_general_laplace_eq_fredholm (d : Gas) (hℓ1 : -Real.log d.q ≤ 1)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : ∀ E ∉ Icc (1 : ℝ) 2, φ E = 0) :
    (∫ x, Real.exp (-∑ a : Fin d.M, φ (physicalEnergy d.q (x a))) ∂d.law) =
      fredholmDet (finitePhysicalKernel d) (fun E => 1 - Real.exp (-φ E)) := by
  let g : ℝ → ℝ := fun E => 1 - Real.exp (-φ E)
  have hg_cont : Continuous g := continuous_const.sub (Real.continuous_exp.comp hφ_cont.neg)
  have hg_supp : ∀ E ∉ Icc (1 : ℝ) 2, g E = 0 := fun E hE => by
    simp [g, hφ_supp E hE]
  let f : ℝ → ℝ := fun x => g (physicalEnergy d.q x)
  have hf_cont : Continuous f := hg_cont.comp (by unfold physicalEnergy; fun_prop)
  haveI : IsProbabilityMeasure ((nativeBand d.q).gas (roots d.q d.M)) := by
    rw [whole_box]; exact native_wall_probability d.h0 d.h1 d.hm
  -- Simultaneous orthonormalization of `roots d.q d.M` and diagonalization of `f` on `wall d.q`
  have hdet : ((nativeBand d.q).mass (roots d.q d.M)).det ≠ 0 := by
    rw [hankel_zero_eq_mass]; exact hankel_zero_det_ne_zero d
  obtain ⟨C, m, h0, h1⟩ := (nativeBand d.q).normalized (roots_cont d.h0 d.h1 d.M) hdet hf_cont
  let p := Band.mix (roots d.q d.M) C
  have hp_cont : ∀ k, Continuous (p k) := Band.mix_cont (roots_cont d.h0 d.h1 d.M) C
  -- Step 1: Evaluate the finite gas integral via `Band.expect`, `detAt_mix`, and Andréief (`integral_det_mul_det`)
  have hnorm_p : (∫ x, (detAt p x) ^ 2 ∂(nativeBand d.q).joint (Fin d.M)) = (d.M.factorial : ℝ) := by
    rw [normalization (nativeBand d.q) hp_cont, h0, Matrix.det_one, mul_one, Fintype.card_fin]
  have hC_det_Z : C.det ^ 2 * (nativeBand d.q).Z (roots d.q d.M) = (d.M.factorial : ℝ) := by
    have h := hnorm_p
    simp_rw [p, detAt_mix, mul_pow, integral_const_mul] at h
    exact h
  have hC_ne : C.det ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by norm_num), zero_mul] at hC_det_Z
    exact (by positivity : (0 : ℝ) < (d.M.factorial : ℝ)).ne' hC_det_Z.symm
  have hfac_ne : (d.M.factorial : ℝ) ≠ 0 := by positivity
  have hprod_eq : ∀ x : Fin d.M → ℝ,
      Real.exp (-∑ a : Fin d.M, φ (physicalEnergy d.q (x a))) = ∏ a : Fin d.M, (1 - f (x a)) := fun x => by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => by simp [f, g]
  have hgas_eq : (∫ x, Real.exp (-∑ a : Fin d.M, φ (physicalEnergy d.q (x a))) ∂d.law) =
      ∏ k : Fin d.M, (1 - m k) := by
    rw [Gas.law, ← whole_box]
    simp_rw [hprod_eq]
    rw [(nativeBand d.q).expect (roots_cont d.h0 d.h1 d.M)]
    have hrew : (∫ x, (detAt (roots d.q d.M) x) ^ 2 * ∏ a : Fin d.M, (1 - f (x a)) ∂(nativeBand d.q).joint (Fin d.M)) =
        (C.det ^ 2)⁻¹ * ∫ x, (detAt p x) ^ 2 * ∏ a : Fin d.M, (1 - f (x a)) ∂(nativeBand d.q).joint (Fin d.M) := by
      simp_rw [p, detAt_mix, mul_pow, mul_assoc, integral_const_mul]
      field_simp [hC_ne]
    rw [hrew]
    have handr : (∫ x, (detAt p x) ^ 2 * ∏ a : Fin d.M, (1 - f (x a)) ∂(nativeBand d.q).joint (Fin d.M)) =
        (d.M.factorial : ℝ) * (Matrix.of fun k l : Fin d.M =>
          ∫ y, p k y * p l y * (1 - f y) ∂(nativeBand d.q).μ).det := by
      have hdet_mul : ∀ x : Fin d.M → ℝ,
          (detAt p x) ^ 2 * ∏ a : Fin d.M, (1 - f (x a)) =
            (Matrix.of fun i j : Fin d.M => p i (x j) * (1 - f (x j))).det *
              (Matrix.of fun i j : Fin d.M => p i (x j)).det := fun x => by
        have hM : (Matrix.of fun i j : Fin d.M => p i (x j) * (1 - f (x j))) =
            (Matrix.of fun i j : Fin d.M => p i (x j)) * Matrix.diagonal (fun j => 1 - f (x j)) := by
          ext i j; simp [Matrix.mul_diagonal]
        rw [hM, Matrix.det_mul, Matrix.det_diagonal, detAt]; ring
      simp_rw [hdet_mul]
      have hint : ∀ i j : Fin d.M,
          Integrable (fun y => (p i y * (1 - f y)) * p j y) (nativeBand d.q).μ := fun i j =>
        (nativeBand d.q).ok (((hp_cont i).mul (continuous_const.sub hf_cont)).mul (hp_cont j))
      rw [Band.joint, CanonicalPacketTilt.integral_det_mul_det (nativeBand d.q).μ _ _ hint, Fintype.card_fin]
      congr 1; apply congrArg Matrix.det; ext k l
      simp only [Matrix.of_apply]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [handr]
    have hmat : (Matrix.of fun k l : Fin d.M => ∫ y, p k y * p l y * (1 - f y) ∂(nativeBand d.q).μ) =
        Matrix.diagonal (fun k => 1 - m k) := by
      ext k l
      have hsub : (∫ y, p k y * p l y * (1 - f y) ∂(nativeBand d.q).μ) =
          (∫ y, p k y * p l y * 1 ∂(nativeBand d.q).μ) - (∫ y, p k y * p l y * f y ∂(nativeBand d.q).μ) := by
        have hi1 : Integrable (fun y => p k y * p l y * 1) (nativeBand d.q).μ :=
          (nativeBand d.q).ok (((hp_cont k).mul (hp_cont l)).mul continuous_const)
        have hi2 : Integrable (fun y => p k y * p l y * f y) (nativeBand d.q).μ :=
          (nativeBand d.q).ok (((hp_cont k).mul (hp_cont l)).mul hf_cont)
        rw [← integral_sub hi1 hi2]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)
      have h0kl : (∫ y, p k y * p l y * 1 ∂(nativeBand d.q).μ) = (1 : Matrix (Fin d.M) (Fin d.M) ℝ) k l :=
        congrArg (fun M => M k l) h0
      have h1kl : (∫ y, p k y * p l y * f y ∂(nativeBand d.q).μ) = Matrix.diagonal m k l :=
        congrArg (fun M => M k l) h1
      simp only [Matrix.of_apply, hsub, h0kl, h1kl, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hmat, Matrix.det_diagonal]
    have hZ_ne : (nativeBand d.q).Z (roots d.q d.M) ≠ 0 := (nativeBand d.q).nonzero (roots_cont d.h0 d.h1 d.M)
    have hcancel : ((nativeBand d.q).Z (roots d.q d.M))⁻¹ * ((C.det ^ 2)⁻¹ * (d.M.factorial : ℝ)) = 1 := by
      rw [← hC_det_Z]; field_simp [hZ_ne, hC_ne]
    calc ((nativeBand d.q).Z (roots d.q d.M))⁻¹ * ((C.det ^ 2)⁻¹ * ((d.M.factorial : ℝ) * ∏ k, (1 - m k)))
        = (((nativeBand d.q).Z (roots d.q d.M))⁻¹ * ((C.det ^ 2)⁻¹ * (d.M.factorial : ℝ))) * ∏ k, (1 - m k) := by ring
      _ = ∏ k, (1 - m k) := by rw [hcancel, one_mul]
  -- Step 2: Pull back the diagonalized matrix to `[1, 2]` with Jacobian `J` and apply `finite_rank_det_eq_fredholm`
  let J := bohrRawWallScale d.q * (-Real.log d.q) ^ 2
  have hJ : 0 < J := physicalJacobian_pos d.h0 d.h1
  let ψ : Fin d.M → ℝ → ℝ := fun k E => Real.sqrt J * p k (physicalCoord d.q E)
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k =>
    continuous_const.mul ((hp_cont k).comp (by unfold physicalCoord; fun_prop))
  have hdiag : ∀ k l : Fin d.M, (∫ E in Icc (1 : ℝ) 2, ψ k E * ψ l E * g E) = if k = l then m k else 0 := fun k l => by
    have h1kl : (∫ x in wall d.q, p k x * p l x * f x) = if k = l then m k else 0 := by
      simpa only [Band.moments, Band.μ, nativeBand, Matrix.of_apply, Matrix.diagonal_apply] using
        congrArg (fun M => M k l) h1
    rw [← h1kl]
    let hE : ℝ → ℝ := fun E => p k (physicalCoord d.q E) * p l (physicalCoord d.q E) * g E
    have hh_supp : ∀ E ∉ Icc (1 : ℝ) 2, hE E = 0 := fun E hE' => by
      simp [hE, hg_supp E hE']
    have hpull := setIntegral_wall_physicalEnergy d hℓ1 hh_supp
    have hrew : (fun x : ℝ => hE (physicalEnergy d.q x)) = fun x => p k x * p l x * f x := by
      funext x; simp [hE, f, physicalCoord_physicalEnergy d.h0 d.h1 x]
    rw [hrew] at hpull
    rw [hpull, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun E _ => ?_
    dsimp only [ψ, hE]
    have hsq : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ.le
    linear_combination (p k (physicalCoord d.q E) * p l (physicalCoord d.q E) * g E) * hsq
  have hK_eq : (fun E F => ∑ k : Fin d.M, ψ k E * ψ k F) = finitePhysicalKernel d := by
    funext E F; exact finitePhysicalKernel_eq_of_orthonormal d C h0 E F
  rw [hgas_eq, finite_rank_det_eq_fredholm ψ hψ_cont g hg_cont m hdiag, hK_eq]

/-- Exact eight-packet raw Laplace transform equals the Fredholm determinant of `finitePhysicalKernel d`,
matching `hankel` ratio verbatim. -/
theorem native_wall_eight_packet_laplace_eq_fredholm (d : Gas) (hℓ1 : -Real.log d.q ≤ 1)
    (θ : Fin 8 → ℝ) :
    let φ : ℝ → ℝ := fun E => ∑ j : Fin 8, θ j * (amplitude j E) ^ 2
    (∫ x, Real.exp (-∑ j, θ j * full d x j) ∂d.law) =
      fredholmDet (finitePhysicalKernel d) (fun E => 1 - Real.exp (-φ E)) ∧
    (hankel d.q d.M (fun j => -θ j)).det / (hankel d.q d.M 0).det =
      fredholmDet (finitePhysicalKernel d) (fun E => 1 - Real.exp (-φ E)) := by
  intro φ
  have hφ_cont : Continuous φ := by
    refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
    unfold amplitude bump scaled
    have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
    exact ((hg.comp (continuous_const.sub ((by fun_prop : Continuous fun E : ℝ => 2 * ((8 : ℕ) * (E - 1) - (j.val + 1 / 2))).pow 2))).div_const _).pow 2
  have hφ_supp : ∀ E ∉ Icc (1 : ℝ) 2, φ E = 0 := fun E hE =>
    Finset.sum_eq_zero fun j _ => by rw [physical_amplitude, inside j hE]; simp
  have hsum_eq : ∀ x : Fin d.M → ℝ,
      (∑ j : Fin 8, θ j * full d x j) = ∑ a : Fin d.M, φ (physicalEnergy d.q (x a)) := fun x => by
    simp only [full, packet, weights, inv_one, one_mul, Function.comp_apply, φ]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h1 : (∫ x, Real.exp (-∑ j, θ j * full d x j) ∂d.law) =
      fredholmDet (finitePhysicalKernel d) (fun E => 1 - Real.exp (-φ E)) := by
    simp_rw [hsum_eq]
    exact native_wall_general_laplace_eq_fredholm d hℓ1 hφ_cont hφ_supp
  exact ⟨h1, (native_wall_raw_packet_laplace d θ).symm.trans h1⟩

end NativeWallFredholm

/-! ### Section 4: PSD Hadamard Bound, Fredholm Continuity, and Approved §1 DPP Interface -/

section FredholmConvergence

/-- PSD Hadamard bound: every `r × r` real symmetric PSD matrix with diagonal entries `≤ B` (`B > 0`)
satisfies `0 ≤ A.det ≤ B ^ r`. Proved in five lines via `PacketSpread.det_price`. -/
theorem posSemidef_det_le_pow {r : ℕ} {B : ℝ} (hB : 0 < B)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hdiag : ∀ i : Fin r, A i i ≤ B) :
    0 ≤ A.det ∧ A.det ≤ B ^ r := by
  refine ⟨hA.det_nonneg, ?_⟩
  have hAB : (B⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr hB.le)
  have hpr := det_price hAB
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul] at hpr
  have htr : B⁻¹ * A.trace - (r : ℝ) ≤ 0 := by
    have hsum : A.trace ≤ (r : ℝ) * B := by
      unfold Matrix.trace
      calc ∑ i : Fin r, A i i ≤ ∑ _i : Fin r, B := Finset.sum_le_sum fun i _ => hdiag i
        _ = (r : ℝ) * B := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB.le)
    rw [← mul_assoc, mul_comm B⁻¹ (r : ℝ), mul_assoc, inv_mul_cancel₀ hB.ne', mul_one] at hmul
    linarith
  have hle1 : (B⁻¹) ^ r * A.det ≤ 1 := hpr.trans (Real.exp_le_one_iff.mpr htr)
  have hBr : 0 < B ^ r := pow_pos hB r
  calc A.det = B ^ r * ((B⁻¹) ^ r * A.det) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, one_mul]
    _ ≤ B ^ r * 1 := mul_le_mul_of_nonneg_left hle1 hBr.le
    _ = B ^ r := mul_one _

/-- Uniform `B ^ r / r!` bound on the `r`-th Fredholm term over `[1, 2]^r` (which has volume `1`). -/
theorem fredholmTerm_abs_le {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hK_psd : ∀ (r : ℕ) (E : Fin r → ℝ), (∀ a, E a ∈ Icc (1 : ℝ) 2) →
      (Matrix.of fun a b : Fin r => K (E a) (E b)).PosSemidef)
    (hK_diag : ∀ E ∈ Icc (1 : ℝ) 2, K E E ≤ B)
    (hg_range : ∀ E ∈ Icc (1 : ℝ) 2, g E ∈ Icc (0 : ℝ) 1) (r : ℕ) :
    |fredholmTerm K g r| ≤ B ^ r / (r.factorial : ℝ) := by
  unfold fredholmTerm
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < r.factorial)]
  let S : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc (1 : ℝ) 2)
  have hvol : volume S = 1 := by
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
    norm_num
  have hbd : ∀ E ∈ S, ‖(∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K (E a) (E b)).det‖ ≤ B ^ r := fun E hE => by
    have hEa : ∀ a : Fin r, E a ∈ Icc (1 : ℝ) 2 := fun a => hE a (Set.mem_univ a)
    have hdet := posSemidef_det_le_pow hB (hK_psd r E hEa) fun a => hK_diag (E a) (hEa a)
    have hg0 : 0 ≤ ∏ a : Fin r, g (E a) := Finset.prod_nonneg fun a _ => (hg_range (E a) (hEa a)).1
    have hg1 : ∏ a : Fin r, g (E a) ≤ 1 := Finset.prod_le_one (fun a _ => (hg_range (E a) (hEa a)).1)
      (fun a _ => (hg_range (E a) (hEa a)).2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 hdet.1)]
    calc (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K (E a) (E b)).det
        ≤ 1 * B ^ r := mul_le_mul hg1 hdet.2 hdet.1 zero_le_one
      _ = B ^ r := one_mul _
  have hint_le : ‖∫ E in S, (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K (E a) (E b)).det‖ ≤ B ^ r := by
    have h1 := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S)
      (hs := by rw [hvol]; exact ENNReal.one_lt_top) hbd
    simpa [Measure.real, hvol] using h1
  rw [← Real.norm_eq_abs]
  calc (1 / (r.factorial : ℝ)) * ‖∫ E in S, (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K (E a) (E b)).det‖
      ≤ (1 / (r.factorial : ℝ)) * B ^ r := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = B ^ r / (r.factorial : ℝ) := by ring

/-- Uniform convergence of continuous PSD kernels on `[1, 2]²` implies convergence of the
Fredholm determinant `fredholmDet (K_n n) g → fredholmDet K g` for every continuous `g : [1, 2] → [0, 1]`. -/
theorem fredholmDet_tendsto_of_uniform {K_n : ℕ → ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hKn_cont : ∀ n, Continuous (fun p : ℝ × ℝ => K_n n p.1 p.2))
    (hKn_psd : ∀ n (r : ℕ) (E : Fin r → ℝ), (∀ a, E a ∈ Icc (1 : ℝ) 2) →
      (Matrix.of fun a b : Fin r => K_n n (E a) (E b)).PosSemidef)
    (hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    (hK_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ E ∈ Icc (1 : ℝ) 2, ∀ F ∈ Icc (1 : ℝ) 2,
      |K_n n E F - K E F| ≤ ε)
    (hg_cont : Continuous g) (hg_range : ∀ E ∈ Icc (1 : ℝ) 2, g E ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => fredholmDet (K_n n) g) atTop (𝓝 (fredholmDet K g)) := by
  have hcomp : IsCompact (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hK_cont.continuousOn
  let B : ℝ := max M₀ 0 + 1
  have hB_pos : 0 < B := by positivity
  have hK_bd : ∀ E ∈ Icc (1 : ℝ) 2, ∀ F ∈ Icc (1 : ℝ) 2, |K E F| ≤ max M₀ 0 := fun E hE F hF =>
    (by simpa [Real.norm_eq_abs] using hM₀ (E, F) ⟨hE, hF⟩ : |K E F| ≤ M₀).trans (le_max_left _ _)
  -- Eventually `K_n n` is bounded by `B` on `[1, 2]²`
  have hEv_bd : ∀ᶠ n in atTop, ∀ E ∈ Icc (1 : ℝ) 2, ∀ F ∈ Icc (1 : ℝ) 2, |K_n n E F| ≤ B := by
    filter_upwards [hK_unif 1 zero_lt_one] with n hn E hE F hF
    have h1 := hn E hE F hF
    have h2 := hK_bd E hE F hF
    have htri := abs_add_le (K_n n E F - K E F) (K E F)
    rw [sub_add_cancel] at htri
    dsimp only [B]; linarith only [htri, h1, h2]
  -- Each fixed `r`-th Fredholm term converges by dominated convergence on the compact cube `[1, 2]^r`
  have hterm_lim : ∀ r : ℕ, Tendsto (fun n => fredholmTerm (K_n n) g r) atTop (𝓝 (fredholmTerm K g r)) := fun r => by
    unfold fredholmTerm
    refine Tendsto.const_mul _ ?_
    let S : Set (Fin r → ℝ) := Set.univ.pi (fun _ => Icc (1 : ℝ) 2)
    have hvol : volume S = 1 := by rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]; norm_num
    have hS_comp : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
    have hF_meas : ∀ n, AEStronglyMeasurable
        (fun E : Fin r → ℝ => (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K_n n (E a) (E b)).det)
        (volume.restrict S) := fun n => by
      have hc : Continuous (fun E : Fin r → ℝ =>
          (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K_n n (E a) (E b)).det) := by
        refine (continuous_finset_prod _ fun a _ => hg_cont.comp (continuous_apply a)).mul ?_
        refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
        have hp : Continuous (fun E : Fin r → ℝ => (E a, E b)) :=
          (continuous_apply a).prodMk (continuous_apply b)
        exact (hKn_cont n).comp hp
      exact hc.aestronglyMeasurable
    have hbound_ev : ∀ᶠ n in atTop, ∀ᵐ E ∂volume.restrict S,
        ‖(∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K_n n (E a) (E b)).det‖ ≤ B ^ r := by
      filter_upwards [hEv_bd] with n hn
      refine (ae_restrict_mem hS_comp.measurableSet).mono fun E hE => ?_
      have hEa : ∀ a : Fin r, E a ∈ Icc (1 : ℝ) 2 := fun a => hE a (Set.mem_univ a)
      have hdet := posSemidef_det_le_pow hB_pos (hKn_psd n r E hEa)
        fun a => (le_abs_self _).trans (hn (E a) (hEa a) (E a) (hEa a))
      have hg0 : 0 ≤ ∏ a : Fin r, g (E a) := Finset.prod_nonneg fun a _ => (hg_range (E a) (hEa a)).1
      have hg1 : ∏ a : Fin r, g (E a) ≤ 1 := Finset.prod_le_one (fun a _ => (hg_range (E a) (hEa a)).1)
        (fun a _ => (hg_range (E a) (hEa a)).2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 hdet.1)]
      exact (mul_le_mul hg1 hdet.2 hdet.1 zero_le_one).trans_eq (one_mul _)
    have hpw : ∀ᵐ E ∂volume.restrict S,
        Tendsto (fun n => (∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K_n n (E a) (E b)).det)
          atTop (𝓝 ((∏ a : Fin r, g (E a)) * (Matrix.of fun a b => K (E a) (E b)).det)) := by
      refine (ae_restrict_mem hS_comp.measurableSet).mono fun E hE => ?_
      have hEa : ∀ a : Fin r, E a ∈ Icc (1 : ℝ) 2 := fun a => hE a (Set.mem_univ a)
      refine Tendsto.const_mul _ ?_
      have hmat : Tendsto (fun n => Matrix.of fun a b : Fin r => K_n n (E a) (E b))
          atTop (𝓝 (Matrix.of fun a b : Fin r => K (E a) (E b))) := by
        rw [tendsto_pi_nhds]; intro a; rw [tendsto_pi_nhds]; intro b
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hK_unif (ε / 2) (half_pos hε))
        exact ⟨N, fun n hn => by
          rw [Real.dist_eq]
          exact (hN n hn (E a) (hEa a) (E b) (hEa b)).trans_lt (half_lt_self hε)⟩
      exact (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hmat
    haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ r)
      (Eventually.of_forall hF_meas) hbound_ev (integrable_const _) hpw
  -- Dominated convergence for `tsum` with summable majorant `B ^ r / r!`
  have hsum : Summable (fun r : ℕ => B ^ r / (r.factorial : ℝ)) := Real.summable_pow_div_factorial B
  -- Restrict to the eventual tail where `|fredholmTerm (K_n n) g r| ≤ B ^ r / r!`
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv_bd
  have hshift : Tendsto (fun n => fredholmDet (K_n (n + N₀)) g) atTop (𝓝 (fredholmDet K g)) := by
    unfold fredholmDet
    refine tendsto_tsum_of_dominated_convergence hsum (fun r => (hterm_lim r).comp (tendsto_add_atTop_nat N₀))
      (Eventually.of_forall fun n r => ?_)
    rw [Real.norm_eq_abs]
    exact fredholmTerm_abs_le hB_pos (hKn_psd (n + N₀))
      (fun E hE => (le_abs_self _).trans (hN₀ (n + N₀) (Nat.le_add_left N₀ n) E hE E hE)) hg_range r
  exact (tendsto_add_atTop_iff_nat N₀).mp hshift

/-- **Continuum Limiting DPP Interface.**
Packet-family-agnostic: records ONLY the uniform kernel limit `finitePhysicalKernel → K` on
`[1, 2]²` (from the two-edge RHP uniform Cauchy operator inverse) and the limiting DPP
probability law `μ` on finite point configurations `Spectrum` satisfying the Fredholm Laplace
functional identity for every continuous nonnegative test `φ` supported on `[1, 2]`.
Contains NO receiver quotient, NO packet cumulant estimate, NO Euler coefficient, and NO
`NativeLimit` conclusion. -/
structure NativeLimitingDpp (κ : ℝ) (hκ : 0 < κ) where
  K : ℝ → ℝ → ℝ
  hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2)
  hK_unif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ E ∈ Icc (1 : ℝ) 2, ∀ F ∈ Icc (1 : ℝ) 2,
    |finitePhysicalKernel (nativeGas κ hκ n) E F - K E F| ≤ ε
  μ : Measure Spectrum
  hμ_prob : IsProbabilityMeasure μ
  hμ_laplace : ∀ φ : ℝ → ℝ, Continuous φ → (∀ E, 0 ≤ φ E) → (∀ E ∉ Icc (1 : ℝ) 2, φ E = 0) →
    (∫ w, Real.exp (-∑ a : Fin w.1, φ (w.2 a)) ∂μ) =
      fredholmDet K (fun E => 1 - Real.exp (-φ E))

attribute [instance] NativeLimitingDpp.hμ_prob

/-- General packet-family-agnostic joint Laplace convergence from `NativeLimitingDpp` along the
explicit coupled path `nativeGas κ hκ`. -/
theorem native_dpp_general_laplace_tendsto {κ : ℝ} (hκ : 0 < κ) (dpp : NativeLimitingDpp κ hκ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ E, 0 ≤ φ E)
    (hφ_supp : ∀ E ∉ Icc (1 : ℝ) 2, φ E = 0) :
    Tendsto (fun n => ∫ x, Real.exp (-∑ a : Fin (nativeGas κ hκ n).M,
        φ (physicalEnergy (nativeGas κ hκ n).q (x a))) ∂(nativeGas κ hκ n).law)
      atTop (𝓝 (∫ w, Real.exp (-∑ a : Fin w.1, φ (w.2 a)) ∂dpp.μ)) := by
  let g : ℝ → ℝ := fun E => 1 - Real.exp (-φ E)
  have hg_cont : Continuous g := continuous_const.sub (Real.continuous_exp.comp hφ_cont.neg)
  have hg_range : ∀ E ∈ Icc (1 : ℝ) 2, g E ∈ Icc (0 : ℝ) 1 := fun E _ =>
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hφ_nn E))),
     sub_le_self 1 (Real.exp_pos _).le⟩
  rw [dpp.hμ_laplace φ hφ_cont hφ_nn hφ_supp]
  have hEq : ∀ n, (∫ x, Real.exp (-∑ a : Fin (nativeGas κ hκ n).M,
      φ (physicalEnergy (nativeGas κ hκ n).q (x a))) ∂(nativeGas κ hκ n).law) =
      fredholmDet (finitePhysicalKernel (nativeGas κ hκ n)) g := fun n =>
    native_wall_general_laplace_eq_fredholm (nativeGas κ hκ n)
      (by simpa [nativeGas, neg_log_nativeQ] using nativeEll_le_one n) hφ_cont hφ_supp
  simp_rw [hEq]
  exact fredholmDet_tendsto_of_uniform (fun n => finitePhysicalKernel_continuous (nativeGas κ hκ n))
    (fun n _ E _ => finitePhysicalKernel_posSemidef (nativeGas κ hκ n) E)
    dpp.hK_cont dpp.hK_unif hg_cont hg_range

/-- Joint Laplace convergence for the eight-packet law `full (nativeGas κ hκ n)` → `packet` under
every nonnegative tilt `θ : Fin 8 → ℝ`. -/
theorem native_dpp_eight_packet_laplace_tendsto {κ : ℝ} (hκ : 0 < κ) (dpp : NativeLimitingDpp κ hκ)
    (θ : Fin 8 → ℝ) (hθ : ∀ j, 0 ≤ θ j) :
    Tendsto (fun n => ∫ x, Real.exp (-∑ j : Fin 8, θ j * full (nativeGas κ hκ n) x j)
        ∂(nativeGas κ hκ n).law)
      atTop (𝓝 (∫ w, Real.exp (-∑ j : Fin 8, θ j * packet w j) ∂dpp.μ)) := by
  let φ : ℝ → ℝ := fun E => ∑ j : Fin 8, θ j * (amplitude j E) ^ 2
  have hφ_cont : Continuous φ := by
    refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
    unfold amplitude bump scaled
    have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
    exact ((hg.comp (continuous_const.sub ((by fun_prop : Continuous fun E : ℝ => 2 * ((8 : ℕ) * (E - 1) - (j.val + 1 / 2))).pow 2))).div_const _).pow 2
  have hφ_nn : ∀ E, 0 ≤ φ E := fun E => Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (sq_nonneg _)
  have hφ_supp : ∀ E ∉ Icc (1 : ℝ) 2, φ E = 0 := fun E hE =>
    Finset.sum_eq_zero fun j _ => by rw [physical_amplitude, inside j hE]; simp
  have hfin : ∀ n (x : Fin (nativeGas κ hκ n).M → ℝ),
      (∑ j : Fin 8, θ j * full (nativeGas κ hκ n) x j) =
        ∑ a : Fin (nativeGas κ hκ n).M, φ (physicalEnergy (nativeGas κ hκ n).q (x a)) := fun n x => by
    simp only [full, packet, weights, inv_one, one_mul, Function.comp_apply, φ]
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hlim : ∀ w : Spectrum,
      (∑ j : Fin 8, θ j * packet w j) = ∑ a : Fin w.1, φ (w.2 a) := fun w => by
    simp only [packet, weights, inv_one, one_mul, φ]
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hfin, hlim]
  exact native_dpp_general_laplace_tendsto hκ dpp hφ_cont hφ_nn hφ_supp

end FredholmConvergence

end SixBirdsBH.Replica.Gravitational.PacketNative
