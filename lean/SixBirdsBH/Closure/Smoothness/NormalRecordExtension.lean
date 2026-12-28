import SixBirdsBH.Closure.Smoothness.ProtectedLocalReturn

/-! Extend a whole finite matrix test to the common occupation core.
This constructs the contractive readout and its two-slot identification
directly from the number-sector Gram calculation. -/
noncomputable section
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.NormalRecordExtension
open SixBirdsQGGR SixBirdsBH.Evaporation ProtectedSlots ProtectedModes ProtectedOscillators
open NormalRecordPrices ProtectedChartReturn ProtectedLocalReturn

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

variable {J G : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def expand (e : J → G) (T : CMatrix J J) : G →ₗ[ℂ] G where
  toFun x := ∑ i, (∑ j, T i j * ⟪e j,x⟫_ℂ) • e i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib,add_smul]
  map_smul' z x := by
    simp only [inner_smul_right,RingHom.id_apply,Finset.smul_sum,smul_smul,Finset.mul_sum]
    simp only [mul_left_comm z]

theorem compression (e : J → G) (he : Orthonormal ℂ e) (T : CMatrix J J) :
    pull e (expand e T) = T := by
  ext i j
  simp [pull,expand,orthonormal_iff_ite.mp he]

theorem bounded (e : J → G) (he : Orthonormal ℂ e) (T : CMatrix J J) (x : G) :
    ‖expand e T x‖ ≤ ‖T‖ * ‖x‖ := by
  let z : EuclideanSpace ℂ J := WithLp.toLp 2 fun i => ⟪e i,x⟫_ℂ
  have hz : ‖z‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    exact he.sum_inner_products_le x
  let A := Matrix.toEuclideanLin T
  have heq : ‖expand e T x‖ = ‖A z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    congr 1
    change ⟪∑ i, A z i • e i,∑ i, A z i • e i⟫_ℂ = _
    rw [he.inner_sum,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (RCLike.inner_apply' _ _).symm
  rw [heq]
  exact ((LinearMap.toContinuousLinearMap A).le_opNorm z).trans (mul_le_mul_of_nonneg_left hz
    (norm_nonneg _))

def extend (e : J → G) (he : Orthonormal ℂ e) (T : CMatrix J J) : G →L[ℂ] G :=
  (expand e T).mkContinuous ‖T‖ (bounded e he T)

theorem contract (e : J → G) (he : Orthonormal ℂ e) (T : CMatrix J J) :
    ‖extend e he T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

variable {F R C H : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype C] {n : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗ[ℂ] G) (q p : Rows F H) (q' p' : Rows F G)
    (P : Holder → H →ₗ[ℂ] H) (P' : Holder → G →ₗ[ℂ] G) (v : R → H)
    (hU : ∀ u w, ⟪U u,U w⟫_ℂ = ⟪u,w⟫_ℂ)
    (hq : swapRows U q q') (hp : swapRows U p p')
    (hP : ∀ t u, U (P t u) = P' t (U u))
    (hv : Ground (count q p) P v) (hr : Orthonormal ℂ v)
    (hc : Canonical (create q' p') (count q' p'))

omit [Fintype R] in
include hU hq hp hP hv hr hc in
theorem output_orthogonal :
    Orthonormal ℂ (after U q' p' P' v ∘ endBasis (n:=n)) := by
  have h : Orthonormal ℂ (after (n:=n) U q' p' P' v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨r,x⟩ ⟨s,y⟩
    rw [after_gram U q p q' p' P P' v hU hq hp hP hv hc,orthonormal_iff_ite.mp hr]
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | tauto
  exact h.comp _ endBasis.injective

variable (C) in
abbrev Tests (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] := C → G →L[ℂ] G

def installed (e : J → G) (he : Orthonormal ℂ e) (T : CQ C J) : Tests C G :=
  fun j => extend e he (T j)

theorem installed_bound (e : J → G) (he : Orthonormal ℂ e) (T : CQ C J)
    (ht : probes T) : ‖installed e he T‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => (contract e he _).trans (ht j))

/-- No isometry or compression identity on a finite output is assumed.
The remaining input is the full normal comparison on the exchanged field
and the actual coefficients of its finite restriction. -/
theorem installed_return
    (hU : ∀ u w, ⟪U u,U w⟫_ℂ = ⟪u,w⟫_ℂ)
    (hq : swapRows U q q') (hp : swapRows U p p')
    (hP : ∀ t u, U (P t u) = P' t (U u))
    (hv : Ground (count q p) P v) (hr : Orthonormal ℂ v)
    (hc : Canonical (create q' p') (count q' p'))
    (X : CQ C (Origin R F n)) (Y : CQ C (Display R F n))
    (μ ν₁ ν₂ ν₃ : Tests C G → ℝ) (d c row ready exportCost : ℝ)
    (hexp : Price μ ν₃ exportCost) (hready : Price ν₃ ν₂ (c*ready))
    (hrow : Price ν₂ ν₁ (c*row))
    (hload : Price ν₁ (fun T => ideal U q p P v X (fun j => (T j).toLinearMap)) d)
    (hactual : ∀ T, μ (installed _ (output_orthogonal (n:=n) U q p q' p' P P' v hU hq hp hP hv hr hc) T) =
      prob Y T) (u : Word F) :
    let W := E R F n
    let x := fun j => W * X j * Wᴴ
    (∀ j, ProtectedRecovery.recover occupy u (x j) = X j) ∧
    CompletedFlaggedBell.halfDistance Y x ≤ d + c*row + c*ready + exportCost ∧
    CompletedFlaggedBell.halfDistance (fun j => ProtectedRecovery.recover occupy u (Y j)) X ≤
      d + c*row + c*ready + exportCost := by
  let e := after U q' p' P' v ∘ endBasis (n:=n)
  have he : Orthonormal ℂ e := output_orthogonal U q p q' p' P P' v hU hq hp hP hv hr hc
  exact local_return U q p q' p' P P' v hq hp hP X Y μ ν₁ ν₂ ν₃ _ d c row ready exportCost
    hexp hready hrow hload (installed e he) (installed_bound e he)
    (fun T j => (T j).toLinearMap) (fun T j => compression e he (T j))
    hactual (fun _ => rfl) u

#print axioms installed_return
#print axioms compression
#print axioms bounded
#print axioms contract
#print axioms output_orthogonal
#print axioms installed_bound
end SixBirdsBH.Closure.Smoothness.NormalRecordExtension
