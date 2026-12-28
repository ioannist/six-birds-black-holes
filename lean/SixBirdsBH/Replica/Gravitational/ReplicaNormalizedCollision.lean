import SixBirdsBH.Replica.Gravitational.ReplicaGeometricCollision

/-!
# Normalized Ordered Collision Residues and Consumer Identification

Assembles the exact normalized difference functional `ΔJ = J_grav - J_co` on positive real
arcs `(B - T, T)` and `(T, B - T)` using the literal four-term receiving quotient
`ReplicaDirac.gravReceivingJ`, proves both ordered short-arc residues as `T ↓ 0`, and
identifies both inputs with their exact downstream consumers:

1. `SharedRealAxisCollisionData`: common physical dataset `(C, b₀, β, B, Z_Dir, M_geo, D_int, H_int)`
   sharing identical canonical spectral data (`canonZ`, `diracBaseF0`), identical thick-moduli cutoff `b₀`,
   identical reflecting NS annular determinant `Z_Dir`, and identical empty annular variance `C_ZZ(β, β)`.
2. `J_grav_real`, `J_co_real`, `deltaJ_real`, and `deltaJ_real_eq`: literal `ReplicaDirac.gravReceivingJ`
   instantiations on positive real arcs with exact algebraic cancellation of the shared empty annular
   variance `F₀ C_ZZ / Z³` and exact vanishing `g_Z^{co} = 0`.
3. `normalizedResidue`, `mul_deltaJ_right_tendsto`, `mul_deltaJ_left_tendsto`,
   `mul_deltaJ_symm_tendsto`, and `mul_deltaJ_both_orientations_at_shift`: prove that in BOTH ordered
   orientations `(B - T, T)` and `(T, B - T)` (including `B = β + 4 a`),
   `lim_{T ↓ 0} T ΔJ = (Z_C(B) / (2π Z_C(β))) (g_Z(B) / Z_C(B) - g_Z(β) / Z_C(β))`.
4. `J_grav_full_eq_J_grav_real`, `physical_ownCoeff_eq_gravReceivingJ`,
   `physical_ownCoeff_tendsto_J_co_real`, and `staged_physical_collision_return`: identify `J_grav_real`
   with the real-axis restriction of `ReplicaDirac.J_grav_full G` and identify `J_co_real` with the
   staged limit (`D_i → ∞`, then `ℓ_k ↓ 0`, then `T ↓ 0`) of `PhysicalCoMovingDensityData.toPhysicalOwnResponse`
   and `physicalJointDoubleCapSource`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set
open scoped BigOperators

/-! ### Section 1: Shared Physical Real-Axis Collision Dataset and Literal Four-Term Difference -/

section SharedCollisionDataset

/-- Common physical real-axis dataset feeding both the gravitational receiving functional `J_grav`
and the co-moving receiving functional `J_co` on positive real arcs `(S, T)` with `S + T = B`.
Both functionals share identical `(C, b₀, β, B)`, identical `F₀ = diracBaseF0`, identical `Z = canonZ`,
identical annular determinant `Z_Dir`, and identical empty annular variance `C_ZZ(β, β)`. -/
structure SharedRealAxisCollisionData where
  (C b₀ β B Z₀ K η : ℝ)
  (hC : 0 < C) (hb₀ : 0 < b₀) (hβ : 0 < β) (hB : 0 < B) (hZ₀ : 0 ≤ Z₀) (hK : 0 ≤ K) (hη : 0 ≤ η)
  (Z_Dir D_int P₀ P₁ : ℝ → ℝ)
  (M_geo H_int : ℝ → ℝ → ℝ → ℝ)
  hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀))
  hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀
  hM_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun b => M_geo b S T) (volume.restrict (Ioi b₀))
  hM_wind : ∀ b ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
    |M_geo b S T - primMarkedKernel C b S T| ≤ windingErrorConst C b₀ B * ReplicaDirac.jtTrumpet C B b
  (hP₀_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₀ L) (hP₁_nn : ∀ L ∈ Ioi b₀, 0 ≤ P₁ L)
  hP_bd : ∀ L ∈ Ioi b₀, P₀ L + P₁ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L)
  (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi b₀))) (hD_bd : ∀ L ∈ Ioi b₀, |D_int L| ≤ P₀ L)
  hH_meas : ∀ S T : ℝ, 0 < S → 0 < T → AEStronglyMeasurable (fun L => H_int L S T) (volume.restrict (Ioi b₀))
  hH_decomp : ∀ L ∈ Ioi b₀, ∀ S T : ℝ, 0 < S → 0 < T → S + T = B →
    |H_int L S T - D_int L * M_geo L S T| ≤ P₁ L * fkMassBound C L S T

namespace SharedRealAxisCollisionData

/-- Literal four-term gravitational receiving functional `J_grav(S, T; β)` via `ReplicaDirac.gravReceivingJ`
evaluated on positive real arcs `(S, T)`. -/
def J_grav_real (D : SharedRealAxisCollisionData) (S T : ℝ) : ℂ :=
  ReplicaDirac.gravReceivingJ
    (fun S' T' => (diracBaseF0 D.C S'.re T'.re : ℂ))
    (fun S' T' => (realMarkedHandle D.b₀ D.H_int S'.re T'.re : ℂ))
    (fun S' T' β' => (annularCFZ D.C D.b₀ β'.re D.Z_Dir D.M_geo S'.re T'.re : ℂ))
    (fun β' => (canonZ D.C β'.re : ℂ))
    (fun β' => (realUnmarkedHandle D.C D.b₀ β'.re D.D_int : ℂ))
    (fun β₁' β₂' => (annularCZZPair D.C D.b₀ β₁'.re β₂'.re D.Z_Dir : ℂ))
    (S : ℂ) (T : ℂ) (D.β : ℂ)

/-- Literal four-term co-moving receiving functional `J_co(S, T; β)` via `ReplicaDirac.gravReceivingJ`
on the same shared `(F₀, Z, Z_Dir, C_ZZ)` with `g_Z^{co} = 0` and primitive marked kernel `M_prim`. -/
def J_co_real (D : SharedRealAxisCollisionData) (S T : ℝ) : ℂ :=
  ReplicaDirac.gravReceivingJ
    (fun S' T' => (diracBaseF0 D.C S'.re T'.re : ℂ))
    (fun S' T' => (physicalFeatureMean D.C D.b₀ D.Z_Dir S'.re T'.re : ℂ))
    (fun S' T' β' => (annularCFZ D.C D.b₀ β'.re D.Z_Dir (primMarkedKernel D.C) S'.re T'.re : ℂ))
    (fun β' => (canonZ D.C β'.re : ℂ))
    (fun _ => (gZ_co : ℂ))
    (fun β₁' β₂' => (annularCZZPair D.C D.b₀ β₁'.re β₂'.re D.Z_Dir : ℂ))
    (S : ℂ) (T : ℂ) (D.β : ℂ)

/-- Normalized difference functional `ΔJ(S, T; β) = J_grav(S, T; β) - J_co(S, T; β)` on real arcs. -/
def deltaJ_real (D : SharedRealAxisCollisionData) (S T : ℝ) : ℂ :=
  D.J_grav_real S T - D.J_co_real S T

/-- Real-valued scalar form of `ΔJ(S, T; β)` after exact cancellation of the shared `F₀ C_ZZ / Z³` term
and `g_Z^{co} = 0`. -/
def deltaJ_scalar (D : SharedRealAxisCollisionData) (S T : ℝ) : ℝ :=
  (realMarkedHandle D.b₀ D.H_int S T - physicalFeatureMean D.C D.b₀ D.Z_Dir S T) / canonZ D.C D.β -
    diracBaseF0 D.C S T * realUnmarkedHandle D.C D.b₀ D.β D.D_int / (canonZ D.C D.β) ^ 2 -
    (annularCFZ D.C D.b₀ D.β D.Z_Dir D.M_geo S T -
      annularCFZ D.C D.b₀ D.β D.Z_Dir (primMarkedKernel D.C) S T) / (canonZ D.C D.β) ^ 2

/-- Target normalized collision residue `(Z_C(B) / (2π Z_C(β))) (g_Z(B) / Z_C(B) - g_Z(β) / Z_C(β))`. -/
def normalizedResidue (D : SharedRealAxisCollisionData) : ℝ :=
  (canonZ D.C D.B / (2 * Real.pi * canonZ D.C D.β)) *
    (realUnmarkedHandle D.C D.b₀ D.B D.D_int / canonZ D.C D.B -
      realUnmarkedHandle D.C D.b₀ D.β D.D_int / canonZ D.C D.β)

/-- Exact algebraic cancellation of the shared empty annular variance `F₀ C_ZZ / Z³` and `g_Z^{co} = 0`
in `ΔJ(S, T; β) = J_grav(S, T; β) - J_co(S, T; β)`. -/
theorem deltaJ_real_eq (D : SharedRealAxisCollisionData) (S T : ℝ) :
    D.deltaJ_real S T = (D.deltaJ_scalar S T : ℂ) := by
  unfold deltaJ_real J_grav_real J_co_real deltaJ_scalar ReplicaDirac.gravReceivingJ ReplicaDirac.ownReceivingQuotient
  rw [gZ_co_eq_zero]; simp only [Complex.ofReal_re, Complex.ofReal_zero, mul_zero, zero_div, sub_zero]; push_cast; ring

/-! ### Section 2: Ordered Short-Arc Normalized Difference Residues (Both Orientations) -/

private lemma normalizedResidue_algebra (D : SharedRealAxisCollisionData) :
    (realUnmarkedHandle D.C D.b₀ D.B D.D_int / (2 * Real.pi) - 0) / canonZ D.C D.β -
      (canonZ D.C D.B / (2 * Real.pi)) * realUnmarkedHandle D.C D.b₀ D.β D.D_int / (canonZ D.C D.β) ^ 2 -
      0 / (canonZ D.C D.β) ^ 2 = D.normalizedResidue := by
  unfold normalizedResidue
  field_simp [(canonZ_pos D.hC D.hB).ne', (canonZ_pos D.hC D.hβ).ne', Real.pi_pos.ne']; ring

private lemma mul_deltaJ_orient_tendsto (D : SharedRealAxisCollisionData)
    {Sf Tf : ℝ → ℝ}
    (h1 : Tendsto (fun T : ℝ => T * realMarkedHandle D.b₀ D.H_int (Sf T) (Tf T)) (𝓝[>] 0)
      (𝓝 (realUnmarkedHandle D.C D.b₀ D.B D.D_int / (2 * Real.pi))))
    (h2 : Tendsto (fun T : ℝ => T * physicalFeatureMean D.C D.b₀ D.Z_Dir (Sf T) (Tf T)) (𝓝[>] 0) (𝓝 0))
    (h3 : Tendsto (fun T : ℝ => T * diracBaseF0 D.C (Sf T) (Tf T)) (𝓝[>] 0)
      (𝓝 (canonZ D.C D.B / (2 * Real.pi))))
    (h4 : Tendsto (fun T : ℝ => T * (annularCFZ D.C D.b₀ D.β D.Z_Dir D.M_geo (Sf T) (Tf T) -
        annularCFZ D.C D.b₀ D.β D.Z_Dir (primMarkedKernel D.C) (Sf T) (Tf T))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T : ℝ => (T : ℂ) * D.deltaJ_real (Sf T) (Tf T)) (𝓝[>] 0)
      (𝓝 (D.normalizedResidue : ℂ)) := by
  have hscal : Tendsto (fun T : ℝ => T * D.deltaJ_scalar (Sf T) (Tf T)) (𝓝[>] 0) (𝓝 D.normalizedResidue) := by
    have hcomb := (((h1.sub h2).div_const (canonZ D.C D.β)).sub
      ((h3.mul_const (realUnmarkedHandle D.C D.b₀ D.β D.D_int)).div_const ((canonZ D.C D.β) ^ 2))).sub
      (h4.div_const ((canonZ D.C D.β) ^ 2))
    rw [D.normalizedResidue_algebra] at hcomb
    exact hcomb.congr fun T => by unfold deltaJ_scalar; ring
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hscal).congr fun T => ?_
  rw [Function.comp_apply, D.deltaJ_real_eq, Complex.ofReal_mul]

/-- Right-ordered short-arc normalized difference residue on positive real arcs `(B - T, T)`:
`lim_{T ↓ 0} T ΔJ(B - T, T; β) = (Z_C(B) / (2π Z_C(β))) (g_Z(B) / Z_C(B) - g_Z(β) / Z_C(β))`. -/
theorem mul_deltaJ_right_tendsto (D : SharedRealAxisCollisionData) :
    Tendsto (fun T : ℝ => (T : ℂ) * D.deltaJ_real (D.B - T) T) (𝓝[>] 0)
      (𝓝 (D.normalizedResidue : ℂ)) :=
  D.mul_deltaJ_orient_tendsto
    (mul_realMarkedHandle_right_tendsto D.hC D.hb₀ D.hB D.hK D.hη
      D.hP₀_nn D.hP₁_nn D.hP_bd D.hD_meas D.hD_bd D.hM_wind D.hH_meas D.hH_decomp)
    (mul_physicalFeatureMean_right_tendsto_zero D.hC D.hb₀ D.hZ₀ D.hB D.hZ_meas D.hZ_bd)
    (mul_diracBaseF0_right_tendsto D.hC D.hB)
    (mul_annularCFZ_diff_both_tendsto_zero D.hC D.hb₀ D.hB D.hβ D.hZ₀ D.hZ_meas D.hZ_bd
      D.hM_meas D.hM_wind).1

/-- Left-ordered short-arc normalized difference residue on positive real arcs `(T, B - T)`:
`lim_{T ↓ 0} T ΔJ(T, B - T; β) = (Z_C(B) / (2π Z_C(β))) (g_Z(B) / Z_C(B) - g_Z(β) / Z_C(β))`. -/
theorem mul_deltaJ_left_tendsto (D : SharedRealAxisCollisionData) :
    Tendsto (fun T : ℝ => (T : ℂ) * D.deltaJ_real T (D.B - T)) (𝓝[>] 0)
      (𝓝 (D.normalizedResidue : ℂ)) :=
  D.mul_deltaJ_orient_tendsto
    (mul_realMarkedHandle_left_tendsto D.hC D.hb₀ D.hB D.hK D.hη
      D.hP₀_nn D.hP₁_nn D.hP_bd D.hD_meas D.hD_bd D.hM_wind D.hH_meas D.hH_decomp)
    (mul_physicalFeatureMean_left_tendsto_zero D.hC D.hb₀ D.hZ₀ D.hB D.hZ_meas D.hZ_bd)
    (mul_diracBaseF0_left_tendsto D.hC D.hB)
    (mul_annularCFZ_diff_both_tendsto_zero D.hC D.hb₀ D.hB D.hβ D.hZ₀ D.hZ_meas D.hZ_bd
      D.hM_meas D.hM_wind).2

/-- Symmetric-sum short-arc normalized difference residue:
`lim_{T ↓ 0} T (ΔJ(B - T, T; β) + ΔJ(T, B - T; β)) = 2 * normalizedResidue`. -/
theorem mul_deltaJ_symm_tendsto (D : SharedRealAxisCollisionData) :
    Tendsto (fun T : ℝ => (T : ℂ) * (D.deltaJ_real (D.B - T) T + D.deltaJ_real T (D.B - T))) (𝓝[>] 0)
      (𝓝 ((2 * D.normalizedResidue : ℝ) : ℂ)) := by
  have hadd := D.mul_deltaJ_right_tendsto.add D.mul_deltaJ_left_tendsto
  refine (hadd.congr fun T => by ring).trans (le_of_eq ?_)
  congr 1; push_cast; ring

/-- Specialization to the physical double-cap total arc length `B = β + 4 a` (`a > 0`):
both ordered residues equal `(Z_C(β + 4a) / (2π Z_C(β))) (g_Z(β + 4a) / Z_C(β + 4a) - g_Z(β) / Z_C(β))`. -/
theorem mul_deltaJ_both_orientations_at_shift (D : SharedRealAxisCollisionData) {a : ℝ}
    (hB_eq : D.B = D.β + 4 * a) :
    Tendsto (fun T : ℝ => (T : ℂ) * D.deltaJ_real (D.β + 4 * a - T) T) (𝓝[>] 0)
      (𝓝 (((canonZ D.C (D.β + 4 * a) / (2 * Real.pi * canonZ D.C D.β)) *
        (realUnmarkedHandle D.C D.b₀ (D.β + 4 * a) D.D_int / canonZ D.C (D.β + 4 * a) -
          realUnmarkedHandle D.C D.b₀ D.β D.D_int / canonZ D.C D.β) : ℝ) : ℂ)) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * D.deltaJ_real T (D.β + 4 * a - T)) (𝓝[>] 0)
      (𝓝 (((canonZ D.C (D.β + 4 * a) / (2 * Real.pi * canonZ D.C D.β)) *
        (realUnmarkedHandle D.C D.b₀ (D.β + 4 * a) D.D_int / canonZ D.C (D.β + 4 * a) -
          realUnmarkedHandle D.C D.b₀ D.β D.D_int / canonZ D.C D.β) : ℝ) : ℂ)) := by
  have hR := D.mul_deltaJ_right_tendsto
  have hL := D.mul_deltaJ_left_tendsto
  unfold normalizedResidue at hR hL
  rw [hB_eq] at hR hL
  exact ⟨hR, hL⟩

end SharedRealAxisCollisionData

end SharedCollisionDataset

/-! ### Section 3: Exact Downstream Consumer Identification (Gravitational and Co-Moving) -/

section ConsumerIdentification

variable {SpinSection : Type*}

/-- Real-axis restriction agreement between a full-domain geometric source `G` and `D`:
both share the identical parameters `(C, b₀, β)`, identical canonical `Z₁` and `F₀`, identical
thick-moduli handle data `(D_int, H_int)` at the fixed spin section `G.σ`, and identical reflecting
NS annular data `(Z_dirac, M_geo)` on positive real arcs. -/
structure GeometricConsumerMatch (D : SharedRealAxisCollisionData)
    (G : ReplicaDirac.IndependentDiracGeometricSource SpinSection) : Prop where
  (hC : G.C₁ = D.C) (hb₀ : G.b₀ = D.b₀) (hβ : G.β = D.β) (hZ₁ : G.Z₁ = (canonZ D.C D.β : ℂ))
  hF₀ : ∀ S T : ℝ, 0 < S → 0 < T → G.F₀ (S : ℂ) (T : ℂ) = (diracBaseF0 D.C S T : ℂ)
  (hD_int : ∀ L ∈ Ioi D.b₀, G.D_int G.σ L = (D.D_int L : ℂ)) (hZ_dirac : ∀ b ∈ Ioi D.b₀, G.Z_dirac b = (D.Z_Dir b : ℂ))
  hH_int : ∀ L ∈ Ioi D.b₀, ∀ S T : ℝ, 0 < S → 0 < T → G.H_int G.σ L (S : ℂ) (T : ℂ) = (D.H_int L S T : ℂ)
  hM_geo : ∀ b ∈ Ioi D.b₀, ∀ S T : ℝ, 0 < S → 0 < T → G.M_geo b (S : ℂ) (T : ℂ) = (D.M_geo b S T : ℂ)

private lemma ofReal_setIntegral_eq {s : Set ℝ} (f : ℝ → ℝ) :
    ((∫ x in s, f x : ℝ) : ℂ) = ∫ x in s, (f x : ℂ) := by
  simpa using (_root_.integral_ofReal (𝕜 := ℂ) (f := f) (μ := volume.restrict s)).symm

/-- Exact identification of `ReplicaDirac.gZ_full G` with `realUnmarkedHandle`. -/
theorem gZ_full_eq_realUnmarkedHandle {D : SharedRealAxisCollisionData}
    {G : ReplicaDirac.IndependentDiracGeometricSource SpinSection} (hM : GeometricConsumerMatch D G) :
    ReplicaDirac.gZ_full G = (realUnmarkedHandle D.C D.b₀ D.β D.D_int : ℂ) := by
  unfold ReplicaDirac.gZ_full ReplicaDirac.unmarkedHandleIntegrand realUnmarkedHandle
  rw [hM.hb₀, hM.hC, hM.hβ, Complex.ofReal_mul, ofReal_setIntegral_eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun L hL => by rw [hM.hD_int L hL]; push_cast; ring

/-- Exact identification of `ReplicaDirac.gF_full G` with `realMarkedHandle` on positive real arcs. -/
theorem gF_full_eq_realMarkedHandle {D : SharedRealAxisCollisionData}
    {G : ReplicaDirac.IndependentDiracGeometricSource SpinSection} (hM : GeometricConsumerMatch D G)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    ReplicaDirac.gF_full G (S : ℂ) (T : ℂ) = (realMarkedHandle D.b₀ D.H_int S T : ℂ) := by
  unfold ReplicaDirac.gF_full ReplicaDirac.markedHandleIntegrand realMarkedHandle
  rw [hM.hb₀, Complex.ofReal_mul, ofReal_setIntegral_eq, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun L hL => by rw [hM.hH_int L hL S T hS hT]; push_cast; ring

/-- Exact identification of `ReplicaDirac.C_FZ_full G` with `annularCFZ` on positive real arcs. -/
theorem C_FZ_full_eq_annularCFZ {D : SharedRealAxisCollisionData}
    {G : ReplicaDirac.IndependentDiracGeometricSource SpinSection} (hM : GeometricConsumerMatch D G)
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    ReplicaDirac.C_FZ_full G (S : ℂ) (T : ℂ) = (annularCFZ D.C D.b₀ D.β D.Z_Dir D.M_geo S T : ℂ) := by
  unfold ReplicaDirac.C_FZ_full ReplicaDirac.annularCFZIntegrand annularCFZ
  rw [hM.hb₀, hM.hC, hM.hβ, ofReal_setIntegral_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun b hb => by rw [hM.hZ_dirac b hb, hM.hM_geo b hb S T hS hT]; push_cast; ring

/-- Exact identification of `ReplicaDirac.C_ZZ_full G` with `annularCZZPair`. -/
theorem C_ZZ_full_eq_annularCZZPair {D : SharedRealAxisCollisionData}
    {G : ReplicaDirac.IndependentDiracGeometricSource SpinSection} (hM : GeometricConsumerMatch D G) :
    ReplicaDirac.C_ZZ_full G = (annularCZZPair D.C D.b₀ D.β D.β D.Z_Dir : ℂ) := by
  unfold ReplicaDirac.C_ZZ_full ReplicaDirac.annularCZZIntegrand annularCZZPair
  rw [hM.hb₀, hM.hC, hM.hβ, ofReal_setIntegral_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun b hb => by rw [hM.hZ_dirac b hb]; push_cast; ring

/-- **Exact Gravitational Consumer Identification:**
on every positive real arc pair `(S, T)`, the literal gravitational receiving functional
`ReplicaDirac.J_grav_full G (S : ℂ) (T : ℂ)` equals `D.J_grav_real S T`. -/
theorem J_grav_full_eq_J_grav_real {D : SharedRealAxisCollisionData}
    {G : ReplicaDirac.IndependentDiracGeometricSource SpinSection}
    (hM : GeometricConsumerMatch D G) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    ReplicaDirac.J_grav_full G (S : ℂ) (T : ℂ) = D.J_grav_real S T := by
  unfold ReplicaDirac.J_grav_full SharedRealAxisCollisionData.J_grav_real
  unfold ReplicaDirac.gravReceivingJ ReplicaDirac.ownReceivingQuotient
  simp only [Complex.ofReal_re]
  rw [hM.hZ₁, hM.hF₀ S T hS hT, gF_full_eq_realMarkedHandle hM hS hT,
    gZ_full_eq_realUnmarkedHandle hM, C_FZ_full_eq_annularCFZ hM hS hT,
    C_ZZ_full_eq_annularCZZPair hM]

/-- **Exact Co-Moving Finite-Head Consumer Identification:**
for any finite-head physical co-moving source `P`, the `D → ∞` receiving coefficient
`(P.toPhysicalOwnResponse hβ hEq_cont S T).ownCoeff` equals the literal four-term
`ReplicaDirac.gravReceivingJ` with `gZ = 0`. -/
theorem physical_ownCoeff_eq_gravReceivingJ (P : PhysicalCoMovingDensityData) {β : ℝ} (hβ : 0 < β)
    (hEq_cont : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw)) (S T : ℂ) :
    (P.toPhysicalOwnResponse hβ hEq_cont S T).ownCoeff =
      ReplicaDirac.gravReceivingJ
        P.physicalFBase
        (fun S' T' => ∑ n : P.I, P.physicalQMat S' T' n n)
        (fun S' T' _ => ∑ n : P.I, P.physicalLRow S' T' n * P.physicalVRow β n)
        (fun _ => P.physicalZBase β)
        (fun _ => (gZ_co : ℂ))
        (fun _ _ => ∑ n : P.I, (P.physicalVRow β n) ^ 2)
        S T (β : ℂ) := by
  rw [(P.toPhysicalOwnResponse hβ hEq_cont S T).ownCoeff_eq]
  unfold ReplicaDirac.gravReceivingJ ReplicaDirac.ownReceivingQuotient
  rw [gZ_co_eq_zero]; dsimp only [PhysicalCoMovingDensityData.toPhysicalOwnResponse]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]; rfl

/-- **Stage 2 Physical Return (`ℓ_k ↓ 0` after `D → ∞`) on Fixed Positive Real Arcs:**
if a sequence of finite-head physical co-moving sources `P_k` has its base partition, base
two-point kernel, diagonal quadratic mean, marked/empty covariance, and empty variance
converging to the physical co-moving operands of `D` at `(S, T)`, then their `D → ∞`
coefficients `(P_k.toPhysicalOwnResponse ...).ownCoeff` converge to `D.J_co_real S T`. -/
theorem physical_ownCoeff_tendsto_J_co_real (D : SharedRealAxisCollisionData)
    (P : ℕ → PhysicalCoMovingDensityData)
    (hEq_cont : ∀ k, ContinuousOn (P k).E_q (Icc (-(P k).a_raw) (P k).a_raw))
    {S T : ℝ}
    (hZ_lim : Tendsto (fun k => (P k).physicalZBase D.β) atTop (𝓝 (canonZ D.C D.β : ℂ)))
    (hF₀_lim : Tendsto (fun k => (P k).physicalFBase (S : ℂ) (T : ℂ)) atTop (𝓝 (diracBaseF0 D.C S T : ℂ)))
    (hgF_lim : Tendsto (fun k => ∑ n : (P k).I, (P k).physicalQMat (S : ℂ) (T : ℂ) n n) atTop
      (𝓝 (physicalFeatureMean D.C D.b₀ D.Z_Dir S T : ℂ)))
    (hCFZ_lim : Tendsto (fun k => ∑ n : (P k).I, (P k).physicalLRow (S : ℂ) (T : ℂ) n * (P k).physicalVRow D.β n)
      atTop (𝓝 (annularCFZ D.C D.b₀ D.β D.Z_Dir (primMarkedKernel D.C) S T : ℂ)))
    (hCZZ_lim : Tendsto (fun k => ∑ n : (P k).I, ((P k).physicalVRow D.β n) ^ 2)
      atTop (𝓝 (annularCZZPair D.C D.b₀ D.β D.β D.Z_Dir : ℂ))) :
    Tendsto (fun k => ((P k).toPhysicalOwnResponse D.hβ (hEq_cont k) (S : ℂ) (T : ℂ)).ownCoeff)
      atTop (𝓝 (D.J_co_real S T)) := by
  have hZne : (canonZ D.C D.β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (canonZ_pos D.hC D.hβ).ne'
  refine (((hgF_lim.div hZ_lim hZne).sub (hCFZ_lim.div (hZ_lim.pow 2) (pow_ne_zero 2 hZne))).add
    ((hF₀_lim.mul hCZZ_lim).div (hZ_lim.pow 3) (pow_ne_zero 3 hZne))).congr' (Eventually.of_forall fun k => ?_) |>.trans (le_of_eq ?_)
  · rw [physical_ownCoeff_eq_gravReceivingJ]; unfold ReplicaDirac.gravReceivingJ ReplicaDirac.ownReceivingQuotient
    rw [gZ_co_eq_zero]; simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero, Pi.div_apply]
  · unfold SharedRealAxisCollisionData.J_co_real ReplicaDirac.gravReceivingJ ReplicaDirac.ownReceivingQuotient
    rw [gZ_co_eq_zero]; simp only [Complex.ofReal_re, Complex.ofReal_zero, mul_zero, zero_div, sub_zero]

/-- **Master Staged Real-Axis Collision Return (Preserving Exact Limit Order `D → ∞`, then `ℓ_k ↓ 0`, then `T ↓ 0`):**
on one shared physical dataset `(D, G, P_k)` with gravitational consumer `G` matching `D` on positive real
arcs and physical co-moving sequence `P_k`:
1. (Stage 1, `D → ∞` at fixed `k` and fixed positive real arcs `(S, T)`): the actual finite-head physical
   own ratio converges to `((P k).toPhysicalOwnResponse ...).ownCoeff`.
2. (Stage 2, `k → ∞` at fixed positive real arcs `(S, T)`): those finite-head coefficients converge to
   `D.J_co_real S T`.
3. (Stage 3, `T ↓ 0` in BOTH ordered orientations `(B - T, T)` and `(T, B - T)`):
   `T (ReplicaDirac.J_grav_full G - D.J_co_real)` converges to
   `(Z_C(B) / (2π Z_C(β))) (g_Z(B) / Z_C(B) - g_Z(β) / Z_C(β))`. -/
theorem staged_physical_collision_return (D : SharedRealAxisCollisionData)
    (G : ReplicaDirac.IndependentDiracGeometricSource SpinSection)
    (hMatch : GeometricConsumerMatch D G)
    (P : ℕ → PhysicalCoMovingDensityData)
    (he_cont : ∀ k, ContinuousOn (P k).e_canon (Icc (-(P k).a_raw) (P k).a_raw))
    (hEq_cont : ∀ k, ContinuousOn (P k).E_q (Icc (-(P k).a_raw) (P k).a_raw))
    (hZ_lim : Tendsto (fun k => (P k).physicalZBase D.β) atTop (𝓝 (canonZ D.C D.β : ℂ)))
    (hF₀_lim : ∀ S T : ℝ, 0 < S → 0 < T →
      Tendsto (fun k => (P k).physicalFBase (S : ℂ) (T : ℂ)) atTop (𝓝 (diracBaseF0 D.C S T : ℂ)))
    (hgF_lim : ∀ S T : ℝ, 0 < S → 0 < T →
      Tendsto (fun k => ∑ n : (P k).I, (P k).physicalQMat (S : ℂ) (T : ℂ) n n) atTop
        (𝓝 (physicalFeatureMean D.C D.b₀ D.Z_Dir S T : ℂ)))
    (hCFZ_lim : ∀ S T : ℝ, 0 < S → 0 < T →
      Tendsto (fun k => ∑ n : (P k).I, (P k).physicalLRow (S : ℂ) (T : ℂ) n * (P k).physicalVRow D.β n)
        atTop (𝓝 (annularCFZ D.C D.b₀ D.β D.Z_Dir (primMarkedKernel D.C) S T : ℂ)))
    (hCZZ_lim : Tendsto (fun k => ∑ n : (P k).I, ((P k).physicalVRow D.β n) ^ 2)
      atTop (𝓝 (annularCZZPair D.C D.b₀ D.β D.β D.Z_Dir : ℂ))) :
    (∀ (k : ℕ) {S T : ℝ}, 0 < S → 0 < T →
      let R := (P k).toPhysicalOwnResponse D.hβ (hEq_cont k) (S : ℂ) (T : ℂ)
      Tendsto (fun Dn : ℕ =>
          ((((P k).toFiniteHeadDensitySource.receivingScale Dn : ℝ) : ℂ) ^ 2) *
            (modeExpect (P k).I Dn
              (fun ω => (P k).physicalTwoPointObs (S : ℂ) (T : ℂ) Dn ω / (P k).physicalEmptyObs D.β Dn ω) -
              R.A_base / R.Z_base))
        atTop (𝓝 R.ownCoeff)) ∧
    (∀ {S T : ℝ} (_hS : 0 < S) (_hT : 0 < T),
      Tendsto (fun k => ((P k).toPhysicalOwnResponse D.hβ (hEq_cont k) (S : ℂ) (T : ℂ)).ownCoeff)
        atTop (𝓝 (D.J_co_real S T))) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G ((D.B - T : ℝ) : ℂ) (T : ℂ) -
        D.J_co_real (D.B - T) T)) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G (T : ℂ) ((D.B - T : ℝ) : ℂ) -
        D.J_co_real T (D.B - T))) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k S T hS hT
    exact (P k).physical_ownRatio_tendsto D.hβ (by simpa using hS) (by simpa using hT) (he_cont k) (hEq_cont k)
  · intro S T hS hT
    exact physical_ownCoeff_tendsto_J_co_real D P hEq_cont hZ_lim (hF₀_lim S T hS hT)
      (hgF_lim S T hS hT) (hCFZ_lim S T hS hT) hCZZ_lim
  · refine D.mul_deltaJ_right_tendsto.congr' (by
      filter_upwards [Ioo_mem_nhdsGT D.hB] with T hT
      unfold SharedRealAxisCollisionData.deltaJ_real; rw [J_grav_full_eq_J_grav_real hMatch (sub_pos.mpr hT.2) hT.1])
  · refine D.mul_deltaJ_left_tendsto.congr' (by
      filter_upwards [Ioo_mem_nhdsGT D.hB] with T hT
      unfold SharedRealAxisCollisionData.deltaJ_real; rw [J_grav_full_eq_J_grav_real hMatch hT.1 (sub_pos.mpr hT.2)])

end ConsumerIdentification

/-! ### Section 4: Constructive `C¹` Plateau Cutoff, IVT Quantile Preimage, and Finite-Sine-Sum Bridge -/

section CutoffAndFiniteSineBridge

/-- Elementary cubic Hermite ramp `0` on `(-∞, 0]`, `3 t² - 2 t³` on `(0, 1)`, `1` on `[1, ∞)`. -/
def hermiteRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

/-- Continuous derivative of `hermiteRamp`: `6 t (1 - t)` on `(0, 1)`, `0` outside. -/
def hermiteRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 6 * t * (1 - t) else 0

lemma hermiteRamp_bounds (t : ℝ) : 0 ≤ hermiteRamp t ∧ hermiteRamp t ≤ 1 := by
  unfold hermiteRamp; split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · push_neg at h1; exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg (1 - t)]⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma hasDerivAt_hermiteRamp (t : ℝ) : HasDerivAt hermiteRamp (hermiteRampDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [show hermiteRampDeriv t = 0 by unfold hermiteRampDeriv; rw [if_pos ht0.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht0] with x hx; unfold hermiteRamp; rw [if_pos hx.le])
  · rw [show hermiteRampDeriv 0 = 0 by unfold hermiteRampDeriv; simp, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun h => 5 * |h|) ?_
      (by simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul 5)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one), self_mem_nhdsWithin] with h hh hne
    rw [smul_eq_mul, zero_add, show hermiteRamp 0 = 0 by unfold hermiteRamp; simp, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases hle : h ≤ 0
    · unfold hermiteRamp; rw [if_pos hle, abs_zero, mul_zero]; positivity
    · push_neg at hle; unfold hermiteRamp; rw [if_neg (not_le.mpr hle), if_pos hh.2, abs_of_pos hle,
        show 3 * h ^ 2 - 2 * h ^ 3 = h * (3 * h - 2 * h ^ 2) by ring, abs_mul, abs_of_pos hle,
        ← mul_assoc, inv_mul_cancel₀ hle.ne', one_mul, abs_of_nonneg (by nlinarith [hh.2] : 0 ≤ 3 * h - 2 * h ^ 2)]
      nlinarith [hh.2]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [show hermiteRampDeriv t = 6 * t * (1 - t) by unfold hermiteRampDeriv; rw [if_neg (not_le.mpr ht0), if_pos ht1.le]]
      refine HasDerivAt.congr_of_eventuallyEq
        (by convert (((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)) using 1; ring)
        (by filter_upwards [Ioo_mem_nhds ht0 ht1] with x hx; unfold hermiteRamp; rw [if_neg (not_le.mpr hx.1), if_pos hx.2]; rfl)
    · rw [show hermiteRampDeriv 1 = 0 by unfold hermiteRampDeriv; norm_num, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun h => 5 * |h|) ?_
        (by simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul 5)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one), self_mem_nhdsWithin] with h hh hne
      rw [smul_eq_mul, show hermiteRamp 1 = 1 by unfold hermiteRamp; norm_num, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hge : 0 ≤ h
      · unfold hermiteRamp; rw [if_neg (by linarith), if_neg (by linarith), sub_self, abs_zero, mul_zero]; positivity
      · push_neg at hge; unfold hermiteRamp; rw [if_neg (by linarith [hh.1]), if_pos (by linarith)]
        rw [show 3 * (1 + h) ^ 2 - 2 * (1 + h) ^ 3 - 1 = (-h) * (3 * h + 2 * h ^ 2) by ring,
          abs_mul, abs_neg, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hne), one_mul,
          abs_of_nonpos (by nlinarith [hh.1] : 3 * h + 2 * h ^ 2 ≤ 0), abs_of_neg hge]
        nlinarith [hh.1]
    · rw [show hermiteRampDeriv t = 0 by unfold hermiteRampDeriv; rw [if_neg (by linarith), if_neg (by linarith)]]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht1] with x (hx : 1 < x); unfold hermiteRamp; rw [if_neg (by linarith), if_neg (by linarith)])

lemma contDiff_hermiteRamp : ContDiff ℝ 1 hermiteRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_hermiteRamp t).differentiableAt, ?_⟩
  rw [show deriv hermiteRamp = hermiteRampDeriv from funext fun t => (hasDerivAt_hermiteRamp t).deriv]
  unfold hermiteRampDeriv
  have h1 : Continuous (fun t : ℝ => if t ≤ 1 then 6 * t * (1 - t) else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun t ht => by simp [ht]
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const fun t ht => by norm_num [ht]

/-- Constructive symmetric `C¹` plateau cutoff supported in `[-a_raw + δ, a_raw - δ] ⊂ (-a_raw, a_raw)`
and identically `1` on `[-a_raw + 2 δ, a_raw - 2 δ]`. -/
def hermiteCutoff (a_raw δ x : ℝ) : ℝ :=
  hermiteRamp ((x + a_raw - δ) / δ) * hermiteRamp ((a_raw - δ - x) / δ)

lemma contDiff_hermiteCutoff (a_raw δ : ℝ) : ContDiff ℝ 1 (hermiteCutoff a_raw δ) :=
  (contDiff_hermiteRamp.comp (((contDiff_id.add contDiff_const).sub contDiff_const).div_const δ)).mul
    (contDiff_hermiteRamp.comp ((contDiff_const.sub contDiff_id).div_const δ))

lemma hermiteCutoff_spec {a_raw δ : ℝ} (hδ : 0 < δ) :
    (∀ x, 0 ≤ hermiteCutoff a_raw δ x ∧ hermiteCutoff a_raw δ x ≤ 1) ∧
    (∀ x, x ≤ -a_raw + δ ∨ a_raw - δ ≤ x → hermiteCutoff a_raw δ x = 0) ∧
    (∀ x ∈ Icc (-a_raw + 2 * δ) (a_raw - 2 * δ), hermiteCutoff a_raw δ x = 1) := by
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · unfold hermiteCutoff
    have hb1 := hermiteRamp_bounds ((x + a_raw - δ) / δ)
    have hb2 := hermiteRamp_bounds ((a_raw - δ - x) / δ)
    exact ⟨mul_nonneg hb1.1 hb2.1, mul_le_one₀ hb1.2 hb2.1 hb2.2⟩
  · unfold hermiteCutoff
    rcases hx with hL | hR
    · have h1 : (x + a_raw - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [show hermiteRamp ((x + a_raw - δ) / δ) = 0 by unfold hermiteRamp; rw [if_pos h1], zero_mul]
    · have h2 : (a_raw - δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [show hermiteRamp ((a_raw - δ - x) / δ) = 0 by unfold hermiteRamp; rw [if_pos h2], mul_zero]
  · unfold hermiteCutoff
    have h1 : 1 ≤ (x + a_raw - δ) / δ := (one_le_div hδ).mpr (by linarith [hx.1])
    have h2 : 1 ≤ (a_raw - δ - x) / δ := (one_le_div hδ).mpr (by linarith [hx.2])
    rw [show hermiteRamp ((x + a_raw - δ) / δ) = 1 by unfold hermiteRamp; rw [if_neg (by linarith), if_neg (by linarith)],
      show hermiteRamp ((a_raw - δ - x) / δ) = 1 by unfold hermiteRamp; rw [if_neg (by linarith), if_neg (by linarith)], mul_one]

/-- Constructive joint before-input `C¹` plateau cutoff theorem:
simultaneously enforces `C¹` smoothness, strict interior support in `(-a_raw, a_raw)`,
exact plateau `χ = 1` on any prescribed compact interior `[u, v] ⊂ (-a_raw, a_raw)`,
and the covariance cutoff budget `(C_bd² / 2) ∑ n ∈ I, n W_n P_n ∫ (1 - χ) g_n ≤ ε`. -/
theorem exists_joint_C1_plateau_cutoff {a_raw u v C_bd ε : ℝ} {I : Finset ℕ}
    {W P_n : ℕ → ℝ} {g_n : ℕ → ℝ → ℝ}
    (ha : 0 < a_raw) (hu : -a_raw < u) (hv : v < a_raw) (hε : 0 < ε)
    (hW : ∀ n ∈ I, 0 ≤ W n) (hP : ∀ n ∈ I, 0 ≤ P_n n)
    (hg_cont : ∀ n ∈ I, ContinuousOn (g_n n) (Icc (-a_raw) a_raw))
    (hg_nn : ∀ n ∈ I, ∀ x ∈ Icc (-a_raw) a_raw, 0 ≤ g_n n x) :
    ∃ δ : ℝ, 0 < δ ∧ 3 * δ < a_raw ∧
      let χ := hermiteCutoff a_raw δ
      ContDiff ℝ 1 χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, x ≤ -a_raw + δ ∨ a_raw - δ ≤ x → χ x = 0) ∧
      (∀ x ∈ Icc u v, χ x = 1) ∧
      (C_bd ^ 2 / 2) * ∑ n ∈ I, (n : ℝ) * W n * P_n n *
        (∫ x in (-a_raw)..a_raw, (1 - χ x) * g_n n x) ≤ ε := by
  have hM_all : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ (n ∈ I → ∀ x ∈ Icc (-a_raw) a_raw, g_n n x ≤ M) := fun n => by
    by_cases hn : n ∈ I
    · rcases isCompact_Icc.exists_bound_of_continuousOn (hg_cont n hn) with ⟨M, hM⟩
      exact ⟨max M 0, le_max_right _ _, fun _ x hx => by
        have h1 := hM x hx; rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n hn x hx)] at h1; exact h1.trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h => (hn h).elim⟩
  choose M_of hM_nn hM_bd using hM_all
  set S_wt : ℝ := (C_bd ^ 2 / 2) * ∑ n ∈ I, (n : ℝ) * W n * P_n n * M_of n
  have hS_nn : 0 ≤ S_wt := mul_nonneg (by positivity) (Finset.sum_nonneg fun n hn =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hW n hn)) (hP n hn)) (hM_nn n))
  set δ : ℝ := min (min (a_raw / 4) (min ((u + a_raw) / 3) ((a_raw - v) / 3))) (ε / (4 * (S_wt + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (div_pos hε (by linarith))
  have h3δ : 3 * δ < a_raw := by
    have : δ ≤ a_raw / 4 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
  have hδ_u : -a_raw + 2 * δ ≤ u := by
    have : δ ≤ (u + a_raw) / 3 := le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_left _ _); linarith
  have hδ_v : v ≤ a_raw - 2 * δ := by
    have : δ ≤ (a_raw - v) / 3 := le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _); linarith
  have hδ_eps : 4 * δ * S_wt ≤ ε := by
    have hmul : δ * (4 * (S_wt + 1)) ≤ ε := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (S_wt + 1))).mp (min_le_right _ _)
    nlinarith
  have hspec := hermiteCutoff_spec (a_raw := a_raw) hδ_pos
  refine ⟨δ, hδ_pos, h3δ, contDiff_hermiteCutoff a_raw δ, hspec.1, hspec.2.1,
    fun x hx => hspec.2.2 x ⟨hδ_u.trans hx.1, hx.2.trans hδ_v⟩, ?_⟩
  have hint_le : ∀ n ∈ I, ∫ x in (-a_raw)..a_raw, (1 - hermiteCutoff a_raw δ x) * g_n n x ≤ 4 * δ * M_of n := fun n hn => by
    set χ := hermiteCutoff a_raw δ
    have hi_sub : ∀ a b, -a_raw ≤ a → a ≤ b → b ≤ a_raw →
        IntervalIntegrable (fun x => (1 - χ x) * g_n n x) volume a b := fun a b ha1 hab hb1 =>
      ((continuousOn_const.sub (contDiff_hermiteCutoff a_raw δ).continuous.continuousOn).mul
        ((hg_cont n hn).mono (Icc_subset_Icc ha1 hb1))).intervalIntegrable_of_Icc hab
    have hle1 : -a_raw ≤ -a_raw + 2 * δ := by linarith
    have hle2 : -a_raw + 2 * δ ≤ a_raw - 2 * δ := by linarith
    have hle3 : a_raw - 2 * δ ≤ a_raw := by linarith
    have hsplit : ∫ x in (-a_raw)..a_raw, (1 - χ x) * g_n n x =
        (∫ x in (-a_raw)..(-a_raw + 2 * δ), (1 - χ x) * g_n n x) +
        (∫ x in (-a_raw + 2 * δ)..(a_raw - 2 * δ), (1 - χ x) * g_n n x) +
        (∫ x in (a_raw - 2 * δ)..a_raw, (1 - χ x) * g_n n x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi_sub _ _ le_rfl hle1 (hle2.trans hle3)) (hi_sub _ _ hle1 hle2 hle3),
        intervalIntegral.integral_add_adjacent_intervals (hi_sub _ _ le_rfl (hle1.trans hle2) hle3) (hi_sub _ _ (hle1.trans hle2) hle3 le_rfl)]
    have hmid : ∫ x in (-a_raw + 2 * δ)..(a_raw - 2 * δ), (1 - χ x) * g_n n x = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        rw [Set.uIcc_of_le hle2] at hx; rw [hspec.2.2 x hx]; ring]; simp
    have hpt : ∀ x ∈ Icc (-a_raw) a_raw, (1 - χ x) * g_n n x ≤ M_of n := fun x hx =>
      (mul_le_mul_of_nonneg_right (by linarith [(hspec.1 x).1] : 1 - χ x ≤ 1) (hg_nn n hn x hx)).trans
        (by rw [one_mul]; exact hM_bd n hn x hx)
    have hL : ∫ x in (-a_raw)..(-a_raw + 2 * δ), (1 - χ x) * g_n n x ≤ 2 * δ * M_of n := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on hle1 (hi_sub _ _ le_rfl hle1 (hle2.trans hle3)) intervalIntegrable_const
          fun x hx => hpt x ⟨hx.1, hx.2.trans (hle2.trans hle3)⟩
    have hR : ∫ x in (a_raw - 2 * δ)..a_raw, (1 - χ x) * g_n n x ≤ 2 * δ * M_of n := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on hle3 (hi_sub _ _ (hle1.trans hle2) hle3 le_rfl) intervalIntegrable_const
          fun x hx => hpt x ⟨(hle1.trans hle2).trans hx.1, hx.2⟩
    linarith
  calc (C_bd ^ 2 / 2) * ∑ n ∈ I, (n : ℝ) * W n * P_n n * (∫ x in (-a_raw)..a_raw, (1 - hermiteCutoff a_raw δ x) * g_n n x)
      ≤ (C_bd ^ 2 / 2) * ∑ n ∈ I, (n : ℝ) * W n * P_n n * (4 * δ * M_of n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (hint_le n hn) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hW n hn)) (hP n hn))) (by positivity)
    _ = 4 * δ * S_wt := by
        dsimp only [S_wt]; rw [show (∑ n ∈ I, (n : ℝ) * W n * P_n n * (4 * δ * M_of n)) =
          4 * δ * ∑ n ∈ I, (n : ℝ) * W n * P_n n * M_of n by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; ring
    _ ≤ ε := hδ_eps

/-- **IVT Quantile Preimage Existence:**
since `P.χ` vanishes outside `(a_lo, a_hi)`, every `x ∈ [a_lo, a_hi]` admits an actual transported
coordinate `y ∈ [a_lo, a_hi]` satisfying `G_{D,ω}(y) = G(x)`. -/
theorem exists_transport_preimage_in_band (P : PhysicalCoMovingDensityData)
    {D : ℕ} (hD : P.toFiniteHeadDensitySource.activeThreshold ≤ D) (ω : ModeDraw P.I D)
    {x : ℝ} (hx : x ∈ Icc P.a_lo P.a_hi) :
    ∃ y ∈ Icc P.a_lo P.a_hi, P.perturbedCDF D ω y = P.baseCDF x := by
  have hsub : Icc P.a_lo P.a_hi ⊆ Icc (-P.a_raw) P.a_raw :=
    fun z hz => ⟨le_trans P.ha_lo.le hz.1, le_trans hz.2 P.ha_hi.le⟩
  have hG_bdry : ∀ z ∈ Icc P.a_lo P.a_hi, z ∉ Ioo P.a_lo P.a_hi → P.perturbedCDF D ω z = P.baseCDF z := fun z hz hout => by
    rw [P.perturbedCDF_eq D ω (hsub hz), if_neg (not_lt.mpr hD),
      Finset.sum_eq_zero fun n _ => by unfold wardFlux; simp [P.hχ_supp z hout], mul_zero, sub_zero]
  have hbase_mono : ∀ a b, a ∈ Icc (-P.a_raw) P.a_raw → b ∈ Icc (-P.a_raw) P.a_raw → a ≤ b →
      P.baseCDF a ≤ P.baseCDF b := fun a b ha hb hab => by
    unfold PhysicalCoMovingDensityData.baseCDF
    have hi1 : IntervalIntegrable P.r volume (-P.a_raw) a := (P.hr_cont.mono fun z hz => ⟨hz.1, hz.2.trans ha.2⟩).intervalIntegrable_of_Icc ha.1
    have hi2 : IntervalIntegrable P.r volume a b := (P.hr_cont.mono fun z hz => ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun z hz => P.hr_nonneg z ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩]
  have hG_cont : ContinuousOn (P.perturbedCDF D ω) (Icc P.a_lo P.a_hi) := by
    have hbase_c : ContinuousOn P.baseCDF (Icc (-P.a_raw) P.a_raw) := by
      have hi : IntegrableOn P.r (uIcc (-P.a_raw) P.a_raw) volume := by
        rw [Set.uIcc_of_le (by linarith [P.ha_raw])]; exact P.hr_cont.integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval hi
      rw [Set.uIcc_of_le (by linarith [P.ha_raw])] at hc; exact hc
    refine ContinuousOn.congr (f := fun z => P.baseCDF z - (D : ℝ)⁻¹ * ∑ n : P.I, modeAmplitude P.W n.1 *
        midpointNormalVar D (ω n) * wardFlux P.χ P.r (physicalPhi P.a_raw P.h_q n.1) z)
      ((hbase_c.mono hsub).sub (continuousOn_const.mul (continuousOn_finset_sum _ fun n _ =>
        continuousOn_const.mul ((P.wardFlux_continuousOn (P.hI_pos n.1 n.2)).mono hsub))))
      (fun z hz => by rw [P.perturbedCDF_eq D ω (hsub hz), if_neg (not_lt.mpr hD)])
  have hmem : P.baseCDF x ∈ Icc (P.perturbedCDF D ω P.a_lo) (P.perturbedCDF D ω P.a_hi) := by
    rw [hG_bdry P.a_lo (left_mem_Icc.mpr P.ha_lo_hi.le) (fun h => lt_irrefl _ h.1),
      hG_bdry P.a_hi (right_mem_Icc.mpr P.ha_lo_hi.le) (fun h => lt_irrefl _ h.2)]
    exact ⟨hbase_mono _ _ (hsub (left_mem_Icc.mpr P.ha_lo_hi.le)) (hsub hx) hx.1,
           hbase_mono _ _ (hsub hx) (hsub (right_mem_Icc.mpr P.ha_lo_hi.le)) hx.2⟩
  exact intermediate_value_Icc P.ha_lo_hi.le hG_cont hmem

/-- **Exact Diagonal `physicalQMat` Sine Representation:**
derives the literal `1 / π²` normalization, `π / (2 C)` prefactor, `ℓ W_n / b_n` weight, and both
complete bare-kernel-times-heat derivatives directly from `P.physicalQMat (S : ℂ) (T : ℂ) n n` via
`laplace_diracBareKernel_repr`, Fubini, `ward_ibp`, and `physical_signed_row_eq`. -/
theorem physicalQMat_diag_eq_sine_integral (P : PhysicalCoMovingDensityData)
    {ℓ S T : ℝ} {n : P.I} (hℓ : 0 < ℓ) (hS : 0 < S) (hT : 0 < T) (hW : 0 ≤ P.W n.1)
    (he_c : ContinuousOn P.e_canon (Icc (-P.a_raw) P.a_raw))
    (hE_c : ContinuousOn P.E_q (Icc (-P.a_raw) P.a_raw))
    (hr_fac : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ),
      P.r (P.a_raw * Real.cos (ℓ * s)) = (P.a_raw / (2 * Real.pi)) * P.h_q (P.a_raw * Real.cos (ℓ * s)) * Real.sin (ℓ * s))
    (hhq_ne : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / ℓ), P.h_q (P.a_raw * Real.cos (ℓ * s)) ≠ 0)
    (hfd : ∀ γ > 0, ∀ p > 0, ∀ x ∈ Icc (-P.a_raw) P.a_raw,
      HasDerivAt (fun u => Real.exp (-γ * diracX P.C (P.e_canon u) - p * P.E_q u))
        (deriv (fun u => Real.exp (-γ * diracX P.C (P.e_canon u) - p * P.E_q u)) x) x)
    (hfdc : ∀ γ > 0, ∀ p > 0, ContinuousOn (deriv (fun u => Real.exp (-γ * diracX P.C (P.e_canon u) - p * P.E_q u)))
      (Icc (-P.a_raw) P.a_raw)) :
    let b_n : ℝ := ℓ * (n.1 : ℝ)
    let fDerS : ℝ → ℝ → ℝ → ℝ := fun γ p s =>
      deriv (fun u => Real.exp (-γ * diracX P.C (P.e_canon u) - p * P.E_q u)) (P.a_raw * Real.cos (ℓ * s)) *
        (-(P.a_raw * ℓ * Real.sin (ℓ * s)))
    P.physicalQMat (S : ℂ) (T : ℂ) n n =
      (((1 / Real.pi ^ 2) * (Real.pi / (2 * P.C)) *
        ∫ γ in Ioi (0 : ℝ), (ℓ * P.W n.1 / b_n) *
          (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) *
          (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r) : ℝ) : ℂ) := by
  intro b_n fDerS
  have ha_le : -P.a_raw ≤ P.a_raw := by linarith [P.ha_raw]
  let qr : ℝ → ℝ := fun x => physicalQn P.a_raw P.r P.h_q P.χ n.1 x * P.r x
  let a_n : ℝ := modeAmplitude P.W n.1
  have hq_c : ContinuousOn qr (Icc (-P.a_raw) P.a_raw) := (P.physicalQn_continuousOn (P.hI_pos n.1 n.2)).mul P.hr_cont
  have hQ_real : P.physicalQMat (S : ℂ) (T : ℂ) n n =
      ((a_n * a_n * ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw,
        diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y : ℝ) : ℂ) := by
    unfold PhysicalCoMovingDensityData.physicalQMat PhysicalCoMovingDensityData.physicalKww
    rw [Complex.ofReal_mul, Complex.ofReal_mul]; congr 1
    simp_rw [intervalIntegral.integral_of_le ha_le]
    rw [ofReal_setIntegral_eq]; refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [ofReal_setIntegral_eq]; refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    dsimp only [qr]; push_cast; rfl
  rw [hQ_real]; congr 1
  let fγ : ℝ → ℝ → ℝ → ℝ := fun γ p x => Real.exp (-γ * diracX P.C (P.e_canon x) - p * P.E_q x)
  have hf_exp : ∀ x y : ℝ, diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y =
      (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (fγ γ S x * qr x) * (fγ γ T y * qr y) := fun x y => by
    rw [← laplace_diracBareKernel_repr P.hC,
      show (Real.pi / (2 * P.C) * ∫ γ in Ioi (0 : ℝ), Real.exp (-γ * diracX P.C (P.e_canon x)) * Real.exp (-γ * diracX P.C (P.e_canon y))) *
            Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y =
          (Real.pi / (2 * P.C)) * ((Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y) *
            ∫ γ in Ioi (0 : ℝ), Real.exp (-γ * diracX P.C (P.e_canon x)) * Real.exp (-γ * diracX P.C (P.e_canon y))) by ring,
      ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun γ _ => ?_
    dsimp only [fγ]
    have hs : ∀ u v w : ℝ, Real.exp (u - v * w) = Real.exp u * Real.exp (-v * w) := fun u v w => by
      rw [show u - v * w = u + (-v * w) by ring, Real.exp_add]
    rw [hs (-S * P.E_q x) T (P.E_q y), hs (-γ * diracX P.C (P.e_canon x)) S (P.E_q x),
      hs (-γ * diracX P.C (P.e_canon y)) T (P.E_q y)]; ring
  rcases isCompact_Icc.exists_bound_of_continuousOn hq_c with ⟨Mq, hMq⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hE_c with ⟨ME, hME⟩
  set B_bnd : ℝ := max Mq 0 ^ 2 * Real.exp ((S + T) * max ME 0)
  have hFub_prod : Integrable (fun q : (ℝ × ℝ) × ℝ => (fγ q.2 S q.1.1 * qr q.1.1) * (fγ q.2 T q.1.2 * qr q.1.2))
      (((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmaj : Integrable (fun q : (ℝ × ℝ) × ℝ => (1 : ℝ) * (B_bnd * Real.exp (-2 * q.2)))
        (((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (integrable_const (1 : ℝ)).mul_prod ((laplace_inv_add_exact (by norm_num : (0 : ℝ) < 2)).1.const_mul B_bnd)
    have hmeas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => (fγ q.2 S q.1.1 * qr q.1.1) * (fγ q.2 T q.1.2 * qr q.1.2))
        (((volume.restrict (Ioc (-P.a_raw) P.a_raw)).prod (volume.restrict (Ioc (-P.a_raw) P.a_raw))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict]
      have hf_c : ∀ p : ℝ, ContinuousOn (fun u : ℝ × ℝ => fγ u.2 p u.1) (Icc (-P.a_raw) P.a_raw ×ˢ univ) := fun p =>
        Real.continuous_exp.comp_continuousOn
          ((continuousOn_snd.neg.mul ((continuous_diracX P.C).comp_continuousOn (he_c.comp continuousOn_fst fun _ h => h.1))).sub
            (continuousOn_const.mul (hE_c.comp continuousOn_fst fun _ h => h.1)))
      have hc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (fγ q.2 S q.1.1 * qr q.1.1) * (fγ q.2 T q.1.2 * qr q.1.2))
          ((Icc (-P.a_raw) P.a_raw ×ˢ Icc (-P.a_raw) P.a_raw) ×ˢ univ) :=
        (((hf_c S).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)).continuousOn fun _ h => ⟨h.1.1, trivial⟩).mul
          (hq_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1).continuousOn fun _ h => h.1.1)).mul
        (((hf_c T).comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2)).continuousOn fun _ h => ⟨h.1.2, trivial⟩).mul
          (hq_c.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2).continuousOn fun _ h => h.1.2))
      exact (hc.aestronglyMeasurable ((measurableSet_Icc.prod measurableSet_Icc).prod MeasurableSet.univ)).mono_measure
        (Measure.restrict_mono (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) (Set.subset_univ _)) le_rfl)
    refine hmaj.mono' hmeas ?_
    rw [Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioi)] with q hq
    have hx := Ioc_subset_Icc_self hq.1.1; have hy := Ioc_subset_Icc_self hq.1.2; have hγ : 0 < q.2 := hq.2
    have hqx : |qr q.1.1| ≤ max Mq 0 := le_trans (by simpa [Real.norm_eq_abs] using hMq _ hx) (le_max_left _ _)
    have hqy : |qr q.1.2| ≤ max Mq 0 := le_trans (by simpa [Real.norm_eq_abs] using hMq _ hy) (le_max_left _ _)
    have hEx : -max ME 0 ≤ P.E_q q.1.1 := by have h := hME _ hx; rw [Real.norm_eq_abs, abs_le] at h; linarith [le_max_left ME 0]
    have hEy : -max ME 0 ≤ P.E_q q.1.2 := by have h := hME _ hy; rw [Real.norm_eq_abs, abs_le] at h; linarith [le_max_left ME 0]
    have hX1 := one_le_diracX P.C (P.e_canon q.1.1); have hX2 := one_le_diracX P.C (P.e_canon q.1.2)
    have hf1 : 0 ≤ fγ q.2 S q.1.1 := (Real.exp_pos _).le; have hf2 : 0 ≤ fγ q.2 T q.1.2 := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul (a := fγ q.2 S q.1.1 * qr q.1.1), abs_mul (a := fγ q.2 S q.1.1),
      abs_mul (a := fγ q.2 T q.1.2), abs_of_nonneg hf1, abs_of_nonneg hf2, one_mul]
    have hexp : fγ q.2 S q.1.1 * fγ q.2 T q.1.2 ≤ Real.exp ((S + T) * max ME 0) * Real.exp (-2 * q.2) := by
      dsimp only [fγ]; rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc fγ q.2 S q.1.1 * |qr q.1.1| * (fγ q.2 T q.1.2 * |qr q.1.2|)
        = (fγ q.2 S q.1.1 * fγ q.2 T q.1.2) * (|qr q.1.1| * |qr q.1.2|) := by ring
      _ ≤ (Real.exp ((S + T) * max ME 0) * Real.exp (-2 * q.2)) * (max Mq 0 * max Mq 0) :=
          mul_le_mul hexp (mul_le_mul hqx hqy (abs_nonneg _) (le_max_right _ _)) (by positivity) (by positivity)
      _ = B_bnd * Real.exp (-2 * q.2) := by dsimp only [B_bnd]; ring
  have hswap : ∫ x in (-P.a_raw)..P.a_raw, ∫ y in (-P.a_raw)..P.a_raw,
        diracBareKernel P.C (P.e_canon x) (P.e_canon y) * Real.exp (-S * P.E_q x - T * P.E_q y) * qr x * qr y =
      (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ),
        (∫ x in (-P.a_raw)..P.a_raw, fγ γ S x * qr x) * (∫ y in (-P.a_raw)..P.a_raw, fγ γ T y * qr y) := by
    simp_rw [hf_exp, intervalIntegral.integral_const_mul]; congr 1
    simp_rw [intervalIntegral.integral_of_le ha_le]
    rw [← MeasureTheory.integral_prod (f := fun p : ℝ × ℝ => ∫ γ in Ioi (0 : ℝ), (fγ γ S p.1 * qr p.1) * (fγ γ T p.2 * qr p.2))
        (by simpa [Function.uncurry] using hFub_prod.integral_prod_left),
      MeasureTheory.integral_integral_swap hFub_prod]
    exact setIntegral_congr_fun measurableSet_Ioi fun γ _ => MeasureTheory.integral_prod_mul (fun x => fγ γ S x * qr x) (fun y => fγ γ T y * qr y)
  have hpullL : a_n * a_n * ((Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ),
        (∫ x in (-P.a_raw)..P.a_raw, fγ γ S x * qr x) * (∫ y in (-P.a_raw)..P.a_raw, fγ γ T y * qr y)) =
      (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ),
        (a_n * ∫ x in (-P.a_raw)..P.a_raw, fγ γ S x * qr x) * (a_n * ∫ y in (-P.a_raw)..P.a_raw, fγ γ T y * qr y) := by
    rw [mul_left_comm (a_n * a_n), ← integral_const_mul]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  have hpullR : (1 / Real.pi ^ 2) * (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (ℓ * P.W n.1 / b_n) *
        (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) *
        (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r) =
      (Real.pi / (2 * P.C)) * ∫ γ in Ioi (0 : ℝ), (1 / Real.pi ^ 2) * ((ℓ * P.W n.1 / b_n) *
        (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) *
        (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r)) := by
    rw [integral_const_mul]; ring
  rw [hswap, hpullL, hpullR]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) => ?_
  have h1D : ∀ p : ℝ, 0 < p →
      a_n * ∫ x in (-P.a_raw)..P.a_raw, fγ γ p x * qr x =
        -(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) *
          ∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ p s := fun p hp => by
    have hibp := P.toFiniteHeadDensitySource.ward_ibp n.2 (hfd γ hγ p hp) (hfdc γ hγ p hp)
    dsimp only [PhysicalCoMovingDensityData.toFiniteHeadDensitySource] at hibp
    have hrow := physical_signed_row_eq P.ha_raw hℓ hW (P.hI_pos n.1 n.2) hr_fac hhq_ne
      ((hfdc γ hγ p hp).mul (P.wardFlux_continuousOn (P.hI_pos n.1 n.2)))
    dsimp only [a_n, qr, fγ]
    rw [hibp, show modeAmplitude P.W n.1 = modeAmplitude (fun _ => P.W n.1) n.1 from rfl]; exact hrow
  rw [h1D S hS, h1D T hT]
  have hnn_w : 0 ≤ ℓ * P.W n.1 / b_n := by
    have : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast (P.hI_pos n.1 n.2)
    dsimp only [b_n]; positivity
  calc -(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) *
          (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) *
        (-(1 / Real.pi) * Real.sqrt (ℓ * P.W n.1 / b_n) *
          (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r))
      = (1 / Real.pi ^ 2) * (Real.sqrt (ℓ * P.W n.1 / b_n) ^ 2 *
          (∫ s in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * s)) * Real.sin (b_n * s) * fDerS γ S s) *
          (∫ r in (0 : ℝ)..(Real.pi / ℓ), P.χ (P.a_raw * Real.cos (ℓ * r)) * Real.sin (b_n * r) * fDerS γ T r)) := by ring
    _ = _ := by rw [Real.sq_sqrt hnn_w]

/-- Canonical finite-head sine sum at mesh `ℓ = 1 / k` on `(b₀, H]` with exact `π⁻²` normalization. -/
def canonicalFiniteSineMean (C b₀ H : ℝ) (Z_Dir : ℝ → ℝ) (S T : ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi ^ 2) * (Real.pi / (2 * C)) *
    ∫ γ in Ioi (0 : ℝ), (Real.pi / 2) *
      ∑ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))),
        (Z_Dir ((n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
          finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
          finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T)

/-- **Canonical Finite-Head Sine-Sum Convergence (`ℓ = 1/k ↓ 0`):**
for `Z_Dir` continuous and bounded on `[b₀, H]`, the canonical finite-head sine sum
converges to `physicalFeatureMeanHead C b₀ H Z_Dir S T` as `k → ∞`. -/
theorem canonicalFiniteSineMean_tendsto_head {C b₀ H Z₀ B_max S T : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hH : b₀ < H) (hZ₀ : 0 ≤ Z₀)
    (hS0 : 0 ≤ S) (hSB : S ≤ B_max) (hT0 : 0 ≤ T) (hTB : T ≤ B_max)
    (hZ_cont : ContinuousOn Z_Dir (Icc b₀ H))
    (hZ_bd : ∀ b ∈ Icc b₀ H, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    Tendsto (canonicalFiniteSineMean C b₀ H Z_Dir S T) atTop
      (𝓝 (physicalFeatureMeanHead C b₀ H Z_Dir S T)) := by
  have hH_pos : 0 < H := hb₀.trans hH
  have hS := gammaFeature_gammaFirst_bound hC hS0 hSB
  have hT := gammaFeature_gammaFirst_bound hC hT0 hTB
  have hint_γ : ∀ {p : ℝ}, 0 ≤ p → p ≤ B_max →
      IntegrableOn (fun γ : ℝ => ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2) (Ioi 0) volume := fun {p} hp0 hpB =>
    (show Integrable (fun q : ℝ × ℝ => (gammaFeatureDeriv C q.1 p q.2) ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) by
        simpa [IntegrableOn, Measure.prod_restrict] using (gammaFeature_gammaFirst_bound hC hp0 hpB).1).integral_prod_left
  have hI_mem : ∀ {k : ℕ}, 0 < (k : ℝ) → ∀ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))),
      (n : ℝ) / (k : ℝ) ∈ Icc b₀ H := fun {k} hk_pos n hn => by
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    refine ⟨(le_div_iff₀ hk_pos).mpr ?_, (div_le_iff₀ hk_pos).mpr (le_trans (by exact_mod_cast h2) (Nat.floor_le (by positivity)))⟩
    have h1r : (Nat.ceil (b₀ * (k : ℝ)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (b₀ * (k : ℝ))]
  let Fk : ℕ → ℝ → ℝ := fun k γ =>
    (Real.pi / 2) * ∑ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))),
      (Z_Dir ((n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
        finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
        finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T)
  let F_lim : ℝ → ℝ := fun γ =>
    (Real.pi / 2) * ∫ b in Ioc b₀ H,
      (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b
  let bound : ℝ → ℝ := fun γ =>
    (Real.pi * Z₀ / (2 * b₀)) *
      ((∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) +
        (∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2)) / 2
  have hlim_int : Tendsto (fun k : ℕ => ∫ γ in Ioi (0 : ℝ), Fk k γ) atTop (𝓝 (∫ γ in Ioi (0 : ℝ), F_lim γ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_
      ((((hint_γ hS0 hSB).add (hint_γ hT0 hTB)).const_mul (Real.pi * Z₀ / (2 * b₀))).div_const 2) ?_ ?_
    · intro k
      have hcoeff_c : ∀ (n : ℕ) (p : ℝ), Continuous (fun γ : ℝ => finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ p)) := fun n p =>
        continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun γ s => Real.sin (1 / (k : ℝ) * (n : ℝ) * s) * gammaFeatureDeriv C γ p s)
          (by unfold gammaFeatureDeriv diracEnergyS; fun_prop) 0 (Real.pi / (1 / (k : ℝ))))
      exact (continuous_const.mul (continuous_finset_sum _ fun n _ =>
        (continuous_const.mul (hcoeff_c n S)).mul (hcoeff_c n T))).aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
      by_cases hk0 : k = 0
      · subst hk0
        have hempty : Finset.Icc (Nat.ceil (b₀ * ((0 : ℕ) : ℝ)) + 1) (Nat.floor (H * ((0 : ℕ) : ℝ))) = ∅ := by simp
        dsimp only [Fk, bound]; rw [hempty, Finset.sum_empty, mul_zero, norm_zero]
        exact div_nonneg (mul_nonneg (by positivity) (add_nonneg
          (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _)
          (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _))) zero_le_two
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hℓ_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        set I_k := Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ)))
        have hI_pos : ∀ n ∈ I_k, 1 ≤ n := fun n hn => le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hn).1
        have hterm : ∀ n ∈ I_k,
            |(Z_Dir ((n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T)| ≤
            (Z₀ / b₀) * ((finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) ^ 2 +
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T) ^ 2) / 2) := fun n hn => by
          have hmem := hI_mem hk_pos n hn
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hZ_bd _ hmem).1 (lt_of_lt_of_le hb₀ hmem.1).le), mul_assoc]
          exact mul_le_mul (div_le_div₀ hZ₀ (hZ_bd _ hmem).2 hb₀ hmem.1)
            (by nlinarith [sq_nonneg (|finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S)| -
              |finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T)|),
              sq_abs (finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S)),
              sq_abs (finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T))])
            (by positivity) (div_nonneg hZ₀ hb₀.le)
        have hbes : ∀ {p : ℝ}, 0 ≤ p → p ≤ B_max →
            ∑ n ∈ I_k, finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ p) ^ 2 ≤
              ∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ p s) ^ 2 := fun hp0 hpB => by
          refine (finiteSine_bessel_le hℓ_pos hI_pos (by unfold gammaFeatureDeriv diracEnergyS; fun_prop : Continuous _).continuousOn).trans ?_
          rw [intervalIntegral.integral_of_le (by positivity)]
          exact setIntegral_mono_set ((gammaFeature_gammaFirst_bound hC hp0 hpB).2.1 γ hγ)
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => h.1)
        dsimp only [Fk, bound]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
        have hsum_le : |∑ n ∈ I_k, (Z_Dir ((n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T)| ≤
            (Z₀ / b₀) * (((∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) +
              (∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2)) / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum hterm).trans <| by
            rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add (hbes hS0 hSB) (hbes hT0 hTB)) zero_le_two) (by positivity)
        calc (Real.pi / 2) * |∑ n ∈ I_k, _|
            ≤ (Real.pi / 2) * ((Z₀ / b₀) * (((∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ S s) ^ 2) +
                (∫ s in Ioi (0 : ℝ), (gammaFeatureDeriv C γ T s) ^ 2)) / 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
      have hfS_c : Continuous (gammaFeatureDeriv C γ S) := by unfold gammaFeatureDeriv diracEnergyS; fun_prop
      have hfT_c : Continuous (gammaFeatureDeriv C γ T) := by unfold gammaFeatureDeriv diracEnergyS; fun_prop
      have hfS_L1 := hS.2.2.1 γ hγ; have hfT_L1 := hT.2.2.1 γ hγ
      have hSinS := sineTransform_L2_le hb₀ hfS_c hfS_L1 (hS.2.1 γ hγ)
      have hSinT := sineTransform_L2_le hb₀ hfT_c hfT_L1 (hT.2.1 γ hγ)
      let g : ℝ → ℝ := fun b =>
        (Z_Dir b / b) * sineTransform (gammaFeatureDeriv C γ S) b * sineTransform (gammaFeatureDeriv C γ T) b
      have hg_c : ContinuousOn g (Icc b₀ H) :=
        ((hZ_cont.div continuousOn_id fun b hb => (lt_of_lt_of_le hb₀ hb.1).ne').mul hSinS.1.continuousOn).mul hSinT.1.continuousOn
      have hRiem := riemann_sum_Icc_tendsto hb₀ hH hg_c
      rw [intervalIntegral.integral_of_le hH.le] at hRiem
      let tailS : ℕ → ℝ := fun k => Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), |gammaFeatureDeriv C γ S s|
      let tailT : ℕ → ℝ := fun k => Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), |gammaFeatureDeriv C γ T s|
      have htail_zero : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioi 0) volume →
          Tendsto (fun k : ℕ => Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), |f s|) atTop (𝓝 0) := fun {f} hfL1 => by
        have hfa : IntegrableOn (fun s => |f s|) (Ioi 0) volume := hfL1.abs
        have hsub : Tendsto (fun R : ℝ => (∫ s in Ioi (0 : ℝ), |f s|) - ∫ s in (0 : ℝ)..R, |f s|) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), |f s|)).sub (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hfa tendsto_id)
        have htailR : Tendsto (fun R : ℝ => ∫ s in Ioi R, |f s|) atTop (𝓝 0) :=
          hsub.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
                          have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
                            (hfa.mono_set Ioc_subset_Ioi_self) (hfa.mono_set (Ioi_subset_Ioi hR))
                          rw [Ioc_union_Ioi_eq_Ioi hR] at hu; rw [intervalIntegral.integral_of_le hR, hu]; ring)
        simpa using (htailR.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)).const_mul (Real.sqrt (2 / Real.pi))
      set LS := Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |gammaFeatureDeriv C γ S s|
      set LT := Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |gammaFeatureDeriv C γ T s|
      have herr_zero : Tendsto (fun k : ℕ =>
          (∑ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))),
            (Z_Dir ((n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T)) -
          (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ))),
            g ((n : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun k => (H + 1) * (Z₀ / b₀) * (LS * tailT k + LT * tailS k)) ?_
          (by simpa [tailS, tailT] using
            (((htail_zero hfT_L1).const_mul LS).add ((htail_zero hfS_L1).const_mul LT)).const_mul ((H + 1) * (Z₀ / b₀)))
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hℓ_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        have hpiℓ : Real.pi / (1 / (k : ℝ)) = (k : ℝ) * Real.pi := by field_simp [hk_pos.ne']
        have hkpi : 0 ≤ (k : ℝ) * Real.pi := by positivity
        set I_k := Finset.Icc (Nat.ceil (b₀ * (k : ℝ)) + 1) (Nat.floor (H * (k : ℝ)))
        have hcard_le : (I_k.card : ℝ) * (1 / (k : ℝ)) ≤ H + 1 := by
          have hcl : I_k.card ≤ Nat.floor (H * (k : ℝ)) + 1 := by dsimp only [I_k]; rw [Nat.card_Icc]; omega
          have hcl_r : (I_k.card : ℝ) ≤ (Nat.floor (H * (k : ℝ)) : ℝ) + 1 := by exact_mod_cast hcl
          have hM_le : (Nat.floor (H * (k : ℝ)) : ℝ) ≤ H * (k : ℝ) := Nat.floor_le (by positivity)
          have hle1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
          calc (I_k.card : ℝ) * (1 / (k : ℝ)) ≤ (H * (k : ℝ) + 1) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hℓ_pos.le
            _ = H + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
            _ ≤ H + 1 := by linarith
        have htrunc_err : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f (Ioi 0) volume → ∀ b : ℝ,
            |Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * f s) - sineTransform f b| ≤
              Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), |f s| ∧
            |Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * f s| ≤
              Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |f s| ∧
            |sineTransform f b| ≤ Real.sqrt (2 / Real.pi) * ∫ s in Ioi (0 : ℝ), |f s| := fun {f} hfc hfL1 b => by
          have hfa : IntegrableOn (fun s => |f s|) (Ioi 0) volume := hfL1.abs
          have hi_sin : IntegrableOn (fun s => Real.sin (b * s) * f s) (Ioi 0) volume :=
            hfa.mono' ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hfc).aestronglyMeasurable
              ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ => by
                rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
          have hpt_s : ∀ s : ℝ, ‖Real.sin (b * s) * f s‖ ≤ |f s| := fun s => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
          refine ⟨?_, ?_, ?_⟩
          · have hu := setIntegral_union (μ := volume) Ioc_disjoint_Ioi_same measurableSet_Ioi
              (hi_sin.mono_set Ioc_subset_Ioi_self) (hi_sin.mono_set (Ioi_subset_Ioi hkpi))
            rw [Ioc_union_Ioi_eq_Ioi hkpi] at hu
            have hsp : Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * f s) - sineTransform f b =
                -(Real.sqrt (2 / Real.pi) * ∫ s in Ioi ((k : ℝ) * Real.pi), Real.sin (b * s) * f s) := by
              unfold sineTransform; rw [intervalIntegral.integral_of_le hkpi, hu]; ring
            rw [hsp, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on (hi_sin.mono_set (Ioi_subset_Ioi hkpi)).norm (hfa.mono_set (Ioi_subset_Ioi hkpi)) measurableSet_Ioi fun s _ => hpt_s s)) (Real.sqrt_nonneg _)
          · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), intervalIntegral.integral_of_le hkpi, ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
              (setIntegral_mono_on (hi_sin.mono_set Ioc_subset_Ioi_self).norm (hfa.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s _ => hpt_s s).trans
                (setIntegral_mono_set hfa (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => h.1))) (Real.sqrt_nonneg _)
          · unfold sineTransform; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on hi_sin.norm hfa measurableSet_Ioi fun s _ => hpt_s s)) (Real.sqrt_nonneg _)
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_e : ∀ n ∈ I_k,
            |(Z_Dir ((n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
                finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
                finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T) -
              (1 / (k : ℝ)) * g ((n : ℝ) / (k : ℝ))| ≤
            (1 / (k : ℝ)) * ((Z₀ / b₀) * (LS * tailT k + LT * tailS k)) := fun n hn => by
          set b : ℝ := (n : ℝ) / (k : ℝ)
          have hmem : b ∈ Icc b₀ H := hI_mem hk_pos n hn
          set aS := Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * gammaFeatureDeriv C γ S s
          set aT := Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * gammaFeatureDeriv C γ T s
          have hfc_eq : finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
              finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T) = (1 / (k : ℝ)) * (aS * aT) := by
            unfold finiteSineCoeff
            rw [hpiℓ, show 1 / (k : ℝ) * (n : ℝ) = b by dsimp only [b]; ring,
              show 2 * (1 / (k : ℝ)) / Real.pi = (1 / (k : ℝ)) * (2 / Real.pi) by ring, Real.sqrt_mul hℓ_pos.le]
            dsimp only [aS, aT]
            calc Real.sqrt (1 / (k : ℝ)) * Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * gammaFeatureDeriv C γ S s) *
                  (Real.sqrt (1 / (k : ℝ)) * Real.sqrt (2 / Real.pi) * (∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * gammaFeatureDeriv C γ T s))
                = (Real.sqrt (1 / (k : ℝ)) ^ 2) * ((Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * gammaFeatureDeriv C γ S s) *
                  (Real.sqrt (2 / Real.pi) * ∫ s in (0 : ℝ)..((k : ℝ) * Real.pi), Real.sin (b * s) * gammaFeatureDeriv C γ T s)) := by ring
              _ = _ := by rw [Real.sq_sqrt hℓ_pos.le]
          have hsub_eq : (Z_Dir b / b) * finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ S) *
                finiteSineCoeff (1 / (k : ℝ)) n (gammaFeatureDeriv C γ T) - (1 / (k : ℝ)) * g b =
              (1 / (k : ℝ)) * (Z_Dir b / b) * (aS * (aT - sineTransform (gammaFeatureDeriv C γ T) b) +
                sineTransform (gammaFeatureDeriv C γ T) b * (aS - sineTransform (gammaFeatureDeriv C γ S) b)) := by
            rw [mul_assoc, hfc_eq]; dsimp only [g]; ring
          rw [hsub_eq, abs_mul, abs_mul, abs_of_nonneg hℓ_pos.le,
            abs_of_nonneg (div_nonneg (hZ_bd b hmem).1 (lt_of_lt_of_le hb₀ hmem.1).le)]
          have hS_e := htrunc_err hfS_c hfS_L1 b; have hT_e := htrunc_err hfT_c hfT_L1 b
          have hprod_e : |aS * (aT - sineTransform (gammaFeatureDeriv C γ T) b) +
                sineTransform (gammaFeatureDeriv C γ T) b * (aS - sineTransform (gammaFeatureDeriv C γ S) b)| ≤
              LS * tailT k + LT * tailS k := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul (a := aS), abs_mul (a := sineTransform (gammaFeatureDeriv C γ T) b)]
            exact add_le_add (mul_le_mul hS_e.2.1 hT_e.1 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)))
              (mul_le_mul hT_e.2.2 hS_e.1 (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div₀ hZ₀ (hZ_bd b hmem).2 hb₀ hmem.1) hprod_e (abs_nonneg _) (div_nonneg hZ₀ hb₀.le)) hℓ_pos.le
        refine (Finset.sum_le_sum hterm_e).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hnn : 0 ≤ (Z₀ / b₀) * (LS * tailT k + LT * tailS k) := by
          have h1 : 0 ≤ LS := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
          have h2 : 0 ≤ LT := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
          have h3 : 0 ≤ tailS k := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
          have h4 : 0 ≤ tailT k := mul_nonneg (Real.sqrt_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _)
          positivity
        exact (mul_le_mul_of_nonneg_right hcard_le hnn).trans_eq (by ring)
      have hsum_lim := (herr_zero.add hRiem).congr fun k => by ring
      rw [zero_add] at hsum_lim
      exact hsum_lim.const_mul (Real.pi / 2)
  exact hlim_int.const_mul ((1 / Real.pi ^ 2) * (Real.pi / (2 * C)))

/-- **Length-Head Exhaustion (`H → ∞`):**
`physicalFeatureMeanHead C b₀ H Z_Dir S T → physicalFeatureMean C b₀ Z_Dir S T` as `H → ∞`,
from the unconditional length-tail bound `abs_physicalFeatureMean_tail_le`. -/
theorem physicalFeatureMeanHead_tendsto {C b₀ Z₀ B_max S T : ℝ} {Z_Dir : ℝ → ℝ}
    (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀)
    (hS0 : 0 ≤ S) (hSB : S ≤ B_max) (hT0 : 0 ≤ T) (hTB : T ≤ B_max)
    (hZ_meas : AEStronglyMeasurable Z_Dir (volume.restrict (Ioi b₀)))
    (hZ_bd : ∀ b ∈ Ioi b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀) :
    Tendsto (fun H : ℝ => physicalFeatureMeanHead C b₀ H Z_Dir S T) atTop
      (𝓝 (physicalFeatureMean C b₀ Z_Dir S T)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_
    (by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Z₀ * gammaMajorantConst C B_max / (4 * C))).div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop b₀] with H hH
  rw [norm_norm, Real.norm_eq_abs, abs_sub_comm]
  refine (abs_physicalFeatureMean_tail_le hC hb₀ hH hZ₀ hZ₀ hS0 hSB hT0 hTB hZ_meas hZ_bd
    (fun b hb => (hZ_bd b (lt_of_le_of_lt hH hb)).2)).trans_eq ?_
  dsimp only [id]; ring

end CutoffAndFiniteSineBridge

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
