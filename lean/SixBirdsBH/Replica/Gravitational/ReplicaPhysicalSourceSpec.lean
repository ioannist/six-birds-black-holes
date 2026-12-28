import SixBirdsBH.Replica.Gravitational.ReplicaCollisionApplication

/-!
# Physical Source Cutoff Certification and Prescribed `q`-JT Specialization

Certifies the single before-input smooth cutoff `commonCutoff` of `PhysicalSourceSequence` against
the literal Ward flux density `|φ_n| * r` and the actual uniform raw-coordinate derivative bounds
on the frozen thermal compact `Ω_k = [1/(k+2), k+2]³`, and specializes the spectral transport
interface to the prescribed `q`-JT co-moving source:

1. `fluxEnvelope_eq_abs_physicalPhi_mul_r` and `commonCutoff_literal_covariance_budget`:
   proves `|physicalPhi (a_raw k) (h_q k) n x| * r k x = fluxEnvelope S k n x` on `(-a_raw k, a_raw k)`
   and identifies the weighted covariance cutoff budget in `commonCutoff_spec` with the literal
   `P_n = ∫ |φ_n| r` and `J_n(χ_k) = ∫ (1 - χ_k) |φ_n| r` integrals.
2. `abs_emptyHeat_deriv_le_covDerivBound` and `abs_markedResponse_deriv_le_covDerivBound`:
   proves that the before-input constant `covDerivBound S k` uniformly dominates BOTH raw-coordinate
   derivatives `|∂_x exp(-γ E_q(x))|` and `|∂_x (exp(-S E_q(x)) P_T(x) + exp(-T E_q(x)) P_S(x))|`
   throughout the frozen thermal compact `Ω_k = [1/(k+2), k+2]³` and `(-a_raw k, a_raw k)`.
3. `PrescribedQJTData`, `PrescribedQJTData.toPhysicalSourceSequence`, and
   `prescribed_qjt_staged_collision_application`: specializes the source to the prescribed `q`-JT
   dispersion `q = exp(-ℓ)`, `a_raw = 2 / √(1 - q)`, `c_disp = 1 / (C ℓ²)`, `E_q(x) = c_disp(1 - x/a_raw)`,
   canonical mass `m_k = ∫_0^{L_cut k} ρ_C(E) dE`, and piecewise quantile derivative envelope
   `A₀ s (s ≤ 1)` / `A₀ ρ(s) (s ≥ 1)`, deriving all dispersion bounds and limits in Lean and
   reapplying `physical_staged_collision_application` with zero added coefficient hypotheses.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

open Filter Topology MeasureTheory Set
open scoped BigOperators

/-! ### Section 1: Literal `|φ_n| * r` Budget and Uniform `covDerivBound` Derivative Certification -/

section CutoffCertification

/-- Exact interior coordinate inversion `x = a_raw k * cos (mesh k * s)` for `x ∈ (-a_raw k, a_raw k)`. -/
lemma exists_s_pull_of_mem_Ioo (S : PhysicalSourceSequence) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    ∃ s ∈ Ioo (0 : ℝ) (Real.pi / PhysicalSourceSequence.mesh k),
      S.a_raw k * Real.cos (PhysicalSourceSequence.mesh k * s) = x ∧
      Real.sin (PhysicalSourceSequence.mesh k * s) = Real.sqrt (1 - (x / S.a_raw k) ^ 2) := by
  have ha := S.ha_raw k; have hm := PhysicalSourceSequence.mesh_pos k
  set u : ℝ := x / S.a_raw k
  have hu1 : -1 < u := by dsimp only [u]; rw [lt_div_iff₀ ha]; linarith [hx.1]
  have hu2 : u < 1 := by dsimp only [u]; rw [div_lt_iff₀ ha]; linarith [hx.2]
  set θ : ℝ := Real.arccos u
  have hcos : Real.cos θ = u := Real.cos_arccos hu1.le hu2.le
  have hθ_pos : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg u) fun h0 => by
    rw [← h0, Real.cos_zero] at hcos; linarith
  have hθ_lt : θ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi u) fun hpi => by
    rw [hpi, Real.cos_pi] at hcos; linarith
  refine ⟨θ / PhysicalSourceSequence.mesh k, ⟨div_pos hθ_pos hm, div_lt_div_of_pos_right hθ_lt hm⟩, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ hm.ne', hcos]; dsimp only [u]; exact mul_div_cancel₀ x ha.ne'
  · rw [mul_div_cancel₀ _ hm.ne']; exact Real.sin_arccos u

/-- Exact pointwise identification `|physicalPhi (a_raw k) (h_q k) n x| * r k x = fluxEnvelope S k n x`
on the open spectral window `(-a_raw k, a_raw k)` from `S.hr_fac`. -/
theorem fluxEnvelope_eq_abs_physicalPhi_mul_r (S : PhysicalSourceSequence) (k n : ℕ) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    |physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x = S.fluxEnvelope k n x := by
  have ha := S.ha_raw k; have hhq := S.hhq_pos_open k x hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases exists_s_pull_of_mem_Ioo S k hx with ⟨s, hs, hcos, hsin⟩
  have hrf := S.hr_fac k s hs
  unfold PhysicalSourceSequence.mesh at hcos hsin
  rw [hcos, hsin] at hrf
  have hu_sq : 0 ≤ 1 - (x / S.a_raw k) ^ 2 := by
    have h1 : |x / S.a_raw k| < 1 := by
      rw [abs_div, abs_of_pos ha, div_lt_one ha, abs_lt]; exact ⟨hx.1, hx.2⟩
    have h2 : (x / S.a_raw k) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x / S.a_raw k)]
    linarith
  unfold physicalPhi PhysicalSourceSequence.fluxEnvelope
  rw [hrf, if_pos hx, max_eq_left hu_sq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (show 0 < (n : ℝ) * S.a_raw k * S.h_q k x by positivity)]
  field_simp [hn_pos.ne', ha.ne', hhq.ne', Real.pi_pos.ne']
  ring

/-- The weighted covariance cutoff budget in `commonCutoff_spec` holds verbatim for the literal
`P_n = ∫ |φ_n| r` and `J_n(χ_k) = ∫ (1 - χ_k) |φ_n| r` integrals. -/
theorem commonCutoff_literal_covariance_budget (S : PhysicalSourceSequence) (k : ℕ) :
    ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), |physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x) *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - S.commonCutoff k x) * (|physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x)) ≤
        (1 / 2 : ℝ) ^ (k + 2) := by
  have hle : -(S.a_raw k) ≤ S.a_raw k := by linarith [S.ha_raw k]
  have hsum : ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), |physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x) *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - S.commonCutoff k x) * (|physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x)) =
      ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x) *
      (∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - S.commonCutoff k x) * S.fluxEnvelope k n x) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (S.headIdx_mem_bounds k hn).1
    have hP : ∫ x in (-(S.a_raw k))..(S.a_raw k), |physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x =
        ∫ x in (-(S.a_raw k))..(S.a_raw k), S.fluxEnvelope k n x := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx => fluxEnvelope_eq_abs_physicalPhi_mul_r S k n hn1 hx
    have hJ : ∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - S.commonCutoff k x) * (|physicalPhi (S.a_raw k) (S.h_q k) n x| * S.r k x) =
        ∫ x in (-(S.a_raw k))..(S.a_raw k), (1 - S.commonCutoff k x) * S.fluxEnvelope k n x := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [fluxEnvelope_eq_abs_physicalPhi_mul_r S k n hn1 hx]
    rw [hP, hJ]
  rw [hsum]; exact (S.commonCutoff_spec k).2.2.2.2.2.2.2

/-- Nonnegativity of `E_q k` on the open spectral window `(-a_raw k, a_raw k)` from `S.hE_lb`. -/
lemma E_q_nonneg_open (S : PhysicalSourceSequence) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) : 0 ≤ S.E_q k x := by
  rcases exists_s_pull_of_mem_Ioo S k hx with ⟨s, hs, hcos, _⟩
  have hlb := S.hE_lb k s hs
  unfold PhysicalSourceSequence.mesh at hcos
  rw [hcos] at hlb
  have hc := S.hc_star
  exact (by positivity : (0 : ℝ) ≤ S.c_star * s ^ 2).trans hlb

/-- **Empty-Heat Derivative Certification:** on the frozen compact `γ ∈ [1/(k+2), k+2]` and
`x ∈ (-a_raw k, a_raw k)`, `|∂_x exp(-γ E_q k x)| ≤ covDerivBound S k`. -/
theorem abs_emptyHeat_deriv_le_covDerivBound (S : PhysicalSourceSequence) (k : ℕ) {γ x : ℝ}
    (hγ_lo : 1 / ((k : ℝ) + 2) ≤ γ) (hγ_hi : γ ≤ (k : ℝ) + 2)
    (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    |deriv (fun u => Real.exp (-γ * S.E_q k u)) x| ≤ S.covDerivBound k := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hEd : HasDerivAt (S.E_q k) (deriv (S.E_q k) x) x :=
    (((S.hEq_C1 k).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hd : HasDerivAt (fun u => Real.exp (-γ * S.E_q k u))
      (Real.exp (-γ * S.E_q k x) * (-γ * deriv (S.E_q k) x)) x := (hEd.const_mul (-γ)).exp
  rw [hd.deriv, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_neg, abs_of_pos hγ_pos]
  have hexp : Real.exp (-γ * S.E_q k x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [E_q_nonneg_open S k hx])
  have h1 : Real.exp (-γ * S.E_q k x) * (γ * |deriv (S.E_q k) x|) ≤ ((k : ℝ) + 2) * S.E_lip k := by
    refine (mul_le_of_le_one_left (by positivity) hexp).trans ?_
    exact mul_le_mul hγ_hi (S.hEq_deriv_bd k x hx) (abs_nonneg _) (by positivity)
  have hZ_nn : 0 ≤ (∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-((1 / ((k : ℝ) + 2)) * S.c_star) * s ^ 2 + 2 * Real.pi * s)) +
      ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-(1 / ((k : ℝ) + 2)) * E') :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by have := S.hA₀; positivity)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le)
  have hfront_nn : 0 ≤ 2 * (((k : ℝ) + 2) * S.E_lip k * (Real.pi / (4 * S.C)) + (2 * Real.pi ^ 3) * S.G_lip k) *
      ((∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-((1 / ((k : ℝ) + 2)) * S.c_star) * s ^ 2 + 2 * Real.pi * s)) +
        ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-(1 / ((k : ℝ) + 2)) * E')) := by
    have := S.hC; have := S.hE_lip_nn k; have := S.hG_lip_nn k; positivity
  unfold PhysicalSourceSequence.covDerivBound; dsimp only; linarith

private lemma partnerEnv_mono (S : PhysicalSourceSequence) (k : ℕ) {q : ℝ} (hq_lo : 1 / ((k : ℝ) + 2) ≤ q) :
    (∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-(q * S.c_star) * s ^ 2 + 2 * Real.pi * s)) +
      (∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-q * E')) ≤
    (∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-((1 / ((k : ℝ) + 2)) * S.c_star) * s ^ 2 + 2 * Real.pi * s)) +
      (∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-(1 / ((k : ℝ) + 2)) * E')) := by
  have hj_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hq_pos : 0 < q := lt_of_lt_of_le hj_pos hq_lo
  have h1 := setIntegral_mono_on (S.integrableOn_rhoPull_majorant hq_pos) (S.integrableOn_rhoPull_majorant hj_pos) measurableSet_Ioi
    fun s (hs : 0 < s) => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg S.hc_star.le (sq_nonneg s)])) (by have := S.hA₀; positivity)
  have h2 := setIntegral_mono_on (integrableOn_diracRho_exp_Ioi S.hC hq_pos) (integrableOn_diracRho_exp_Ioi S.hC hj_pos) measurableSet_Ioi
    fun E' (hE' : 0 < E') => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (diracRho_nonneg S.hC.le)
  exact add_le_add h1 h2

private lemma hasDerivAt_and_abs_le_exp_deformedPartner (S : PhysicalSourceSequence) (k : ℕ)
    {p q x : ℝ} (hp_lo : 1 / ((k : ℝ) + 2) ≤ p) (hp_hi : p ≤ (k : ℝ) + 2) (hq_lo : 1 / ((k : ℝ) + 2) ≤ q)
    (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    let j : ℝ := (k : ℝ) + 2
    let Z_env : ℝ :=
      (∫ s in Ioi (0 : ℝ), S.A₀ * (1 + s) * Real.exp (-((1 / j) * S.c_star) * s ^ 2 + 2 * Real.pi * s)) +
        ∫ E' in Ioi (0 : ℝ), diracRho S.C E' * Real.exp (-(1 / j) * E')
    ∃ d : ℝ, HasDerivAt (fun u => Real.exp (-p * S.E_q k u) * deformedPartner S k q u) d x ∧
      |d| ≤ (j * S.E_lip k * (Real.pi / (4 * S.C)) + (2 * Real.pi ^ 3) * S.G_lip k) * Z_env := by
  intro j Z_env
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
  have hEd : HasDerivAt (S.E_q k) (deriv (S.E_q k) x) x :=
    (((S.hEq_C1 k).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hed : HasDerivAt (S.e_canon k) (deriv (S.e_canon k) x) x :=
    (((S.he_C1 k).differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hPd : HasDerivAt (deformedPartner S k q) (partnerDerivOfE S k q (S.e_canon k x) * deriv (S.e_canon k) x) x :=
    (hasDerivAt_partnerOfE S k hq_pos (S.he_pos_open k x hx)).comp x hed
  have hprod := ((hEd.const_mul (-p)).exp).mul hPd
  refine ⟨_, hprod, ?_⟩
  have hP := partnerOfE_and_deriv_bounds S k hq_pos (S.he_pos_open k x hx)
  have hZm := partnerEnv_mono S k hq_lo
  have hP_le : deformedPartner S k q x ≤ (Real.pi / (4 * S.C)) * Z_env :=
    hP.2.1.trans (mul_le_mul_of_nonneg_left hZm (by have := S.hC; positivity))
  have hP'_le : |partnerDerivOfE S k q (S.e_canon k x)| ≤ (2 * Real.pi ^ 3) * Z_env :=
    hP.2.2.trans (mul_le_mul_of_nonneg_left hZm (by positivity))
  have hexp : Real.exp (-p * S.E_q k x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [E_q_nonneg_open S k hx])
  have hP1 : 0 ≤ deformedPartner S k q x := hP.1
  have ht1 : |Real.exp (-p * S.E_q k x) * (-p * deriv (S.E_q k) x) * deformedPartner S k q x| ≤
      j * S.E_lip k * (Real.pi / (4 * S.C)) * Z_env := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_neg, abs_of_pos hp_pos, abs_of_nonneg hP1]
    have hpe : Real.exp (-p * S.E_q k x) * (p * |deriv (S.E_q k) x|) ≤ j * S.E_lip k :=
      (mul_le_of_le_one_left (by positivity) hexp).trans (mul_le_mul hp_hi (S.hEq_deriv_bd k x hx) (abs_nonneg _) (by positivity))
    exact (mul_le_mul hpe hP_le hP1 (by have := S.hE_lip_nn k; positivity)).trans_eq (by ring)
  have ht2 : |Real.exp (-p * S.E_q k x) * (partnerDerivOfE S k q (S.e_canon k x) * deriv (S.e_canon k) x)| ≤
      (2 * Real.pi ^ 3) * S.G_lip k * Z_env := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
    exact (mul_le_of_le_one_left (by positivity) hexp).trans
      ((mul_le_mul hP'_le (S.he_deriv_bd k x hx) (abs_nonneg _) (by
        have hZ_nn : 0 ≤ Z_env := add_nonneg (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by have := S.hA₀; positivity)
          (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (diracRho_nonneg S.hC.le) (Real.exp_pos _).le)
        positivity)).trans_eq (by ring))
  exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-- **Symmetric Marked-Response Derivative Certification:** on the frozen compact
`S_arc, T_arc ∈ [1/(k+2), k+2]` and `x ∈ (-a_raw k, a_raw k)`,
`|∂_x (exp(-S_arc E_q k x) P_{T_arc}(x) + exp(-T_arc E_q k x) P_{S_arc}(x))| ≤ covDerivBound S k`. -/
theorem abs_markedResponse_deriv_le_covDerivBound (S : PhysicalSourceSequence) (k : ℕ)
    {S_arc T_arc x : ℝ}
    (hS_lo : 1 / ((k : ℝ) + 2) ≤ S_arc) (hS_hi : S_arc ≤ (k : ℝ) + 2)
    (hT_lo : 1 / ((k : ℝ) + 2) ≤ T_arc) (hT_hi : T_arc ≤ (k : ℝ) + 2)
    (hx : x ∈ Ioo (-(S.a_raw k)) (S.a_raw k)) :
    |deriv (fun u => Real.exp (-S_arc * S.E_q k u) * deformedPartner S k T_arc u +
        Real.exp (-T_arc * S.E_q k u) * deformedPartner S k S_arc u) x| ≤ S.covDerivBound k := by
  rcases hasDerivAt_and_abs_le_exp_deformedPartner S k hS_lo hS_hi hT_lo hx with ⟨d1, hd1, hb1⟩
  rcases hasDerivAt_and_abs_le_exp_deformedPartner S k hT_lo hT_hi hS_lo hx with ⟨d2, hd2, hb2⟩
  have hadd : HasDerivAt (fun u => Real.exp (-S_arc * S.E_q k u) * deformedPartner S k T_arc u +
      Real.exp (-T_arc * S.E_q k u) * deformedPartner S k S_arc u) (d1 + d2) x := hd1.add hd2
  rw [hadd.deriv]
  have hjE : 0 ≤ ((k : ℝ) + 2) * S.E_lip k := mul_nonneg (by positivity) (S.hE_lip_nn k)
  unfold PhysicalSourceSequence.covDerivBound; dsimp only
  linarith [(abs_add_le d1 d2).trans (add_le_add hb1 hb2)]

end CutoffCertification

/-! ### Section 2: Prescribed `q`-JT Dispersion Formulas, Bounds, Limits, and Specialization -/

section PrescribedQJTSpecialization

/-- Prescribed `q`-JT scaling parameter `q_k = exp(-ℓ_k)` at mesh `ℓ_k = 1 / (k + 1)`. -/
def qjtQ (k : ℕ) : ℝ := Real.exp (-(PhysicalSourceSequence.mesh k))

/-- Prescribed raw spectral edge `a_raw(k) = 2 / √(1 - q_k)`. -/
def qjtARaw (k : ℕ) : ℝ := 2 / Real.sqrt (1 - qjtQ k)

/-- Prescribed dispersion scale `c_disp(C, k) = 1 / (C ℓ_k²)`. -/
def qjtCDisp (C : ℝ) (k : ℕ) : ℝ := 1 / (C * (PhysicalSourceSequence.mesh k) ^ 2)

/-- Prescribed `q`-JT energy coordinate `E_q(C, k, x) = c_disp(C, k) * (1 - x / a_raw(k))`. -/
def qjtEq (C : ℝ) (k : ℕ) (x : ℝ) : ℝ := qjtCDisp C k * (1 - x / qjtARaw k)

/-- Prescribed canonical window mass `m(C, L) = ∫_0^L ρ_C(E) dE`. -/
def qjtMass (C L : ℝ) : ℝ := ∫ E in (0 : ℝ)..L, diracRho C E

/-- Uniform Jordan-inequality quadratic dispersion lower constant `c_* = 2 / (π² C)`. -/
def qjtCStar (C : ℝ) : ℝ := 2 / (Real.pi ^ 2 * C)

lemma qjtARaw_pos (k : ℕ) : 0 < qjtARaw k := by
  unfold qjtARaw qjtQ
  have h1 : Real.exp (-(PhysicalSourceSequence.mesh k)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (PhysicalSourceSequence.mesh_pos k))
  exact div_pos two_pos (Real.sqrt_pos.mpr (by linarith))

lemma qjtCDisp_pos {C : ℝ} (hC : 0 < C) (k : ℕ) : 0 < qjtCDisp C k := by
  unfold qjtCDisp; have := PhysicalSourceSequence.mesh_pos k; positivity

lemma qjtCStar_pos {C : ℝ} (hC : 0 < C) : 0 < qjtCStar C := by
  unfold qjtCStar; positivity

lemma qjtMass_pos {C L : ℝ} (hC : 0 < C) (hL : 0 < L) : 0 < qjtMass C L := by
  unfold qjtMass
  refine intervalIntegral.integral_pos hL continuous_diracRho.continuousOn
    (fun E _ => diracRho_nonneg hC.le) ⟨L, ⟨hL.le, le_rfl⟩, ?_⟩
  unfold diracRho
  have hsh : 0 < Real.sinh (2 * Real.pi * Real.sqrt (2 * C * L)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  positivity

lemma qjtEq_pull_eq (C : ℝ) (k : ℕ) (s : ℝ) :
    qjtEq C k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)) =
      (1 - Real.cos (PhysicalSourceSequence.mesh k * s)) / (C * (PhysicalSourceSequence.mesh k) ^ 2) := by
  unfold qjtEq qjtCDisp
  rw [mul_div_cancel_left₀ _ (qjtARaw_pos k).ne', one_div_mul_eq_div]

/-- Exact Jordan-inequality lower bound `qjtCStar C * s² ≤ E_q(a_raw cos(ℓ s))` on `(0, π / ℓ)`. -/
theorem qjtEq_lb {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi / PhysicalSourceSequence.mesh k)) :
    qjtCStar C * s ^ 2 ≤ qjtEq C k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)) := by
  rw [qjtEq_pull_eq]
  have hm := PhysicalSourceSequence.mesh_pos k
  set u : ℝ := PhysicalSourceSequence.mesh k * s / 2
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hm.le hs.1.le) zero_le_two
  have hup : u ≤ Real.pi / 2 := by
    have hlt := mul_lt_mul_of_pos_left hs.2 hm
    rw [mul_div_cancel₀ _ hm.ne'] at hlt
    dsimp only [u]; linarith
  have hsin_lb : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu0 hup
  have hcos_id : 1 - Real.cos (PhysicalSourceSequence.mesh k * s) = 2 * (Real.sin u) ^ 2 := by
    have h2u : PhysicalSourceSequence.mesh k * s = 2 * u := by dsimp only [u]; ring
    rw [h2u, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq u]
  rw [hcos_id]
  have hsq : (2 / Real.pi * u) ^ 2 ≤ (Real.sin u) ^ 2 := pow_le_pow_left₀ (by positivity) hsin_lb 2
  have hden : 0 < C * (PhysicalSourceSequence.mesh k) ^ 2 := by positivity
  calc qjtCStar C * s ^ 2
      = 2 * (2 / Real.pi * u) ^ 2 / (C * (PhysicalSourceSequence.mesh k) ^ 2) := by
          unfold qjtCStar; dsimp only [u]; field_simp [hC.ne', hm.ne', Real.pi_pos.ne']
    _ ≤ 2 * (Real.sin u) ^ 2 / (C * (PhysicalSourceSequence.mesh k) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hden.le

lemma hasDerivAt_qjtEq_pull {C : ℝ} (hC : 0 < C) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun u => qjtEq C k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * u)))
      (Real.sin (PhysicalSourceSequence.mesh k * s) / (C * PhysicalSourceSequence.mesh k)) s := by
  have hm := PhysicalSourceSequence.mesh_pos k
  have h1 : HasDerivAt (fun u => PhysicalSourceSequence.mesh k * u) (PhysicalSourceSequence.mesh k) s := by
    simpa using (hasDerivAt_id s).const_mul (PhysicalSourceSequence.mesh k)
  have h2 := ((Real.hasDerivAt_cos (PhysicalSourceSequence.mesh k * s)).comp s h1).const_sub 1
  have h3 := h2.div_const (C * (PhysicalSourceSequence.mesh k) ^ 2)
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun u => qjtEq_pull_eq C k u)).congr_deriv ?_
  field_simp [hC.ne', hm.ne']

/-- Exact pullback derivative bound `|E_ℓ'(s)| ≤ s / C` for every `s ≥ 0`. -/
theorem qjtEq_pull_deriv_bd {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |deriv (fun u => qjtEq C k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * u))) s| ≤ s / C := by
  rw [(hasDerivAt_qjtEq_pull hC k s).deriv]
  have hm := PhysicalSourceSequence.mesh_pos k
  rw [abs_div, abs_of_pos (mul_pos hC hm)]
  have hsin : |Real.sin (PhysicalSourceSequence.mesh k * s)| ≤ PhysicalSourceSequence.mesh k * s := by
    simpa [abs_of_nonneg (mul_nonneg hm.le hs)] using Real.abs_sin_le_abs (x := PhysicalSourceSequence.mesh k * s)
  calc |Real.sin (PhysicalSourceSequence.mesh k * s)| / (C * PhysicalSourceSequence.mesh k)
      ≤ (PhysicalSourceSequence.mesh k * s) / (C * PhysicalSourceSequence.mesh k) :=
        div_le_div_of_nonneg_right hsin (mul_pos hC hm).le
    _ = s / C := by field_simp [hC.ne', hm.ne']

private lemma tendsto_sin_div_self_zero : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at h
  exact h.congr fun x => by simp [slope_def_field, Real.sin_zero]

private lemma tendsto_mesh_mul_nhdsWithin {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => PhysicalSourceSequence.mesh k * c) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hm0 : Tendsto PhysicalSourceSequence.mesh atTop (𝓝 0) := by
      unfold PhysicalSourceSequence.mesh
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hm0.mul_const c
  · exact Eventually.of_forall fun k => (mul_pos (PhysicalSourceSequence.mesh_pos k) hc).ne'

/-- Exact dispersion limit `qjtEq C k (qjtARaw k * cos(ℓ_k s)) → s² / (2 C)` for every `s > 0`. -/
theorem qjtEq_pull_tendsto {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ => qjtEq C k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)))
      atTop (𝓝 (diracEnergyS C s)) := by
  have hsinc : Tendsto (fun k : ℕ => Real.sin (PhysicalSourceSequence.mesh k * (s / 2)) / (PhysicalSourceSequence.mesh k * (s / 2)))
      atTop (𝓝 1) := tendsto_sin_div_self_zero.comp (tendsto_mesh_mul_nhdsWithin (half_pos hs))
  have hsq : Tendsto (fun k : ℕ => diracEnergyS C s * (Real.sin (PhysicalSourceSequence.mesh k * (s / 2)) / (PhysicalSourceSequence.mesh k * (s / 2))) ^ 2)
      atTop (𝓝 (diracEnergyS C s)) := by
    simpa using (hsinc.pow 2).const_mul (diracEnergyS C s)
  refine hsq.congr fun k => ?_
  rw [qjtEq_pull_eq]
  have hm := PhysicalSourceSequence.mesh_pos k
  have hcos : 1 - Real.cos (PhysicalSourceSequence.mesh k * s) = 2 * (Real.sin (PhysicalSourceSequence.mesh k * (s / 2))) ^ 2 := by
    have h2 : PhysicalSourceSequence.mesh k * s = 2 * (PhysicalSourceSequence.mesh k * (s / 2)) := by ring
    rw [h2, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (PhysicalSourceSequence.mesh k * (s / 2))]
  rw [hcos]; unfold diracEnergyS
  field_simp [hC.ne', hm.ne', hs.ne']

/-- Exact pullback derivative limit `∂_s E_q(a_raw cos(ℓ_k s)) → s / C` for every `s > 0`. -/
theorem qjtEq_pull_deriv_tendsto {C : ℝ} (hC : 0 < C) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ => deriv (fun u => qjtEq C k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * u))) s)
      atTop (𝓝 (s / C)) := by
  have hsinc : Tendsto (fun k : ℕ => Real.sin (PhysicalSourceSequence.mesh k * s) / (PhysicalSourceSequence.mesh k * s))
      atTop (𝓝 1) := tendsto_sin_div_self_zero.comp (tendsto_mesh_mul_nhdsWithin hs)
  refine (by simpa using hsinc.const_mul (s / C) : Tendsto _ atTop (𝓝 (s / C))).congr fun k => ?_
  rw [(hasDerivAt_qjtEq_pull hC k s).deriv]
  have hm := PhysicalSourceSequence.mesh_pos k
  field_simp [hC.ne', hm.ne', hs.ne']

/-- Exact raw-coordinate derivative bound `|∂_x E_q(C, k, x)| = c_disp(C, k) / a_raw(k)` everywhere. -/
theorem qjtEq_raw_deriv_bd {C : ℝ} (hC : 0 < C) (k : ℕ) (x : ℝ) :
    |deriv (qjtEq C k) x| ≤ qjtCDisp C k / qjtARaw k := by
  have hd : HasDerivAt (qjtEq C k) (-(qjtCDisp C k / qjtARaw k)) x := by
    unfold qjtEq
    convert (((hasDerivAt_id x).div_const (qjtARaw k)).const_sub 1).const_mul (qjtCDisp C k) using 1
    ring
  rw [hd.deriv, abs_neg, abs_of_pos (div_pos (qjtCDisp_pos hC k) (qjtARaw_pos k))]

/-- Piecewise quantile derivative envelope `A₀ s` (on `(0, 1]`) and `A₀ ρ(s)` (on `[1, ∞)`)
is bounded uniformly by `rStar A₀ s = A₀ (s + ρ(s))`. -/
lemma qjtR_deriv_le_rStar {A₀ s d : ℝ} (hA : 0 ≤ A₀) (hs : 0 < s)
    (hlo : s ≤ 1 → |d| ≤ A₀ * s) (hhi : 1 ≤ s → |d| ≤ A₀ * diracRhoS s) :
    |d| ≤ rStar A₀ s := by
  unfold rStar
  have hrho_nn : 0 ≤ diracRhoS s := by
    unfold diracRhoS; have := Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ 2 * Real.pi * s); positivity
  by_cases h1 : s ≤ 1
  · exact (hlo h1).trans (by nlinarith)
  · exact (hhi (le_of_not_ge h1)).trans (by nlinarith)

/-- **Prescribed `q`-JT Co-Moving Source Data:**
fixes the prescribed `q`-JT dispersion (`q = exp(-ℓ)`, `a_raw = 2 / √(1 - q)`, `c_disp = 1 / (C ℓ²)`,
`E_q(x) = c_disp (1 - x / a_raw)`), canonical window mass `m_k = ∫_0^{L_cut k} ρ_C(E) dE`,
and piecewise quantile derivative envelope `A₀ s` (`s ≤ 1`) / `A₀ ρ(s)` (`s ≥ 1`), with
`a_raw`, `m`, `E_q`, `c_star`, `E_lip`, and all `E_q` dispersion bounds/limits derived internally. -/
structure PrescribedQJTData where
  (C b₀ Z₀ A₀ : ℝ)
  (hC : 0 < C) (hb₀ : 0 < b₀) (hZ₀ : 0 ≤ Z₀) (hA₀ : 0 ≤ A₀)
  Z_Dir : ℝ → ℝ
  hZ_cont : ContinuousOn Z_Dir (Ici b₀)
  hZ_bd : ∀ b ∈ Ici b₀, 0 ≤ Z_Dir b ∧ Z_Dir b ≤ Z₀
  L_cut : ℕ → ℝ
  hL_cut : ∀ k, 0 < L_cut k
  hL_top : Tendsto L_cut atTop atTop
  (r h_q e_canon : ℕ → ℝ → ℝ)
  (hr_cont : ∀ k, ContinuousOn (r k) (Icc (-(qjtARaw k)) (qjtARaw k)))
  (hr_nonneg : ∀ k, ∀ x ∈ Icc (-(qjtARaw k)) (qjtARaw k), 0 ≤ r k x)
  (hr_int_one : ∀ k, ∫ x in (-(qjtARaw k))..(qjtARaw k), r k x = 1)
  (hr_pos_open : ∀ k, ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k), 0 < r k x)
  (hr_C1 : ∀ k, ContDiffOn ℝ 1 (r k) (Ioo (-(qjtARaw k)) (qjtARaw k)))
  (hhq_pos_open : ∀ k, ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k), 0 < h_q k x)
  (hhq_C1 : ∀ k, ContDiffOn ℝ 1 (h_q k) (Ioo (-(qjtARaw k)) (qjtARaw k)))
  (hr_fac : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / PhysicalSourceSequence.mesh k),
    r k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)) =
      (qjtARaw k / (2 * Real.pi)) * h_q k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)) *
        Real.sin (PhysicalSourceSequence.mesh k * s))
  (he_cont : ∀ k, ContinuousOn (e_canon k) (Icc (-(qjtARaw k)) (qjtARaw k)))
  (he_C1 : ∀ k, ContDiffOn ℝ 1 (e_canon k) (Ioo (-(qjtARaw k)) (qjtARaw k)))
  (he_pos_open : ∀ k, ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k), 0 < e_canon k x)
  (he_right_zero : ∀ k, e_canon k (qjtARaw k) = 0)
  (he_left_Lcut : ∀ k, e_canon k (-(qjtARaw k)) = L_cut k)
  (G_lip : ℕ → ℝ)
  (hG_lip_nn : ∀ k, 0 ≤ G_lip k)
  (he_deriv_bd : ∀ k, ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k), |deriv (e_canon k) x| ≤ G_lip k)
  (hR_deriv_small : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / PhysicalSourceSequence.mesh k), s ≤ 1 →
    |deriv (fun u => e_canon k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * u))) s| ≤ A₀ * s)
  (hR_deriv_large : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / PhysicalSourceSequence.mesh k), 1 ≤ s →
    |deriv (fun u => e_canon k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * u))) s| ≤ A₀ * diracRhoS s)
  (hρ_bd : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) (Real.pi / PhysicalSourceSequence.mesh k),
    qjtMass C (L_cut k) * r k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)) *
        qjtARaw k * PhysicalSourceSequence.mesh k * Real.sin (PhysicalSourceSequence.mesh k * s) ≤
      A₀ * (1 + s) * Real.exp (2 * Real.pi * s))
  (hR_lim : ∀ s > 0, Tendsto (fun k : ℕ => e_canon k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)))
    atTop (𝓝 (diracEnergyS C s)))
  (hR'_lim : ∀ s > 0, Tendsto (fun k : ℕ => deriv (fun u => e_canon k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * u))) s)
    atTop (𝓝 (s / C)))
  (hρ_lim : ∀ s > 0, Tendsto (fun k : ℕ =>
    qjtMass C (L_cut k) * r k (qjtARaw k * Real.cos (PhysicalSourceSequence.mesh k * s)) *
      qjtARaw k * PhysicalSourceSequence.mesh k * Real.sin (PhysicalSourceSequence.mesh k * s))
    atTop (𝓝 (diracRhoS s)))

/-- Constructs the certified `PhysicalSourceSequence` from `PrescribedQJTData`, proving all
`q`-JT dispersion identities, Jordan lower bound `c_* = 2 / (π² C)`, pullback derivative bounds
and limits, raw derivative bound `E_lip k = c_disp(C, k) / a_raw(k)`, and `rStar` domination. -/
def PrescribedQJTData.toPhysicalSourceSequence (Q : PrescribedQJTData) : PhysicalSourceSequence where
  C := Q.C
  b₀ := Q.b₀
  Z₀ := Q.Z₀
  c_star := qjtCStar Q.C
  A₀ := Q.A₀
  hC := Q.hC
  hb₀ := Q.hb₀
  hZ₀ := Q.hZ₀
  hc_star := qjtCStar_pos Q.hC
  hA₀ := Q.hA₀
  Z_Dir := Q.Z_Dir
  hZ_cont := Q.hZ_cont
  hZ_bd := Q.hZ_bd
  a_raw := qjtARaw
  m := fun k => qjtMass Q.C (Q.L_cut k)
  L_cut := Q.L_cut
  ha_raw := qjtARaw_pos
  hm := fun k => qjtMass_pos Q.hC (Q.hL_cut k)
  hL_cut := Q.hL_cut
  hL_top := Q.hL_top
  r := Q.r
  h_q := Q.h_q
  e_canon := Q.e_canon
  E_q := qjtEq Q.C
  hr_cont := Q.hr_cont
  hr_nonneg := Q.hr_nonneg
  hr_int_one := Q.hr_int_one
  hr_pos_open := Q.hr_pos_open
  hr_C1 := Q.hr_C1
  hhq_pos_open := Q.hhq_pos_open
  hhq_C1 := Q.hhq_C1
  hr_fac := Q.hr_fac
  he_cont := Q.he_cont
  hEq_cont := fun k => (by unfold qjtEq; fun_prop : Continuous (qjtEq Q.C k)).continuousOn
  he_C1 := Q.he_C1
  hEq_C1 := fun k => (by unfold qjtEq; fun_prop : ContDiff ℝ 1 (qjtEq Q.C k)).contDiffOn
  he_pos_open := Q.he_pos_open
  he_right_zero := Q.he_right_zero
  he_left_Lcut := Q.he_left_Lcut
  G_lip := Q.G_lip
  E_lip := fun k => qjtCDisp Q.C k / qjtARaw k
  hG_lip_nn := Q.hG_lip_nn
  hE_lip_nn := fun k => (div_pos (qjtCDisp_pos Q.hC k) (qjtARaw_pos k)).le
  he_deriv_bd := Q.he_deriv_bd
  hEq_deriv_bd := fun k x _ => qjtEq_raw_deriv_bd Q.hC k x
  hE_lb := fun k _ hs => qjtEq_lb Q.hC k hs
  hE_deriv_bd := fun k _ hs => qjtEq_pull_deriv_bd Q.hC k hs.1.le
  hR_deriv_bd := fun k s hs => qjtR_deriv_le_rStar Q.hA₀ hs.1 (Q.hR_deriv_small k s hs) (Q.hR_deriv_large k s hs)
  hρ_bd := Q.hρ_bd
  hR_lim := Q.hR_lim
  hR'_lim := Q.hR'_lim
  hE_lim := fun _ hs => qjtEq_pull_tendsto Q.hC hs
  hE'_lim := fun _ hs => qjtEq_pull_deriv_tendsto Q.hC hs
  hρ_lim := Q.hρ_lim

variable {SpinSection : Type*}

/-- **Prescribed `q`-JT Staged Collision Application:**
delivers on one single before-input `PrescribedQJTData` source `Q`:
1. Smooth (`ContDiff ℝ (⊤ : ℕ∞)`) common interior cutoff `χ_k` covering BOTH the expanding
   `s`-plateau AND the canonical-energy preimage `e_canon k ⁻¹([1/(k+2), min (k+2) (L_cut k / 2)])`;
2. Certified before-input derivative envelope `covDerivBound` dominating BOTH the empty-heat and
   symmetric marked-response raw derivatives uniformly on `Ω_k = [1/(k+2), k+2]³`, paired with the
   literal `|φ_n| * r` weighted covariance budget `≤ (1/2)^(k+2)`;
3. All three staged collision limits (`D → ∞`, `k → ∞`, and `T ↓ 0` in both orientations) via
   `physical_staged_collision_application` with zero added coefficient hypotheses. -/
theorem prescribed_qjt_staged_collision_application
    (Q : PrescribedQJTData)
    {β B K η : ℝ} (hβ : 0 < β) (hB : 0 < B) (hK : 0 ≤ K) (hη : 0 ≤ η)
    {D_int P₀ P₁ : ℝ → ℝ} {M_geo H_int : ℝ → ℝ → ℝ → ℝ} {μ_fk : ℝ → ℝ → ℝ → Measure ℝ}
    (hM_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → AEStronglyMeasurable (fun b => M_geo b S_arc T_arc) (volume.restrict (Ioi Q.b₀)))
    (hμ_fin : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B → μ_fk L S_arc T_arc (Ioo 0 L) ≠ ⊤)
    (hμ_mass : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      (μ_fk L S_arc T_arc).real (Ioo 0 L) ≤ fkMassBound Q.C L S_arc T_arc)
    (hM_fk : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      M_geo L S_arc T_arc - primMarkedKernel Q.C L S_arc T_arc =
        ∫ x in Ioo 0 L, (∑' k : ℕ, nsPairedSummand L x (k + 1)) ∂(μ_fk L S_arc T_arc))
    (hP₀_nn : ∀ L ∈ Ioi Q.b₀, 0 ≤ P₀ L) (hP₁_nn : ∀ L ∈ Ioi Q.b₀, 0 ≤ P₁ L)
    (hP_bd : ∀ L ∈ Ioi Q.b₀, P₀ L + P₁ L ≤ K * ReplicaDirac.wpVolume11 L * Real.exp (η * L))
    (hD_meas : AEStronglyMeasurable D_int (volume.restrict (Ioi Q.b₀)))
    (hD_bd : ∀ L ∈ Ioi Q.b₀, |D_int L| ≤ P₀ L)
    (hH_meas : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → AEStronglyMeasurable (fun L => H_int L S_arc T_arc) (volume.restrict (Ioi Q.b₀)))
    (hH_decomp : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → S_arc + T_arc = B →
      |H_int L S_arc T_arc - D_int L * M_geo L S_arc T_arc| ≤ P₁ L * fkMassBound Q.C L S_arc T_arc)
    (G : ReplicaDirac.IndependentDiracGeometricSource SpinSection)
    (hC_eq : G.C₁ = Q.C) (hb₀_eq : G.b₀ = Q.b₀) (hβ_eq : G.β = β) (hZ₁_eq : G.Z₁ = (canonZ Q.C β : ℂ))
    (hF₀_eq : ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → G.F₀ (S_arc : ℂ) (T_arc : ℂ) = (diracBaseF0 Q.C S_arc T_arc : ℂ))
    (hD_eq : ∀ L ∈ Ioi Q.b₀, G.D_int G.σ L = (D_int L : ℂ))
    (hZ_eq : ∀ b ∈ Ioi Q.b₀, G.Z_dirac b = (Q.Z_Dir b : ℂ))
    (hH_eq : ∀ L ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → G.H_int G.σ L (S_arc : ℂ) (T_arc : ℂ) = (H_int L S_arc T_arc : ℂ))
    (hM_eq : ∀ b ∈ Ioi Q.b₀, ∀ S_arc T_arc : ℝ, 0 < S_arc → 0 < T_arc → G.M_geo b (S_arc : ℂ) (T_arc : ℂ) = (M_geo b S_arc T_arc : ℂ)) :
    let S := Q.toPhysicalSourceSequence
    let D : SharedRealAxisCollisionData :=
      { C := S.C, b₀ := S.b₀, β := β, B := B, Z₀ := S.Z₀, K := K, η := η,
        hC := S.hC, hb₀ := S.hb₀, hβ := hβ, hB := hB, hZ₀ := S.hZ₀, hK := hK, hη := hη,
        Z_Dir := S.Z_Dir, D_int := D_int, P₀ := P₀, P₁ := P₁, M_geo := M_geo, H_int := H_int,
        hZ_meas := (S.hZ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
        hZ_bd := fun b (hb : S.b₀ < b) => S.hZ_bd b (show S.b₀ ≤ b from hb.le), hM_meas := hM_meas,
        hM_wind := fun L hL S_arc T_arc hS hT hST => by
          rw [← hST]; exact abs_prim_sub_geo_from_fk S.hC S.hb₀ hL.le hS hT
            (hμ_fin L hL S_arc T_arc hS hT hST) (hμ_mass L hL S_arc T_arc hS hT hST) (hM_fk L hL S_arc T_arc hS hT hST),
        hP₀_nn := hP₀_nn, hP₁_nn := hP₁_nn, hP_bd := hP_bd, hD_meas := hD_meas, hD_bd := hD_bd,
        hH_meas := hH_meas, hH_decomp := hH_decomp }
    (∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (S.commonCutoff k) ∧
      (∀ x ∈ Icc (-(qjtARaw k)) (qjtARaw k), 1 / ((k : ℝ) + 2) ≤ Q.e_canon k x →
        Q.e_canon k x ≤ min ((k : ℝ) + 2) (Q.L_cut k / 2) → S.commonCutoff k x = 1) ∧
      (∀ γ ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2), ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k),
        |deriv (fun u => Real.exp (-γ * qjtEq Q.C k u)) x| ≤ S.covDerivBound k) ∧
      (∀ S_arc ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2), ∀ T_arc ∈ Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2),
        ∀ x ∈ Ioo (-(qjtARaw k)) (qjtARaw k),
        |deriv (fun u => Real.exp (-S_arc * qjtEq Q.C k u) * deformedPartner S k T_arc u +
          Real.exp (-T_arc * qjtEq Q.C k u) * deformedPartner S k S_arc u) x| ≤ S.covDerivBound k) ∧
      ((S.covDerivBound k) ^ 2 / 2) * ∑ n ∈ S.headIdx k, (n : ℝ) * S.modeWeight k n *
        (∫ x in (-(qjtARaw k))..(qjtARaw k), |physicalPhi (qjtARaw k) (Q.h_q k) n x| * Q.r k x) *
        (∫ x in (-(qjtARaw k))..(qjtARaw k), (1 - S.commonCutoff k x) * (|physicalPhi (qjtARaw k) (Q.h_q k) n x| * Q.r k x)) ≤
          (1 / 2 : ℝ) ^ (k + 2)) ∧
    (∀ (k : ℕ) {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      let R := (S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)
      Tendsto (fun Dn : ℕ => ((((S.toPhysicalData k).toFiniteHeadDensitySource.receivingScale Dn : ℝ) : ℂ) ^ 2) *
          (modeExpect (S.toPhysicalData k).I Dn (fun ω => (S.toPhysicalData k).physicalTwoPointObs (S_arc : ℂ) (T_arc : ℂ) Dn ω /
            (S.toPhysicalData k).physicalEmptyObs β Dn ω) - R.A_base / R.Z_base)) atTop (𝓝 R.ownCoeff)) ∧
    (∀ {S_arc T_arc : ℝ}, 0 < S_arc → 0 < T_arc →
      Tendsto (fun k => ((S.toPhysicalData k).toPhysicalOwnResponse hβ (S.hEq_cont k) (S_arc : ℂ) (T_arc : ℂ)).ownCoeff)
        atTop (𝓝 (D.J_co_real S_arc T_arc))) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G ((B - T : ℝ) : ℂ) (T : ℂ) -
        D.J_co_real (B - T) T)) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) ∧
    Tendsto (fun T : ℝ => (T : ℂ) * (ReplicaDirac.J_grav_full G (T : ℂ) ((B - T : ℝ) : ℂ) -
        D.J_co_real T (B - T))) (𝓝[>] 0) (𝓝 (D.normalizedResidue : ℂ)) := by
  intro S D
  have hmain := physical_staged_collision_application S hβ hB hK hη hM_meas hμ_fin hμ_mass hM_fk
    hP₀_nn hP₁_nn hP_bd hD_meas hD_bd hH_meas hH_decomp G hC_eq hb₀_eq hβ_eq hZ₁_eq hF₀_eq hD_eq hZ_eq hH_eq hM_eq
  refine ⟨fun k => ⟨(S.commonCutoff_spec k).2.2.1, (S.commonCutoff_spec k).2.2.2.2.2.2.1,
    fun γ hγ x hx => abs_emptyHeat_deriv_le_covDerivBound S k hγ.1 hγ.2 hx,
    fun S_arc hS T_arc hT x hx => abs_markedResponse_deriv_le_covDerivBound S k hS.1 hS.2 hT.1 hT.2 hx,
    commonCutoff_literal_covariance_budget S k⟩, hmain⟩

end PrescribedQJTSpecialization

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
