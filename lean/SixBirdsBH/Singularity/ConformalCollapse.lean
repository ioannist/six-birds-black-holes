import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-!
# Fixed-Background `1+1`-Dimensional Conformal Collapse (`prop:collapse`)

Public Lean 4 formalization of `prop:collapse` (`app_o.tex:792`, proof in `app_j.tex:21-70`):

1. **Exact ray map and Schwarzian derivative** (`collapse_ray_map_bijection`,
   `collapse_ray_map_derivatives_and_schwarzian`): for fixed mass `M > 0` and horizon value
   `pH : ℝ`, the retarded-time chart `u(x) = pH - 4 M (x + log x)` is a smooth strictly
   decreasing bijection `(0, ∞) → ℝ` with inverse `x(u) = W(exp((pH - u)/(4M))) > 0`.
   The incoming ray map `p(u) = pH - 4 M x(u)` has exact range `(-∞, pH)`, derivatives
   `p'(u) = x / (1 + x)`, `p''(u) = -x / (4 M (1 + x)^3)`, `p'''(u) = x (1 - 2 x) / (16 M^2 (1 + x)^5)`,
   and Schwarzian `{p, u} = -(1 + 4 x) / (32 M^2 (1 + x)^4) < 0`.

2. **Point-split positive-frequency vacuum current, flux, and unbounded cumulative energy**
   (`chiral_vacuum_current_positive_frequency_integral`, `point_split_schwarzian_limit`,
   `collapse_outgoing_flux_and_energy`): from the positive-frequency vacuum integral
   `∫_0^∞ ω exp(-(ε + i Δ) ω) dω = (ε + i Δ)^{-2}` and the general `C^3` point-splitting limit
   `lim_{h → 0} (p'(u) p'(u+h) / (p(u+h) - p(u))^2 - 1/h^2) = {p, u} / 6`, the vacuum-subtracted
   outgoing stress flux is `F(u) = -(c/(24π)) {p, u} = c (1 + 4 x) / (768 π M^2 (1 + x)^4) > 0`,
   and its exact cumulative integral `E_out(u)` increases strictly from `0` at `-∞` to `+∞` at `+∞`
   with linear late-time rate `E_out(u) - c (u - pH) / (768 π M^2) → c / (384 π M)`.

3. **Regulated continuum chiral vacuum modular-spectrum Rényi/von Neumann bridge, replica
   order-one derivative, and absence of a finite Page maximum**
   (`chiral_modular_renyi_and_vn_integrals`, `chiral_uniformizing_schwarzian_twist_weight`,
   `regulated_interval_subtraction_limit`, `collapse_radiation_entropy_no_page_maximum`):
   - For the `c = 1` chiral vacuum Fermi–Dirac modular spectrum `λ(u) = (1 + e^u)^{-1}`,
     exact integration via `hasSum_zeta_two` (`∑ 1/n^2 = π²/6`) proves
     `(1 / (4 π²)) ∫_{-∞}^∞ log(λ(u)^n + (1 - λ(u))^n) du = -(1/24)(n - 1/n) = -h_n(c=1)`
     for every `n > 0`, and directly proves the von Neumann spectral integral
     `(1 / (4 π²)) ∫_{-∞}^∞ h(λ(u)) du = 1/12 = -(d/dn)|_{n=1} (-h_n(c=1))`, matching the
     `n`-sheet uniformizing Schwarzian twist weight `h_n = (c/24)(n - 1/n)` and its order-one
     derivative `c/12`.
   - On any regulated interval `[u0, u]` with independent outgoing endpoint gaps `δ_0, δ_1 > 0`,
     the Möbius-coordinate length subtraction
     `L_z(p(u0), p(u); p(u0+δ_0)-p(u0), p(u)-p(u-δ_1)) - L_z(u0, u; δ_0, δ_1)` cancels every
     non-universal UV constant and converges as `(δ_0, δ_1) → (0^+, 0^+)` to
     `log((p(u) - p(u0))^2 / ((u - u0)^2 p'(u0) p'(u)))`.
   - Sending `u0 → -∞` gives `S_rad(u) = -(c/12) log p'(u) = (c/12) log((1 + x)/x)` with
     `S_rad'(u) = c / (48 M (1 + x)^2) > 0`, `S_rad''(u) = c x / (96 M^2 (1 + x)^4) > 0`,
     `S_rad(-∞) = 0`, `S_rad(u) - c (u - pH) / (48 M) → 0`, and `S_rad(+∞) = +∞`: no finite
     Page maximum exists.

4. **Local entropy–flux identity, convexity no-return obstruction, and missed incoming Weyl
   algebra** (`collapse_local_entropy_flux_and_convexity_obstruction`,
   `collapse_missed_incoming_weyl_algebra`, `conformal_collapse_master_return`):
   `F = (1/(2π))(S_rad'' + (6/c)(S_rad')^2)`; `q = exp(6 S/c)` satisfies `q'' = (12π/c) F q`,
   ruling out nontrivial bounded `F ≥ 0` solutions with vanishing endpoint slopes; and an explicit
   compactly supported `C^2`/`C^1` (hence `H^1_c`) test pair `f_1, f_2 = f_1'` on `[pH + 1, pH + 2]`
   has symplectic pairing `-1/770 ≠ 0`,
   giving a Weyl conjugation phase `-1 ≠ 1` on the missed incoming algebra while commuting with
   every outgoing pullback supported on `(-∞, pH)`.

Scope boundary: the continuum QFT operator-algebra identification equating the restricted Hardy
projection on `[a, b]` (or general-`c` chiral CFT twist correlators) with the Möbius modular
density is carried as the regulated modular-spectrum model interface; every ray-map, integral,
limit, derivative, and symplectic Weyl step from that interface is proved unconditionally in Lean.
-/

noncomputable section
open Filter MeasureTheory Set Topology

namespace SixBirdsBH.Singularity.ConformalCollapse

/-! ### Section 1: Exact Ray Map, Inverse Chart, Derivatives, and Schwarzian -/

/-- Retarded-time coordinate `u(x) = pH - 4 M (x + log x)` on `x > 0`. -/
def collapseRetarded (M pH x : ℝ) : ℝ :=
  pH - 4 * M * (x + Real.log x)

/-- Incoming affine coordinate `p(x) = pH - 4 M x`. -/
def collapseIncoming (M pH x : ℝ) : ℝ :=
  pH - 4 * M * x

private theorem collapseRetarded_strictAntiOn {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    StrictAntiOn (collapseRetarded M pH) (Ioi 0) := by
  intro x hx y hy hxy
  unfold collapseRetarded
  have hlog : Real.log x < Real.log y := Real.log_lt_log hx hxy
  nlinarith

private theorem collapseRetarded_continuousOn (M pH : ℝ) :
    ContinuousOn (collapseRetarded M pH) (Ioi 0) := by
  unfold collapseRetarded
  refine continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.add ?_))
  exact Real.continuousOn_log.mono fun x hx => ne_of_gt hx

private theorem collapseRetarded_tendsto_atTop_zero {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    Tendsto (collapseRetarded M pH) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun x : ℝ => x + Real.log x) (𝓝[>] 0) atBot := by
    have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using Filter.Tendsto.add_atBot hid hlog
  have h2 : Tendsto (fun x : ℝ => -(4 * M) * (x + Real.log x)) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atBot_of_neg (by linarith) h1
  have h3 : Tendsto (fun x : ℝ => pH + -(4 * M) * (x + Real.log x)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left (𝓝[>] 0) pH h2
  refine h3.congr fun x => ?_
  unfold collapseRetarded; ring

private theorem collapseRetarded_tendsto_atBot_atTop {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    Tendsto (collapseRetarded M pH) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => x + Real.log x) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun x hx => by
        show x ≤ x + Real.log x
        linarith [Real.log_nonneg hx])
      tendsto_id
  have h2 : Tendsto (fun x : ℝ => -(4 * M) * (x + Real.log x)) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h1
  have h3 : Tendsto (fun x : ℝ => pH + -(4 * M) * (x + Real.log x)) atTop atBot :=
    tendsto_atBot_add_const_left atTop pH h2
  refine h3.congr fun x => ?_
  unfold collapseRetarded; ring

private theorem collapseRetarded_exists_unique {M : ℝ} (hM : 0 < M) (pH u : ℝ) :
    ∃! x : ℝ, 0 < x ∧ collapseRetarded M pH x = u := by
  have htop := collapseRetarded_tendsto_atTop_zero hM pH
  have hbot := collapseRetarded_tendsto_atBot_atTop hM pH
  have ha_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), u < collapseRetarded M pH x :=
    htop.eventually (Filter.eventually_gt_atTop u)
  have hb_ev : ∀ᶠ x in atTop, collapseRetarded M pH x < u :=
    hbot.eventually (Filter.eventually_lt_atBot u)
  rcases (ha_ev.and self_mem_nhdsWithin).exists with ⟨a, hua, ha0⟩
  rcases (hb_ev.and (Filter.eventually_gt_atTop a)).exists with ⟨b, hbu, hab⟩
  have hcont : ContinuousOn (collapseRetarded M pH) (Icc a b) :=
    (collapseRetarded_continuousOn M pH).mono fun x hx => lt_of_lt_of_le ha0 hx.1
  have hmem : u ∈ Icc (collapseRetarded M pH b) (collapseRetarded M pH a) := ⟨hbu.le, hua.le⟩
  rcases intermediate_value_Icc' hab.le hcont hmem with ⟨x, hx_mem, hxu⟩
  refine ⟨x, ⟨lt_of_lt_of_le ha0 hx_mem.1, hxu⟩, ?_⟩
  intro y ⟨hy0, hyu⟩
  exact (collapseRetarded_strictAntiOn hM pH).injOn hy0 (lt_of_lt_of_le ha0 hx_mem.1) (hyu.trans hxu.symm)

/-- The inverse chart `x(u) = W(exp((pH - u)/(4M))) > 0` satisfying `u(x(u)) = u`. -/
def collapseX (M pH u : ℝ) : ℝ :=
  if hM : 0 < M then Classical.choose (collapseRetarded_exists_unique hM pH u) else 1

theorem collapseX_pos {M : ℝ} (hM : 0 < M) (pH u : ℝ) :
    0 < collapseX M pH u := by
  unfold collapseX
  rw [dif_pos hM]
  exact (Classical.choose_spec (collapseRetarded_exists_unique hM pH u)).1.1

theorem collapseRetarded_collapseX {M : ℝ} (hM : 0 < M) (pH u : ℝ) :
    collapseRetarded M pH (collapseX M pH u) = u := by
  unfold collapseX
  rw [dif_pos hM]
  exact (Classical.choose_spec (collapseRetarded_exists_unique hM pH u)).1.2

theorem collapseX_collapseRetarded {M : ℝ} (hM : 0 < M) (pH : ℝ) {x : ℝ} (hx : 0 < x) :
    collapseX M pH (collapseRetarded M pH x) = x := by
  have hspec := collapseRetarded_exists_unique hM pH (collapseRetarded M pH x)
  have huniq := (Classical.choose_spec hspec).2
  unfold collapseX
  rw [dif_pos hM]
  exact (huniq x ⟨hx, rfl⟩).symm

theorem collapseX_strictAnti {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    StrictAnti (collapseX M pH) := by
  intro u v huv
  by_contra hle
  push_neg at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hanti := collapseRetarded_strictAntiOn hM pH
      (collapseX_pos hM pH u) (collapseX_pos hM pH v) hlt
    rw [collapseRetarded_collapseX hM pH u, collapseRetarded_collapseX hM pH v] at hanti
    linarith
  · have := congrArg (collapseRetarded M pH) heq
    rw [collapseRetarded_collapseX hM pH u, collapseRetarded_collapseX hM pH v] at this
    linarith

theorem collapseX_continuous {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    Continuous (collapseX M pH) := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x := collapseX M pH u
  have hx : 0 < x := collapseX_pos hM pH u
  set a := max (x / 2) (x - ε / 2)
  set b := x + ε / 2
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hax : a < x := max_lt (by linarith) (by linarith)
  have hxb : x < b := by dsimp [b]; linarith
  have hb0 : 0 < b := lt_trans hx hxb
  have hlu : collapseRetarded M pH b < u := by
    rw [← collapseRetarded_collapseX hM pH u]
    exact collapseRetarded_strictAntiOn hM pH hx hb0 hxb
  have hur : u < collapseRetarded M pH a := by
    rw [← collapseRetarded_collapseX hM pH u]
    exact collapseRetarded_strictAntiOn hM pH ha0 hx hax
  set δ := min (u - collapseRetarded M pH b) (collapseRetarded M pH a - u)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_gt : collapseRetarded M pH b < v := by
    have h1 : u - v ≤ |v - u| := by rw [abs_sub_comm]; exact le_abs_self (u - v)
    have h2 : |v - u| < u - collapseRetarded M pH b := lt_of_lt_of_le hv (min_le_left _ _)
    linarith
  have hv_lt : v < collapseRetarded M pH a := by
    have : v - u < collapseRetarded M pH a - u :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hv (min_le_right _ _))
    linarith
  have hxv_gt : a < collapseX M pH v := by
    rw [← collapseX_collapseRetarded hM pH ha0]
    exact collapseX_strictAnti hM pH hv_lt
  have hxv_lt : collapseX M pH v < b := by
    rw [← collapseX_collapseRetarded hM pH hb0]
    exact collapseX_strictAnti hM pH hv_gt
  have ha_ge : x - ε / 2 ≤ a := le_max_right _ _
  rw [abs_lt]
  constructor
  · linarith
  · dsimp [b] at hxv_lt; linarith

theorem collapseX_tendsto_zero {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    Tendsto (collapseX M pH) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨collapseRetarded M pH (ε / 2), fun u hu => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (collapseX_pos hM pH u)]
  have hle : collapseX M pH u ≤ ε / 2 := by
    rw [← collapseX_collapseRetarded hM pH (show 0 < ε / 2 by positivity)]
    exact (collapseX_strictAnti hM pH).antitone hu
  linarith

theorem collapseX_tendsto_atTop {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    Tendsto (collapseX M pH) atBot atTop := by
  rw [Filter.tendsto_atBot_atTop]
  intro B
  set y := max 1 B
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨collapseRetarded M pH y, fun u hu => ?_⟩
  have hge : y ≤ collapseX M pH u := by
    rw [← collapseX_collapseRetarded hM pH hy0]
    exact (collapseX_strictAnti hM pH).antitone hu
  exact le_trans (le_max_right _ _) hge

/-- The exact ray map `p(u) = pH - 4 M x(u)`. -/
def collapseRayMap (M pH u : ℝ) : ℝ :=
  collapseIncoming M pH (collapseX M pH u)

/-- First derivative `p'(u) = x(u) / (1 + x(u))`. -/
def collapseRayDeriv1 (M pH u : ℝ) : ℝ :=
  collapseX M pH u / (1 + collapseX M pH u)

/-- Second derivative `p''(u) = -x(u) / (4 M (1 + x(u))^3)`. -/
def collapseRayDeriv2 (M pH u : ℝ) : ℝ :=
  -collapseX M pH u / (4 * M * (1 + collapseX M pH u) ^ 3)

/-- Third derivative `p'''(u) = x(u) (1 - 2 x(u)) / (16 M^2 (1 + x(u))^5)`. -/
def collapseRayDeriv3 (M pH u : ℝ) : ℝ :=
  collapseX M pH u * (1 - 2 * collapseX M pH u) / (16 * M ^ 2 * (1 + collapseX M pH u) ^ 5)

/-- Schwarzian derivative `{p, u} = p''' / p' - (3 / 2) (p'' / p')^2`. -/
def collapseSchwarzian (M pH u : ℝ) : ℝ :=
  collapseRayDeriv3 M pH u / collapseRayDeriv1 M pH u -
    (3 / 2 : ℝ) * (collapseRayDeriv2 M pH u / collapseRayDeriv1 M pH u) ^ 2

/-- Theorem 1 (`prop:collapse` ray-map bijection and exact range `(-∞, pH)`):
for every `M > 0` and `pH : ℝ`, `u(x) = pH - 4 M (x + log x)` is a bijection `(0, ∞) → ℝ`
with inverse `collapseX M pH`, and `collapseRayMap M pH` is strictly increasing with exact range
`(-∞, pH)`, `lim_{u→-∞} p(u) = -∞`, and `lim_{u→+∞} p(u) = pH`. -/
theorem collapse_ray_map_bijection {M : ℝ} (hM : 0 < M) (pH : ℝ) :
    StrictMono (collapseRayMap M pH) ∧
    range (collapseRayMap M pH) = Iio pH ∧
    Tendsto (collapseRayMap M pH) atBot atBot ∧
    Tendsto (collapseRayMap M pH) atTop (𝓝 pH) := by
  have hmono : StrictMono (collapseRayMap M pH) := by
    intro u v huv
    unfold collapseRayMap collapseIncoming
    have hlt := collapseX_strictAnti hM pH huv
    nlinarith
  have hrange : range (collapseRayMap M pH) = Iio pH := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      unfold collapseRayMap collapseIncoming
      have hx := collapseX_pos hM pH u
      show pH - 4 * M * collapseX M pH u < pH
      nlinarith
    · intro hy
      set x := (pH - y) / (4 * M)
      have hx : 0 < x := div_pos (sub_pos.mpr hy) (by positivity)
      refine ⟨collapseRetarded M pH x, ?_⟩
      unfold collapseRayMap collapseIncoming
      rw [collapseX_collapseRetarded hM pH hx]
      dsimp [x]
      field_simp [hM.ne']
      ring
  have hbot : Tendsto (collapseRayMap M pH) atBot atBot := by
    have h1 := Filter.Tendsto.const_mul_atTop_of_neg (show -(4 * M) < 0 by linarith)
      (collapseX_tendsto_atTop hM pH)
    have h2 := tendsto_atBot_add_const_left atBot pH h1
    refine h2.congr fun u => ?_
    unfold collapseRayMap collapseIncoming; ring
  have htop : Tendsto (collapseRayMap M pH) atTop (𝓝 pH) := by
    have h1 := (collapseX_tendsto_zero hM pH).const_mul (4 * M)
    have h2 := (tendsto_const_nhds (x := pH)).sub h1
    simpa [collapseRayMap, collapseIncoming] using h2
  exact ⟨hmono, hrange, hbot, htop⟩

private theorem hasDerivAt_collapseRetarded (M pH : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (collapseRetarded M pH) (-4 * M * (1 + x) / x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t + Real.log t) (1 + x⁻¹) x :=
    (hasDerivAt_id x).add (Real.hasDerivAt_log hx.ne')
  have h2 : HasDerivAt (fun t : ℝ => pH - 4 * M * (t + Real.log t)) (0 - 4 * M * (1 + x⁻¹)) x :=
    (h1.const_mul (4 * M)).const_sub pH |>.congr_deriv (by ring)
  convert h2 using 1
  field_simp [hx.ne']
  ring

theorem hasDerivAt_collapseX {M : ℝ} (hM : 0 < M) (pH u : ℝ) :
    HasDerivAt (collapseX M pH) (-collapseX M pH u / (4 * M * (1 + collapseX M pH u))) u := by
  set x := collapseX M pH u
  have hx : 0 < x := collapseX_pos hM pH u
  have h1x : 0 < 1 + x := by linarith
  have hf := hasDerivAt_collapseRetarded M pH hx
  have hf'_ne : (-4 * M * (1 + x) / x : ℝ) ≠ 0 := by
    refine div_ne_zero ?_ hx.ne'
    nlinarith
  have hinv : HasDerivAt (collapseX M pH) (-4 * M * (1 + x) / x)⁻¹ u :=
    HasDerivAt.of_local_left_inverse
      (collapseX_continuous hM pH).continuousAt
      (by simpa [x] using hf)
      hf'_ne
      (Eventually.of_forall fun v => collapseRetarded_collapseX hM pH v)
  refine hinv.congr_deriv ?_
  dsimp [x]
  field_simp [hM.ne', hx.ne', h1x.ne']

/-- Theorem 2 (`prop:collapse` exact derivatives `p', p'', p'''` and Schwarzian `{p, u}`):
for every `M > 0`, `pH : ℝ`, and `u : ℝ`, the ray map `p(u)` satisfies the exact derivative chain
and Schwarzian formula `{p, u} = -(1 + 4 x) / (32 M^2 (1 + x)^4) < 0`, with `p'(-∞) = 1` and
`p'(+∞) = 0`. -/
theorem collapse_ray_map_derivatives_and_schwarzian {M : ℝ} (hM : 0 < M) (pH u : ℝ) :
    HasDerivAt (collapseRayMap M pH) (collapseRayDeriv1 M pH u) u ∧
    HasDerivAt (collapseRayDeriv1 M pH) (collapseRayDeriv2 M pH u) u ∧
    HasDerivAt (collapseRayDeriv2 M pH) (collapseRayDeriv3 M pH u) u ∧
    collapseSchwarzian M pH u =
      -(1 + 4 * collapseX M pH u) / (32 * M ^ 2 * (1 + collapseX M pH u) ^ 4) ∧
    collapseSchwarzian M pH u < 0 ∧
    Tendsto (collapseRayDeriv1 M pH) atBot (𝓝 1) ∧
    Tendsto (collapseRayDeriv1 M pH) atTop (𝓝 0) := by
  set x := collapseX M pH u
  have hx : 0 < x := collapseX_pos hM pH u
  have h1x : 0 < 1 + x := by linarith
  have hdx := hasDerivAt_collapseX hM pH u
  have h1dx : HasDerivAt (fun t : ℝ => 1 + collapseX M pH t) (-x / (4 * M * (1 + x))) u := by
    simpa [x] using hdx.const_add 1
  have hp1 : HasDerivAt (collapseRayMap M pH) (collapseRayDeriv1 M pH u) u := by
    have h := (hdx.const_mul (4 * M)).const_sub pH
    refine h.congr_deriv ?_
    unfold collapseRayDeriv1
    field_simp [hM.ne', h1x.ne']
  have hp2 : HasDerivAt (collapseRayDeriv1 M pH) (collapseRayDeriv2 M pH u) u := by
    have h := hdx.fun_div h1dx h1x.ne'
    refine h.congr_deriv ?_
    unfold collapseRayDeriv2
    dsimp [x]
    field_simp [hM.ne', h1x.ne']
    ring
  have hp3 : HasDerivAt (collapseRayDeriv2 M pH) (collapseRayDeriv3 M pH u) u := by
    have hpow : HasDerivAt (fun t : ℝ => (1 + collapseX M pH t) ^ 3)
        ((3 : ℕ) * (1 + x) ^ (3 - 1) * (-x / (4 * M * (1 + x)))) u :=
      h1dx.fun_pow 3
    have hden : HasDerivAt (fun t : ℝ => 4 * M * (1 + collapseX M pH t) ^ 3)
        (4 * M * ((3 : ℕ) * (1 + x) ^ (3 - 1) * (-x / (4 * M * (1 + x))))) u :=
      hpow.const_mul (4 * M)
    have hden_ne : (4 * M * (1 + x) ^ 3 : ℝ) ≠ 0 := by positivity
    have h := hdx.fun_neg.fun_div hden hden_ne
    refine h.congr_deriv ?_
    unfold collapseRayDeriv3
    have h1x' : (1 + collapseX M pH u : ℝ) ≠ 0 := h1x.ne'
    dsimp only [x]
    field_simp [hM.ne', h1x']
    ring
  have hschw : collapseSchwarzian M pH u = -(1 + 4 * x) / (32 * M ^ 2 * (1 + x) ^ 4) := by
    unfold collapseSchwarzian collapseRayDeriv1 collapseRayDeriv2 collapseRayDeriv3
    dsimp only [x]
    have hx' : collapseX M pH u ≠ 0 := hx.ne'
    have h1x' : 1 + collapseX M pH u ≠ 0 := h1x.ne'
    field_simp [hM.ne', hx', h1x']
    ring
  have hschw_neg : collapseSchwarzian M pH u < 0 := by
    rw [hschw]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hbot : Tendsto (collapseRayDeriv1 M pH) atBot (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ => (collapseX M pH t)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (collapseX_tendsto_atTop hM pH)
    have hlim : Tendsto (fun t : ℝ => (1 + (collapseX M pH t)⁻¹)⁻¹) atBot (𝓝 (1 + 0)⁻¹) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at hlim
    refine hlim.congr fun t => ?_
    have hxt := collapseX_pos hM pH t
    unfold collapseRayDeriv1
    field_simp [hxt.ne', (show (0 : ℝ) < 1 + collapseX M pH t by linarith).ne']
    ring
  have htop : Tendsto (collapseRayDeriv1 M pH) atTop (𝓝 0) := by
    have hlim := (collapseX_tendsto_zero hM pH).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (collapseX_tendsto_zero hM pH)) (by norm_num)
    simpa [collapseRayDeriv1] using hlim
  exact ⟨hp1, hp2, hp3, hschw, hschw_neg, hbot, htop⟩

/-! ### Section 2: Positive-Frequency Current, Point-Splitting Schwarzian Limit, Flux, and Energy -/

private theorem chiral_vacuum_current_positive_frequency_integral_aux {ε : ℝ} (hε : 0 < ε) (Δ : ℝ) :
    (∫ ω in Ioi (0 : ℝ), (ω : ℂ) * Complex.exp (-((ε : ℂ) + Complex.I * (Δ : ℂ)) * (ω : ℂ))) =
      (((ε : ℂ) + Complex.I * (Δ : ℂ))⁻¹) ^ 2 := by
  set w : ℂ := (ε : ℂ) + Complex.I * (Δ : ℂ)
  have hw_re : w.re = ε := by simp [w]
  have hw_ne : w ≠ 0 := by
    intro h0
    have : w.re = 0 := by rw [h0]; simp
    linarith
  let P : ℝ → ℂ := fun ω => -((ω : ℂ) / w + w⁻¹ ^ 2) * Complex.exp (-w * (ω : ℂ))
  let f : ℝ → ℂ := fun ω => (ω : ℂ) * Complex.exp (-w * (ω : ℂ))
  have hderiv : ∀ ω ∈ Ici (0 : ℝ), HasDerivAt P (f ω) ω := by
    intro ω _
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
    have hpoly : HasDerivAt (fun t : ℝ => -((t : ℂ) / w + w⁻¹ ^ 2)) (-(1 / w)) ω := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) / w) (1 / w) ω := hlin.div_const w
      exact (h1.add_const (w⁻¹ ^ 2)).fun_neg
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-w * (ω : ℂ)) * (-w)) ω := by
      have harg : HasDerivAt (fun t : ℝ => -w * (t : ℂ)) (-w * 1) ω := hlin.const_mul (-w)
      simpa [mul_one] using harg.cexp
    have hprod := hpoly.mul hexp
    refine hprod.congr_deriv ?_
    dsimp [f]
    field_simp [hw_ne]
    ring
  have hP_lim : Tendsto P atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun ω : ℝ => (ω / ‖w‖ + ‖w‖⁻¹ ^ 2) * Real.exp (-ε * ω)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ω : ℝ => (ε * ω) * Real.exp (-(ε * ω))) atTop (𝓝 0) := by
        have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Filter.Tendsto.const_mul_atTop hε tendsto_id)
        simpa [pow_one] using this
      have h1' : Tendsto (fun ω : ℝ => (ω / ‖w‖) * Real.exp (-ε * ω)) atTop (𝓝 0) := by
        have hm := h1.const_mul (1 / (ε * ‖w‖))
        rw [mul_zero] at hm
        refine hm.congr fun ω => ?_
        have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
        have : -(ε * ω) = -ε * ω := by ring
        rw [this]
        field_simp [hε.ne', hwn]
      have h2 : Tendsto (fun ω : ℝ => ‖w‖⁻¹ ^ 2 * Real.exp (-ε * ω)) atTop (𝓝 0) := by
        have hex := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.Tendsto.const_mul_atTop hε tendsto_id)).const_mul (‖w‖⁻¹ ^ 2)
        rw [mul_zero] at hex
        refine hex.congr fun ω => ?_
        show ‖w‖⁻¹ ^ 2 * Real.exp (-(ε * ω)) = ‖w‖⁻¹ ^ 2 * Real.exp (-ε * ω)
        rw [neg_mul]
      simpa [add_mul] using h1'.add h2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ω hω
    show ‖‖P ω‖‖ ≤ (ω / ‖w‖ + ‖w‖⁻¹ ^ 2) * Real.exp (-ε * ω)
    rw [norm_norm]
    dsimp [P]
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-w * (ω : ℂ)).re = -ε * ω := by
      simp [w]
    rw [hre]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ‖(ω : ℂ) / w + w⁻¹ ^ 2‖
        ≤ ‖(ω : ℂ) / w‖ + ‖w⁻¹ ^ 2‖ := norm_add_le _ _
      _ = ω / ‖w‖ + ‖w‖⁻¹ ^ 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω, norm_pow, norm_inv]
  have hint : IntegrableOn f (Ioi 0) := by
    have hdom : IntegrableOn (fun ω : ℝ => ω * Real.exp (-ε * ω)) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := ε)
        (by norm_num) le_rfl hε
      refine h.congr_fun (fun ω _ => ?_) measurableSet_Ioi
      simp [Real.rpow_one, neg_mul]
    refine hdom.mono' ?_ ?_
    · exact (Complex.continuous_ofReal.mul
        ((continuous_const.mul Complex.continuous_ofReal).cexp)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      have hω' : 0 < ω := hω
      dsimp [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hω'.le, Complex.norm_exp]
      have hre : (-w * (ω : ℂ)).re = -ε * ω := by simp [w]
      rw [hre]
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hP_lim
  rw [hval]
  dsimp [P]
  simp

/-- Theorem 3 (`prop:collapse` positive-frequency vacuum current integral and `ε → 0^+` kernel limit):
for every UV cutoff `ε > 0` and real separation `Δ : ℝ`,
`∫_0^∞ ω exp(-(ε + i Δ) ω) dω = (ε + i Δ)^{-2}`, giving the regulated vacuum current kernel
`+(c/(4π)) / (ε + i Δ)^2` whose `ε → 0^+` limit for `Δ ≠ 0` is `-(c/(4π)) / Δ^2`. -/
theorem chiral_vacuum_current_positive_frequency_integral (Δ c : ℝ) :
    (∀ {ε : ℝ}, 0 < ε →
      (∫ ω in Ioi (0 : ℝ), (ω : ℂ) * Complex.exp (-((ε : ℂ) + Complex.I * (Δ : ℂ)) * (ω : ℂ))) =
        (((ε : ℂ) + Complex.I * (Δ : ℂ))⁻¹) ^ 2) ∧
    (Δ ≠ 0 →
      Tendsto (fun ε : ℝ =>
        ((c : ℂ) / (4 * (Real.pi : ℂ))) *
          (((ε : ℂ) + Complex.I * (Δ : ℂ))⁻¹) ^ 2)
        (𝓝[>] 0) (𝓝 (-((c : ℂ) / (4 * (Real.pi : ℂ))) / (Δ : ℂ) ^ 2))) := by
  refine ⟨fun {ε} hε => chiral_vacuum_current_positive_frequency_integral_aux hε Δ, fun hΔ => ?_⟩
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hIΔ : Complex.I * (Δ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hΔc
  have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun ε : ℝ => (ε : ℂ) + Complex.I * (Δ : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.I * (Δ : ℂ))) := by
    simpa using h0.add (tendsto_const_nhds (x := Complex.I * (Δ : ℂ)))
  have hmul := ((harg.inv₀ hIΔ).pow 2).const_mul ((c : ℂ) / (4 * (Real.pi : ℂ)))
  convert hmul using 1
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  field_simp [hΔc, Complex.I_ne_zero]
  rw [hI2]
  ring

private theorem taylor_rem_order2 {f f1 f2 : ℝ → ℝ} {u : ℝ}
    (hf : ∀ᶠ t in 𝓝 u, HasDerivAt f (f1 t) t)
    (hf1 : HasDerivAt f1 (f2 u) u) :
    Tendsto (fun h : ℝ => (f (u + h) - f u - f1 u * h - (f2 u / 2) * h ^ 2) / h ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  let N : ℝ → ℝ := fun h => f (u + h) - f u - f1 u * h - (f2 u / 2) * h ^ 2
  let D : ℝ → ℝ := fun h => h ^ 2
  let N' : ℝ → ℝ := fun h => f1 (u + h) - f1 u - f2 u * h
  let D' : ℝ → ℝ := fun h => 2 * h
  have hshift : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hN_deriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt N (N' h) h := by
    filter_upwards [(hshift.eventually hf).filter_mono nhdsWithin_le_nhds] with h hh
    have hcomp : HasDerivAt (fun t : ℝ => f (u + t)) (f1 (u + h)) h := by
      simpa [mul_one] using hh.comp h ((hasDerivAt_id h).const_add u)
    have hlin : HasDerivAt (fun t : ℝ => f1 u * t) (f1 u) h := by
      simpa [mul_one] using (hasDerivAt_id h).const_mul (f1 u)
    have hsq : HasDerivAt (fun t : ℝ => (f2 u / 2) * t ^ 2) (f2 u * h) h := by
      have := ((hasDerivAt_id h).fun_pow 2).const_mul (f2 u / 2)
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    exact ((hcomp.sub_const (f u)).fun_sub hlin).fun_sub hsq
  have hD_deriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt D (D' h) h :=
    Eventually.of_forall fun h => by
      have := (hasDerivAt_id h).fun_pow 2
      refine this.congr_deriv ?_; dsimp [D']; ring
  have hD'_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), D' h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp [D']
    exact mul_ne_zero two_ne_zero hh
  have hN0 : Tendsto N (𝓝[≠] 0) (𝓝 0) := by
    have hf_cont : ContinuousAt f u := (hf.self_of_nhds).continuousAt
    have h1 : Tendsto (fun h : ℝ => f (u + h)) (𝓝 0) (𝓝 (f u)) :=
      hf_cont.tendsto.comp hshift
    have h2 : Tendsto N (𝓝 0) (𝓝 (f u - f u - f1 u * 0 - (f2 u / 2) * 0 ^ 2)) :=
      ((h1.sub tendsto_const_nhds).sub (tendsto_const_nhds.mul tendsto_id)).sub
        (tendsto_const_nhds.mul (tendsto_id.pow 2))
    simpa using h2.mono_left nhdsWithin_le_nhds
  have hD0 : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := tendsto_id.pow 2
    simpa [D] using this.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun h : ℝ => N' h / D' h) (𝓝[≠] 0) (𝓝 0) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf1
    have hlim : Tendsto (fun h : ℝ => ((f1 (u + h) - f1 u) / h - f2 u) / 2) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ => (f1 (u + h) - f1 u) / h) (𝓝[≠] 0) (𝓝 (f2 u)) := by
        refine hslope.congr fun h => ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      simpa using (h1.sub (tendsto_const_nhds (x := f2 u))).div_const 2
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    dsimp [N', D']
    field_simp [hh']
  exact HasDerivAt.lhopital_zero_nhdsNE hN_deriv hD_deriv hD'_ne hN0 hD0 hratio

private theorem taylor_rem_order3 {f f1 f2 f3 : ℝ → ℝ} {u : ℝ}
    (hf : ∀ᶠ t in 𝓝 u, HasDerivAt f (f1 t) t)
    (hf1 : ∀ᶠ t in 𝓝 u, HasDerivAt f1 (f2 t) t)
    (hf2 : HasDerivAt f2 (f3 u) u) :
    Tendsto (fun h : ℝ =>
      (f (u + h) - f u - f1 u * h - (f2 u / 2) * h ^ 2 - (f3 u / 6) * h ^ 3) / h ^ 3)
      (𝓝[≠] 0) (𝓝 0) := by
  let N : ℝ → ℝ := fun h => f (u + h) - f u - f1 u * h - (f2 u / 2) * h ^ 2 - (f3 u / 6) * h ^ 3
  let D : ℝ → ℝ := fun h => h ^ 3
  let N' : ℝ → ℝ := fun h => f1 (u + h) - f1 u - f2 u * h - (f3 u / 2) * h ^ 2
  let D' : ℝ → ℝ := fun h => 3 * h ^ 2
  have hshift : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hN_deriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt N (N' h) h := by
    filter_upwards [(hshift.eventually hf).filter_mono nhdsWithin_le_nhds] with h hh
    have hcomp : HasDerivAt (fun t : ℝ => f (u + t)) (f1 (u + h)) h := by
      simpa [mul_one] using hh.comp h ((hasDerivAt_id h).const_add u)
    have hlin : HasDerivAt (fun t : ℝ => f1 u * t) (f1 u) h := by
      simpa [mul_one] using (hasDerivAt_id h).const_mul (f1 u)
    have hsq : HasDerivAt (fun t : ℝ => (f2 u / 2) * t ^ 2) (f2 u * h) h := by
      have := ((hasDerivAt_id h).fun_pow 2).const_mul (f2 u / 2)
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    have hcu : HasDerivAt (fun t : ℝ => (f3 u / 6) * t ^ 3) ((f3 u / 2) * h ^ 2) h := by
      have := ((hasDerivAt_id h).fun_pow 3).const_mul (f3 u / 6)
      refine this.congr_deriv ?_; simp only [id_eq]; ring
    exact (((hcomp.sub_const (f u)).fun_sub hlin).fun_sub hsq).fun_sub hcu
  have hD_deriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt D (D' h) h :=
    Eventually.of_forall fun h => by
      have := (hasDerivAt_id h).fun_pow 3
      refine this.congr_deriv ?_; dsimp [D']; ring
  have hD'_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), D' h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp [D']
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hh)
  have hN0 : Tendsto N (𝓝[≠] 0) (𝓝 0) := by
    have hf_cont : ContinuousAt f u := (hf.self_of_nhds).continuousAt
    have h1 : Tendsto (fun h : ℝ => f (u + h)) (𝓝 0) (𝓝 (f u)) :=
      hf_cont.tendsto.comp hshift
    have h2 : Tendsto N (𝓝 0)
        (𝓝 (f u - f u - f1 u * 0 - (f2 u / 2) * 0 ^ 2 - (f3 u / 6) * 0 ^ 3)) :=
      (((h1.sub tendsto_const_nhds).sub (tendsto_const_nhds.mul tendsto_id)).sub
        (tendsto_const_nhds.mul (tendsto_id.pow 2))).sub
        (tendsto_const_nhds.mul (tendsto_id.pow 3))
    simpa using h2.mono_left nhdsWithin_le_nhds
  have hD0 : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h ^ 3) (𝓝 0) (𝓝 ((0 : ℝ) ^ 3)) := tendsto_id.pow 3
    simpa [D] using this.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun h : ℝ => N' h / D' h) (𝓝[≠] 0) (𝓝 0) := by
    have h2 := (taylor_rem_order2 hf1 hf2).div_const 3
    rw [zero_div] at h2
    refine h2.congr fun h => ?_
    dsimp [N', D']
    ring
  exact HasDerivAt.lhopital_zero_nhdsNE hN_deriv hD_deriv hD'_ne hN0 hD0 hratio

/-- Theorem 4 (general `C^3` point-splitting Schwarzian limit):
for ANY `p : ℝ → ℝ` with derivatives `p1, p2` near `u` and `HasDerivAt p2 (p3 u) u` with `p1 u ≠ 0`,
the vacuum-subtracted point-split kernel satisfies
`lim_{h → 0, h ≠ 0} (p1 u * p1 (u + h) / (p (u + h) - p u)^2 - 1 / h^2) = {p, u} / 6`. -/
theorem point_split_schwarzian_limit {p p1 p2 p3 : ℝ → ℝ} {u : ℝ}
    (hp : ∀ᶠ t in 𝓝 u, HasDerivAt p (p1 t) t)
    (hp1 : ∀ᶠ t in 𝓝 u, HasDerivAt p1 (p2 t) t)
    (hp2 : HasDerivAt p2 (p3 u) u)
    (hp1_ne : p1 u ≠ 0) :
    Tendsto (fun h : ℝ => p1 u * p1 (u + h) / (p (u + h) - p u) ^ 2 - 1 / h ^ 2)
      (𝓝[≠] 0) (𝓝 ((p3 u / p1 u - (3 / 2 : ℝ) * (p2 u / p1 u) ^ 2) / 6)) := by
  set a1 := p1 u
  set a2 := p2 u
  set a3 := p3 u
  let rp : ℝ → ℝ := fun h =>
    (p (u + h) - p u - a1 * h - (a2 / 2) * h ^ 2 - (a3 / 6) * h ^ 3) / h ^ 3
  let rq : ℝ → ℝ := fun h =>
    (p1 (u + h) - a1 - a2 * h - (a3 / 2) * h ^ 2) / h ^ 2
  have hrp : Tendsto rp (𝓝[≠] 0) (𝓝 0) := taylor_rem_order3 hp hp1 hp2
  have hrq : Tendsto rq (𝓝[≠] 0) (𝓝 0) := taylor_rem_order2 hp1 hp2
  have hid : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  -- (p(u+h) - p(u)) / h = a1 + (a2/2) h + (a3/6) h^2 + h^2 * rp h -> a1
  let Q : ℝ → ℝ := fun h => a1 + (a2 / 2) * h + (a3 / 6) * h ^ 2 + h ^ 2 * rp h
  have hQ_lim : Tendsto Q (𝓝[≠] 0) (𝓝 a1) := by
    have h1 : Tendsto Q (𝓝[≠] 0) (𝓝 (a1 + (a2 / 2) * 0 + (a3 / 6) * 0 ^ 2 + 0 ^ 2 * 0)) :=
      (((tendsto_const_nhds (x := a1)).add ((tendsto_const_nhds (x := a2 / 2)).mul hid)).add
        ((tendsto_const_nhds (x := a3 / 6)).mul (hid.pow 2))).add ((hid.pow 2).mul hrp)
    simpa using h1
  -- Numerator divided by h^4:
  let Num : ℝ → ℝ := fun h =>
    (a1 * a3 / 6 - a2 ^ 2 / 4) +
      a1 * rq h - 2 * a1 * rp h -
      (a2 * a3 / 6 + a2 * rp h) * h -
      ((a3 / 6 + rp h) ^ 2) * h ^ 2
  have hNum_lim : Tendsto Num (𝓝[≠] 0) (𝓝 (a1 * a3 / 6 - a2 ^ 2 / 4)) := by
    have h1 : Tendsto Num (𝓝[≠] 0)
        (𝓝 ((a1 * a3 / 6 - a2 ^ 2 / 4) + a1 * 0 - 2 * a1 * 0 -
          (a2 * a3 / 6 + a2 * 0) * 0 - ((a3 / 6 + 0) ^ 2) * 0 ^ 2)) :=
      ((((tendsto_const_nhds (x := a1 * a3 / 6 - a2 ^ 2 / 4)).add
        ((tendsto_const_nhds (x := a1)).mul hrq)).sub
        ((tendsto_const_nhds (x := 2 * a1)).mul hrp)).sub
        (((tendsto_const_nhds (x := a2 * a3 / 6)).add
          ((tendsto_const_nhds (x := a2)).mul hrp)).mul hid)).sub
        ((((tendsto_const_nhds (x := a3 / 6)).add hrp).pow 2).mul (hid.pow 2))
    simpa using h1
  have hdiv_lim : Tendsto (fun h : ℝ => Num h / (Q h) ^ 2) (𝓝[≠] 0)
      (𝓝 ((a1 * a3 / 6 - a2 ^ 2 / 4) / a1 ^ 2)) :=
    hNum_lim.div (hQ_lim.pow 2) (pow_ne_zero 2 hp1_ne)
  have htarget : (a1 * a3 / 6 - a2 ^ 2 / 4) / a1 ^ 2 =
      (a3 / a1 - (3 / 2 : ℝ) * (a2 / a1) ^ 2) / 6 := by
    field_simp [hp1_ne]; ring
  rw [htarget] at hdiv_lim
  have hQ_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), Q h ≠ 0 :=
    hQ_lim.eventually_ne hp1_ne
  refine hdiv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hQ_ne] with h hh hQh
  have hp_eq : p (u + h) - p u = h * Q h := by
    have hh' : h ≠ 0 := hh
    dsimp [Q, rp]
    field_simp [hh']
    ring
  have hp1_eq : p1 (u + h) = a1 + a2 * h + (a3 / 2) * h ^ 2 + h ^ 2 * rq h := by
    have hh' : h ≠ 0 := hh
    dsimp [rq]
    field_simp [hh']
    ring
  have hdiff_ne : p (u + h) - p u ≠ 0 := by
    rw [hp_eq]; exact mul_ne_zero hh hQh
  have hnum_id : a1 * (a1 + a2 * h + a3 / 2 * h ^ 2 + h ^ 2 * rq h) - Q h ^ 2 = h ^ 2 * Num h := by
    dsimp [Num, Q]; ring
  rw [hp_eq, hp1_eq]
  change Num h / Q h ^ 2 =
    a1 * (a1 + a2 * h + a3 / 2 * h ^ 2 + h ^ 2 * rq h) / (h * Q h) ^ 2 - 1 / h ^ 2
  have hh' : h ≠ 0 := hh
  field_simp [hh', hQh]
  linarith [hnum_id]

/-- Outgoing stress flux `F(u) = -(c / (24 π)) {p, u} = c (1 + 4 x) / (768 π M^2 (1 + x)^4)`. -/
def collapseFlux (M c pH u : ℝ) : ℝ :=
  -(c / (24 * Real.pi)) * collapseSchwarzian M pH u

/-- Cumulative emitted energy `E_out(u)` from `-∞` to `u`. -/
def collapseEnergy (M c pH u : ℝ) : ℝ :=
  c / (192 * Real.pi * M) *
    (Real.log ((1 + collapseX M pH u) / collapseX M pH u) -
      1 / (1 + collapseX M pH u) + (3 / 2 : ℝ) / (1 + collapseX M pH u) ^ 2)

/-- Theorem 5 (`prop:collapse` point-split flux and unbounded cumulative energy):
for `M > 0`, `c > 0`, `pH : ℝ`:
1. the vacuum-subtracted point-split flux converges to `F(u) = c(1 + 4x)/(768 π M^2 (1 + x)^4) > 0`;
2. `HasDerivAt (collapseEnergy M c pH) (collapseFlux M c pH u) u` everywhere;
3. `collapseEnergy M c pH` is strictly increasing, vanishes at `-∞`, has late linear asymptote
   `E_out(u) - c(u - pH)/(768 π M^2) → c/(384 π M)`, and diverges to `+∞`. -/
theorem collapse_outgoing_flux_and_energy {M c : ℝ} (hM : 0 < M) (hc : 0 < c) (pH : ℝ) :
    (∀ u : ℝ,
      Tendsto (fun h : ℝ => -(c / (4 * Real.pi)) *
        (collapseRayDeriv1 M pH u * collapseRayDeriv1 M pH (u + h) /
          (collapseRayMap M pH (u + h) - collapseRayMap M pH u) ^ 2 - 1 / h ^ 2))
        (𝓝[≠] 0) (𝓝 (collapseFlux M c pH u))) ∧
    (∀ u : ℝ, collapseFlux M c pH u =
      c * (1 + 4 * collapseX M pH u) / (768 * Real.pi * M ^ 2 * (1 + collapseX M pH u) ^ 4) ∧
      0 < collapseFlux M c pH u) ∧
    (∀ u : ℝ, HasDerivAt (collapseEnergy M c pH) (collapseFlux M c pH u) u) ∧
    StrictMono (collapseEnergy M c pH) ∧
    Tendsto (collapseEnergy M c pH) atBot (𝓝 0) ∧
    Tendsto (fun u => collapseEnergy M c pH u - c * (u - pH) / (768 * Real.pi * M ^ 2))
      atTop (𝓝 (c / (384 * Real.pi * M))) ∧
    Tendsto (collapseEnergy M c pH) atTop atTop := by
  have hflux_form : ∀ u : ℝ,
      collapseFlux M c pH u =
        c * (1 + 4 * collapseX M pH u) / (768 * Real.pi * M ^ 2 * (1 + collapseX M pH u) ^ 4) ∧
      0 < collapseFlux M c pH u := by
    intro u
    have hschw := (collapse_ray_map_derivatives_and_schwarzian hM pH u).2.2.2.1
    have hx := collapseX_pos hM pH u
    have h1x : 0 < 1 + collapseX M pH u := by linarith
    have heq : collapseFlux M c pH u =
        c * (1 + 4 * collapseX M pH u) / (768 * Real.pi * M ^ 2 * (1 + collapseX M pH u) ^ 4) := by
      unfold collapseFlux
      rw [hschw]
      field_simp [Real.pi_ne_zero, hM.ne', h1x.ne']
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hsplit : ∀ u : ℝ,
      Tendsto (fun h : ℝ => -(c / (4 * Real.pi)) *
        (collapseRayDeriv1 M pH u * collapseRayDeriv1 M pH (u + h) /
          (collapseRayMap M pH (u + h) - collapseRayMap M pH u) ^ 2 - 1 / h ^ 2))
        (𝓝[≠] 0) (𝓝 (collapseFlux M c pH u)) := by
    intro u
    have hx := collapseX_pos hM pH u
    have hp1_ne : collapseRayDeriv1 M pH u ≠ 0 := by
      unfold collapseRayDeriv1
      exact div_ne_zero hx.ne' (by linarith)
    have hlim := point_split_schwarzian_limit
      (Eventually.of_forall fun t => (collapse_ray_map_derivatives_and_schwarzian hM pH t).1)
      (Eventually.of_forall fun t => (collapse_ray_map_derivatives_and_schwarzian hM pH t).2.1)
      (collapse_ray_map_derivatives_and_schwarzian hM pH u).2.2.1
      hp1_ne
    have hmul := hlim.const_mul (-(c / (4 * Real.pi)))
    convert hmul using 2
    unfold collapseFlux collapseSchwarzian
    ring
  have hE_deriv : ∀ u : ℝ, HasDerivAt (collapseEnergy M c pH) (collapseFlux M c pH u) u := by
    intro u
    set x := collapseX M pH u
    have hx : 0 < x := collapseX_pos hM pH u
    have h1x : 0 < 1 + x := by linarith
    have hdx := hasDerivAt_collapseX hM pH u
    have h1dx : HasDerivAt (fun t : ℝ => 1 + collapseX M pH t) (-x / (4 * M * (1 + x))) u := by
      simpa [x] using hdx.const_add 1
    have hquot : HasDerivAt (fun t : ℝ => (1 + collapseX M pH t) / collapseX M pH t)
        (((-x / (4 * M * (1 + x))) * x - (1 + x) * (-x / (4 * M * (1 + x)))) / x ^ 2) u :=
      h1dx.fun_div hdx hx.ne'
    have hlog : HasDerivAt (fun t : ℝ => Real.log ((1 + collapseX M pH t) / collapseX M pH t))
        (((((-x / (4 * M * (1 + x))) * x - (1 + x) * (-x / (4 * M * (1 + x)))) / x ^ 2)) /
          ((1 + x) / x)) u :=
      hquot.log (div_ne_zero h1x.ne' hx.ne')
    have hinv1 : HasDerivAt (fun t : ℝ => (1 : ℝ) / (1 + collapseX M pH t))
        ((0 * (1 + x) - 1 * (-x / (4 * M * (1 + x)))) / (1 + x) ^ 2) u :=
      (hasDerivAt_const u 1).fun_div h1dx h1x.ne'
    have hpow2 : HasDerivAt (fun t : ℝ => (1 + collapseX M pH t) ^ 2)
        ((2 : ℕ) * (1 + x) ^ (2 - 1) * (-x / (4 * M * (1 + x)))) u :=
      h1dx.fun_pow 2
    have hinv2 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) / (1 + collapseX M pH t) ^ 2)
        ((0 * (1 + x) ^ 2 - (3 / 2) * ((2 : ℕ) * (1 + x) ^ (2 - 1) * (-x / (4 * M * (1 + x))))) /
          ((1 + x) ^ 2) ^ 2) u :=
      (hasDerivAt_const u (3 / 2 : ℝ)).fun_div hpow2 (pow_ne_zero 2 h1x.ne')
    have hcomb := ((hlog.fun_sub hinv1).fun_add hinv2).const_mul (c / (192 * Real.pi * M))
    refine hcomb.congr_deriv ?_
    rw [(hflux_form u).1]
    have hx' : collapseX M pH u ≠ 0 := hx.ne'
    have h1x' : 1 + collapseX M pH u ≠ 0 := h1x.ne'
    dsimp only [x]
    field_simp [Real.pi_ne_zero, hM.ne', hx', h1x']
    ring
  have hE_mono : StrictMono (collapseEnergy M c pH) :=
    strictMono_of_deriv_pos fun u => by
      rw [(hE_deriv u).deriv]
      exact (hflux_form u).2
  have hE_bot : Tendsto (collapseEnergy M c pH) atBot (𝓝 0) := by
    have hx_inv : Tendsto (fun u : ℝ => (collapseX M pH u)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (collapseX_tendsto_atTop hM pH)
    have h1x_inv : Tendsto (fun u : ℝ => (1 + collapseX M pH u)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atBot 1 (collapseX_tendsto_atTop hM pH))
    have hlog_lim : Tendsto (fun u : ℝ => Real.log ((1 + collapseX M pH u) / collapseX M pH u))
        atBot (𝓝 0) := by
      have harg : Tendsto (fun u : ℝ => 1 + (collapseX M pH u)⁻¹) atBot (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hx_inv)
      have hl : Tendsto (fun u : ℝ => Real.log (1 + (collapseX M pH u)⁻¹)) atBot (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      rw [Real.log_one] at hl
      refine hl.congr fun u => ?_
      have hxu := collapseX_pos hM pH u
      congr 1; field_simp [hxu.ne']; ring
    have hlim : Tendsto (fun u : ℝ => c / (192 * Real.pi * M) *
        (Real.log ((1 + collapseX M pH u) / collapseX M pH u) -
          (1 + collapseX M pH u)⁻¹ + (3 / 2 : ℝ) * ((1 + collapseX M pH u)⁻¹) ^ 2))
        atBot (𝓝 (c / (192 * Real.pi * M) * (0 - 0 + (3 / 2 : ℝ) * 0 ^ 2))) :=
      tendsto_const_nhds.mul ((hlog_lim.sub h1x_inv).add (tendsto_const_nhds.mul (h1x_inv.pow 2)))
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at hlim
    refine hlim.congr fun u => ?_
    have h1x : 0 < 1 + collapseX M pH u := by linarith [collapseX_pos hM pH u]
    unfold collapseEnergy
    field_simp [Real.pi_ne_zero, hM.ne', h1x.ne']
  have hE_asymp : Tendsto (fun u => collapseEnergy M c pH u - c * (u - pH) / (768 * Real.pi * M ^ 2))
      atTop (𝓝 (c / (384 * Real.pi * M))) := by
    have hx0 := collapseX_tendsto_zero hM pH
    have h1x_lim : Tendsto (fun u : ℝ => 1 + collapseX M pH u) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hx0
    have hlim : Tendsto (fun u : ℝ => c / (192 * Real.pi * M) *
        (Real.log (1 + collapseX M pH u) + collapseX M pH u -
          1 / (1 + collapseX M pH u) + (3 / 2 : ℝ) / (1 + collapseX M pH u) ^ 2))
        atTop (𝓝 (c / (192 * Real.pi * M) * (Real.log 1 + 0 - 1 / 1 + (3 / 2 : ℝ) / 1 ^ 2))) :=
      tendsto_const_nhds.mul
        (((((Real.continuousAt_log one_ne_zero).tendsto.comp h1x_lim).add hx0).sub
          (tendsto_const_nhds.div h1x_lim one_ne_zero)).add
          (tendsto_const_nhds.div (h1x_lim.pow 2) (by norm_num)))
    have hval : c / (192 * Real.pi * M) * (Real.log 1 + 0 - 1 / 1 + (3 / 2 : ℝ) / 1 ^ 2) =
        c / (384 * Real.pi * M) := by
      rw [Real.log_one]; field_simp [Real.pi_ne_zero, hM.ne']; ring
    rw [hval] at hlim
    refine hlim.congr fun u => ?_
    have hu_eq : u - pH = -4 * M * (collapseX M pH u + Real.log (collapseX M pH u)) := by
      have := collapseRetarded_collapseX hM pH u
      unfold collapseRetarded at this
      linarith
    have hx := collapseX_pos hM pH u
    have h1x : 0 < 1 + collapseX M pH u := by linarith
    unfold collapseEnergy
    rw [Real.log_div h1x.ne' hx.ne', hu_eq]
    field_simp [Real.pi_ne_zero, hM.ne', h1x.ne']
    ring
  have hE_top : Tendsto (collapseEnergy M c pH) atTop atTop := by
    have hlin : Tendsto (fun u : ℝ => c * (u - pH) / (768 * Real.pi * M ^ 2)) atTop atTop := by
      have hpos : 0 < c / (768 * Real.pi * M ^ 2) := by
        have hpi := Real.pi_pos; positivity
      have h1 := Filter.Tendsto.const_mul_atTop hpos
        (tendsto_atTop_add_const_right atTop (-pH) tendsto_id)
      refine h1.congr fun u => ?_; show (c / (768 * Real.pi * M ^ 2)) * (u + -pH) = _; ring
    have hsum := Filter.Tendsto.add_atTop hE_asymp hlin
    refine hsum.congr fun u => ?_; ring
  exact ⟨hsplit, hflux_form, hE_deriv, hE_mono, hE_bot, hE_asymp, hE_top⟩

/-! ### Section 3: Exact `c = 1` Chiral Modular-Spectrum Rényi & von Neumann Integrals,
    Uniformizing Schwarzian Twist Weight, and Regulated Interval Subtraction -/

/-- Fermi–Dirac modular occupation spectrum `λ(u) = (1 + exp u)⁻¹` on the Möbius coordinate. -/
def fermiDirac (u : ℝ) : ℝ :=
  (1 + Real.exp u)⁻¹

/-- Binary von Neumann entropy `h(p) = -(p log p + (1 - p) log (1 - p))`. -/
def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Chiral `n`-sheet twist dimension `h_n = (c / 24) (n - 1 / n)`. -/
def chiralTwistWeight (c n : ℝ) : ℝ :=
  c * (n - 1 / n) / 24

private theorem alternating_zeta_two :
    (∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 12 := by
  have hzeta : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hzeta
  have hshift_sum : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
    have h0 := hzeta.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_add, Nat.cast_add, Nat.cast_one] at h0
    exact h0.symm
  have halt_summ : Summable (fun k : ℕ => (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) := by
    refine Summable.of_norm ?_
    refine hshift.congr fun k => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (sq_nonneg _)]
  have heven_summ : Summable (fun m : ℕ => (1 : ℝ) / ((2 * m : ℕ) + 1 : ℝ) ^ 2) := by
    have hsub := hshift.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)
    simpa [Function.comp_def, Nat.cast_mul] using hsub
  have hodd_summ : Summable (fun m : ℕ => (1 : ℝ) / ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2) := by
    have hsub := hshift.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_mul] using hsub
  have hodd_val : (∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 24 := by
    have h1 : ∀ m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2 =
        (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1) ^ 2) := by
      intro m
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast
      have h2m : (2 * (m : ℝ) + 1 + 1) = 2 * ((m : ℝ) + 1) := by ring
      rw [h2m, mul_pow]
      field_simp [hm.ne']
      ring
    simp_rw [h1, tsum_mul_left, hshift_sum]; ring
  have hsplit_pos := tsum_even_add_odd (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
    (by simpa [Nat.cast_mul] using heven_summ)
    (by simpa [Nat.cast_add, Nat.cast_mul] using hodd_summ)
  have hsplit_alt := tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2)
    (by
      refine heven_summ.congr fun m => ?_
      simp [pow_mul, Nat.cast_mul])
    (by
      refine hodd_summ.neg.congr fun m => ?_
      simp [pow_add, pow_mul, Nat.cast_add, Nat.cast_mul, neg_div])
  have hev_eq : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m) / ((2 * m : ℕ) + 1 : ℝ) ^ 2) =
      ∑' m : ℕ, (1 : ℝ) / ((2 * m : ℕ) + 1 : ℝ) ^ 2 := by
    congr 1; ext m; simp [pow_mul]
  have hodd_eq : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m + 1) / ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2) =
      -(∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) + 1 : ℝ) ^ 2) := by
    rw [← tsum_neg]; congr 1; ext m; simp [pow_add, pow_mul, neg_div]
  rw [← hsplit_alt]
  rw [hev_eq, hodd_eq]
  have hev_val : (∑' m : ℕ, (1 : ℝ) / (((2 * m : ℕ) : ℝ) + 1) ^ 2) =
      Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 := by
    linarith [hsplit_pos, hshift_sum, hodd_val]
  linarith [hev_val, hodd_val]

private theorem integrableOn_exp_neg_mul_Ioi_aux {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.exp (-(a * u))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (b := a)
    (by norm_num) le_rfl ha
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [Real.rpow_zero, Real.rpow_one]

private theorem integrableOn_mul_exp_neg_mul_Ioi_aux {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(a * u))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a)
    (by norm_num) le_rfl ha
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

private theorem integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-(a * u))) = 1 / a := by
  let P : ℝ → ℝ := fun u => -(1 / a) * Real.exp (-(a * u))
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt P (Real.exp (-(a * u))) u := by
    intro u _
    have harg : HasDerivAt (fun t : ℝ => -(a * t)) (-a) u := by
      simpa [mul_one] using ((hasDerivAt_id u).const_mul a).fun_neg
    have h := harg.exp.const_mul (-(1 / a))
    refine h.congr_deriv ?_
    field_simp [ha.ne']
  have hlim : Tendsto P atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop ha tendsto_id)).const_mul (-(1 / a))
    simp [P] at h1 ⊢
    exact h1
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-(a * u))) (Ioi 0) :=
    integrableOn_exp_neg_mul_Ioi_aux ha
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hval]
  simp [P]

private theorem integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0 : ℝ), u * Real.exp (-(a * u))) = 1 / a ^ 2 := by
  let P : ℝ → ℝ := fun u => -(u / a + 1 / a ^ 2) * Real.exp (-(a * u))
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt P (u * Real.exp (-(a * u))) u := by
    intro u _
    have hpoly : HasDerivAt (fun t : ℝ => -(t / a + 1 / a ^ 2)) (-(1 / a)) u := by
      exact (((hasDerivAt_id u).div_const a).add_const (1 / a ^ 2)).fun_neg
    have harg : HasDerivAt (fun t : ℝ => -(a * t)) (-a) u := by
      simpa [mul_one] using ((hasDerivAt_id u).const_mul a).fun_neg
    have h := hpoly.mul harg.exp
    refine h.congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hlim : Tendsto P atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (a * u) * Real.exp (-(a * u))) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.const_mul_atTop ha tendsto_id)
      simpa [pow_one] using this
    have h1' : Tendsto (fun u : ℝ => -(u / a) * Real.exp (-(a * u))) atTop (𝓝 0) := by
      have hm := h1.const_mul (-(1 / a ^ 2))
      rw [mul_zero] at hm
      refine hm.congr fun u => ?_
      field_simp [ha.ne']
    have h2 : Tendsto (fun u : ℝ => -(1 / a ^ 2) * Real.exp (-(a * u))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop ha tendsto_id)).const_mul (-(1 / a ^ 2))
      simpa using this
    have hsum := h1'.add h2
    rw [add_zero] at hsum
    refine hsum.congr fun u => ?_
    dsimp [P]; ring
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-(a * u))) (Ioi 0) :=
    integrableOn_mul_exp_neg_mul_Ioi_aux ha
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hval]
  simp [P]

private theorem integral_log_one_add_exp_neg_Ioi :
    (∫ u in Ioi (0 : ℝ), Real.log (1 + Real.exp (-u))) = Real.pi ^ 2 / 12 := by
  let F : ℕ → ℝ → ℝ := fun k u => (-1 : ℝ) ^ k * Real.exp (-(((k : ℝ) + 1) * u)) / ((k : ℝ) + 1)
  have hFi : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h : IntegrableOn (fun u => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * u)))
        (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi_aux hk).const_mul ((-1 : ℝ) ^ k / ((k : ℝ) + 1))
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have hF_int : ∀ k : ℕ, (∫ u in Ioi (0 : ℝ), F k u) = (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : ∀ u, F k u = ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * u)) := by
      intro u; dsimp [F]; ring
    simp_rw [hrew, integral_const_mul, integral_exp_neg_mul_Ioi hk]
    field_simp [hk.ne']
  have hF_norm : ∀ k : ℕ, (∫ u in Ioi (0 : ℝ), ‖F k u‖) = 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : ∀ u, ‖F k u‖ = (1 / ((k : ℝ) + 1)) * Real.exp (-(((k : ℝ) + 1) * u)) := by
      intro u
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hk.le]
      ring
    simp_rw [hrew, integral_const_mul, integral_exp_neg_mul_Ioi hk]
    field_simp [hk.ne']
  have hS : Summable fun k : ℕ => ∫ u in Ioi (0 : ℝ), ‖F k u‖ := by
    simp_rw [hF_norm]
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hpt : ∀ u ∈ Ioi (0 : ℝ), Real.log (1 + Real.exp (-u)) = ∑' k : ℕ, F k u := by
    intro u hu
    have hu' : 0 < u := hu
    have habs : |-Real.exp (-u)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith
    have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg
    have hlog : - -Real.log (1 - -Real.exp (-u)) = Real.log (1 + Real.exp (-u)) := by ring_nf
    rw [hlog] at hsum
    rw [← hsum.tsum_eq]
    congr 1; ext k
    dsimp [F]
    have hexp : (-Real.exp (-u)) ^ (k + 1) = -((-1 : ℝ) ^ k * Real.exp (-(((k : ℝ) + 1) * u))) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
      have h1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
      have h2 : (k + 1 : ℕ) * (-u) = -(((k : ℝ) + 1) * u) := by push_cast; ring
      rw [h1, h2]; ring
    rw [hexp]; ring
  calc
    (∫ u in Ioi (0 : ℝ), Real.log (1 + Real.exp (-u)))
        = ∫ u in Ioi (0 : ℝ), ∑' k : ℕ, F k u :=
          setIntegral_congr_fun measurableSet_Ioi hpt
    _ = ∑' k : ℕ, ∫ u in Ioi (0 : ℝ), F k u :=
          (integral_tsum_of_summable_integral_norm hFi hS).symm
    _ = ∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by simp_rw [hF_int]
    _ = Real.pi ^ 2 / 12 := alternating_zeta_two

private theorem integral_u_div_one_add_exp_Ioi :
    (∫ u in Ioi (0 : ℝ), u / (1 + Real.exp u)) = Real.pi ^ 2 / 12 := by
  let F : ℕ → ℝ → ℝ := fun k u => (-1 : ℝ) ^ k * u * Real.exp (-(((k : ℝ) + 1) * u))
  have hFi : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h : IntegrableOn (fun u => (-1 : ℝ) ^ k * (u * Real.exp (-(((k : ℝ) + 1) * u)))) (Ioi 0) :=
      (integrableOn_mul_exp_neg_mul_Ioi_aux hk).const_mul ((-1 : ℝ) ^ k)
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have hF_int : ∀ k : ℕ, (∫ u in Ioi (0 : ℝ), F k u) = (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : ∀ u, F k u = (-1 : ℝ) ^ k * (u * Real.exp (-(((k : ℝ) + 1) * u))) := by
      intro u; dsimp [F]; ring
    simp_rw [hrew, integral_const_mul, integral_mul_exp_neg_mul_Ioi hk]
    ring
  have hF_norm : ∀ k : ℕ, (∫ u in Ioi (0 : ℝ), ‖F k u‖) = 1 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrew : ∀ u ∈ Ioi (0 : ℝ), ‖F k u‖ = u * Real.exp (-(((k : ℝ) + 1) * u)) := by
      intro u hu
      have hu' : 0 < u := hu
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hu'.le, abs_of_nonneg (Real.exp_pos _).le]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_mul_exp_neg_mul_Ioi hk]
  have hS : Summable fun k : ℕ => ∫ u in Ioi (0 : ℝ), ‖F k u‖ := by
    simp_rw [hF_norm]
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  have hpt : ∀ u ∈ Ioi (0 : ℝ), u / (1 + Real.exp u) = ∑' k : ℕ, F k u := by
    intro u hu
    have hu' : 0 < u := hu
    have habs : |-Real.exp (-u)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have hgeom := (hasSum_geometric_of_abs_lt_one habs).mul_left (u * Real.exp (-u))
    have hlhs : u * Real.exp (-u) * (1 - -Real.exp (-u))⁻¹ = u / (1 + Real.exp u) := by
      have he : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
      rw [he]
      have hp : 0 < Real.exp u := Real.exp_pos u
      have h1p : (1 + Real.exp u : ℝ) ≠ 0 := (show (0 : ℝ) < 1 + Real.exp u by linarith).ne'
      have h1i : (1 - -(Real.exp u)⁻¹ : ℝ) = (1 + Real.exp u) / Real.exp u := by
        field_simp [hp.ne']; ring
      rw [h1i]
      field_simp [hp.ne', h1p]
    rw [hlhs] at hgeom
    rw [← hgeom.tsum_eq]
    congr 1; ext k
    dsimp [F]
    have hpow : (-Real.exp (-u)) ^ k = (-1 : ℝ) ^ k * Real.exp (k * -u) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
    rw [hpow]
    have hprod : Real.exp (-u) * Real.exp (k * -u) = Real.exp (-(((k : ℝ) + 1) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc u * Real.exp (-u) * ((-1 : ℝ) ^ k * Real.exp (k * -u))
        = (-1 : ℝ) ^ k * u * (Real.exp (-u) * Real.exp (k * -u)) := by ring
      _ = (-1 : ℝ) ^ k * u * Real.exp (-(((k : ℝ) + 1) * u)) := by rw [hprod]
  calc
    (∫ u in Ioi (0 : ℝ), u / (1 + Real.exp u))
        = ∫ u in Ioi (0 : ℝ), ∑' k : ℕ, F k u :=
          setIntegral_congr_fun measurableSet_Ioi hpt
    _ = ∑' k : ℕ, ∫ u in Ioi (0 : ℝ), F k u :=
          (integral_tsum_of_summable_integral_norm hFi hS).symm
    _ = ∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 := by simp_rw [hF_int]
    _ = Real.pi ^ 2 / 12 := alternating_zeta_two

private theorem integrableOn_log_one_add_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.log (1 + Real.exp (-(a * u)))) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(a * u))) (Ioi 0) :=
    integrableOn_exp_neg_mul_Ioi_aux ha
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun u : ℝ => Real.log (1 + Real.exp (-(a * u)))) :=
      Continuous.log (continuous_const.add
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)))
        (fun u => by positivity)
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hnn : 0 ≤ Real.log (1 + Real.exp (-(a * u))) :=
      Real.log_nonneg (by linarith [Real.exp_pos (-(a * u))])
    rw [Real.norm_of_nonneg hnn]
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(a * u)) by positivity)
    linarith

private theorem integral_log_one_add_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0 : ℝ), Real.log (1 + Real.exp (-(a * u)))) = (1 / a) * (Real.pi ^ 2 / 12) := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun v : ℝ => Real.log (1 + Real.exp (-v))) 0 ha
  simp only [mul_zero, smul_eq_mul] at h
  rw [h, integral_log_one_add_exp_neg_Ioi, one_div]

private theorem integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (heven : ∀ u, g (-u) = g u)
    (hpos : IntegrableOn g (Ioi 0)) :
    Integrable g ∧ (∫ u : ℝ, g u) = 2 * ∫ u in Ioi (0 : ℝ), g u := by
  have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
    ext x; simp
  have hneg_int : IntegrableOn g (Iio 0) := by
    have h1 := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := g) (s := Ioi 0)
    have h2 : IntegrableOn (g ∘ fun x : ℝ => -x) ((fun x : ℝ => -x) ⁻¹' Ioi 0) :=
      h1.mpr hpos
    rw [hpre] at h2
    exact h2.congr_fun (fun u _ => heven u) measurableSet_Iio
  have hIic_int : IntegrableOn g (Iic 0) := by
    have hsub : Iic (0 : ℝ) = Iio 0 ∪ {0} := by ext x; simp [le_iff_lt_or_eq]
    rw [hsub]
    exact hneg_int.union (integrableOn_singleton (hx := by simp))
  have hfull : Integrable g := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ)), Set.compl_Ioi]
    exact hpos.union hIic_int
  have hsplit : (∫ u in Ioi (0 : ℝ), g u) + (∫ u in Iic (0 : ℝ), g u) = ∫ u : ℝ, g u := by
    simpa [Set.compl_Ioi] using MeasureTheory.integral_add_compl measurableSet_Ioi hfull
  have hIic_eq : (∫ u in Iic (0 : ℝ), g u) = ∫ u in Iio (0 : ℝ), g u :=
    MeasureTheory.integral_Iic_eq_integral_Iio
  have hIio_eq : (∫ u in Iio (0 : ℝ), g u) = ∫ u in Ioi (0 : ℝ), g u := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi 0)
    rw [hpre] at h1
    calc (∫ u in Iio (0 : ℝ), g u)
        = ∫ u in Iio (0 : ℝ), g (-u) := setIntegral_congr_fun measurableSet_Iio fun u _ => (heven u).symm
      _ = ∫ u in Ioi (0 : ℝ), g u := h1
  refine ⟨hfull, ?_⟩
  linarith

private theorem fermiDirac_renyi_ident (n u : ℝ) :
    Real.log (fermiDirac u ^ n + (1 - fermiDirac u) ^ n) =
      Real.log (1 + Real.exp (-(n * |u|))) - n * Real.log (1 + Real.exp (-|u|)) := by
  have h1 : ∀ t : ℝ, 0 ≤ t →
      Real.log (fermiDirac t ^ n + (1 - fermiDirac t) ^ n) =
        Real.log (1 + Real.exp (-(n * t))) - n * Real.log (1 + Real.exp (-t)) := by
    intro t _
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have h1e_pos : 0 < 1 + Real.exp t := by linarith
    have h1ne_pos : 0 < 1 + Real.exp (-t) := by positivity
    have h1nne_pos : 0 < 1 + Real.exp (-(n * t)) := by positivity
    have hfd : fermiDirac t = Real.exp (-t) / (1 + Real.exp (-t)) := by
      unfold fermiDirac
      rw [Real.exp_neg]
      field_simp [he_pos.ne', h1e_pos.ne']
      ring
    have h1fd : 1 - fermiDirac t = 1 / (1 + Real.exp (-t)) := by
      rw [hfd]
      field_simp [h1ne_pos.ne']
      ring
    have hpow1 : fermiDirac t ^ n = Real.exp (-(n * t)) / (1 + Real.exp (-t)) ^ n := by
      rw [hfd, Real.div_rpow (Real.exp_pos _).le h1ne_pos.le, ← Real.exp_mul]
      congr 2; ring
    have hpow2 : (1 - fermiDirac t) ^ n = 1 / (1 + Real.exp (-t)) ^ n := by
      rw [h1fd, Real.div_rpow zero_le_one h1ne_pos.le, Real.one_rpow]
    have hsum : fermiDirac t ^ n + (1 - fermiDirac t) ^ n =
        (1 + Real.exp (-(n * t))) / (1 + Real.exp (-t)) ^ n := by
      rw [hpow1, hpow2]; ring
    rw [hsum, Real.log_div h1nne_pos.ne' (Real.rpow_pos_of_pos h1ne_pos n).ne',
      Real.log_rpow h1ne_pos]
  have hsym : ∀ t : ℝ, fermiDirac (-t) = 1 - fermiDirac t := by
    intro t
    unfold fermiDirac
    rw [Real.exp_neg]
    have he := Real.exp_pos t
    field_simp [he.ne', (show (0 : ℝ) < 1 + Real.exp t by linarith).ne']
    ring
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]; exact h1 u hu
  · push_neg at hu
    rw [abs_of_neg hu]
    have hswap : fermiDirac u ^ n + (1 - fermiDirac u) ^ n =
        fermiDirac (-u) ^ n + (1 - fermiDirac (-u)) ^ n := by
      rw [hsym u]; ring
    rw [hswap]
    exact h1 (-u) (by linarith)

private theorem binaryEntropy_fermiDirac_ident (u : ℝ) :
    binaryEntropy (fermiDirac u) = Real.log (1 + Real.exp (-|u|)) + |u| / (1 + Real.exp |u|) := by
  have h1 : ∀ t : ℝ, 0 ≤ t →
      binaryEntropy (fermiDirac t) = Real.log (1 + Real.exp (-t)) + t / (1 + Real.exp t) := by
    intro t _
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have h1e_pos : 0 < 1 + Real.exp t := by linarith
    have h1ne_pos : 0 < 1 + Real.exp (-t) := by positivity
    have hfd : fermiDirac t = (1 + Real.exp t)⁻¹ := rfl
    have h1fd : 1 - fermiDirac t = Real.exp t / (1 + Real.exp t) := by
      rw [hfd]
      field_simp [h1e_pos.ne']
      ring
    have hlog_rel : Real.log (1 + Real.exp t) = t + Real.log (1 + Real.exp (-t)) := by
      have hfac : 1 + Real.exp t = Real.exp t * (1 + Real.exp (-t)) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [hfac, Real.log_mul he_pos.ne' h1ne_pos.ne', Real.log_exp]
    unfold binaryEntropy
    rw [h1fd, hfd, Real.log_inv, Real.log_div he_pos.ne' h1e_pos.ne', Real.log_exp, hlog_rel]
    field_simp [h1e_pos.ne']
    ring
  have hsym : fermiDirac (-u) = 1 - fermiDirac u := by
    unfold fermiDirac
    rw [Real.exp_neg]
    have he := Real.exp_pos u
    field_simp [he.ne', (show (0 : ℝ) < 1 + Real.exp u by linarith).ne']
    ring
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]; exact h1 u hu
  · push_neg at hu
    rw [abs_of_neg hu]
    have hswap : binaryEntropy (fermiDirac u) = binaryEntropy (fermiDirac (-u)) := by
      unfold binaryEntropy; rw [hsym]; ring
    rw [hswap]
    exact h1 (-u) (by linarith)

/-- Theorem 6 (exact `c = 1` chiral vacuum modular-spectrum Rényi & von Neumann integrals and
exact match with the order-one replica derivative):
1. For every `n > 0`, the Fermi–Dirac modular spectral integral equals
   `(1 / (4 π²)) ∫_{-∞}^∞ log(λ(u)^n + (1 - λ(u))^n) du = -(1/24)(n - 1/n) = -chiralTwistWeight 1 n`.
2. The direct von Neumann modular spectral integral equals
   `(1 / (4 π²)) ∫_{-∞}^∞ binaryEntropy (λ(u)) du = 1 / 12`.
3. For every central charge `c : ℝ`, `HasDerivAt (fun n => -(chiralTwistWeight c n)) (-(c / 12)) 1`,
   so `-d/dn|_{n=1} (-chiralTwistWeight c n) = c / 12`, agreeing identically at `c = 1` with the
   direct modular von Neumann entropy density `1 / 12`. -/
theorem chiral_modular_renyi_and_vn_integrals :
    (∀ {n : ℝ}, 0 < n →
      (1 / (4 * Real.pi ^ 2)) * ∫ u : ℝ, Real.log (fermiDirac u ^ n + (1 - fermiDirac u) ^ n) =
        -chiralTwistWeight 1 n) ∧
    (1 / (4 * Real.pi ^ 2)) * ∫ u : ℝ, binaryEntropy (fermiDirac u) = 1 / 12 ∧
    (∀ c : ℝ, HasDerivAt (fun n : ℝ => -chiralTwistWeight c n) (-(c / 12)) 1) := by
  have hrenyi : ∀ {n : ℝ}, 0 < n →
      (1 / (4 * Real.pi ^ 2)) * ∫ u : ℝ, Real.log (fermiDirac u ^ n + (1 - fermiDirac u) ^ n) =
        -chiralTwistWeight 1 n := by
    intro n hn
    have hrew : (fun u : ℝ => Real.log (fermiDirac u ^ n + (1 - fermiDirac u) ^ n)) =
        fun u : ℝ => Real.log (1 + Real.exp (-(n * |u|))) - n * Real.log (1 + Real.exp (-|u|)) := by
      ext u; exact fermiDirac_renyi_ident n u
    rw [hrew]
    have hpos1 : IntegrableOn (fun u : ℝ => Real.log (1 + Real.exp (-(n * |u|)))) (Ioi 0) :=
      (integrableOn_log_one_add_exp_neg_mul hn).congr_fun
        (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
    have hpos2 : IntegrableOn (fun u : ℝ => Real.log (1 + Real.exp (-|u|))) (Ioi 0) :=
      (integrableOn_log_one_add_exp_neg_mul one_pos).congr_fun
        (fun u hu => by rw [abs_of_pos hu, one_mul]) measurableSet_Ioi
    have hev1 := integral_even_eq_two_mul_Ioi
      (g := fun u : ℝ => Real.log (1 + Real.exp (-(n * |u|))))
      (fun u => by simp [abs_neg]) hpos1
    have hev2 := integral_even_eq_two_mul_Ioi
      (g := fun u : ℝ => Real.log (1 + Real.exp (-|u|)))
      (fun u => by simp [abs_neg]) hpos2
    have hi1 : (∫ u in Ioi (0 : ℝ), Real.log (1 + Real.exp (-(n * |u|)))) =
        (1 / n) * (Real.pi ^ 2 / 12) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => by rw [abs_of_pos hu])]
      exact integral_log_one_add_exp_neg_mul_Ioi hn
    have hi2 : (∫ u in Ioi (0 : ℝ), Real.log (1 + Real.exp (-|u|))) = Real.pi ^ 2 / 12 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => by rw [abs_of_pos hu])]
      exact integral_log_one_add_exp_neg_Ioi
    rw [integral_sub hev1.1 (hev2.1.const_mul n), integral_const_mul, hev1.2, hev2.2, hi1, hi2]
    unfold chiralTwistWeight
    field_simp [Real.pi_ne_zero, hn.ne']
    ring
  have hvn : (1 / (4 * Real.pi ^ 2)) * ∫ u : ℝ, binaryEntropy (fermiDirac u) = 1 / 12 := by
    have hrew : (fun u : ℝ => binaryEntropy (fermiDirac u)) =
        fun u : ℝ => Real.log (1 + Real.exp (-|u|)) + |u| / (1 + Real.exp |u|) := by
      ext u; exact binaryEntropy_fermiDirac_ident u
    rw [hrew]
    have hpos1 : IntegrableOn (fun u : ℝ => Real.log (1 + Real.exp (-|u|))) (Ioi 0) :=
      (integrableOn_log_one_add_exp_neg_mul one_pos).congr_fun
        (fun u hu => by rw [abs_of_pos hu, one_mul]) measurableSet_Ioi
    have hpos2 : IntegrableOn (fun u : ℝ => |u| / (1 + Real.exp |u|)) (Ioi 0) := by
      have hdom : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) := by
        simpa [one_mul] using integrableOn_mul_exp_neg_mul_Ioi_aux one_pos
      refine hdom.mono' ?_ ?_
      · exact (continuous_abs.div (continuous_const.add (Real.continuous_exp.comp continuous_abs))
          (fun u => (show (0 : ℝ) < 1 + Real.exp |u| by positivity).ne')).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu' : 0 < u := hu
        rw [abs_of_pos hu', Real.norm_of_nonneg (by positivity), Real.exp_neg]
        have he : 0 < Real.exp u := Real.exp_pos u
        have h1e : Real.exp u ≤ 1 + Real.exp u := by linarith
        calc u / (1 + Real.exp u) ≤ u / Real.exp u :=
              div_le_div_of_nonneg_left hu'.le he h1e
          _ = u * (Real.exp u)⁻¹ := div_eq_mul_inv _ _
    have hev1 := integral_even_eq_two_mul_Ioi
      (g := fun u : ℝ => Real.log (1 + Real.exp (-|u|))) (fun u => by simp [abs_neg]) hpos1
    have hev2 := integral_even_eq_two_mul_Ioi
      (g := fun u : ℝ => |u| / (1 + Real.exp |u|)) (fun u => by simp [abs_neg]) hpos2
    have hi1 : (∫ u in Ioi (0 : ℝ), Real.log (1 + Real.exp (-|u|))) = Real.pi ^ 2 / 12 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => by rw [abs_of_pos hu])]
      exact integral_log_one_add_exp_neg_Ioi
    have hi2 : (∫ u in Ioi (0 : ℝ), |u| / (1 + Real.exp |u|)) = Real.pi ^ 2 / 12 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => by rw [abs_of_pos hu])]
      exact integral_u_div_one_add_exp_Ioi
    rw [integral_add hev1.1 hev2.1, hev1.2, hev2.2, hi1, hi2]
    field_simp [Real.pi_ne_zero]
    ring
  have hderiv : ∀ c : ℝ, HasDerivAt (fun n : ℝ => -chiralTwistWeight c n) (-(c / 12)) 1 := by
    intro c
    have hinv : HasDerivAt (fun n : ℝ => (1 : ℝ) / n) (-1 : ℝ) 1 := by
      have h := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div (hasDerivAt_id 1) one_ne_zero
      refine h.congr_deriv ?_; norm_num
    have hsub := (hasDerivAt_id (1 : ℝ)).fun_sub hinv
    have hmul := (hsub.const_mul c).div_const 24
    have hneg := hmul.fun_neg
    refine hneg.congr_deriv ?_
    ring
  exact ⟨hrenyi, hvn, hderiv⟩

/-- Theorem 7 (`prop:collapse` `n`-sheet uniformizing Schwarzian twist weight):
for the `n`-sheet uniformizing map `w(t) = ((t - a)/(t - b))^{1/n}` (verified directly on `a < b < z`),
its branch-free logarithmic derivative `L(t) = w''(t)/w'(t) = (1/n - 1)/(t - a) - (1/n + 1)/(t - b)`
has Schwarzian `L'(z) - L(z)^2 / 2` yielding the exact copied stress tensor
`(n * c / 12) * {w, z} = chiralTwistWeight c n * ((b - a) / ((z - a) * (z - b)))^2`. -/
theorem chiral_uniformizing_schwarzian_twist_weight {a b z n c : ℝ}
    (hza : z ≠ a) (hzb : z ≠ b) (hn : n ≠ 0) :
    let L : ℝ → ℝ := fun t => (1 / n - 1) / (t - a) - (1 / n + 1) / (t - b)
    let L' : ℝ := -(1 / n - 1) / (z - a) ^ 2 + (1 / n + 1) / (z - b) ^ 2
    HasDerivAt L L' z ∧
    (n * c / 12) * (L' - L z ^ 2 / 2) =
      chiralTwistWeight c n * ((b - a) / ((z - a) * (z - b))) ^ 2 ∧
    (a < b → b < z →
      let w : ℝ → ℝ := fun t => ((t - a) / (t - b)) ^ (1 / n)
      let w1 : ℝ → ℝ := fun t =>
        ((a - b) / n) * (t - a) ^ (1 / n - 1) * (t - b) ^ (-(1 / n + 1))
      HasDerivAt w (w1 z) z ∧ HasDerivAt w1 (L z * w1 z) z) := by
  intro L L'
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hzb' : z - b ≠ 0 := sub_ne_zero.mpr hzb
  have hderiv : HasDerivAt L L' z := by
    have h1 : HasDerivAt (fun t : ℝ => (1 / n - 1) / (t - a))
        ((0 * (z - a) - (1 / n - 1) * 1) / (z - a) ^ 2) z :=
      (hasDerivAt_const z (1 / n - 1)).div ((hasDerivAt_id z).sub_const a) hza'
    have h2 : HasDerivAt (fun t : ℝ => (1 / n + 1) / (t - b))
        ((0 * (z - b) - (1 / n + 1) * 1) / (z - b) ^ 2) z :=
      (hasDerivAt_const z (1 / n + 1)).div ((hasDerivAt_id z).sub_const b) hzb'
    convert h1.sub h2 using 1
    dsimp [L']
    ring
  refine ⟨hderiv, ?_, ?_⟩
  · unfold chiralTwistWeight
    dsimp [L, L']
    field_simp [hn, hza', hzb']
    ring
  · intro hab hbz w w1
    have hza_pos : 0 < z - a := by linarith
    have hzb_pos : 0 < z - b := by linarith
    have hq_pos : 0 < (z - a) / (z - b) := div_pos hza_pos hzb_pos
    have hq_deriv : HasDerivAt (fun t : ℝ => (t - a) / (t - b))
        ((1 * (z - b) - (z - a) * 1) / (z - b) ^ 2) z :=
      ((hasDerivAt_id z).sub_const a).div ((hasDerivAt_id z).sub_const b) hzb_pos.ne'
    have hw_deriv : HasDerivAt w (w1 z) z := by
      have hd := hq_deriv.rpow_const (p := 1 / n) (Or.inl hq_pos.ne')
      refine hd.congr_deriv ?_
      dsimp [w1]
      rw [Real.div_rpow hza_pos.le hzb_pos.le]
      have hcomb : (z - b) ^ (-(1 / n + 1)) = ((z - b) ^ (1 / n - 1) * (z - b) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast (z - b) 2, ← Real.rpow_add hzb_pos, ← Real.rpow_neg hzb_pos.le]
        congr 1; push_cast; ring
      rw [hcomb]
      have hpb_ne : (z - b) ^ (1 / n - 1) ≠ 0 := (Real.rpow_pos_of_pos hzb_pos _).ne'
      field_simp [hn, hzb_pos.ne', hpb_ne]
      ring
    have hw1_deriv : HasDerivAt w1 (L z * w1 z) z := by
      have h1 : HasDerivAt (fun t : ℝ => (t - a) ^ (1 / n - 1))
          ((1 / n - 1) * (z - a) ^ ((1 / n - 1) - 1)) z := by
        simpa only [one_mul, id_eq] using
          ((hasDerivAt_id z).sub_const a).rpow_const (p := 1 / n - 1) (Or.inl hza_pos.ne')
      have h2 : HasDerivAt (fun t : ℝ => (t - b) ^ (-(1 / n + 1)))
          ((-(1 / n + 1)) * (z - b) ^ ((-(1 / n + 1)) - 1)) z := by
        simpa only [one_mul, id_eq] using
          ((hasDerivAt_id z).sub_const b).rpow_const (p := -(1 / n + 1)) (Or.inl hzb_pos.ne')
      have hprod := (h1.const_mul ((a - b) / n)).mul h2
      refine hprod.congr_deriv ?_
      dsimp [L, w1]
      have ha_split : (z - a) ^ ((1 / n - 1) - 1) = (z - a) ^ (1 / n - 1) / (z - a) := by
        rw [Real.rpow_sub hza_pos, Real.rpow_one]
      have hb_split : (z - b) ^ ((-(1 / n + 1)) - 1) = (z - b) ^ (-(1 / n + 1)) / (z - b) := by
        rw [Real.rpow_sub hzb_pos, Real.rpow_one]
      rw [ha_split, hb_split]
      ring
    exact ⟨hw_deriv, hw1_deriv⟩

/-- Regulated Möbius modular length `L_z(a, b; ea, eb) = log(((b - a - ea)(b - a - eb)) / (ea * eb))`. -/
def mobiusRegLen (a b ea eb : ℝ) : ℝ :=
  Real.log (((b - a - ea) * (b - a - eb)) / (ea * eb))

/-- Vacuum-subtracted chiral interval entropy
`ΔS([u0, u]) = (c / 12) * log((p(u) - p(u0))^2 / ((u - u0)^2 * p'(u0) * p'(u)))`. -/
def chiralSubtractedIntervalEntropy (c u0 u p0 p1 dp0 dp1 : ℝ) : ℝ :=
  (c / 12) * Real.log ((p1 - p0) ^ 2 / ((u - u0) ^ 2 * dp0 * dp1))

/-- Theorem 8 (regulated continuum vacuum interval subtraction limit with independent endpoint gaps
and order-one replica agreement):
for ANY `p : ℝ → ℝ` with `u0 < u1`, `p u0 < p u1`, `HasDerivAt p dp0 u0` (`dp0 > 0`), and
`HasDerivAt p dp1 u1` (`dp1 > 0`), with two independent outgoing endpoint gaps `(δ_0, δ_1) → (0^+, 0^+)`:
1. The Möbius regulated-length difference
   `ΔL(δ_0, δ_1) = L_z(p(u0), p(u1); p(u0+δ_0)-p(u0), p(u1)-p(u1-δ_1)) - L_z(u0, u1; δ_0, δ_1)`
   converges along `(𝓝[>] 0) ×ˢ (𝓝[>] 0)` to `log((p(u1) - p(u0))^2 / ((u1 - u0)^2 * dp0 * dp1))`.
2. For every `n, c, regConst : ℝ`, the vacuum-subtracted Rényi-`n` log-trace ratio
   `(regConst - chiralTwistWeight c n * L_z_in(δ_0, δ_1)) - (regConst - chiralTwistWeight c n * L_z_out(δ_0, δ_1))`
   cancels `regConst` identically and converges along `(𝓝[>] 0) ×ˢ (𝓝[>] 0)` to
   `-chiralTwistWeight c n * log((p(u1) - p(u0))^2 / ((u1 - u0)^2 * dp0 * dp1))`.
3. Both the `-d/dn|_{n=1}` replica derivative of that limit AND the `(δ_0, δ_1) → (0^+, 0^+)` limit
   of the direct vacuum-subtracted von Neumann modular entropy `(c / 12) * ΔL(δ_0, δ_1)` equal
   `chiralSubtractedIntervalEntropy c u0 u1 (p u0) (p u1) dp0 dp1`. -/
theorem regulated_interval_subtraction_limit {p : ℝ → ℝ} {u0 u1 dp0 dp1 c : ℝ}
    (hu : u0 < u1) (hp : p u0 < p u1)
    (hdp0 : HasDerivAt p dp0 u0) (hdp1 : HasDerivAt p dp1 u1)
    (hdp0_pos : 0 < dp0) (hdp1_pos : 0 < dp1) :
    let ΔL : ℝ × ℝ → ℝ := fun pδ =>
      mobiusRegLen (p u0) (p u1) (p (u0 + pδ.1) - p u0) (p u1 - p (u1 - pδ.2)) -
        mobiusRegLen u0 u1 pδ.1 pδ.2
    let G : ℝ := Real.log ((p u1 - p u0) ^ 2 / ((u1 - u0) ^ 2 * dp0 * dp1))
    Tendsto ΔL ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 G) ∧
    (∀ (n regConst : ℝ),
      Tendsto (fun pδ : ℝ × ℝ =>
        (regConst - chiralTwistWeight c n *
          mobiusRegLen (p u0) (p u1) (p (u0 + pδ.1) - p u0) (p u1 - p (u1 - pδ.2))) -
        (regConst - chiralTwistWeight c n * mobiusRegLen u0 u1 pδ.1 pδ.2))
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (-chiralTwistWeight c n * G))) ∧
    HasDerivAt (fun n : ℝ => -chiralTwistWeight c n * G)
      (-chiralSubtractedIntervalEntropy c u0 u1 (p u0) (p u1) dp0 dp1) 1 ∧
    Tendsto (fun pδ : ℝ × ℝ => (c / 12) * ΔL pδ) ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)))
      (𝓝 (chiralSubtractedIntervalEntropy c u0 u1 (p u0) (p u1) dp0 dp1)) := by
  intro ΔL G
  let F : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))
  have hdu : 0 < u1 - u0 := sub_pos.mpr hu
  have hdp : 0 < p u1 - p u0 := sub_pos.mpr hp
  -- Slopes at left and right endpoints lifted to independent gaps (δ_0, δ_1)
  have hslope0_1d : Tendsto (fun δ : ℝ => (p (u0 + δ) - p u0) / δ) (𝓝[>] 0) (𝓝 dp0) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdp0).mono_left
      (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
    refine h.congr fun δ => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hslope1_1d : Tendsto (fun δ : ℝ => (p u1 - p (u1 - δ)) / δ) (𝓝[>] 0) (𝓝 dp1) := by
    have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact neg_ne_zero.mpr (ne_of_gt hδ)
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdp1).comp hneg
    refine h.congr fun δ => ?_
    simp [smul_eq_mul, sub_eq_add_neg, div_eq_inv_mul]
    ring
  have hea0_1d : Tendsto (fun δ : ℝ => p (u0 + δ) - p u0) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt p u0 := hdp0.continuousAt
    have hshift : Tendsto (fun δ : ℝ => u0 + δ) (𝓝[>] 0) (𝓝 u0) := by
      simpa using ((tendsto_const_nhds (x := u0)).add (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    simpa using (hcont.tendsto.comp hshift).sub (tendsto_const_nhds (x := p u0))
  have heb0_1d : Tendsto (fun δ : ℝ => p u1 - p (u1 - δ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt p u1 := hdp1.continuousAt
    have hshift : Tendsto (fun δ : ℝ => u1 - δ) (𝓝[>] 0) (𝓝 u1) := by
      simpa using ((tendsto_const_nhds (x := u1)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := p u1)).sub (hcont.tendsto.comp hshift)
  have hid0_1d : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hslope0 : Tendsto (fun pδ : ℝ × ℝ => (p (u0 + pδ.1) - p u0) / pδ.1) F (𝓝 dp0) :=
    hslope0_1d.comp tendsto_fst
  have hslope1 : Tendsto (fun pδ : ℝ × ℝ => (p u1 - p (u1 - pδ.2)) / pδ.2) F (𝓝 dp1) :=
    hslope1_1d.comp tendsto_snd
  have hea0 : Tendsto (fun pδ : ℝ × ℝ => p (u0 + pδ.1) - p u0) F (𝓝 0) :=
    hea0_1d.comp tendsto_fst
  have heb0 : Tendsto (fun pδ : ℝ × ℝ => p u1 - p (u1 - pδ.2)) F (𝓝 0) :=
    heb0_1d.comp tendsto_snd
  have hid0 : Tendsto (fun pδ : ℝ × ℝ => pδ.1) F (𝓝 0) := hid0_1d.comp tendsto_fst
  have hid1 : Tendsto (fun pδ : ℝ × ℝ => pδ.2) F (𝓝 0) := hid0_1d.comp tendsto_snd
  -- Ratio of arguments of the two logs:
  let R : ℝ × ℝ → ℝ := fun pδ =>
    ((p u1 - p u0 - (p (u0 + pδ.1) - p u0)) * (p u1 - p u0 - (p u1 - p (u1 - pδ.2)))) /
      ((u1 - u0 - pδ.1) * (u1 - u0 - pδ.2) *
        ((p (u0 + pδ.1) - p u0) / pδ.1) * ((p u1 - p (u1 - pδ.2)) / pδ.2))
  have hR_lim : Tendsto R F (𝓝 ((p u1 - p u0) ^ 2 / ((u1 - u0) ^ 2 * dp0 * dp1))) := by
    have hnum : Tendsto (fun pδ : ℝ × ℝ => (p u1 - p u0 - (p (u0 + pδ.1) - p u0)) *
        (p u1 - p u0 - (p u1 - p (u1 - pδ.2)))) F (𝓝 ((p u1 - p u0) * (p u1 - p u0))) := by
      simpa using ((tendsto_const_nhds (x := p u1 - p u0)).sub hea0).mul
        ((tendsto_const_nhds (x := p u1 - p u0)).sub heb0)
    have hden : Tendsto (fun pδ : ℝ × ℝ => (u1 - u0 - pδ.1) * (u1 - u0 - pδ.2) *
        ((p (u0 + pδ.1) - p u0) / pδ.1) * ((p u1 - p (u1 - pδ.2)) / pδ.2)) F
        (𝓝 ((u1 - u0) * (u1 - u0) * dp0 * dp1)) := by
      simpa using ((((tendsto_const_nhds (x := u1 - u0)).sub hid0).mul
        ((tendsto_const_nhds (x := u1 - u0)).sub hid1)).mul hslope0).mul hslope1
    have hden_ne : (u1 - u0) * (u1 - u0) * dp0 * dp1 ≠ 0 := by positivity
    have hq := hnum.div hden hden_ne
    simpa [R, sq] using hq
  have htarget_pos : 0 < (p u1 - p u0) ^ 2 / ((u1 - u0) ^ 2 * dp0 * dp1) := by positivity
  have hlogR : Tendsto (fun pδ : ℝ × ℝ => Real.log (R pδ)) F (𝓝 G) :=
    (Real.continuousAt_log htarget_pos.ne').tendsto.comp hR_lim
  have hΔL : Tendsto ΔL F (𝓝 G) := by
    have hev_d0 : ∀ᶠ pδ : ℝ × ℝ in F, 0 < pδ.1 := tendsto_fst.eventually self_mem_nhdsWithin
    have hev_d1 : ∀ᶠ pδ : ℝ × ℝ in F, 0 < pδ.2 := tendsto_snd.eventually self_mem_nhdsWithin
    have hev_a : ∀ᶠ pδ : ℝ × ℝ in F, 0 < (p (u0 + pδ.1) - p u0) / pδ.1 :=
      hslope0.eventually (lt_mem_nhds hdp0_pos)
    have hev_b : ∀ᶠ pδ : ℝ × ℝ in F, 0 < (p u1 - p (u1 - pδ.2)) / pδ.2 :=
      hslope1.eventually (lt_mem_nhds hdp1_pos)
    have hev_pa : ∀ᶠ pδ : ℝ × ℝ in F, 0 < p u1 - p u0 - (p (u0 + pδ.1) - p u0) :=
      (tendsto_const_nhds.sub hea0).eventually (lt_mem_nhds (by linarith))
    have hev_pb : ∀ᶠ pδ : ℝ × ℝ in F, 0 < p u1 - p u0 - (p u1 - p (u1 - pδ.2)) :=
      (tendsto_const_nhds.sub heb0).eventually (lt_mem_nhds (by linarith))
    have hev_u0 : ∀ᶠ pδ : ℝ × ℝ in F, 0 < u1 - u0 - pδ.1 :=
      (tendsto_const_nhds.sub hid0).eventually (lt_mem_nhds (by linarith))
    have hev_u1 : ∀ᶠ pδ : ℝ × ℝ in F, 0 < u1 - u0 - pδ.2 :=
      (tendsto_const_nhds.sub hid1).eventually (lt_mem_nhds (by linarith))
    refine hlogR.congr' ?_
    filter_upwards [hev_d0, hev_d1, hev_a, hev_b, hev_pa, hev_pb, hev_u0, hev_u1] with
      pδ hδ0 hδ1 hqa hqb hpa hpb huδ0 huδ1
    have hea_pos : 0 < p (u0 + pδ.1) - p u0 := by
      have := mul_pos hqa hδ0; rwa [div_mul_cancel₀ _ hδ0.ne'] at this
    have heb_pos : 0 < p u1 - p (u1 - pδ.2) := by
      have := mul_pos hqb hδ1; rwa [div_mul_cancel₀ _ hδ1.ne'] at this
    have harg1 : 0 < ((p u1 - p u0 - (p (u0 + pδ.1) - p u0)) *
        (p u1 - p u0 - (p u1 - p (u1 - pδ.2)))) /
        ((p (u0 + pδ.1) - p u0) * (p u1 - p (u1 - pδ.2))) := by
      positivity
    have harg2 : 0 < ((u1 - u0 - pδ.1) * (u1 - u0 - pδ.2)) / (pδ.1 * pδ.2) := by positivity
    dsimp [ΔL, mobiusRegLen]
    rw [← Real.log_div harg1.ne' harg2.ne']
    congr 1
    dsimp [R]
    field_simp [hδ0.ne', hδ1.ne', hea_pos.ne', heb_pos.ne', huδ0.ne', huδ1.ne']
  have hrenyi_lim : ∀ (n regConst : ℝ),
      Tendsto (fun pδ : ℝ × ℝ =>
        (regConst - chiralTwistWeight c n *
          mobiusRegLen (p u0) (p u1) (p (u0 + pδ.1) - p u0) (p u1 - p (u1 - pδ.2))) -
        (regConst - chiralTwistWeight c n * mobiusRegLen u0 u1 pδ.1 pδ.2))
        F (𝓝 (-chiralTwistWeight c n * G)) := by
    intro n regConst
    have hm := hΔL.const_mul (-chiralTwistWeight c n)
    refine hm.congr fun pδ => ?_
    dsimp [ΔL]; ring
  have hderiv1 : HasDerivAt (fun n : ℝ => -chiralTwistWeight c n * G)
      (-chiralSubtractedIntervalEntropy c u0 u1 (p u0) (p u1) dp0 dp1) 1 := by
    have h := (chiral_modular_renyi_and_vn_integrals.2.2 c).mul_const G
    convert h using 1
    unfold chiralSubtractedIntervalEntropy
    dsimp [G]; ring
  have hvn_lim : Tendsto (fun pδ : ℝ × ℝ => (c / 12) * ΔL pδ) F
      (𝓝 (chiralSubtractedIntervalEntropy c u0 u1 (p u0) (p u1) dp0 dp1)) := by
    simpa [chiralSubtractedIntervalEntropy, G] using hΔL.const_mul (c / 12)
  exact ⟨hΔL, hrenyi_lim, hderiv1, hvn_lim⟩

/-- Vacuum-subtracted interval entropy on `[u0, u]` for the collapse ray map. -/
def collapseIntervalEntropy (M c pH u0 u : ℝ) : ℝ :=
  chiralSubtractedIntervalEntropy c u0 u
    (collapseRayMap M pH u0) (collapseRayMap M pH u)
    (collapseRayDeriv1 M pH u0) (collapseRayDeriv1 M pH u)

/-- Early-endpoint-removed outgoing radiation entropy
`S_rad(u) = -(c / 12) log p'(u) = (c / 12) log((1 + x)/x)`. -/
def collapseRadiationEntropy (M c pH u : ℝ) : ℝ :=
  -(c / 12) * Real.log (collapseRayDeriv1 M pH u)

/-- First derivative `S_rad'(u) = c / (48 M (1 + x)^2)`. -/
def collapseRadiationEntropyDeriv (M c pH u : ℝ) : ℝ :=
  c / (48 * M * (1 + collapseX M pH u) ^ 2)

/-- Second derivative `S_rad''(u) = c x / (96 M^2 (1 + x)^4)`. -/
def collapseRadiationEntropyDeriv2 (M c pH u : ℝ) : ℝ :=
  c * collapseX M pH u / (96 * M ^ 2 * (1 + collapseX M pH u) ^ 4)

/-- Theorem 9 (`prop:collapse` early-endpoint removal, strict monotone growth, linear late rate,
and absence of any finite Page maximum):
for every `M > 0`, `c > 0`, `pH : ℝ`:
1. `lim_{u0 → -∞} collapseIntervalEntropy M c pH u0 u = collapseRadiationEntropy M c pH u`
   `= (c / 12) * log((1 + x)/x)`;
2. `HasDerivAt S_rad S_rad' u` (`> 0`) and `HasDerivAt S_rad' S_rad'' u` (`> 0`);
3. `StrictMono S_rad`, `S_rad(-∞) = 0`, `S_rad(u) - c(u - pH)/(48 M) → 0` as `u → +∞`, and
   `S_rad(+∞) = +∞`;
4. NO finite Page maximum: `∀ u_max, ∃ u > u_max, S_rad u > S_rad u_max` and
   `∀ B, ∃ u, B < S_rad u`. -/
theorem collapse_radiation_entropy_no_page_maximum {M c : ℝ} (hM : 0 < M) (hc : 0 < c) (pH : ℝ) :
    (∀ u : ℝ, Tendsto (fun u0 => collapseIntervalEntropy M c pH u0 u) atBot
      (𝓝 (collapseRadiationEntropy M c pH u))) ∧
    (∀ u : ℝ, collapseRadiationEntropy M c pH u =
      (c / 12) * Real.log ((1 + collapseX M pH u) / collapseX M pH u)) ∧
    (∀ u : ℝ, HasDerivAt (collapseRadiationEntropy M c pH) (collapseRadiationEntropyDeriv M c pH u) u ∧
      0 < collapseRadiationEntropyDeriv M c pH u) ∧
    (∀ u : ℝ, HasDerivAt (collapseRadiationEntropyDeriv M c pH)
      (collapseRadiationEntropyDeriv2 M c pH u) u ∧
      0 < collapseRadiationEntropyDeriv2 M c pH u) ∧
    StrictMono (collapseRadiationEntropy M c pH) ∧
    Tendsto (collapseRadiationEntropy M c pH) atBot (𝓝 0) ∧
    Tendsto (fun u => collapseRadiationEntropy M c pH u - c * (u - pH) / (48 * M)) atTop (𝓝 0) ∧
    Tendsto (collapseRadiationEntropy M c pH) atTop atTop ∧
    (∀ u_max : ℝ, ∃ u : ℝ, u_max < u ∧
      collapseRadiationEntropy M c pH u_max < collapseRadiationEntropy M c pH u) ∧
    (∀ B : ℝ, ∃ u : ℝ, B < collapseRadiationEntropy M c pH u) := by
  have hS_form : ∀ u : ℝ, collapseRadiationEntropy M c pH u =
      (c / 12) * Real.log ((1 + collapseX M pH u) / collapseX M pH u) := by
    intro u
    unfold collapseRadiationEntropy collapseRayDeriv1
    have hx := collapseX_pos hM pH u
    have h1x : 0 < 1 + collapseX M pH u := by linarith
    rw [Real.log_div hx.ne' h1x.ne', Real.log_div h1x.ne' hx.ne']
    ring
  have hremove : ∀ u : ℝ, Tendsto (fun u0 => collapseIntervalEntropy M c pH u0 u) atBot
      (𝓝 (collapseRadiationEntropy M c pH u)) := by
    intro u
    -- (p(u) - p(u0)) / (u - u0) -> 1 as u0 -> -∞
    have hratio : Tendsto (fun u0 : ℝ => (collapseRayMap M pH u - collapseRayMap M pH u0) / (u - u0))
        atBot (𝓝 1) := by
      have hx_top := collapseX_tendsto_atTop hM pH
      have hlogx_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hlog_comp : Tendsto (fun u0 : ℝ => Real.log (collapseX M pH u0) / collapseX M pH u0)
          atBot (𝓝 0) := hlogx_div.comp hx_top
      have hinv_x : Tendsto (fun u0 : ℝ => (collapseX M pH u0)⁻¹) atBot (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hx_top
      -- Rewrite (p(u)-p(u0))/(u-u0) = (1 - x(u)/x(u0)) / (1 + log(x(u0))/x(u0) + (u - pH)/(4 M x(u0)))
      have hnum : Tendsto (fun u0 : ℝ => 1 - collapseX M pH u * (collapseX M pH u0)⁻¹)
          atBot (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hinv_x.const_mul (collapseX M pH u))
      have hden : Tendsto (fun u0 : ℝ => 1 + Real.log (collapseX M pH u0) / collapseX M pH u0 +
          ((u - pH) / (4 * M)) * (collapseX M pH u0)⁻¹) atBot (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hlog_comp).add (hinv_x.const_mul ((u - pH) / (4 * M)))
      have hq := hnum.div hden one_ne_zero
      rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot u] with u0 _
      have hx0 : 0 < collapseX M pH u0 := collapseX_pos hM pH u0
      have hu0_eq : u0 = pH - 4 * M * (collapseX M pH u0 + Real.log (collapseX M pH u0)) :=
        (collapseRetarded_collapseX hM pH u0).symm
      have hden_eq : u - u0 = 4 * M * collapseX M pH u0 *
          (1 + Real.log (collapseX M pH u0) / collapseX M pH u0 +
            ((u - pH) / (4 * M)) * (collapseX M pH u0)⁻¹) := by
        have hret : u0 = pH - 4 * M * (collapseX M pH u0 + Real.log (collapseX M pH u0)) := hu0_eq
        conv_lhs => rw [hret]
        field_simp [hM.ne', hx0.ne']
        ring
      have hnum_eq : collapseRayMap M pH u - collapseRayMap M pH u0 =
          4 * M * collapseX M pH u0 * (1 - collapseX M pH u * (collapseX M pH u0)⁻¹) := by
        unfold collapseRayMap collapseIncoming
        field_simp [hM.ne', hx0.ne']
        ring
      have hfac : (4 * M * collapseX M pH u0 : ℝ) ≠ 0 := by positivity
      change (1 - collapseX M pH u * (collapseX M pH u0)⁻¹) /
          (1 + Real.log (collapseX M pH u0) / collapseX M pH u0 +
            (u - pH) / (4 * M) * (collapseX M pH u0)⁻¹) =
        (collapseRayMap M pH u - collapseRayMap M pH u0) / (u - u0)
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hfac]
    have hdp0_lim : Tendsto (collapseRayDeriv1 M pH) atBot (𝓝 1) :=
      (collapse_ray_map_derivatives_and_schwarzian hM pH u).2.2.2.2.2.1
    have hdp_pos : 0 < collapseRayDeriv1 M pH u := by
      unfold collapseRayDeriv1
      have hx := collapseX_pos hM pH u
      positivity
    have harg : Tendsto (fun u0 =>
        (collapseRayMap M pH u - collapseRayMap M pH u0) ^ 2 /
          ((u - u0) ^ 2 * collapseRayDeriv1 M pH u0 * collapseRayDeriv1 M pH u))
        atBot (𝓝 ((collapseRayDeriv1 M pH u)⁻¹)) := by
      have h1 : Tendsto (fun u0 =>
          ((collapseRayMap M pH u - collapseRayMap M pH u0) / (u - u0)) ^ 2 /
            (collapseRayDeriv1 M pH u0 * collapseRayDeriv1 M pH u))
          atBot (𝓝 (1 ^ 2 / (1 * collapseRayDeriv1 M pH u))) :=
        (hratio.pow 2).div (hdp0_lim.mul tendsto_const_nhds) (by positivity)
      simp only [one_pow, one_mul, one_div] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot u] with u0 hu0
      have hu_ne : u - u0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu0)
      field_simp [hu_ne]
    have hlog := ((Real.continuousAt_log (inv_ne_zero hdp_pos.ne')).tendsto.comp harg).const_mul (c / 12)
    rw [Real.log_inv] at hlog
    convert hlog using 2
    unfold collapseRadiationEntropy; ring
  have hS1 : ∀ u : ℝ, HasDerivAt (collapseRadiationEntropy M c pH)
      (collapseRadiationEntropyDeriv M c pH u) u ∧ 0 < collapseRadiationEntropyDeriv M c pH u := by
    intro u
    have hx := collapseX_pos hM pH u
    have h1x : 0 < 1 + collapseX M pH u := by linarith
    have hp1_ne : collapseRayDeriv1 M pH u ≠ 0 := by
      unfold collapseRayDeriv1; exact div_ne_zero hx.ne' h1x.ne'
    have hd := ((collapse_ray_map_derivatives_and_schwarzian hM pH u).2.1.log hp1_ne).const_mul
      (-(c / 12))
    refine ⟨?_, by unfold collapseRadiationEntropyDeriv; positivity⟩
    convert hd using 1
    unfold collapseRadiationEntropyDeriv collapseRayDeriv1 collapseRayDeriv2
    field_simp [hM.ne', hx.ne', h1x.ne']
    ring
  have hS2 : ∀ u : ℝ, HasDerivAt (collapseRadiationEntropyDeriv M c pH)
      (collapseRadiationEntropyDeriv2 M c pH u) u ∧ 0 < collapseRadiationEntropyDeriv2 M c pH u := by
    intro u
    set x := collapseX M pH u
    have hx : 0 < x := collapseX_pos hM pH u
    have h1x : 0 < 1 + x := by linarith
    have hdx := hasDerivAt_collapseX hM pH u
    have h1dx : HasDerivAt (fun t : ℝ => 1 + collapseX M pH t) (-x / (4 * M * (1 + x))) u := by
      simpa [x] using hdx.const_add 1
    have hpow : HasDerivAt (fun t : ℝ => (1 + collapseX M pH t) ^ 2)
        ((2 : ℕ) * (1 + x) ^ (2 - 1) * (-x / (4 * M * (1 + x)))) u :=
      h1dx.fun_pow 2
    have hden : HasDerivAt (fun t : ℝ => 48 * M * (1 + collapseX M pH t) ^ 2)
        (48 * M * ((2 : ℕ) * (1 + x) ^ (2 - 1) * (-x / (4 * M * (1 + x))))) u :=
      hpow.const_mul (48 * M)
    have hden_ne : (48 * M * (1 + x) ^ 2 : ℝ) ≠ 0 := by positivity
    have hd := (hasDerivAt_const u c).fun_div hden hden_ne
    refine ⟨?_, by unfold collapseRadiationEntropyDeriv2; positivity⟩
    refine hd.congr_deriv ?_
    unfold collapseRadiationEntropyDeriv2
    dsimp [x]
    field_simp [hM.ne', h1x.ne']
    ring
  have hmono : StrictMono (collapseRadiationEntropy M c pH) :=
    strictMono_of_deriv_pos fun u => by
      rw [(hS1 u).1.deriv]; exact (hS1 u).2
  have hbot : Tendsto (collapseRadiationEntropy M c pH) atBot (𝓝 0) := by
    have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp
      (collapse_ray_map_derivatives_and_schwarzian hM pH 0).2.2.2.2.2.1).const_mul (-(c / 12))
    rw [Real.log_one, mul_zero] at h1
    refine h1.congr fun u => ?_
    simp only [Function.comp_apply, collapseRadiationEntropy]
  have hasymp : Tendsto (fun u => collapseRadiationEntropy M c pH u - c * (u - pH) / (48 * M))
      atTop (𝓝 0) := by
    have hx0 := collapseX_tendsto_zero hM pH
    have h1x_lim : Tendsto (fun u => 1 + collapseX M pH u) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hx0
    have hlim : Tendsto (fun u => (c / 12) * (Real.log (1 + collapseX M pH u) + collapseX M pH u))
        atTop (𝓝 ((c / 12) * (Real.log 1 + 0))) :=
      tendsto_const_nhds.mul (((Real.continuousAt_log one_ne_zero).tendsto.comp h1x_lim).add hx0)
    simp only [Real.log_one, add_zero, mul_zero] at hlim
    refine hlim.congr fun u => ?_
    rw [hS_form u]
    have hx := collapseX_pos hM pH u
    have h1x : 0 < 1 + collapseX M pH u := by linarith
    have hu_eq : u - pH = -4 * M * (collapseX M pH u + Real.log (collapseX M pH u)) := by
      have := collapseRetarded_collapseX hM pH u
      unfold collapseRetarded at this; linarith
    rw [Real.log_div h1x.ne' hx.ne', hu_eq]
    field_simp [hM.ne']
    ring
  have htop : Tendsto (collapseRadiationEntropy M c pH) atTop atTop := by
    have hlin : Tendsto (fun u : ℝ => c * (u - pH) / (48 * M)) atTop atTop := by
      have hpos : 0 < c / (48 * M) := by positivity
      have h1 := Filter.Tendsto.const_mul_atTop hpos
        (tendsto_atTop_add_const_right atTop (-pH) tendsto_id)
      refine h1.congr fun u => ?_; show (c / (48 * M)) * (u + -pH) = _; ring
    have hsum := Filter.Tendsto.add_atTop hasymp hlin
    refine hsum.congr fun u => ?_; ring
  have hno_max : ∀ u_max : ℝ, ∃ u : ℝ, u_max < u ∧
      collapseRadiationEntropy M c pH u_max < collapseRadiationEntropy M c pH u :=
    fun u_max => ⟨u_max + 1, by linarith, hmono (by linarith)⟩
  have hunbdd : ∀ B : ℝ, ∃ u : ℝ, B < collapseRadiationEntropy M c pH u := fun B =>
    (htop.eventually (Filter.eventually_gt_atTop B)).exists
  exact ⟨hremove, hS_form, hS1, hS2, hmono, hbot, hasymp, htop, hno_max, hunbdd⟩

/-! ### Section 4: Local Entropy–Flux Identity, Convexity Obstruction, and Missed Incoming Algebra -/

/-- Theorem 10 (local entropy–flux identity and general convexity no-Page-return obstruction):
1. On the collapse ray map, `F(u) = (1 / (2 π)) * (S_rad''(u) + (6 / c) * (S_rad'(u))^2)`.
2. For ANY `C^2` function `S : ℝ → ℝ` with `q(u) = exp(6 S(u) / c)`,
   `q''(u) = (12 π / c) * ((1 / (2 π)) * (S''(u) + (6 / c) * (S'(u))^2)) * q(u)`.
   Consequently, if `F(u) := (1 / (2 π)) * (S''(u) + (6 / c) * (S'(u))^2) ≥ 0` everywhere, `S` is
   bounded above (`S(u) ≤ B`), and `S'(u) → 0` at BOTH `-∞` and `+∞`, then `S` is constant. -/
theorem collapse_local_entropy_flux_and_convexity_obstruction {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (pH : ℝ) :
    (∀ u : ℝ, collapseFlux M c pH u =
      (1 / (2 * Real.pi)) *
        (collapseRadiationEntropyDeriv2 M c pH u +
          (6 / c) * (collapseRadiationEntropyDeriv M c pH u) ^ 2)) ∧
    (∀ (S S1 S2 : ℝ → ℝ),
      (∀ u, HasDerivAt S (S1 u) u) →
      (∀ u, HasDerivAt S1 (S2 u) u) →
      (∀ u, 0 ≤ S2 u + (6 / c) * (S1 u) ^ 2) →
      (∃ B : ℝ, ∀ u, S u ≤ B) →
      Tendsto S1 atBot (𝓝 0) →
      Tendsto S1 atTop (𝓝 0) →
      ∀ u v : ℝ, S u = S v) := by
  have hlocal : ∀ u : ℝ, collapseFlux M c pH u =
      (1 / (2 * Real.pi)) *
        (collapseRadiationEntropyDeriv2 M c pH u +
          (6 / c) * (collapseRadiationEntropyDeriv M c pH u) ^ 2) := by
    intro u
    rw [(collapse_outgoing_flux_and_energy hM hc pH).2.1 u |>.1]
    unfold collapseRadiationEntropyDeriv collapseRadiationEntropyDeriv2
    have h1x : 0 < 1 + collapseX M pH u := by linarith [collapseX_pos hM pH u]
    field_simp [Real.pi_ne_zero, hM.ne', hc.ne', h1x.ne']
    ring
  have hconv : ∀ (S S1 S2 : ℝ → ℝ),
      (∀ u, HasDerivAt S (S1 u) u) →
      (∀ u, HasDerivAt S1 (S2 u) u) →
      (∀ u, 0 ≤ S2 u + (6 / c) * (S1 u) ^ 2) →
      (∃ B : ℝ, ∀ u, S u ≤ B) →
      Tendsto S1 atBot (𝓝 0) →
      Tendsto S1 atTop (𝓝 0) →
      ∀ u v : ℝ, S u = S v := by
    intro S S1 S2 hS hS1 hF ⟨B, hB⟩ hbot htop
    let q : ℝ → ℝ := fun u => Real.exp ((6 / c) * S u)
    let q1 : ℝ → ℝ := fun u => (6 / c) * S1 u * q u
    let q2 : ℝ → ℝ := fun u => (6 / c) * (S2 u + (6 / c) * (S1 u) ^ 2) * q u
    have hq_deriv : ∀ u, HasDerivAt q (q1 u) u := fun u => by
      have h := ((hS u).const_mul (6 / c)).exp
      convert h using 1
      dsimp [q, q1]; ring
    have hq1_deriv : ∀ u, HasDerivAt q1 (q2 u) u := fun u => by
      have h := ((hS1 u).const_mul (6 / c)).mul (hq_deriv u)
      convert h using 1
      dsimp [q1, q2]; ring
    have hq1_mono : Monotone q1 :=
      monotone_of_deriv_nonneg (fun u => (hq1_deriv u).differentiableAt) fun u => by
        rw [(hq1_deriv u).deriv]
        have hqpos : 0 < q u := Real.exp_pos _
        have hFu := hF u
        dsimp [q2]; positivity
    have hq_le : ∀ u, q u ≤ Real.exp ((6 / c) * B) := fun u => by
      dsimp [q]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hB u) (by positivity))
    have hq1_bot : Tendsto q1 atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun u => ((6 / c) * Real.exp ((6 / c) * B)) * ‖S1 u‖) atBot (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hbot).const_mul
          ((6 / c) * Real.exp ((6 / c) * B))
      refine squeeze_zero_norm' (Eventually.of_forall fun u => ?_) hdom
      show ‖‖q1 u‖‖ ≤ (6 / c) * Real.exp ((6 / c) * B) * ‖S1 u‖
      rw [norm_norm]
      dsimp [q1]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 6 / c), abs_of_nonneg (Real.exp_pos _).le]
      have h1 : (6 / c) * |S1 u| * q u ≤ (6 / c) * |S1 u| * Real.exp ((6 / c) * B) :=
        mul_le_mul_of_nonneg_left (hq_le u) (by positivity)
      linarith
    have hq1_top : Tendsto q1 atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun u => ((6 / c) * Real.exp ((6 / c) * B)) * ‖S1 u‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp htop).const_mul
          ((6 / c) * Real.exp ((6 / c) * B))
      refine squeeze_zero_norm' (Eventually.of_forall fun u => ?_) hdom
      show ‖‖q1 u‖‖ ≤ (6 / c) * Real.exp ((6 / c) * B) * ‖S1 u‖
      rw [norm_norm]
      dsimp [q1]
      rw [abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 6 / c), abs_of_nonneg (Real.exp_pos _).le]
      have h1 : (6 / c) * |S1 u| * q u ≤ (6 / c) * |S1 u| * Real.exp ((6 / c) * B) :=
        mul_le_mul_of_nonneg_left (hq_le u) (by positivity)
      linarith
    have hq1_zero : ∀ u, q1 u = 0 := by
      intro u
      have hge : 0 ≤ q1 u :=
        le_of_tendsto hq1_bot ((Filter.eventually_le_atBot u).mono fun w hw => hq1_mono hw)
      have hle : q1 u ≤ 0 :=
        ge_of_tendsto hq1_top ((Filter.eventually_ge_atTop u).mono fun w hw => hq1_mono hw)
      linarith
    have hS1_zero : ∀ u, S1 u = 0 := fun u => by
      have h0 := hq1_zero u
      dsimp [q1] at h0
      have hqpos : q u ≠ 0 := (Real.exp_pos _).ne'
      have h6c : (6 / c : ℝ) ≠ 0 := by positivity
      have := mul_eq_zero.mp h0
      rcases this with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left h6c
      · exact absurd h2 hqpos
    intro u v
    exact is_const_of_deriv_eq_zero (fun t => (hS t).differentiableAt)
      (fun t => by rw [(hS t).deriv]; exact hS1_zero t) u v
  exact ⟨hlocal, hconv⟩

/-- First compactly supported `C^2` test function on `[pH + 1, pH + 2]`, vanishing outside it. -/
def missedTest1 (pH x : ℝ) : ℝ :=
  if pH + 1 ≤ x ∧ x ≤ pH + 2 then (x - (pH + 1)) ^ 3 * (1 - (x - (pH + 1))) ^ 3 else 0

/-- Second compactly supported test function `f_2 = f_1'` on `[pH + 1, pH + 2]`. -/
def missedTest2 (pH x : ℝ) : ℝ :=
  if pH + 1 ≤ x ∧ x ≤ pH + 2 then
    3 * (x - (pH + 1)) ^ 2 * (1 - (x - (pH + 1))) ^ 2 * (1 - 2 * (x - (pH + 1)))
  else 0

/-- Derivative `f_2'` of `missedTest2` on `[pH + 1, pH + 2]`. -/
def missedTest2Deriv (pH x : ℝ) : ℝ :=
  if pH + 1 ≤ x ∧ x ≤ pH + 2 then
    6 * (x - (pH + 1)) * (1 - (x - (pH + 1))) *
      (1 - 5 * (x - (pH + 1)) + 5 * (x - (pH + 1)) ^ 2)
  else 0

/-- Chiral symplectic form `σ(f, g') = ∫_ℝ f(x) g'(x) dx` between a test `f` and derivative `g'`. -/
def chiralSymplectic (f g' : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, f x * g' x

/-- Theorem 11 (`prop:collapse` missed incoming Weyl algebra above `pH`):
for every `pH : ℝ`:
1. `missedTest1 pH`, `missedTest2 pH`, and `missedTest2Deriv pH` vanish identically on `Iio pH`
   (in fact outside `[pH + 1, pH + 2]`), and `HasDerivAt (missedTest1 pH) (missedTest2 pH x) x`
   and `HasDerivAt (missedTest2 pH) (missedTest2Deriv pH x) x` hold at EVERY `x : ℝ`.
2. Their exact symplectic pairing is `chiralSymplectic (missedTest1 pH) (missedTest2Deriv pH) = -1 / 770 ≠ 0`.
3. Every outgoing pullback `g` supported in `Iio pH` (the exact range of `collapseRayMap M pH`)
   has ZERO symplectic pairing with both `missedTest1 pH` and `missedTest2 pH`.
4. With `α = -770 * Real.pi`, the Weyl commutation phase `Complex.exp (Complex.I * σ(α f_1, f_2'))`
   equals `-1 ≠ 1` on the missed incoming pair, while `Complex.exp (Complex.I * σ(α f_1, g')) = 1`
   for EVERY outgoing pullback `g'` supported in `Iio pH`. -/
theorem collapse_missed_incoming_weyl_algebra (pH : ℝ) :
    (∀ x : ℝ, x < pH → missedTest1 pH x = 0 ∧ missedTest2 pH x = 0 ∧ missedTest2Deriv pH x = 0) ∧
    (∀ x : ℝ, HasDerivAt (missedTest1 pH) (missedTest2 pH x) x) ∧
    (∀ x : ℝ, HasDerivAt (missedTest2 pH) (missedTest2Deriv pH x) x) ∧
    chiralSymplectic (missedTest1 pH) (missedTest2Deriv pH) = -(1 / 770 : ℝ) ∧
    (∀ g' : ℝ → ℝ, (∀ x, pH ≤ x → g' x = 0) →
      chiralSymplectic (missedTest1 pH) g' = 0 ∧
      chiralSymplectic (missedTest2 pH) g' = 0) ∧
    Complex.exp (Complex.I * (chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
      (missedTest2Deriv pH) : ℂ)) = -1 ∧
    (∀ g' : ℝ → ℝ, (∀ x, pH ≤ x → g' x = 0) →
      Complex.exp (Complex.I * (chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
        g' : ℂ)) = 1) := by
  have hvan : ∀ x : ℝ, x < pH →
      missedTest1 pH x = 0 ∧ missedTest2 pH x = 0 ∧ missedTest2Deriv pH x = 0 := by
    intro x hx
    have hnot : ¬ (pH + 1 ≤ x ∧ x ≤ pH + 2) := fun h => by linarith
    simp [missedTest1, missedTest2, missedTest2Deriv, hnot]
  -- Smooth piecewise helper for polynomial vanishing to order ≥ 2 at endpoints
  let P1 : ℝ → ℝ := fun x => (x - (pH + 1)) ^ 3 * (1 - (x - (pH + 1))) ^ 3
  let P2 : ℝ → ℝ := fun x =>
    3 * (x - (pH + 1)) ^ 2 * (1 - (x - (pH + 1))) ^ 2 * (1 - 2 * (x - (pH + 1)))
  let P3 : ℝ → ℝ := fun x =>
    6 * (x - (pH + 1)) * (1 - (x - (pH + 1))) *
      (1 - 5 * (x - (pH + 1)) + 5 * (x - (pH + 1)) ^ 2)
  have hP1_deriv : ∀ x : ℝ, HasDerivAt P1 (P2 x) x := by
    intro x
    have ht : HasDerivAt (fun y : ℝ => y - (pH + 1)) 1 x := (hasDerivAt_id x).sub_const _
    have h1 : HasDerivAt (fun y : ℝ => (y - (pH + 1)) ^ 3) (3 * (x - (pH + 1)) ^ 2 * 1) x := by
      simpa using ht.fun_pow 3
    have h2 : HasDerivAt (fun y : ℝ => (1 - (y - (pH + 1))) ^ 3)
        (3 * (1 - (x - (pH + 1))) ^ 2 * (-1)) x := by
      simpa using (ht.const_sub 1).fun_pow 3
    refine (h1.mul h2).congr_deriv ?_
    dsimp [P2]; ring
  have hP2_deriv : ∀ x : ℝ, HasDerivAt P2 (P3 x) x := by
    intro x
    have ht : HasDerivAt (fun y : ℝ => y - (pH + 1)) 1 x := (hasDerivAt_id x).sub_const _
    have h1 : HasDerivAt (fun y : ℝ => 3 * (y - (pH + 1)) ^ 2) (6 * (x - (pH + 1))) x := by
      have := (ht.fun_pow 2).const_mul 3
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun y : ℝ => (1 - (y - (pH + 1))) ^ 2)
        (-2 * (1 - (x - (pH + 1)))) x := by
      have := (ht.const_sub 1).fun_pow 2
      refine this.congr_deriv ?_; ring
    have h3 : HasDerivAt (fun y : ℝ => 1 - 2 * (y - (pH + 1))) (-2) x := by
      have := (ht.const_mul 2).const_sub 1
      refine this.congr_deriv ?_; ring
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    dsimp [P3]; ring
  have hpiece_deriv : ∀ (f g : ℝ → ℝ) (F G : ℝ → ℝ),
      (∀ x, f x = if pH + 1 ≤ x ∧ x ≤ pH + 2 then F x else 0) →
      (∀ x, g x = if pH + 1 ≤ x ∧ x ≤ pH + 2 then G x else 0) →
      (∀ x, HasDerivAt F (G x) x) →
      F (pH + 1) = 0 → G (pH + 1) = 0 → F (pH + 2) = 0 → G (pH + 2) = 0 →
      ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro f g F G hf hg hFG hF1 hG1 hF2 hG2 x
    by_cases hlt1 : x < pH + 1
    · have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hlt1] with y hy
        rw [hf y, if_neg (fun h => by linarith)]
      have hgx : g x = 0 := by rw [hg x, if_neg (fun h => by linarith)]
      rw [hgx]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hgt2 : pH + 2 < x
      · have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [eventually_gt_nhds hgt2] with y hy
          rw [hf y, if_neg (fun h => by linarith)]
        have hgx : g x = 0 := by rw [hg x, if_neg (fun h => by linarith)]
        rw [hgx]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · push_neg at hlt1 hgt2
        by_cases heq1 : x = pH + 1
        · subst heq1
          have hgx : g (pH + 1) = 0 := by rw [hg, if_pos ⟨le_rfl, by linarith⟩, hG1]
          rw [hgx]
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have hFslope := hasDerivAt_iff_tendsto_slope_zero.mp (hFG (pH + 1))
          rw [hF1, hG1] at hFslope
          have hleft : Tendsto (fun t : ℝ => t⁻¹ • (f (pH + 1 + t) - f (pH + 1))) (𝓝[<] 0) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht' : t < 0 := ht
            rw [hf (pH + 1 + t), if_neg (fun h => by linarith),
              hf (pH + 1), if_pos ⟨le_rfl, by linarith⟩, hF1, sub_self, smul_zero]
          have hright : Tendsto (fun t : ℝ => t⁻¹ • (f (pH + 1 + t) - f (pH + 1))) (𝓝[>] 0) (𝓝 0) := by
            refine (hFslope.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)).congr' ?_
            filter_upwards [self_mem_nhdsWithin,
              (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with
              t ht ht1
            have ht' : 0 < t := ht
            rw [hf (pH + 1 + t), if_pos ⟨by linarith, by linarith⟩,
              hf (pH + 1), if_pos ⟨le_rfl, by linarith⟩, hF1, sub_zero]
          rw [← nhdsLT_sup_nhdsGT]
          exact hleft.sup hright
        · by_cases heq2 : x = pH + 2
          · subst heq2
            have hgx : g (pH + 2) = 0 := by rw [hg, if_pos ⟨by linarith, le_rfl⟩, hG2]
            rw [hgx]
            rw [hasDerivAt_iff_tendsto_slope_zero]
            have hFslope := hasDerivAt_iff_tendsto_slope_zero.mp (hFG (pH + 2))
            rw [hF2, hG2] at hFslope
            have hright : Tendsto (fun t : ℝ => t⁻¹ • (f (pH + 2 + t) - f (pH + 2))) (𝓝[>] 0) (𝓝 0) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht
              have ht' : 0 < t := ht
              rw [hf (pH + 2 + t), if_neg (fun h => by linarith),
                hf (pH + 2), if_pos ⟨by linarith, le_rfl⟩, hF2, sub_self, smul_zero]
            have hleft : Tendsto (fun t : ℝ => t⁻¹ • (f (pH + 2 + t) - f (pH + 2))) (𝓝[<] 0) (𝓝 0) := by
              refine (hFslope.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_lt ht)).congr' ?_
              filter_upwards [self_mem_nhdsWithin,
                (eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds] with
                t ht ht1
              have ht' : t < 0 := ht
              rw [hf (pH + 2 + t), if_pos ⟨by linarith, by linarith⟩,
                hf (pH + 2), if_pos ⟨by linarith, le_rfl⟩, hF2, sub_zero]
            rw [← nhdsLT_sup_nhdsGT]
            exact hleft.sup hright
          · have hgt1 : pH + 1 < x := lt_of_le_of_ne hlt1 (Ne.symm heq1)
            have hlt2 : x < pH + 2 := lt_of_le_of_ne hgt2 heq2
            have hev : f =ᶠ[𝓝 x] F := by
              filter_upwards [eventually_gt_nhds hgt1, eventually_lt_nhds hlt2] with y hy1 hy2
              rw [hf y, if_pos ⟨hy1.le, hy2.le⟩]
            have hgx : g x = G x := by rw [hg x, if_pos ⟨hlt1, hgt2⟩]
            rw [hgx]
            exact (hFG x).congr_of_eventuallyEq hev
  have hd1 : ∀ x : ℝ, HasDerivAt (missedTest1 pH) (missedTest2 pH x) x :=
    hpiece_deriv (missedTest1 pH) (missedTest2 pH) P1 P2 (fun _ => rfl) (fun _ => rfl) hP1_deriv
      (by dsimp [P1]; norm_num) (by dsimp [P2]; norm_num)
      (by dsimp [P1]; norm_num) (by dsimp [P2]; norm_num)
  have hd2 : ∀ x : ℝ, HasDerivAt (missedTest2 pH) (missedTest2Deriv pH x) x :=
    hpiece_deriv (missedTest2 pH) (missedTest2Deriv pH) P2 P3 (fun _ => rfl) (fun _ => rfl) hP2_deriv
      (by dsimp [P2]; norm_num) (by dsimp [P3]; norm_num)
      (by dsimp [P2]; norm_num) (by dsimp [P3]; norm_num)
  have hpair : chiralSymplectic (missedTest1 pH) (missedTest2Deriv pH) = -(1 / 770 : ℝ) := by
    unfold chiralSymplectic
    have hsupp : (fun x : ℝ => missedTest1 pH x * missedTest2Deriv pH x) =
        (Icc (pH + 1) (pH + 2)).indicator (fun x => P1 x * P3 x) := by
      ext x
      by_cases hx : x ∈ Icc (pH + 1) (pH + 2)
      · rw [Set.indicator_of_mem hx]
        simp [missedTest1, missedTest2Deriv, P1, P3, hx.1, hx.2]
      · rw [Set.indicator_of_notMem hx]
        have hnot : ¬ (pH + 1 ≤ x ∧ x ≤ pH + 2) := hx
        simp [missedTest1, missedTest2Deriv, hnot]
    rw [hsupp, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show pH + 1 ≤ pH + 2 by linarith)]
    -- Shift variable t = x - (pH + 1) on [0, 1]
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ => (t ^ 3 * (1 - t) ^ 3) * (6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)))
      (pH + 1) (a := pH + 1) (b := pH + 2)
    simp only [sub_self, show pH + 2 - (pH + 1) = 1 by ring] at hshift
    change (∫ x in (pH + 1)..(pH + 2),
      (fun t : ℝ => (t ^ 3 * (1 - t) ^ 3) * (6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)))
        (x - (pH + 1))) = -(1 / 770 : ℝ)
    rw [hshift]
    -- Explicit polynomial antiderivative on [0, 1]
    -- Integrand: 6 t^4 (1-t)^4 (1 - 5t + 5t^2)
    -- = 6 t^4 - 54 t^5 + 186 t^6 - 324 t^7 + 306 t^8 - 150 t^9 + 30 t^10
    let A : ℝ → ℝ := fun t =>
      (6 / 5 : ℝ) * t ^ 5 - 9 * t ^ 6 + (186 / 7 : ℝ) * t ^ 7 - (81 / 2 : ℝ) * t ^ 8 +
        34 * t ^ 9 - 15 * t ^ 10 + (30 / 11 : ℝ) * t ^ 11
    have hA_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt A ((t ^ 3 * (1 - t) ^ 3) * (6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (6 / 5 : ℝ) * s ^ 5) (6 * t ^ 4) t := by
        have := ((hasDerivAt_id t).fun_pow 5).const_mul (6 / 5 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h2 : HasDerivAt (fun s : ℝ => (9 : ℝ) * s ^ 6) (54 * t ^ 5) t := by
        have := ((hasDerivAt_id t).fun_pow 6).const_mul (9 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h3 : HasDerivAt (fun s : ℝ => (186 / 7 : ℝ) * s ^ 7) (186 * t ^ 6) t := by
        have := ((hasDerivAt_id t).fun_pow 7).const_mul (186 / 7 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h4 : HasDerivAt (fun s : ℝ => (81 / 2 : ℝ) * s ^ 8) (324 * t ^ 7) t := by
        have := ((hasDerivAt_id t).fun_pow 8).const_mul (81 / 2 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h5 : HasDerivAt (fun s : ℝ => (34 : ℝ) * s ^ 9) (306 * t ^ 8) t := by
        have := ((hasDerivAt_id t).fun_pow 9).const_mul (34 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h6 : HasDerivAt (fun s : ℝ => (15 : ℝ) * s ^ 10) (150 * t ^ 9) t := by
        have := ((hasDerivAt_id t).fun_pow 10).const_mul (15 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      have h7 : HasDerivAt (fun s : ℝ => (30 / 11 : ℝ) * s ^ 11) (30 * t ^ 10) t := by
        have := ((hasDerivAt_id t).fun_pow 11).const_mul (30 / 11 : ℝ)
        refine this.congr_deriv ?_; simp only [id_eq]; ring
      refine ((((((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_add h5).fun_sub h6).fun_add h7).congr_deriv ?_
      ring
    have hcont : Continuous (fun t : ℝ =>
        (t ^ 3 * (1 - t) ^ 3) * (6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA_deriv (hcont.intervalIntegrable 0 1)]
    dsimp [A]
    norm_num
  have hzero_out : ∀ g' : ℝ → ℝ, (∀ x, pH ≤ x → g' x = 0) →
      chiralSymplectic (missedTest1 pH) g' = 0 ∧ chiralSymplectic (missedTest2 pH) g' = 0 := by
    intro g' hg'
    constructor
    · unfold chiralSymplectic
      have hz : (fun x : ℝ => missedTest1 pH x * g' x) = fun _ => 0 := by
        ext x
        by_cases hx : x < pH
        · rw [(hvan x hx).1, zero_mul]
        · push_neg at hx; rw [hg' x hx, mul_zero]
      rw [hz, integral_zero]
    · unfold chiralSymplectic
      have hz : (fun x : ℝ => missedTest2 pH x * g' x) = fun _ => 0 := by
        ext x
        by_cases hx : x < pH
        · rw [(hvan x hx).2.1, zero_mul]
        · push_neg at hx; rw [hg' x hx, mul_zero]
      rw [hz, integral_zero]
  have hweyl_nontriv : Complex.exp (Complex.I *
      (chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
        (missedTest2Deriv pH) : ℂ)) = -1 := by
    have hlin : chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
        (missedTest2Deriv pH) = Real.pi := by
      unfold chiralSymplectic
      have hrew : (fun x => (-770 * Real.pi) * missedTest1 pH x * missedTest2Deriv pH x) =
          fun x => (-770 * Real.pi) * (missedTest1 pH x * missedTest2Deriv pH x) := by
        ext x; ring
      rw [hrew, integral_const_mul]
      change (-770 * Real.pi) * chiralSymplectic (missedTest1 pH) (missedTest2Deriv pH) = Real.pi
      rw [hpair]; ring
    rw [hlin, mul_comm, Complex.exp_pi_mul_I]
  have hweyl_triv : ∀ g' : ℝ → ℝ, (∀ x, pH ≤ x → g' x = 0) →
      Complex.exp (Complex.I * (chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
        g' : ℂ)) = 1 := by
    intro g' hg'
    have hlin : chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x) g' = 0 := by
      unfold chiralSymplectic
      have hrew : (fun x => (-770 * Real.pi) * missedTest1 pH x * g' x) =
          fun x => (-770 * Real.pi) * (missedTest1 pH x * g' x) := by
        ext x; ring
      rw [hrew, integral_const_mul]
      change (-770 * Real.pi) * chiralSymplectic (missedTest1 pH) g' = 0
      rw [(hzero_out g' hg').1, mul_zero]
    rw [hlin]
    simp
  exact ⟨hvan, hd1, hd2, hpair, hzero_out, hweyl_nontriv, hweyl_triv⟩

/-- Theorem 12 (`prop:collapse` master return on one shared fixed-mass collapse ray map):
bundles all four conclusions of `prop:collapse` (`app_o.tex:792`, `app_j.tex:21-70`) on the single
shared `(M, c, pH)` ray map:
1. Exact ray-map monotonicity and range `(-∞, pH)`.
2. Regulated continuum chiral vacuum modular-spectrum Rényi/von Neumann identification (`c = 1`),
   order-one replica derivative, instantiated independent two-gap regulated subtraction limit on
   `collapseRayMap M pH` yielding `collapseIntervalEntropy`, early-endpoint `u0 → -∞` removal to
   `S_rad(u)` with `S_rad(-∞) = 0`, strict unbounded growth of `S_rad(u)`, and no finite Page maximum.
3. Point-split positive-frequency vacuum current flux limit `F(u) > 0`, local entropy–flux identity,
   and cumulative emitted energy `E_out(u)` with `E_out(-∞) = 0` and `E_out(+∞) = +∞`.
4. Nontrivial incoming Weyl algebra above `pH` (conjugation phase `-1 ≠ 1`) commuting with every
   outgoing pullback supported on `(-∞, pH) = range (collapseRayMap M pH)`. -/
theorem conformal_collapse_master_return {M c : ℝ} (hM : 0 < M) (hc : 0 < c) (pH : ℝ) :
    StrictMono (collapseRayMap M pH) ∧
    range (collapseRayMap M pH) = Iio pH ∧
    ((∀ n : ℝ, 0 < n →
      (1 / (4 * Real.pi ^ 2)) *
        (∫ u : ℝ, Real.log (fermiDirac u ^ n + (1 - fermiDirac u) ^ n)) =
          -chiralTwistWeight 1 n) ∧
     (1 / (4 * Real.pi ^ 2)) * (∫ u : ℝ, binaryEntropy (fermiDirac u)) = 1 / 12 ∧
     HasDerivAt (fun n : ℝ => -chiralTwistWeight c n) (-(c / 12)) 1) ∧
    (∀ {u0 u : ℝ}, u0 < u →
      Tendsto (fun pδ : ℝ × ℝ =>
        (c / 12) *
          (mobiusRegLen (collapseRayMap M pH u0) (collapseRayMap M pH u)
            (collapseRayMap M pH (u0 + pδ.1) - collapseRayMap M pH u0)
            (collapseRayMap M pH u - collapseRayMap M pH (u - pδ.2)) -
          mobiusRegLen u0 u pδ.1 pδ.2))
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)))
        (𝓝 (collapseIntervalEntropy M c pH u0 u))) ∧
    (∀ u : ℝ, Tendsto (fun u0 => collapseIntervalEntropy M c pH u0 u) atBot
      (𝓝 (collapseRadiationEntropy M c pH u))) ∧
    Tendsto (collapseRadiationEntropy M c pH) atBot (𝓝 0) ∧
    StrictMono (collapseRadiationEntropy M c pH) ∧
    (∀ u_max : ℝ, ∃ u : ℝ, u_max < u ∧
      collapseRadiationEntropy M c pH u_max < collapseRadiationEntropy M c pH u) ∧
    Tendsto (collapseRadiationEntropy M c pH) atTop atTop ∧
    (∀ u : ℝ, Tendsto (fun h : ℝ =>
      -(c / (4 * Real.pi)) *
        (collapseRayDeriv1 M pH u * collapseRayDeriv1 M pH (u + h) /
          (collapseRayMap M pH (u + h) - collapseRayMap M pH u) ^ 2 - 1 / h ^ 2))
      (𝓝[≠] 0) (𝓝 (collapseFlux M c pH u))) ∧
    (∀ u : ℝ, HasDerivAt (collapseEnergy M c pH) (collapseFlux M c pH u) u ∧
      0 < collapseFlux M c pH u) ∧
    Tendsto (collapseEnergy M c pH) atBot (𝓝 0) ∧
    Tendsto (collapseEnergy M c pH) atTop atTop ∧
    (∀ u : ℝ, collapseFlux M c pH u =
      (1 / (2 * Real.pi)) *
        (collapseRadiationEntropyDeriv2 M c pH u +
          (6 / c) * (collapseRadiationEntropyDeriv M c pH u) ^ 2)) ∧
    Complex.exp (Complex.I * (chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
      (missedTest2Deriv pH) : ℂ)) = -1 ∧
    (∀ g' : ℝ → ℝ, (∀ x, pH ≤ x → g' x = 0) →
      Complex.exp (Complex.I * (chiralSymplectic (fun x => (-770 * Real.pi) * missedTest1 pH x)
        g' : ℂ)) = 1) := by
  have h1 := collapse_ray_map_bijection hM pH
  have h5 := collapse_outgoing_flux_and_energy hM hc pH
  have h6 := chiral_modular_renyi_and_vn_integrals
  have h9 := collapse_radiation_entropy_no_page_maximum hM hc pH
  have h10 := collapse_local_entropy_flux_and_convexity_obstruction hM hc pH
  have h11 := collapse_missed_incoming_weyl_algebra pH
  have h8_inst : ∀ {u0 u : ℝ}, u0 < u →
      Tendsto (fun pδ : ℝ × ℝ =>
        (c / 12) *
          (mobiusRegLen (collapseRayMap M pH u0) (collapseRayMap M pH u)
            (collapseRayMap M pH (u0 + pδ.1) - collapseRayMap M pH u0)
            (collapseRayMap M pH u - collapseRayMap M pH (u - pδ.2)) -
          mobiusRegLen u0 u pδ.1 pδ.2))
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)))
        (𝓝 (collapseIntervalEntropy M c pH u0 u)) := by
    intro u0 u hu
    have hdp0 := (collapse_ray_map_derivatives_and_schwarzian hM pH u0).1
    have hdp1 := (collapse_ray_map_derivatives_and_schwarzian hM pH u).1
    have hdp0_pos : 0 < collapseRayDeriv1 M pH u0 := by
      unfold collapseRayDeriv1
      have hx := collapseX_pos hM pH u0
      positivity
    have hdp1_pos : 0 < collapseRayDeriv1 M pH u := by
      unfold collapseRayDeriv1
      have hx := collapseX_pos hM pH u
      positivity
    exact (regulated_interval_subtraction_limit (c := c) hu (h1.1 hu) hdp0 hdp1 hdp0_pos hdp1_pos).2.2.2
  exact ⟨h1.1, h1.2.1, ⟨fun _ hn => h6.1 hn, h6.2.1, h6.2.2 c⟩, h8_inst,
    h9.1, h9.2.2.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2.2.2.2.1, h9.2.2.2.2.2.2.2.1,
    h5.1, fun u => ⟨h5.2.2.1 u, (h5.2.1 u).2⟩, h5.2.2.2.2.1, h5.2.2.2.2.2.2,
    h10.1, h11.2.2.2.2.2.1, h11.2.2.2.2.2.2⟩

#print axioms collapse_ray_map_bijection
#print axioms collapse_ray_map_derivatives_and_schwarzian
#print axioms chiral_vacuum_current_positive_frequency_integral
#print axioms point_split_schwarzian_limit
#print axioms collapse_outgoing_flux_and_energy
#print axioms chiral_modular_renyi_and_vn_integrals
#print axioms chiral_uniformizing_schwarzian_twist_weight
#print axioms regulated_interval_subtraction_limit
#print axioms collapse_radiation_entropy_no_page_maximum
#print axioms collapse_local_entropy_flux_and_convexity_obstruction
#print axioms collapse_missed_incoming_weyl_algebra
#print axioms conformal_collapse_master_return

end SixBirdsBH.Singularity.ConformalCollapse
