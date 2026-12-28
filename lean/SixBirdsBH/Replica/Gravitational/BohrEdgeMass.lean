import SixBirdsBH.Replica.Gravitational.BohrBeyOrdered
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integrated edge asymptotics in the BEY coefficient-one chart. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrEdgeMass
open Asymptotics Filter Set MeasureTheory BohrThermalEmissionContinuumReturn
open scoped Topology Asymptotics

def mass (lam x : ℝ) := ∫ t in (0:ℝ)..x, bohrReflectedQDensity lam t

private theorem density_cont {lam : ℝ} (hl : 0 < lam) : Continuous (bohrReflectedQDensity lam) := by
  have hc : Continuous (bohrRawQDensity lam) :=
    ((bohr_raw_q_profile_smooth hl).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  unfold bohrReflectedQDensity
  exact (hc.comp (continuous_const.sub (continuous_id.div_const _))).div_const _

/-- Integrating the relative density error gains a full power of the
distance to the edge, with the explicit leading constant 2/3. -/
theorem mass_remainder_of_shape {ρ R : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hcont : Continuous ρ) (hR : (fun t => R t-1) =O[𝓝 (0:ℝ)] (fun t => t))
    (hρ : ∀ t ∈ Icc 0 B, ρ t = Real.sqrt t*R t) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧ ∀ x ∈ Icc 0 ε,
      |(∫ t in (0:ℝ)..x, ρ t) - (2/3)*x^(3/2:ℝ)| ≤ M * x^(5/2:ℝ) := by
  obtain ⟨K,hK⟩ := hR.bound
  have hk : ∀ᶠ t : ℝ in 𝓝 0, |R t - 1| ≤ K * |t| := by
    simpa only [Real.norm_eq_abs] using hK
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp hk
  let δ := min (ε/2) (B)
  have hδ : 0 < δ := lt_min (half_pos hε) hB
  refine ⟨δ,|K| * (2/5),hδ,by positivity,?_⟩
  intro x hx
  have hI := (hcont.sub Real.continuous_sqrt).intervalIntegrable (μ:=volume) 0 x
  have hm (t : ℝ) (ht : t ∈ Icc 0 x) :
      |ρ t - Real.sqrt t| ≤ |K| * t^(3/2:ℝ) := by
    have htb : t ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact (ht.2.trans (hx.2.trans (min_le_left _ _))).trans_lt (by linarith)
    have hrt := hball t htb
    rw [abs_of_nonneg ht.1] at hrt
    rw [hρ t ⟨ht.1,ht.2.trans (hx.2.trans (min_le_right _ _))⟩,
      ← mul_sub_one,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ Real.sqrt t * (|K| * t) :=
           mul_le_mul_of_nonneg_left (hrt.trans (mul_le_mul_of_nonneg_right (le_abs_self K) ht.1))
             (Real.sqrt_nonneg t)
         _ = _ := by
           rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2+1 by norm_num,
             Real.rpow_add' ht.1 (by norm_num : (1/2+1:ℝ) ≠ 0), Real.rpow_one]
           ring
  have hlead : (∫ t in (0:ℝ)..x, Real.sqrt t) = (2/3)*x^(3/2:ℝ) := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
    norm_num
    ring
  rw [← hlead, ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (Real.continuous_sqrt.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
  have hP : Continuous (fun t : ℝ => |K| * t^(3/2:ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  calc _ ≤ ∫ t in (0:ℝ)..x, |K| * t^(3/2:ℝ) :=
         intervalIntegral.integral_mono_on hx.1 hI.abs (hP.intervalIntegrable _ _) hm
       _ = _ := by
         rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 3/2))]
         norm_num
         ring


theorem mass_remainder {lam : ℝ} (hl : 0 < lam) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧ ∀ x ∈ Icc 0 ε,
      |mass lam x - (2/3)*x^(3/2:ℝ)| ≤ M * x^(5/2:ℝ) := by
  obtain ⟨hs,R,hR,hρ⟩ := bohr_raw_q_reflected_edge hl
  exact mass_remainder_of_shape (by linarith [mul_pos (bohr_raw_radius_lt_wall hl).1 hs])
    (density_cont hl) hR hρ

/-- For any fixed positive rank, the exact reflected quantiles have the
endpoint shift used to undo the centering in BEY (2.9). -/
theorem fixed_rank_center_of_shape {ρ R : ℝ → ℝ} {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hcont : Continuous ρ) (hp : ∀ x ∈ Ioo 0 L, 0 < ρ x)
    (hR : (fun t => R t-1) =O[𝓝 (0:ℝ)] (fun t => t))
    (hρ : ∀ t ∈ Icc 0 L, ρ t = Real.sqrt t*R t)
    (D : ℕ → ℕ) (hD : Tendsto D atTop atTop) (γ : ℕ → ℝ)
    (hγ : ∀ᶠ n in atTop, γ n ∈ Icc 0 L ∧ (∫ t in (0:ℝ)..γ n, ρ t) = k/(D n:ℝ)) :
    Tendsto (fun n => (D n:ℝ)^(2/3:ℝ)*γ n) atTop (𝓝 ((3*k/2)^(2/3:ℝ))) := by
  let m (x : ℝ) := ∫ t in (0:ℝ)..x, ρ t
  change ∀ᶠ n in atTop, γ n ∈ Icc 0 L ∧ m (γ n) = k/(D n:ℝ) at hγ
  have hc := hcont.intervalIntegrable (μ:=volume)
  have hmono : StrictMonoOn (m) (Icc 0 L) := by
    intro x hx y hy hxy
    apply sub_pos.mp
    dsimp only [m]
    rw [intervalIntegral.integral_interval_sub_left (hc _ _) (hc _ _)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc _ _)
      (fun t ht => hp t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩) hxy
  have hzero : m 0 = 0 := by simp [m]
  have hsmall : Tendsto (fun n => k/(D n:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat k).comp hD
  have hgt : ∀ᶠ n in atTop, 0 < (D n:ℝ) := by
    filter_upwards [(tendsto_atTop.mp hD) 1] with n hn
    exact_mod_cast hn
  have hxpos : ∀ᶠ n in atTop, 0 < γ n := by
    filter_upwards [hγ,hgt] with n hn hDn
    have hc' : 0 < m (γ n) := hn.2 ▸ div_pos hk hDn
    by_contra! h
    rw [le_antisymm h hn.1.1,hzero] at hc'
    exact (lt_irrefl _ hc')
  have hxlim : Tendsto γ atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := min (ε/2) L
    have hd : 0 < d := lt_min (half_pos hε) hL
    have hdL : d ≤ L := min_le_right _ _
    have hm : 0 < m d := hzero ▸ hmono ⟨le_rfl,hL.le⟩ ⟨hd.le,hdL⟩ hd
    filter_upwards [hγ,hsmall.eventually_lt_const hm] with n hn hlt
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn.1.1]
    have hnd : γ n < d := by
      by_contra! hnd
      exact (not_le_of_gt (hn.2.trans_lt hlt)) (hmono.monotoneOn ⟨hd.le,hdL⟩ hn.1 hnd)
    exact hnd.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  obtain ⟨ε,M,hε,hM,he⟩ := mass_remainder_of_shape hL hcont hR hρ
  let K (n : ℕ) := m (γ n)/(γ n)^(3/2:ℝ)
  have hK : Tendsto K atTop (𝓝 (2/3)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hlim0 : Tendsto (fun n => M*γ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hxlim.const_mul M
    have hb := hlim0.eventually_lt_const hδ
    filter_upwards [hxpos,hxlim.eventually_lt_const hε,hb] with n hn hne hMn
    have hd : 0 < (γ n)^(3/2:ℝ) := Real.rpow_pos_of_pos hn _
    rw [Real.dist_eq,show K n - 2/3 = (m (γ n)-(2/3)*(γ n)^(3/2:ℝ))/(γ n)^(3/2:ℝ) by
      dsimp [K]; field_simp,abs_div,abs_of_pos hd]
    calc _ ≤ (M*(γ n)^(5/2:ℝ))/(γ n)^(3/2:ℝ) := div_le_div_of_nonneg_right (he _ ⟨hn.le,hne.le⟩) hd.le
         _ = M*γ n := by rw [mul_div_assoc,← Real.rpow_sub hn,show (5/2:ℝ)-3/2 = 1 by norm_num,Real.rpow_one]
         _ < δ := hMn
  have hlim := ((tendsto_const_nhds (x:=k)).div hK (by norm_num : (2/3:ℝ) ≠ 0)).rpow_const (p:= (2/3:ℝ)) (Or.inr (by norm_num))
  have hl' : Tendsto (fun n => (k / K n)^(2/3:ℝ)) atTop (𝓝 ((3*k/2)^(2/3:ℝ))) := by
    convert hlim using 1
    congr 2
    ring
  apply hl'.congr'
  filter_upwards [hγ,hgt,hxpos] with n hn hDn hx
  have hpow : 0 < (γ n)^(3/2:ℝ) := Real.rpow_pos_of_pos hx _
  have heq : k/K n = (D n:ℝ)*(γ n)^(3/2:ℝ) := by
    dsimp [K]
    rw [hn.2]
    field_simp
  rw [heq,Real.mul_rpow hDn.le hpow.le,← Real.rpow_mul hx.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]


theorem fixed_rank_center {lam k : ℝ} (hl : 0 < lam) (hk : 0 < k)
    (D : ℕ → ℕ) (hD : Tendsto D atTop atTop) (γ : ℕ → ℝ)
    (hγ : ∀ᶠ n in atTop, γ n ∈ Icc 0 (2*bohrRawRadius lam*bohrRawQEdgeScale lam) ∧
      mass lam (γ n) = k/(D n:ℝ)) :
    Tendsto (fun n => (D n:ℝ)^(2/3:ℝ)*γ n) atTop (𝓝 ((3*k/2)^(2/3:ℝ))) := by
  let L := 2*bohrRawRadius lam*bohrRawQEdgeScale lam
  have ha := (bohr_raw_radius_lt_wall hl).1
  have hs := (bohr_raw_q_reflected_edge hl).1
  have hL : 0 < L := by dsimp [L]; positivity
  have hp (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 < bohrReflectedQDensity lam x := by
    apply div_pos _ hs
    apply (bohr_raw_q_density_support hl).1.mpr
    apply abs_lt.mpr
    constructor
    · have hlt : x / bohrRawQEdgeScale lam < 2*bohrRawRadius lam :=
        (div_lt_iff₀ hs).mpr hx.2
      linarith
    · exact sub_lt_self _ (div_pos hx.1 hs)
  obtain ⟨_,R,hR,hρ⟩ := bohr_raw_q_reflected_edge hl
  exact fixed_rank_center_of_shape hL hk (density_cont hl) hp hR hρ D hD γ hγ

/-- The selected quantile at a fixed positive one-based rank. The zero
fallback is used only at sizes smaller than the requested rank. -/
def reflectedLocation {lam : ℝ} (hl : 0 < lam) (k D : ℕ) (hk : 0 < k) : ℝ :=
  if h : k ≤ D then
    Classical.choose (BohrBeyOrdered.reflected_classical_rank hl
      (⟨k-1, by omega⟩ : Fin D))
  else 0

/-- In particular, the second quantile has limiting endpoint shift
`3^(2/3)` in the coefficient-one density convention. -/
theorem selected_fixed_rank_center {lam : ℝ} (hl : 0 < lam) {k : ℕ} (hk : 0 < k)
    (D : ℕ → ℕ) (hD : Tendsto D atTop atTop) :
    Tendsto (fun n => (D n:ℝ)^(2/3:ℝ)*reflectedLocation hl k (D n) hk) atTop
      (𝓝 ((3*(k:ℝ)/2)^(2/3:ℝ))) := by
  apply fixed_rank_center hl (by exact_mod_cast hk) D hD
  filter_upwards [hD.eventually_ge_atTop k] with n hn
  let i : Fin (D n) := ⟨k-1, by omega⟩
  have H := Classical.choose_spec (BohrBeyOrdered.reflected_classical_rank hl i)
  have he : (i.val:ℝ)+1 = (k:ℝ) := by
    exact_mod_cast (show i.val+1 = k by dsimp [i]; omega)
  rw [reflectedLocation,dif_pos hn]
  exact ⟨H.1,H.2.trans (congrArg (fun r : ℝ => r/(D n:ℝ)) he)⟩

#print axioms mass_remainder_of_shape
#print axioms fixed_rank_center_of_shape
#print axioms selected_fixed_rank_center
#print axioms fixed_rank_center
#print axioms mass_remainder
end SixBirdsBH.Replica.Gravitational.BohrEdgeMass
