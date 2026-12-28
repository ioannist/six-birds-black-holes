import SixBirdsBH.Singularity.FormationMeanSigns
import SixBirdsBH.Singularity.FormationTrueRates

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
include m
theorem settled (ht : dist t (f.S+8) ≤ 2*η) : f.H.value t = 1 := by
  have he : EqOn f.H.rate (fun _ => 0) (uIcc (f.S+8) t) := by
    intro x hx
    apply m.early
    rw [Real.dist_eq,abs_le] at ht ⊢
    rcases mem_uIcc.mp hx with hx|hx <;>
      constructor <;> linarith [hx.1,hx.2,ht.1,ht.2,m.pos]
  have hc := f.H.regular
  rw [Pulse.value,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable f.S (f.S+8)) (hc.intervalIntegrable (f.S+8) t),
    intervalIntegral.integral_congr he,f.H.unit]
  simp
theorem stock_left (ht : dist t (f.S+8) ≤ 2*η) : 13/16 ≤ e.remain t := by
  rw [Held.remain,m.settled ht]
  linarith [e.part.2,(e.h.limits t).2]

theorem date (ht : dist t (f.S+8) ≤ 2*η) : t ∈ Icc (f.S-4) (f.S+9) := by
  rw [Real.dist_eq,abs_le] at ht
  constructor <;> linarith [ht.1,ht.2,m.small]
theorem axis (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    e.B (t,r) ∈ Ico (999/1000:ℝ) 1 ∧
    1/50 < (e.plant a).C d (t,r) ∧ (e.plant a).C d (t,r) ≤ 1 := by
  obtain ⟨w,h⟩ := m.admissible
  let g := e.ground a h.width h.stock
  let b : Blend (e.plant a) := blend rfl
  let s := g.controls h.radius h.safe
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  let j := e.family a h.stock hu hv
  have hz := m.date ht
  have hh := collar s b j (g.front b j) h.radius h.trial hz hr
  have hp := e.paid h.stock hz (e.tube (s.window_in hr))
  have he := (s.charges b j (g.front b j) h.radius h.trial hz (s.window_in hr)).2.1
  have h₀ : 0 < r := by linarith [hr.1]
  have ha := h.radius
  have hy := (s.profile (r/a) (div_nonneg h₀.le ha.le)).1
  have hc : 0 ≤ (e.plant a).core d r :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.trial.2) ha.le) hy) (by norm_num)
  exact ⟨hp,hh.1,sub_le_self _ (div_nonneg (mul_nonneg (by norm_num)
    (add_nonneg hc he)) h₀.le)⟩

/-- Sharper two-ball cap bound across the full forming calendar `[S-4, S+9]` and
window `[1.98, 2.02]` matching `s_formation.tex` (`sup:form-select`):
exports `C > 165/1000`, the static/distant lapse factorization `B(t,r) = β(t) * B_s(r)`
with both `B_s(r), B(t,r) ∈ [999/1000, 1)`, and both `v`- and `v̂`-infaller energy floors
`> 0.999 * (1 + 0.165/4) = 1.04020875 > 1.04`. -/
theorem window_sharp (ht : t ∈ Icc (f.S-4) (f.S+9)) (hr : r ∈ window) :
    let Bs := Real.exp (-(e.ζ*μ*f.s.due r))
    let β := Real.exp (e.y t)
    let C := (e.plant a).C d (t,r)
    e.B (t,r) = β * Bs ∧
    Bs ∈ Ico (999/1000:ℝ) 1 ∧
    e.B (t,r) ∈ Ico (999/1000:ℝ) 1 ∧
    (165/1000:ℝ) < C ∧ C ≤ 1 ∧
    (104/100:ℝ) < (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) ∧
    (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < Bs * (1 + C/4) ∧
    (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < e.B (t,r) * (1 + C/4) := by
  dsimp only
  obtain ⟨w,h⟩ := m.admissible
  let g := e.ground a h.width h.stock
  let b : Blend (e.plant a) := blend rfl
  let s := g.controls h.radius h.safe
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  let j := e.family a h.stock hu hv
  have hx := s.window_in hr
  have htube := e.tube hx
  have hBfact : e.B (t,r) = Real.exp (e.y t) * Real.exp (-(e.ζ*μ*f.s.due r)) := by
    rw [Held.B, sub_eq_add_neg, Real.exp_add]
  have hBs : Real.exp (-(e.ζ*μ*f.s.due r)) ∈ Ico (999/1000:ℝ) 1 := by
    have hn : 0 < e.ζ * μ := mul_pos e.small.1 h.stock.1
    obtain ⟨hl',hu'⟩ := f.s.charge htube
    have hpos : 0 < e.ζ * μ * f.s.due r :=
      lt_of_lt_of_le (mul_pos hn f.s.beyond) (mul_le_mul_of_nonneg_left hl' hn.le)
    have hzm : e.ζ * μ ≤ μ := mul_le_of_le_one_left h.stock.1.le e.small.2
    have hdle : f.s.due r ≤ f.reserve := by
      unfold FrontData.reserve
      linarith [f.s.beyond]
    have hupper : e.ζ * μ * f.s.due r ≤ 1/1000 := by
      have h1 : e.ζ * μ * f.s.due r ≤ μ * f.reserve :=
        (mul_le_mul_of_nonneg_left hdle hn.le).trans
          (mul_le_mul_of_nonneg_right hzm f.reserve_pos.le)
      exact h1.trans (h.stock.2.2.2.trans (min_le_left _ _))
    refine ⟨?_, Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hexp := Real.add_one_le_exp (-(e.ζ*μ*f.s.due r))
    linarith
  have hp : e.B (t,r) ∈ Ico (999/1000:ℝ) 1 := e.paid h.stock ht htube
  have h₀ : 0 < r := by linarith [hr.1]
  have ha := h.radius
  have hprof := s.profile (r/a) (div_nonneg h₀.le ha.le)
  have hc_nonneg : 0 ≤ (e.plant a).core d r :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.trial.2) ha.le) hprof.1) (by norm_num)
  have hc_le : (e.plant a).core d r ≤ (e.plant a).removed d :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprof.2.2 (mul_nonneg (sub_nonneg.mpr h.trial.2) ha.le))
      (by norm_num)
  have hchg := s.charges b j (g.front b j) h.radius h.trial ht hx
  have hC_le_one : (e.plant a).C d (t,r) ≤ 1 :=
    sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (add_nonneg hc_nonneg hchg.2.1)) h₀.le)
  have hQ_eq : (e.plant a).Q r = 7/10 + 3/10 * Ball.moment b.B * r^3 :=
    (b.collar hr).self_of_nhds
  have hmom : Ball.moment b.B ≤ 1 / ((17/5 : ℝ) * (1 - 1/1000))^3 := by
    letI := b.second
    exact b.outer.inverse
  have hr3 : r^3 ≤ (101/50 : ℝ)^3 := pow_le_pow_left₀ h₀.le hr.2 3
  have hQ_ub : (e.plant a).Q r ≤ 7/10 + 3/10 * (1 / ((17/5 : ℝ) * (1 - 1/1000))^3) * (101/50 : ℝ)^3 := by
    rw [hQ_eq]
    have h1 : Ball.moment b.B * r^3 ≤ (1 / ((17/5 : ℝ) * (1 - 1/1000))^3) * r^3 :=
      mul_le_mul_of_nonneg_right hmom (pow_nonneg h₀.le 3)
    have h2 : (1 / ((17/5 : ℝ) * (1 - 1/1000))^3) * r^3 ≤
        (1 / ((17/5 : ℝ) * (1 - 1/1000))^3) * (101/50 : ℝ)^3 :=
      mul_le_mul_of_nonneg_left hr3 (by positivity)
    linarith
  have hM_ub : 2 * (e.plant a).M d t r < (1 - 165/1000) * r := by
    have hM1 : (e.plant a).M d t r ≤ 1/200 + (e.plant a).Q r := by
      unfold Plant.M
      linarith only [hc_le, (s.paid h.radius h.trial hx).2.1, s.tiny, hchg.2.2.2]
    have hnum : 2 * (1/200 + (7/10 + 3/10 * (1 / ((17/5 : ℝ) * (1 - 1/1000))^3) * (101/50 : ℝ)^3)) <
        (1 - 165/1000) * (99/50 : ℝ) := by norm_num
    have hr_lo : (1 - 165/1000 : ℝ) * (99/50) ≤ (1 - 165/1000) * r :=
      mul_le_mul_of_nonneg_left hr.1 (by norm_num)
    linarith
  have hC_gt : (165/1000 : ℝ) < (e.plant a).C d (t,r) := by
    unfold Plant.C
    apply lt_sub_comm.mpr
    exact (div_lt_iff₀ h₀).mpr hM_ub
  have hfloor : (104/100 : ℝ) < (999/1000 : ℝ) * (1 + (165/1000 : ℝ)/4) := by norm_num
  have hEvhat : (999/1000 : ℝ) * (1 + (165/1000 : ℝ)/4) <
      Real.exp (-(e.ζ*μ*f.s.due r)) * (1 + (e.plant a).C d (t,r)/4) := by
    nlinarith [hBs.1, hC_gt]
  have hEv : (999/1000 : ℝ) * (1 + (165/1000 : ℝ)/4) <
      e.B (t,r) * (1 + (e.plant a).C d (t,r)/4) := by
    nlinarith [hp.1, hC_gt]
  exact ⟨hBfact, hBs, hp, hC_gt, hC_le_one, hfloor, hEvhat, hEv⟩

/-- Sharper pad-window corollary of `window_sharp` on `dist t (S+8) ≤ 2*η`, `r ∈ window`. -/
theorem axis_sharp (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    let Bs := Real.exp (-(e.ζ*μ*f.s.due r))
    let β := Real.exp (e.y t)
    let C := (e.plant a).C d (t,r)
    e.B (t,r) = β * Bs ∧
    Bs ∈ Ico (999/1000:ℝ) 1 ∧
    e.B (t,r) ∈ Ico (999/1000:ℝ) 1 ∧
    (165/1000:ℝ) < C ∧ C ≤ 1 ∧
    (104/100:ℝ) < (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) ∧
    (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < Bs * (1 + C/4) ∧
    (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < e.B (t,r) * (1 + C/4) :=
  m.window_sharp (m.date ht) hr

/-- Literal marginal-sphere `(v_H, ρ(v_H))` evaluation matching
`s_formation.tex` (`sup:form-select`) and `s_geometry.tex` (`sup:geo-shell`):
verifies `ρ(v_H) = 2 B_H`, `Ω(v_H, ρ(v_H)) = B_H^2`, `B_H = β_H B_s(ρ_H)`, exact unit-timelike
auxiliary tangents in both `(v,r)` and `(v̂,r)` charts, exact energy relation
`E_{v,H} = β_H E_{v̂,H}`, `C_H > 165/1000`, and both initial energies
`E_{v̂,H}, E_{v,H} > 0.999 * (1 + 0.165/4) = 1.04020875 > 1.04`. -/
theorem marginal_infaller_energy :
    let vH := f.S + 8
    let rH := u vH
    let BsH := Real.exp (-(e.ζ*μ*f.s.due rH))
    let βH := Real.exp (e.y vH)
    let BH := e.B (vH, rH)
    let CH := (e.plant a).C d (vH, rH)
    let vdot := 1 / (2 * BH)
    let vhatdot := 1 / (2 * BsH)
    let rdot := CH / 4 - 1
    let Evhat := BsH * (1 + CH / 4)
    let Ev := BH * (1 + CH / 4)
    rH = 2 * BH ∧
    rH ∈ Ioo (99/50:ℝ) (101/50) ∧
    m.actual vH rH = BH ^ 2 ∧
    BH = βH * BsH ∧
    vhatdot = βH * vdot ∧
    -(BH ^ 2) * CH * vdot ^ 2 + 2 * BH * vdot * rdot = -1 ∧
    -(BsH ^ 2) * CH * vhatdot ^ 2 + 2 * BsH * vhatdot * rdot = -1 ∧
    -(-(BH ^ 2) * CH * vdot + BH * rdot) = Ev ∧
    -(-(BsH ^ 2) * CH * vhatdot + BsH * rdot) = Evhat ∧
    Ev = βH * Evhat ∧
    BsH ∈ Ico (999/1000:ℝ) 1 ∧
    BH ∈ Ico (999/1000:ℝ) 1 ∧
    (165/1000:ℝ) < CH ∧ CH ≤ 1 ∧
    (104/100:ℝ) < (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) ∧
    (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < Evhat ∧
    (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < Ev := by
  dsimp only
  obtain ⟨w,h⟩ := m.admissible
  obtain ⟨c,K,hh⟩ := m.tuned
  have hrH_in : u (f.S + 8) ∈ Ioo (99/50:ℝ) (101/50) := hh.band
  have hrH_win : u (f.S + 8) ∈ window := Ioo_subset_Icc_self hrH_in
  have ht_dist : dist (f.S + 8) (f.S + 8) ≤ 2 * η := by
    rw [dist_self]; linarith [m.pos]
  have hsharp := m.axis_sharp ht_dist hrH_win
  obtain ⟨hBfact, hBs, hB, hC_gt, hC_le, hfloor, hEvhat, hEv⟩ := hsharp
  have hmatched : u (f.S + 8) = 2 * e.B (f.S + 8, u (f.S + 8)) := hh.matched
  have hinner : u (f.S + 8) ∈ Ioo (199/100:ℝ) (201/100) :=
    h.behind (t := f.S + 8) ⟨by linarith, by linarith⟩ hh (by norm_num)
  have hactual : m.actual (f.S + 8) (u (f.S + 8)) = e.B (f.S + 8, u (f.S + 8)) ^ 2 := by
    rw [m.plateau (f.S + 8) hinner, m.center (by rw [dist_self]; exact m.pos.le), e.initial a d u]
  have hBH_ne : e.B (f.S + 8, u (f.S + 8)) ≠ 0 := by linarith [hB.1]
  have hBsH_ne : Real.exp (-(e.ζ*μ*f.s.due (u (f.S + 8)))) ≠ 0 := (Real.exp_pos _).ne'
  have hβH_ne : Real.exp (e.y (f.S + 8)) ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨hmatched, hrH_in, hactual, hBfact, ?_, ?_, ?_, ?_, ?_, ?_,
    hBs, hB, hC_gt, hC_le, hfloor, hEvhat, hEv⟩
  · rw [hBfact]; field_simp [hBsH_ne, hβH_ne]
  · field_simp [hBH_ne]; ring
  · field_simp [hBsH_ne]; ring
  · field_simp [hBH_ne]; ring
  · field_simp [hBsH_ne]; ring
  · rw [hBfact]; ring

end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.settled
#print axioms Plant.Source.Mean.stock_left
#print axioms Plant.Source.Mean.date
#print axioms Plant.Source.Mean.axis
#print axioms Plant.Source.Mean.window_sharp
#print axioms Plant.Source.Mean.axis_sharp
#print axioms Plant.Source.Mean.marginal_infaller_energy
end SixBirdsBH.Singularity.Formation
