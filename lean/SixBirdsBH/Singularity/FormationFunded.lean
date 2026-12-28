import SixBirdsBH.Singularity.FormationOuterShoulder
import SixBirdsBH.Singularity.FormationOnePulse

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
open SixBirdsBH.Singularity.MatchedSource.Weyl
open SixBirdsBH.Singularity.MatchedSource.Weyl.Radial
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)
def Backed :=
  (∀ t, dist t (f.S+8) ≤ 2*η → ∀ r ∈ window, m.affordable t r) ∧
  (∀ᶠ t in 𝓝 (f.S+8), (e.plant a).Strip d u m.F t ∧
    ∀ r ∈ window, m.inner t r < 0 ∧ (201/100 ≤ r → 0 < m.outer t r)) ∧
  (f.S+8+2*η < f.S+9 ∧ ∀ t ∈ Ioc (f.S+8+2*η) (f.S+9), ∀ r ∈ window,
    m.actual t r = 1 ∧ 1/50 < (e.plant a).C d (t,r) ∧
    jordanIngoingAreaRate m.F t r < 0 ∧
    0 < jordanOutgoingAreaRate m.F t r (e.B (t,r)) ((e.plant a).C d (t,r)))
end Mean

namespace FrontData
variable (f : FrontData)

/-- One choice before the far splice and exact root. The remaining
budgets are measured on this same compact metric and paid on the
entire closed pad, including the radial and temporal tapers. -/
theorem funded (hk : f.s.k ≤ 1/2) {Δ : ℝ} (hΔ : Δ < 8) (hs : ∀ t, f.S+Δ < t → f.H.rate t = 0) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∀ p : Calendar, p.v₀ ≤ f.S → p.H = f.H.rate →
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀ A : ℝ, 32*ζ ≤ A →
    ∃ hw : Width (l*(ζ*μ)),
    ∀ᶠ b in atTop, ∀ Λ > 1, ∀ y, f.Physical p (ζ*μ) b Λ y →
      ∃ (e : Held f μ) (d : ℝ) (u : ℝ → ℝ),
        e.ζ = ζ ∧ e.U = 4*ζ/A ∧ e.h = f.centered hw ∧ e.y = y ∧
        (∀ w : Calendar.Seed, 4*ζ/A = w.U → ∀ t,
          f.H.value t = p.prim p.H t ∧ e.remain t = p.remaining w e.h.rate t) ∧
        (∀ t ∈ Icc (f.S-4) (f.S+9), ∃ s : Splice p t, s.χ = switch b Λ ∧
          ∀ r ∈ Icc (4:ℝ) b, e.B (t,r) = Radial.B (s.f (ζ*μ) f.s.k) r) ∧
        (e.plant a).Hit c K d u ∧
        ∃ m : Mean e a d u (l*(ζ*μ)), m.Backed := by
  obtain ⟨W,hW⟩ := cutoff_bounds
  have hp := price_pos (f:=f) hW
  have hb := budget_pos (f:=f) hW
  filter_upwards [f.one hΔ hs,self_mem_nhdsWithin] with μ hm hμ
  change 0 < μ at hμ
  obtain ⟨c,K,hc,ho,hr⟩ := hm
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [hr,Mean.core_size f] with a ha hsmall
  intro p h₀ hH
  filter_upwards [ha p h₀ hH,available f] with l hl hgood
  obtain ⟨z,hz,hz'⟩ := SixBirdsBH.Singularity.MatchedSource.Pulse.choice hμ Rows.pos hp hgood.1
  have he : 0 < (1/4000)/(2*budget f W*μ) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he),mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with ζ hζ h₁ h₂ h₃
  intro A hA
  obtain ⟨hw,hb'⟩ := hl ζ A hζ (by linarith) hA
  refine ⟨hw,?_⟩
  filter_upwards [hb'] with b hx
  intro Λ hΛ y hy
  obtain ⟨e,d,u,hed,hU,hg,hy',hs',ht',hd,m⟩ := hx Λ hΛ y hy
  refine ⟨e,d,u,hed,hU,hg,hy',hs',ht',hd,m,?_,?_,m.clearance,
    fun _ ht _ hr' => m.after ht hr'⟩
  · obtain ⟨h₄,h₅⟩ := hz' e.ζ (hed.symm ▸ (show ζ ∈ Ioc 0 z from ⟨hζ,h₁.le⟩))
    exact fun _ ht _ h => m.reserved hW hgood (by rw [hed]) h₄ h₅ hk
      (by rw [hed]; exact h₃.le) hsmall ht h
  · have hh : 2*budget f W*(e.ζ*μ) ≤ 1/4000 := by
      rw [hed]
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2*budget f W*μ)).mp h₂]
    filter_upwards [m.signs.2,m.shoulder hW hh hsmall] with t h₁' h₂'
    exact ⟨h₁'.2.2.1,h₂'⟩

/-- Sharper infaller-energy export bundled directly with `FrontData.funded`:
preserves every conclusion of `funded` (`Hit`, `Backed`, exact splice/calendar matching)
and additionally exports the sharper two-ball cap bound `C > 165/1000` on the entire
calendar `[S-4, S+9]` and window `[1.98, 2.02]`, together with both normalized initial
infaller energies `E_{v̂,H} = B_s(ρ_H)(1 + C_H/4)` and `E_{v,H} = β_H E_{v̂,H} = B_H(1 + C_H/4)`
exceeding `0.999 * (1 + 0.165/4) = 1.04020875 > 1.04` at `(v_H, ρ(v_H))`. -/
theorem funded_infaller (hk : f.s.k ≤ 1/2) {Δ : ℝ} (hΔ : Δ < 8)
    (hs : ∀ t, f.S+Δ < t → f.H.rate t = 0) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∀ p : Calendar, p.v₀ ≤ f.S → p.H = f.H.rate →
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ᶠ ζ in 𝓝[>] (0:ℝ), ∀ A : ℝ, 32*ζ ≤ A →
    ∃ hw : Width (l*(ζ*μ)),
    ∀ᶠ b in atTop, ∀ Λ > 1, ∀ y, f.Physical p (ζ*μ) b Λ y →
      ∃ (e : Held f μ) (d : ℝ) (u : ℝ → ℝ),
        e.ζ = ζ ∧ e.U = 4*ζ/A ∧ e.h = f.centered hw ∧ e.y = y ∧
        (∀ w : Calendar.Seed, 4*ζ/A = w.U → ∀ t,
          f.H.value t = p.prim p.H t ∧ e.remain t = p.remaining w e.h.rate t) ∧
        (∀ t ∈ Icc (f.S-4) (f.S+9), ∃ s : Splice p t, s.χ = switch b Λ ∧
          ∀ r ∈ Icc (4:ℝ) b, e.B (t,r) = Radial.B (s.f (ζ*μ) f.s.k) r) ∧
        (e.plant a).Hit c K d u ∧
        ∃ m : Mean e a d u (l*(ζ*μ)),
          m.Backed ∧
          (∀ t ∈ Icc (f.S-4) (f.S+9), ∀ r ∈ window,
            (165/1000:ℝ) < (e.plant a).C d (t,r)) ∧
          (let vH := f.S + 8
           let rH := u vH
           let BsH := Real.exp (-(e.ζ*μ*f.s.due rH))
           let βH := Real.exp (e.y vH)
           let BH := e.B (vH, rH)
           let CH := (e.plant a).C d (vH, rH)
           let Evhat := BsH * (1 + CH / 4)
           let Ev := BH * (1 + CH / 4)
           BH = βH * BsH ∧
           BsH ∈ Ico (999/1000:ℝ) 1 ∧
           BH ∈ Ico (999/1000:ℝ) 1 ∧
           (165/1000:ℝ) < CH ∧
           Ev = βH * Evhat ∧
           (104/100:ℝ) < (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) ∧
           (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < Evhat ∧
           (999/1000:ℝ) * (1 + (165/1000:ℝ)/4) < Ev) := by
  filter_upwards [f.funded hk hΔ hs] with μ hμ
  obtain ⟨c,K,hc,ho,ha⟩ := hμ
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [ha] with a ha'
  intro p h₀ hH
  filter_upwards [ha' p h₀ hH] with l hl
  filter_upwards [hl] with ζ hζ
  intro A hA
  obtain ⟨hw,hb⟩ := hζ A hA
  refine ⟨hw,?_⟩
  filter_upwards [hb] with b hb'
  intro Λ hΛ y hy
  obtain ⟨e,d,u,he,hU,hhw,hy',hseed,hspl,hhit,m,hback⟩ := hb' Λ hΛ y hy
  have hmarg := m.marginal_infaller_energy
  refine ⟨e,d,u,he,hU,hhw,hy',hseed,hspl,hhit,m,hback,
    fun t ht r hr => (m.window_sharp ht hr).2.2.2.1,
    hmarg.2.2.2.1, hmarg.2.2.2.2.2.2.2.2.2.2.1, hmarg.2.2.2.2.2.2.2.2.2.2.2.1,
    hmarg.2.2.2.2.2.2.2.2.2.2.2.2.1, hmarg.2.2.2.2.2.2.2.2.2.1,
    hmarg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmarg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hmarg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end FrontData

end Source
end Plant

#print axioms Plant.Source.FrontData.funded
#print axioms Plant.Source.FrontData.funded_infaller
end SixBirdsBH.Singularity.Formation
