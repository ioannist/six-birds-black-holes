import SixBirdsBH.Singularity.FormationMeanSupport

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
namespace FrontData
variable (f : FrontData)

/-- Choose the stock-rate profile from the clock and amplitude,
before the splice and before the arrival root. -/
theorem one {Δ : ℝ} (hΔ : Δ < 8) (hs : ∀ t, f.S+Δ < t → f.H.rate t = 0) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∃ c K, 0 < c ∧ c < K ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∀ p : Calendar, p.v₀ ≤ f.S → p.H = f.H.rate →
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ ζ A : ℝ, 0 < ζ → ζ ≤ 1 → 32*ζ ≤ A →
    ∃ hw : Width (l*(ζ*μ)),
    ∀ᶠ b in atTop, ∀ Λ > 1, ∀ y, f.Physical p (ζ*μ) b Λ y →
      ∃ (e : Held f μ) (d : ℝ) (u : ℝ → ℝ),
        e.ζ = ζ ∧ e.U = 4*ζ/A ∧ e.h = f.centered hw ∧ e.y = y ∧
        (∀ w : Calendar.Seed, 4*ζ/A = w.U → ∀ t,
          f.H.value t = p.prim p.H t ∧ e.remain t = p.remaining w e.h.rate t) ∧
        (∀ t ∈ Icc (f.S-4) (f.S+9), ∃ s : Splice p t, s.χ = switch b Λ ∧
          ∀ r ∈ Icc (4:ℝ) b, e.B (t,r) = Radial.B (s.f (ζ*μ) f.s.k) r) ∧
        (e.plant a).Hit c K d u ∧ Mean e a d u (l*(ζ*μ)) := by
  obtain ⟨w,hw⟩ := f.width_ok
  filter_upwards [f.installed,f.weak hw] with μ hm hh
  obtain ⟨c,K,hc,ho,hr⟩ := hm
  have hf := mul_pos hh.1 (f.s.nonzero (show (0:ℝ) < 1/4 by norm_num))
  refine ⟨c,K,hc,ho,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos zero_lt_one (hc.trans ho))),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<μ*f.s.mass (1/4)/5 by positivity))]
    with a ha hp hl ht
  intro p h₀ hH
  filter_upwards [available f,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < (8-Δ)/4 by linarith))] with l h hgap
  intro ζ A hz h₁ hA
  have hedge (t : ℝ) (hu : dist t (f.S+8) ≤ 4*(l*(ζ*μ))) : f.H.rate t = 0 := by
    have hu' := mul_le_of_le_one_left hh.1.le h₁
    have hx := mul_le_of_le_one_right h.1.le (show ζ*μ ≤ 1 by linarith [hh.2.1])
    rw [Real.dist_eq,abs_le] at hu
    apply hs
    linarith [hu.1]
  let W := size h hh (show ζ ∈ Ioc (0:ℝ) 1 from ⟨hz,h₁⟩)
  refine ⟨W,?_⟩
  filter_upwards [ha p h₀ hH ζ A hz h₁ hA (f.centered W)] with b hb
  intro Λ hΛ y hy
  obtain ⟨e,he,hU,hb',hy',hg,hs',d,u,hd,_⟩ := hb Λ hΛ y hy
  have hv := (lt_div_iff₀ (hc.trans ho)).mp hl
  have htrial : d ∈ Ioo (c*a) (K*a) := hd.inside
  have hq : d ∈ Icc (0:ℝ) 1 :=
    ⟨(mul_pos hc hp).le.trans htrial.1.le,htrial.2.le.trans (by linarith)⟩
  refine ⟨e,d,u,he,hU,hb',hy',by rw [hb']; exact hg,hs',hd,
    W,hb',hedge,⟨w,hw,hh,hp,by linarith,hq⟩,⟨c,K,hd⟩,l,h,?_⟩
  rw [he]

end FrontData

end Source
end Plant

#print axioms Plant.Source.FrontData.one
end SixBirdsBH.Singularity.Formation
