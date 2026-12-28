import SixBirdsBH.Closure.Smoothness.RetimedInstalledMember
import SixBirdsBH.Singularity.RetirementObservationPad

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open SixBirdsBH.Singularity.Retirement Scale

/-- Select the clock on the actual frozen seed. The angular floor
and tube precede the release choice. The same exponent then enters
the four physical regions and the normalized far mass in Installed. -/
theorem original_member (p : Frozen) {μ ζ a d : ℝ} (hμ : 0 < μ)
    (hζ : ζ < (p.k+3)/(4*(p.k+2))) (hd : p.d = μ/p.k) (hlap : p.a = ζ*μ)
    (u v w : ℝ) (hd₀ : 0 ≤ d) (ha : 0 < a) (hak : a < p.k) :
    let hk := p.small.2.trans (by norm_num : (1:ℝ)/8 < 1/2)
    let t := Late.together u v w hd₀ ha hak hk
    ∀ᶠ R in atTop, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ b in atTop, 4*R < b ∧
    ∀ (rel ε L floor collector : ℝ) (he : 0 < ε) (hl : 0 < L),
    ∀ᶠ U : ℝ in atTop, ∃ hu : 0 < U,
      let a₀ : Clock := ⟨rel,ε,U,L,t.σ,he,hu,hl,t.s⟩
      floor < U ∧ 8*collector < 3*U/8 ∧
      (∀ r ∈ Icc R (2*R), ∀ s, c/2 ≤ Shield.shifted r (p.mass r)
         (p.density r) (deriv p.density r) (p.slope r) (deriv p.slope r)
         (Shield.ζ R r) (deriv (Shield.ζ R) r) (deriv (deriv (Shield.ζ R)) r)
         (Shield.ready a₀ s) (1-a₀.lam s)) ∧
      (∀ x > U/2, ∀ s, |s+x| < x/4 → 1-a₀.lam s = ε/(-s) ∧
        HasDerivAt (fun y => 1-a₀.lam y) (ε/s^2) s) ∧
      Installed p b a a₀ t hak hk := by
  intro hk t
  filter_upwards [p.profile (p.room_of_seed hμ hζ hd hlap)] with R hx
  obtain ⟨hr,q,c,hc,hm,hn,hl',hf,hg,hmargin⟩ := hx
  obtain ⟨D,hD,hbound⟩ := q.allowance hr hc hmargin
  refine ⟨c,hc,?_⟩
  filter_upwards [p.tubes,eventually_gt_atTop (4*R)] with b tube hb
  refine ⟨hb,?_⟩
  intro rel ε L floor collector he hl
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (-8*rel),
    eventually_ge_atTop (rel+3),eventually_gt_atTop (336*ε),eventually_gt_atTop (84*ε/D),
    eventually_gt_atTop floor,eventually_gt_atTop (64*collector/3)] with U hu h₁ h₂ h₃ h₄ h₅ h₆
  let a₀ : Clock := ⟨rel,ε,U,L,t.σ,he,hu,hl,t.s⟩
  have hw := a₀.fits h₁ h₂ h₃
  have hprice := a₀.choose hD.1 h₂ h₄
  refine ⟨hu,h₅,by linarith,?_,?_,install tube ha hak hk t hw rfl⟩
  · intro r h s
    have hh := Shield.loss_bound a₀ hw s
    have hb' := hbound r h _ (Shield.temporal a₀ s).1 (1-a₀.lam s)
      ⟨hh.1.le,hh.2.trans hprice.le⟩
    simpa only [Shield.Profile.actual,hm,hn,hl',hf,hg] using hb'
  · intro x hx s hs
    obtain ⟨_,_,hh,_,hh'⟩ := a₀.observation hw hx hs
    exact ⟨hh,hh'⟩

#print axioms original_member
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
