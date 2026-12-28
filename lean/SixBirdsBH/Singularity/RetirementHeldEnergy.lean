import SixBirdsBH.Singularity.RetirementHeldCone

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Held
open Real Wide
variable {p : Frozen} {b r a u K : ℝ} {w : Clock} (h : Wide p b)
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)
variable {j : Core} {P : ℝ} (hj : j.Regular b) (hb : j.Bound b P)

def price (p : Frozen) (b a K P : ℝ) := budget p b a K+3*P

include h hw hp ha hk hs hb
theorem euler (hu : Ready w P u) (hr : 0 ≤ r) :
    |deriv (ln j p b a w r) u|+|deriv (lc j p b a w r) u|/2 ≤
      price p b a K P*(-w.dq u) := by
  obtain ⟨hl,hlb⟩ := lb_price h hp ha hk hs hb w u hr
  obtain ⟨hc,hcb⟩ := lc_price h hw ha hk hs hb hu hr
  have he := hl.hasDerivAt.add (hc.hasDerivAt.div_const 2)
  rw [(split h hw hb a hu hr).deriv_eq]
  erw [he.deriv]
  have ht := abs_add_le (deriv (lb j p b a w r) u) (deriv (lc j p b a w r) u/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  unfold price budget
  linarith only [ht,hlb,hcb]

def maxEn (p : Frozen) (b a K P : ℝ) (w : Clock) (E₀ U₀ : ℝ) :=
  E₀ * exp (price p b a K P * w.q U₀)

theorem energy {d s t : ℝ} (hst : s ≤ t) (γ : Travel j p b a w d s t)
    (hu : ∀ x ∈ Icc s t, Ready w P (γ.U x)) :
    γ.U s ≤ γ.U t ∧ γ.E t ≤ maxEn p b a K P w (γ.E s) (γ.U s) := by
  have hc (x : ℝ) (hx : x ∈ Icc s t) := cone h hw hb a d (hu x hx)
    (γ.radius x hx) (γ.future x hx) (γ.angular x hx) (γ.causal x hx) (γ.time x hx)
  have hn (x : ℝ) (hx : x ∈ Icc s t) := (positive _ _ _).2.trans_le
    (metric h hw hb a d (hu x hx) (γ.radius x hx)).1
  have ht := late_geodesic_all_visits_energy_bound
    (u:=γ.U) (N:=fun x => lapse j p b a w (γ.R x) (γ.U x))
    (zeta:=fun x => switch d (γ.R x))
    (z:=fun x => Z j p b a w (γ.R x) (γ.U x) (γ.v x) (γ.e x))
    (logNRate:=fun x => deriv (ln j p b a w (γ.R x)) (γ.U x))
    (logCRate:=fun x => deriv (lc j p b a w (γ.R x)) (γ.U x))
    (lam:=fun _ => w.star) (dlam:=fun _ => 0) (K:=price p b a K P) hst
    hn γ.future (fun x hx => (hc x hx).1) (fun _ _ => range _ _)
    γ.pair γ.euler (fun x hx => (γ.clock x hx).congr_deriv (hc x hx).2)
    w.q_rate (fun x => hasDerivAt_const x w.star)
    (fun x hx => by simpa using euler h hw hp ha hk hs hb (hu x hx) (γ.radius x hx))
  have h₀ : s ∈ Icc s t := left_mem_Icc.mpr hst
  have he : 0 < γ.E s := (γ.pair s h₀).symm ▸ mul_pos (hn s h₀) (γ.future _ h₀)
  have hv : 0 ≤ price p b a K P :=
    add_nonneg (budget_nn hs p b a) (mul_nonneg (by norm_num) (zero_le_one.trans hb.1))
  refine ⟨ht.1,ht.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ he.le
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [w.q_pos (γ.U t)]) hv)
end Held

#print axioms Held.euler
#print axioms Held.energy
end SixBirdsBH.Singularity.Retirement
