import SixBirdsBH.Closure.Smoothness.JTLateSlots
import SixBirdsBH.Closure.Smoothness.JTPrices

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open PhysicalRealizationGeometry

namespace Retirement
/-- The selected outer-tube prices do not depend on either
stiffness or number of auxiliary species. M includes stock work.
p is the lower bound on the future-cone reference contribution. -/
def Safe (L a δ K M p R : ℝ) :=
  0 < L ∧ R < L^2 ∧ M < L^2*p ∧ 0 ≤ |a|/L^2 ∧ |a|/L^2 < 1/4 ∧
  |a|/L^2 < δ ∧ 2*K ≤ (L^2+L^2)*(1/2-|a|/L^2)^2

theorem stiffness (a δ K M p R : ℝ) (hd : 0 < δ) (hp : 0 < p) :
    ∃ L, Safe L a δ K M p R := by
  let z := 1 + |R| + |M/p| + 4*|a| + |a|/δ + 16*|K|
  have h : 0 ≤ |a|/δ := by positivity
  have hh : 0 < z := by unfold z; positivity
  have hk : 16*K < z := by
    unfold z
    linarith [abs_nonneg R,abs_nonneg (M/p),abs_nonneg a,le_abs_self K]
  have ha : 4*|a| < z := by
    unfold z
    linarith [abs_nonneg R,abs_nonneg (M/p),abs_nonneg K]
  have hb : |a|/δ < z := by
    unfold z
    linarith [abs_nonneg R,abs_nonneg (M/p),abs_nonneg a,abs_nonneg K]
  have he : |a|/z < 1/4 := (div_lt_iff₀ hh).mpr (by linarith)
  refine ⟨Real.sqrt z,Real.sqrt_pos.mpr hh,?_⟩
  rw [Real.sq_sqrt hh.le]
  refine ⟨?_,(div_lt_iff₀ hp).mp ?_,by positivity,he,
    (div_lt_iff₀ hh).mpr (by linarith [(div_lt_iff₀ hd).mp hb]),?_⟩
  · unfold z
    linarith [le_abs_self R,abs_nonneg (M/p),abs_nonneg a,abs_nonneg K]
  · unfold z
    linarith [abs_nonneg R,le_abs_self (M/p),abs_nonneg a,abs_nonneg K]
  · have hl : (1/4:ℝ)^2 ≤ (1/2-|a|/z)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    linarith [mul_le_mul_of_nonneg_left hl hh.le]

/-- The guard is beyond the latest physical support, by a
fixed strip-time separation. An actual error estimate, with
the same L as in the quantum comparison, suffices on this slice. -/
theorem shutdown {L a δ K M p R : ℝ} (safe : Safe L a δ K M p R)
    (F F' F'' G G' : ℝ → ℝ) (t off : ℝ)
    (hf : ∀ u, HasDerivAt F (F' u) u) (hf' : ∀ u, HasDerivAt F' (F'' u) u)
    (pf : Function.Periodic F' (2*Real.pi))
    (hg : ∀ u, HasDerivAt G (G' u) u) (pg : Function.Periodic G' (2*Real.pi))
    (ht : off + δ ≤ t)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) Real.pi, |jtClockWave F t x - t| ≤ |a|/L^2)
    (slice : ∀ x ∈ Set.Icc (0:ℝ) Real.pi, ∀ b ∈ ({x,-x} : Set ℝ),
      |F' (t+b)-1/2| ≤ |a|/L^2 ∧ |G' (t+b)-1/2| ≤ |a|/L^2) :
    ∀ x ∈ Set.Icc (0:ℝ) Real.pi, ∀ Z : ℝ → ℝ, (∀ s, off < s → Z s = 0) →
      ∀ τ ≥ t, Z (jtClockWave F τ x) = 0 := by
  rcases safe with ⟨_,_,_,hn,he,hd,_⟩
  have hz := realization2_jt_permanent_shutdown_guard F F' F'' G G' t off (|a|/L^2)
    hf hf' pf hg pg hn he
    (fun x hx => ⟨(slice x hx x (by simp)).1, by
      simpa only [sub_eq_add_neg] using (slice x hx (-x) (by simp)).1⟩)
    (fun x hx => ⟨(slice x hx x (by simp)).2, by
      simpa only [sub_eq_add_neg] using (slice x hx (-x) (by simp)).2⟩)
  intro x hx
  exact (hz.2.2.2 (fun _ => x) (fun _ => 0) (fun u _ => hasDerivAt_const u x)
    (by intro; simp) (by dsimp; linarith [(abs_le.mp (hc x hx)).1])).2

/-- All remaining prices may depend on the *selected* L.
This chooses N only once, after L. The last inequality concerns
every future slice, not a separately fitted N at each time. -/
theorem member (a δ K M p R : ℝ) (hd : 0 < δ) (hp : 0 < p)
    (threshold change vacuum : ℝ → ℝ) :
    ∃ (L : ℝ) (N : ℕ), Safe L a δ K M p R ∧ threshold L < (N:ℝ) ∧
    0 < N ∧ 240*Real.pi*(change L/2+vacuum L) < (N:ℝ) ∧
    ∀ κ B Φ : ℝ, 0 < κ → 1/10 ≤ B →
      κ * ((N/(24*Real.pi))*B - change L/2 - vacuum L) ≤ Φ → 0 < Φ := by
  obtain ⟨L,hL⟩ := stiffness a δ K M p R hd hp
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (threshold L) (max 0 (240*Real.pi*(change L/2+vacuum L))))
  obtain ⟨ht,hN⟩ := max_lt_iff.mp hN
  obtain ⟨hn,hb⟩ := max_lt_iff.mp hN
  exact ⟨L,N,hL,ht,by exact_mod_cast hn,hb,fun κ B Φ hκ hB hΦ =>
    realization2_jt_strip_green_and_dilaton_positivity.2.2.2.2.2.2
      κ N B (change L) (vacuum L) Φ hκ hn hB hb hΦ⟩
end Retirement

#print axioms Retirement.Safe
#print axioms Retirement.stiffness
#print axioms Retirement.shutdown
#print axioms Retirement.member
end SixBirdsBH.Closure.Smoothness.JTCollector
