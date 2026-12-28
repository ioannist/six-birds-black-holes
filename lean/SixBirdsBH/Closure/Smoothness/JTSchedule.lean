import SixBirdsBH.Closure.Smoothness.JTStripDecoder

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

namespace FinitePlan

/-- At stage i, coefficients may depend on *all* earlier choices,
including the finite graph bounds on the already selected ideal
trajectory. The geometric term allows the true aperture price. -/
structure Row where
  start : ℕ
  A : ℝ
  B : ℝ
  q : ℕ
  r : ℝ
  inside : |r| < 1

def Row.cost (l : Row) (k : ℕ) :=
  |l.A| / (k:ℝ) + |l.B| * ((k:ℝ)^l.q * |l.r|^k)

theorem eventually_small (l : Row) (hd : 0 < d) :
    ∃ k : ℕ, l.start + 3 ≤ k ∧ l.cost k < d := by
  have ha := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he := tendsto_pow_const_mul_const_pow_of_lt_one l.q (abs_nonneg l.r) l.inside
  have h : Tendsto l.cost atTop (𝓝 0) := by
    simpa [Row.cost] using
      ((tendsto_const_nhds (x:=|l.A|)).div_atTop ha).add (he.const_mul |l.B|)
  exact ((eventually_ge_atTop (l.start+3)).and (h.eventually (gt_mem_nhds hd))).exists

abbrev Rules := ℕ → (ℕ → ℕ) → Row
def prefixOf (s : ℕ → ℕ) (i j : ℕ) : ℕ := if j < i then s j else 0
def now (P : Rules) (s : ℕ → ℕ) (i : ℕ) := P i (prefixOf s i)
def cost (P : Rules) (s : ℕ → ℕ) (i : ℕ) := (now P s i).cost (s i)

theorem choose_once (P : Rules) (n : ℕ) (hd : 0 < d) :
    ∃ s : ℕ → ℕ, ∀ i < n, (now P s i).start + 3 ≤ s i ∧ cost P s i < d := by
  induction n with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨k,hk⟩ := eventually_small (now P s n) hd
    let u := Function.update s n k
    have hu (i : ℕ) (hi : i ≤ n) : now P u i = now P s i := by
      have hh : prefixOf u i = prefixOf s i := by
        funext j
        by_cases hj : j < i
        · simp [prefixOf,u,hj,Function.update_of_ne (show j ≠ n by omega)]
        · simp [prefixOf,hj]
      rw [now,now,hh]
    refine ⟨u,fun i hi => ?_⟩
    unfold cost
    rw [hu i (by omega)]
    by_cases h : i = n
    · simpa [h,u] using hk
    · rw [show u i = s i from Function.update_of_ne h _ _]
      exact hs i (by omega)

def Fits (P : Rules) (s : ℕ → ℕ) (n : ℕ) (d : ℝ) :=
  ∀ i < n, (now P s i).start + 3 ≤ s i ∧ cost P s i < d/(2*(n+1:ℝ))

theorem fixed (P : Rules) (n : ℕ) (N : ℝ) : ∃ s, Fits P s n (margin N) :=
  choose_once P n (div_pos (settings N).1 (by positivity))

theorem total {P : Rules} {s : ℕ → ℕ} (hd : 0 < d) (hs : Fits P s n d) :
    ∑ i ∈ Finset.range n, cost P s i ≤ d/2 := by
  refine (Finset.sum_le_sum (fun i hi =>
    (hs i (Finset.mem_range.mp hi)).2.le)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  linarith

variable {A : Type} [NormedAddCommGroup A]

/-- Every hybrid is evaluated *after* all subsequent actions.
Nothing here divides by the probability of a record. -/
structure Trial (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Rules) (s : ℕ → ℕ) (n : ℕ) (X Y : A → ℝ) where
  u : ℕ → A → ℝ
  initial : u 0 = X
  last : u n = Y
  compare : ∀ i < n, Variation H (u i) (u (i+1)) (cost P s i)

theorem trial {P : Rules} {s : ℕ → ℕ} {X Y : A → ℝ}
    (hd : 0 < d) (hs : Fits P s n d) (z : Trial H P s n X Y) :
    Price X Y (d/2) := by
  have h : ∀ m ≤ n, Price (z.u 0) (z.u m) (∑ i ∈ Finset.range m, cost P s i) := by
    intro m
    induction m with
    | zero => intro _ _ _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      exact chain (ih (by omega)) (state_bound (z.compare m hm))
  have hh := h n le_rfl
  rw [z.initial,z.last] at hh
  intro a ha
  linarith [hh a ha,total hd hs]
end FinitePlan

#print axioms FinitePlan.Row
#print axioms FinitePlan.Row.cost
#print axioms FinitePlan.eventually_small
#print axioms FinitePlan.prefixOf
#print axioms FinitePlan.now
#print axioms FinitePlan.cost
#print axioms FinitePlan.choose_once
#print axioms FinitePlan.Fits
#print axioms FinitePlan.fixed
#print axioms FinitePlan.total
#print axioms FinitePlan.Trial
#print axioms FinitePlan.trial
end SixBirdsBH.Closure.Smoothness.JTCollector
