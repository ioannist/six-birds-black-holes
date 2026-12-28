import SixBirdsBH.Closure.Smoothness.InstalledReadouts

/-! Spectator leakage, execution and true bare cutoffs. The nonvacuum
probability is derived from the total number on all installed spectator
rows in their joint chart. No product of marginals is used for the actual
state. Apply the public ordering argument only after taking the limit. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder Topology
namespace SixBirdsBH.Closure.Smoothness.RawBareReadouts
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling Filter
open SixBirdsBH.Access.TerminalField FilteredPortSource FourDReadouts OrderedBareHistory
open MatchedPortReadouts InstalledReadouts CompletedFlaggedBell
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

variable {N m : ℕ} {u : ℝ} {I : Type} [Fintype I] [DecidableEq I]

def energy (ρ : Density (I × Fin (m+1))) (k : Fin (m+1) → ℕ) :=
  ∑ i, ∑ s, (k s:ℝ) * (ρ.matrix (i,s) (i,s)).re

omit [DecidableEq I] in
theorem leakage (ρ : Density (I × Fin (m+1))) (k : Fin (m+1) → ℕ)
    (hk : ∀ s, s ≠ 0 → 1 ≤ k s) :
    1 - (∑ i, (ρ.matrix (i,0) (i,0)).re) ≤ energy ρ k := by
  have ht := congrArg Complex.re ρ.trace_one
  simp only [Matrix.trace, Matrix.diag_apply,Fintype.sum_prod_type,Complex.re_sum,Complex.one_re] at ht
  rw [← ht,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_ite_eq' Finset.univ 0 (fun s => (ρ.matrix (i,s) (i,s)).re) |>.trans
    (if_pos (Finset.mem_univ _)),← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hp := (Complex.le_def.mp (ρ.positive.diag_nonneg (i:=(i,s)))).1
  by_cases hs : s = 0
  · subst s; simp; exact mul_nonneg (by positivity) hp
  · simp [hs]
    exact le_mul_of_one_le_left hp (by exact_mod_cast hk _ hs)

def limit : ℝ := 1/4194304

theorem finite (σ : Density I) (ρ : Density (I × Fin (m+1))) (k : Fin (m+1) → ℕ)
    (hk : ∀ s, s ≠ 0 → 1 ≤ k s) (hocc : energy ρ k ≤ limit)
    (hu : 0 < u) (hs : u ≤ 1/1024) {δ : ℝ}
    (h : Observations N u (3/1024+δ) (fun _ : Unit => partialTraceSpec ρ.matrix) (fun _ => σ.matrix)) :
    (1/2:ℝ) * traceNorm (ρ.matrix - (σ.tensor (basisState (0 : Fin (m+1)))).matrix) ≤
      1/256 + allowance limit + δ := by
  have hx := charged hu (by linarith) h
  have hbase : (1/2:ℝ) * ∑ _ : Unit, traceNorm (partialTraceSpec ρ.matrix - σ.matrix) ≤
      1/256 + δ := (show _ ≤ u + (3/1024+δ) from hx).trans (by linarith)
  have he := terminal_full_catalogue_cq_ledger_and_spectator_cap (0 : Fin (m+1))
    (fun _ : Unit => ρ.matrix) (fun _ => ρ.matrix) (fun _ => σ.matrix) 1 limit (1/256+δ)
    (fun _ => rfl) (fun _ => ρ.positive) (by simp [ρ.trace_one])
    (by simpa using (leakage ρ k hk).trans hocc) hbase (by norm_num [limit])
  have hv : vacProj (0 : Fin (m+1)) = (basisState (0 : Fin (m+1))).matrix := by
    ext i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp [vacProj,basisState,Density.pure,Matrix.vecMulVec,hi,hj]
  have hy := he.2
  simp only [hv,Fintype.sum_unique,Nat.cast_one,one_mul] at hy
  exact hy.trans_eq (by unfold allowance; ring)

/-- The physical inputs are the trace-class cutoff convergence, joint
occupation measurement and the full comparison on the measured algebra
at that cut. The ideal base and the implementation are kept separate. -/
def Raw (N : ℕ) (u : ℝ) (σ : Density I) (p : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (ρ : (n : ℕ) → Density (I × Fin (m n+1)))
    (k : (n : ℕ) → Fin (m n+1) → ℕ),
    Tendsto (fun n => purity (ρ n)) atTop (𝓝 p) ∧
    (∀ n s, s ≠ 0 → 1 ≤ k n s) ∧
    (∀ᶠ n in atTop, energy (ρ n) (k n) ≤ limit) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      Observations N u (3/1024+δ) (fun _ : Unit => partialTraceSpec (ρ n).matrix) (fun _ => σ.matrix)

theorem read {σ : Density I} {p : ℝ} (hu : 0 < u) (hs : u ≤ 1/1024) (h : Raw N u σ p) :
    Read σ (1/256 + allowance limit) p := by
  obtain ⟨m,ρ,k,hp,hk,ho,h⟩ := h
  refine ⟨m,ρ,hp,fun δ hδ => ?_⟩
  filter_upwards [ho,h δ hδ] with n hn hr
  exact finite σ (ρ n) (k n) (hk n) hn hu hs hr

variable {T F : Type} [LinearOrder T] [Fintype T] [Fintype F] [DecidableEq F]

/-- Every early cut of the installed calendar, including idle repeats.
The receipt occupies the actual exterior B/flagB face. -/
def Calendar (N : ℕ) (u : ℝ) (τ : Density Flags) (f : F) (P : T → ℝ)
    (receipt diary : T) : Prop :=
  (∀ t < receipt, P t = 1 ∨ Raw N u τ.marginalRight (P t) ∨ Raw N u τ (P t)) ∧
  Raw N u τ (P receipt) ∧ Raw N u (late τ f) (P diary)

theorem return_calendar (ρ : Density Ports) (f : F) (P : T → ℝ) (receipt diary : T)
    (hu : 0 < u) (hs : u ≤ 1/1024)
    (hc : (1/2:ℝ)*traceNorm (ρ.matrix-source.matrix) < 1/20)
    (h : Calendar N u (outer ρ) f P receipt diary) :
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P diary ∧ P diary < k11LatePurityCeil ∧ 1 ≤ floorBits (P diary)) ∧
    receipt < diary ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have he (t : T) (ht : t ≤ receipt) : Early (outer ρ) (1/256 + allowance limit) (P t) := by
    rcases ht.eq_or_lt with rfl|hlt
    · exact Or.inr (Or.inr (read hu hs h.2.1))
    rcases h.1 t hlt with a|b|c
    · exact Or.inl a
    · exact Or.inr (Or.inl (read hu hs b))
    · exact Or.inr (Or.inr (read hu hs c))
  exact ordered P receipt diary (outer ρ) f (allowance limit) (by linarith [outer_bound ρ])
    (spectator _ (by norm_num [limit]) le_rfl) he (read hu hs h.2.2)

#print axioms leakage
#print axioms finite
#print axioms read
#print axioms return_calendar
end SixBirdsBH.Closure.Smoothness.RawBareReadouts
