import SixBirdsBH.Replica.Gravitational.QuantumExpansion

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
namespace Inner
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ) (i : Fin D) (T : ℝ) (W : Writer H) (f : C(H,ℝ))

/-- The remaining time, accumulated amplitude and observed memory
are all allowed to move. The prefix retains interference. -/
theorem count_limit (k : ℕ)
    {d : ℕ → ℝ} {a : ℕ → Coupling D} {v : ℕ → H}
    {t : ℝ} {A : Coupling D} {z : H}
    (hd : ∀ j, 0 ≤ d j) (hl : Tendsto d atTop (𝓝 0))
    (ht : Tendsto (fun j => (n j : ℝ) * d j) atTop (𝓝 t))
    (hv : Tendsto v atTop (𝓝 z)) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun j => readCount E B g Ω i T W f (d j) (n j) k (v j) (a j))
      atTop (𝓝 (exactCount E B g Ω i T W f k (t,z,A))) := by
  induction k generalizing n d a v t A z with
  | zero =>
    refine ((exactCount E B g Ω i T W f 0).continuous.tendsto (t,z,A) |>.comp
      (ht.prodMk_nhds (hv.prodMk_nhds ha))).congr ?_
    intro j
    rw [silent,Function.comp_apply,exactCount]
    rfl
  | succ k ih =>
    let U := exactCount E B g Ω i T W f k
    let b := fun j => slice E B g Ω i T W f (d j) (n j) k (v j) (a j)
    let J := integrand E B g Ω T W k U (t,z,A)
    have hc : Continuous J := (integrand_cont E B g Ω T W k U).comp
      (continuous_const.prodMk continuous_id)
    simp_rw [show ∀ j, readCount E B g Ω i T W f (d j) (n j) (k+1) (v j) (a j) =
        ∑ x ∈ Finset.range (n j), d j * b j x from
        fun j => expansion E B g Ω i T W f (hd j) _ _ _ _]
    rw [read_next]
    apply riemann (a := b) hd hl ht hc
    intro u r s hu hr
    refine tendsto_finset_sum _ (fun ω _ => ?_)
    have hx : Tendsto (fun j => n (u j) * d (u j) - r j * d (u j) - d (u j))
        atTop (𝓝 (t-s)) := by
      simpa only [sub_zero,Function.comp_def] using ((ht.comp hu).sub hr).sub (hl.comp hu)
    have hz := ((W k).continuous.tendsto (T-s,ω.val,z)).comp
      ((tendsto_const_nhds.sub hr).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (hv.comp hu)))
    have hy := ((L_cont E B g Ω ω).comp (hl.comp hu)).mul
      ((((V_cont E B g Ω).tendsto _).comp hx).mul (ha.comp hu))
    exact ih (fun j => hd (u j)) (hl.comp hu) hr hz hy
end Inner

#print axioms Inner.count_limit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
