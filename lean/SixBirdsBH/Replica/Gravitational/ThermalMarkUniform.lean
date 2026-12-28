import SixBirdsBH.Replica.Gravitational.ThermalMarkLimits

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {κ x y s a : ℝ} {i : ℕ} {ι : Type*} {l : Filter ι} {m S X Y : ι → ℝ}

/-- Uniform estimate from the limit on the restricted product filter.
The parameter can depend on the scale. -/
theorem around {E : Type} (P : ℝ → E → Prop) (Q : ℝ → E → Prop)
    (h : ∀ {l : Filter (ℝ × E)} {m : ℝ × E → ℝ} {a : ℝ × E → E},
      Tendsto m l atTop → (∀ᶠ i in l, P (m i) (a i)) → ∀ᶠ i in l, Q (m i) (a i)) :
    ∀ᶠ μ in atTop, ∀ e, P μ e → Q μ e := by
  let k := Filter.comap (Prod.fst : ℝ × E → ℝ) atTop
  let A : Set (ℝ × E) := {i | P i.1 i.2}
  have hh : ∀ᶠ i : ℝ × E in k ⊓ Filter.principal A, Q i.1 i.2 :=
    h (a := Prod.snd) (m := Prod.fst) (tendsto_comap.mono_left inf_le_left)
      (eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h))
  have hi := eventually_comap.mp (eventually_inf_principal.mp hh)
  exact hi.mono fun μ hx e => hx (μ,e) rfl

def patch (μ : ℝ) (i : ℕ) := Set.Icc (point μ (2*i)) (point μ (2*i+2))

theorem diff_patch {j : ι → ℕ} (hm : Tendsto m l atTop)
    (hs : ∀ᶠ a in l, keep (m a) (j a))
    (hf : ∀ᶠ a in l, X a ∈ patch (m a) (j a)) :
    Tendsto (fun a => X a - point (m a) (2*j a)) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate_zero.comp hm)
  · exact hf.mono fun _ h => sub_nonneg.mpr h.1
  filter_upwards [hm.eventually (eventually_ge_atTop (100:ℝ)),hs,hf] with a ha hu hv
  exact (sub_le_sub hv.2 le_rfl).trans (pair_width ha hu)

def Level (κ μ δ : ℝ) :=
  ∀ i, keep μ i → ∀ x ∈ patch μ i, ∀ y ∈ patch μ i,
    |relative κ μ (point μ (2*i)) x y - 1| ≤ δ

theorem level (hk : 0 < κ) (hd : 0 < δ) : ∀ᶠ μ in atTop, Level κ μ δ := by
  let P (μ : ℝ) (e : ℕ × ℝ × ℝ) := keep μ e.1 ∧ e.2.1 ∈ patch μ e.1 ∧ e.2.2 ∈ patch μ e.1
  let Q (μ : ℝ) (e : ℕ × ℝ × ℝ) :=
    |relative κ μ (point μ (2*e.1)) e.2.1 e.2.2 - 1| ≤ δ
  suffices hh : ∀ᶠ μ in atTop, ∀ e, P μ e → Q μ e by
    exact hh.mono fun _ he i hi a ha b hb => he (i,a,b) ⟨hi,ha,hb⟩
  apply around
  intro l m a hm h
  have hx := converges (s := fun i => (a i).2.1) hm (h.mono fun _ t => t.1 _ t.2.1)
  have hy := converges (s := fun i => (a i).2.2) hm (h.mono fun _ t => t.1 _ t.2.2)
  have hs : ∀ᶠ i in l, keep (m i) (a i).1 := h.mono fun _ t => t.1
  have ht := relative_tends hk hm hx hy (diff_patch hm hs (h.mono fun _ t => t.2.1))
    (diff_patch hm hs (h.mono fun _ t => t.2.2))
  exact (Metric.tendsto_nhds.mp ht δ hd).mono fun _ hi => by rw [Real.dist_eq] at hi; exact hi.le

#print axioms around
#print axioms patch
#print axioms diff_patch
#print axioms Level
#print axioms level
end SixBirdsBH.Replica.Gravitational.ThermalMark
