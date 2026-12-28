import SixBirdsBH.Replica.Gravitational.TwinRecordEmpirical
import SixBirdsBH.Replica.Gravitational.TwinRecordTests

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

/-- The selected tick family, with a common physical horizon. -/
structure Tests where
  N : ℕ → ℕ
  δ : ℕ → ℝ
  ceiling : ℝ
  T : ℝ
  F : ℝ
  L : ℝ
  f : ∀ D, (Fin (N D) → Option ℝ) → ℝ
  positive : 0 ≤ ceiling ∧ 0 ≤ T ∧ 0 ≤ F ∧ 0 ≤ L
  clock : ∀ D, 0 ≤ δ D ∧ δ D ≤ ceiling
  horizon : ∀ D, (N D:ℝ) * δ D ≤ T
  bound : ∀ D x, |f D x| ≤ F
  lip : ∀ D, IsBohrRecordLipschitz L (f D)

def Paid (h : 0 < l) (C Φ g Ω β lo hi ε : ℝ) (t : Tests) (x : Frame D) : Prop :=
  Floors Φ β lo hi (floorMass h C β lo hi / 2) x ∧
  Crossing lo hi Φ x < ε ∧
  error (canonicalHeatQ l) Φ g Ω β lo hi (t.δ D) (t.f D) x < ε

theorem on_sequence (h : 0 < l) (hC : 0 < C) (hΦ : 0 < Φ) (g : ℝ) (hΩ : 0 < Ω)
    (hβ : 0 ≤ β) (hm : 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc lo hi))
    (hM : 0 ≤ M) (t : Tests) (x : ∀ d, Frame d)
    (hl : ∀ d, Legal (canonicalHeatQ l) Φ M (x d))
    (hn : ∀ᶠ d in atTop, Near h C K S (x d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, Paid h C Φ g Ω β lo hi ε t (x d) := by
  obtain ⟨hb,hf,hd,hp⟩ := bohr_interval_conditioned_gibbs_prior_tendsto_zero
    (q := canonicalHeatQ l) (g := g) (fun d => (x d).E) (fun d => (x d).B)
    hΦ hΩ hβ t.positive.1 t.positive.2.1 hM t.positive.2.2.1 t.positive.2.2.2
    t.δ t.clock (fun d => (x d).ξ) (fun d => (hl d).1) (fun d => (hl d).2.1)
    (fun d => (x d).bad) (fun d h' => ((hl d).2.2.2 h').1)
    (fun d h' => ((hl d).2.2.2 h').2.1) (fun d h' => ((hl d).2.2.2 h').2.2)
    (bad_fraction h hn) (fun d => (hl d).2.2.1)
    t.N t.horizon t.f t.bound t.lip (bohrEquilibriumEnergyLaw h C : Measure ℝ)
    (fun f hc _ => weak h hn f hc)
    (bohr_equilibrium_energy_atomless h hC lo) (bohr_equilibrium_energy_atomless h hC hi)
    (mass_pos h hm β)
  have he := hd.add hp
  rw [add_zero] at he
  filter_upwards [hf,hb.eventually_lt_const hε,he.eventually_lt_const hε,
    eventually_ge_atTop (2:ℕ)] with d h1 h2 h3 h4
  simp only [if_pos h4] at h3
  exact ⟨h1,h2,h3⟩

/-- A failure at arbitrarily large sizes would select a counterexample
sequence under the same pointwise and eventual conditions. -/
theorem all_choices {X : ℕ → Type*} (P H G : ∀ d, X d → Prop)
    (hp : ∀ d, ∃ x, P d x)
    (hh : ∀ᶠ d in atTop, ∃ x, P d x ∧ H d x)
    (hs : ∀ x : (∀ d, X d), (∀ d, P d (x d)) → (∀ᶠ d in atTop, H d (x d)) →
      ∀ᶠ d in atTop, G d (x d)) :
    ∀ᶠ d in atTop, ∀ x, P d x → H d x → G d x := by
  classical
  have hall (d : ℕ) : ∃ x, P d x ∧ ((∃ y, P d y ∧ H d y) → H d x) ∧
      (G d x → ∀ y, P d y → H d y → G d y) := by
    by_cases h : ∀ y, P d y → H d y → G d y
    · by_cases he : ∃ y, P d y ∧ H d y
      · obtain ⟨y,hp',hh'⟩ := he
        exact ⟨y,hp',fun _ => hh',fun _ => h⟩
      · obtain ⟨y,hy⟩ := hp d
        exact ⟨y,hy,fun hh' => (he hh').elim,fun _ => h⟩
    · push Not at h
      obtain ⟨y,hp',hh',hg'⟩ := h
      exact ⟨y,hp',fun _ => hh',fun hg => (hg' hg).elim⟩
  choose x hx using hall
  exact (hs x (fun d => (hx d).1) (hh.mono fun d hd => (hx d).2.1 hd)).mono
    fun d hd => (hx d).2.2 hd

#print axioms on_sequence
#print axioms all_choices
end SixBirdsBH.Replica.Gravitational.TwinRecord
