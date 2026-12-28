import SixBirdsBH.Replica.Gravitational.NativePurityEntries
import SixBirdsBH.Replica.Gravitational.LogicalEmission

/-! The finite return in emission (iii). The accuracy is chosen before
the launch, word, preparation and prior. Its admissible interval contains
a positive number. Only the occupations at the prescribed marks enter
the return, so no all-time Markov comparison is required of the physical
source. A separate theorem constructs the entire finite Markov schedule. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.NativePurityCone
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Limits.NativeSaturationTime SixBirdsBH.Limits.NativeNearestGrid
open SixBirdsBH.Replica.Gravitational.LogicalEmission
open Filter Topology

variable {Ω : Type*} [Fintype Ω] {N : ℕ}

abbrev Marks (N : ℕ) := Fin (N + 1)

/-- Full vector law and the two time rows, including the actual conditioning
masses. No injectivity of the realization map from history labels is assumed. -/
def Agreement (r : ℕ) (μ : Ω → ℝ) (q b : Ω → Marks N → ℝ) : Prop :=
  (∀ w, μ w ≠ 0 → ∀ k, bin r (b w k) = bin r (q w k)) ∧
  (∀ a : Marks N → ℕ,
    (∑ w, if (fun k => bin r (b w k)) = a then μ w else 0) =
      ∑ w, if (fun k => bin r (q w k)) = a then μ w else 0) ∧
  (∀ (k l : Marks N) (a c : ℕ),
    let d := ∑ w, if bin r (b w k) = a then μ w else 0
    let d₀ := ∑ w, if bin r (q w k) = a then μ w else 0
    d = d₀ ∧
    (∑ w, if bin r (b w l) = c ∧ bin r (b w k) = a then μ w else 0) / d =
    (∑ w, if bin r (q w l) = c ∧ bin r (q w k) = a then μ w else 0) / d₀)

/-- Occupation at mark k, in stage j. The weaker instance allowing
a different probability vector for each word also covers a common one. -/
def stagePurity (p : Ω → Marks N → Marks N → ℝ) (q : Ω → Marks N → ℝ)
    (w : Ω) (k : Marks N) : ℝ := ∑ j, (p w k j)^2 * q w j

def Stable (r : ℕ) (q : Ω → Marks N → ℝ) (δ : ℝ) : Prop :=
  (∀ w k, ∀ x : ℝ, |x - q w k| < δ → bin r x = bin r (q w k)) ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 2 * ε^2 < δ →
    ∀ p : Ω → Marks N → Marks N → ℝ, (∀ w k j, 0 ≤ p w k j) →
      (∀ w k, (∑ j, p w k j) = 1) → (∀ w k, 1 - p w k k ≤ ε^2) →
      (∀ w k, q w k - 2*ε^2 ≤ stagePurity p q w k ∧ stagePurity p q w k ≤ q w k + ε^4) ∧
      ∀ μ : Ω → ℝ, Agreement r μ q (stagePurity p q)

theorem one_budget {q : Ω → Marks N → ℝ} (r : ℕ)
    (hq : ∀ w k, 0 ≤ q w k ∧ q w k ≤ 1)
    (hl : ∀ w k, ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, |x - q w k| < d → bin r x = bin r (q w k)) :
    ∃ δ : ℝ, 0 < δ ∧ Stable r q δ := by
  choose d hd hb using hl
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ w k, t < d w k :=
    eventually_all.mpr fun w => eventually_all.mpr fun k => Iio_mem_nhds (hd w k)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ht
  have hc : ∀ w k, ∀ x : ℝ, |x - q w k| < δ → bin r x = bin r (q w k) := by
    intro w k x hx
    apply hb w k x
    exact hh (y := |x - q w k|) (by simpa [Real.dist_eq] using hx) w k
  refine ⟨δ,hδ,hc,?_⟩
  intro ε he he1 hgap p hp hs hmark
  have hshift : ∀ w k, q w k - 2*ε^2 ≤ stagePurity p q w k ∧
      stagePurity p q w k ≤ q w k + ε^4 := by
    intro w k
    obtain ⟨ha,hb',hc',hd'⟩ := stage_amplitude_error_to_purity_bounds.{0,0}.2
      (p w k) (q w) k ε (hp w k) (hs w k) (hq w) (hmark w k)
    exact ⟨(sub_le_sub_left hb' _).trans ha, hc'.trans (add_le_add_right hd' _)⟩
  exact ⟨hshift, fun μ => bin_margin_invariance_joint_laws (bin r) μ q (stagePurity p q)
    (fun _ _ => δ) ε he.le he1 (fun w _ => hc w) (fun w _ => hshift w)
    (fun _ _ _ => hgap)⟩

theorem admissible_accuracy {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * ε ^ 2 < δ := by
  let ε := min 1 (δ / 4)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have h1 : ε ≤ 1 := min_le_left _ _
  refine ⟨ε,he,h1,?_⟩
  have h2 : ε ≤ δ / 4 := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]

theorem Stable.cascade {r : ℕ} {q : Ω → Marks N → ℝ} {δ : ℝ}
    (h : Stable r q δ) (hN : 1 ≤ N) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hgap : 2 * ε ^ 2 < δ) :
    ∃ (Γ : Fin N → ℝ) (t : Marks N → ℝ) (p : Marks N → ℝ → ℝ),
      (∀ k, 0 < Γ k) ∧ t 0 = 0 ∧ StrictMono t ∧
      p 0 0 = 1 ∧ (∀ j, j ≠ 0 → p j 0 = 0) ∧
      (∀ s, 0 ≤ s → ∀ j, 0 ≤ p j s) ∧ (∀ s, 0 ≤ s → (∑ j, p j s) = 1) ∧
      (∀ s, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 s) s) ∧
      (∀ (k : Fin N) (s : ℝ),
        HasDerivAt (p k.succ)
          (Γ k * p k.castSucc s -
            (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ s else 0)) s) ∧
      (∀ k, 1 - p k (t k) ≤ ε^2) ∧
      (∀ s, t (Fin.last N) ≤ s → 1 - p (Fin.last N) s ≤ (1/3 : ℝ) * ε^2) ∧
      ∀ μ : Ω → ℝ, Agreement r μ q (stagePurity (fun _ k j => p j (t k)) q) := by
  obtain ⟨Γ,t,hΓ,ht0,hmono,⟨p,h0,hz,hp,hs,hder0,hder⟩,hmarks⟩ :=
    autonomous_hierarchical_cascade_marks hN he he1
  obtain ⟨hclose,hlate⟩ := hmarks p h0 hz hp hs hder0 hder
  have ht (k : Marks N) : 0 ≤ t k := ht0.symm.le.trans (hmono.monotone (Fin.zero_le k))
  have ho : ∀ k, 1 - p k (t k) ≤ ε^2 := by
    intro k
    by_cases hk : k = 0
    · rw [hk, ht0, h0, sub_self]
      exact sq_nonneg _
    · exact (hclose k (Nat.pos_of_ne_zero (fun e => hk (Fin.ext e)))).2
  exact ⟨Γ,t,p,hΓ,ht0,hmono,h0,hz,hp,hs,hder0,hder,ho,fun s hst => (hlate s hst).1,
    (h.2 ε he he1 hgap (fun _ k j => p j (t k))
      (fun _ k => hp _ (ht k)) (fun _ k => hs _ (ht k)) (fun _ => ho)).2⟩

variable {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ}

/-- The finite label may include the whole syntax, formation, diary,
and any classical selection shared by the readouts. -/
theorem native_return (r : ℕ) (order : W ≃ Fin (n+1)) {L : Ω → ℕ} {depth : Ω → Fin n → ℕ}
    (x : ∀ w, NativeHistory order (L w) (depth w)) (ρ : Ω → Density (Basis W))
    (hρ : ∀ w, Native (ρ w).matrix) :
    let q : Ω → Marks (n+1) → ℝ := fun w k =>
      nativePrefixPurity (physicalCut order k.val) order (x w) k.val (ρ w)
    ∃ δ : ℝ, 0 < δ ∧ Stable r q δ := by
  letI : Nonempty W := ⟨order.symm 0⟩
  intro q
  exact one_budget r (fun w k => by
    have hc := native_cut_margin order (x w) k.val r (ρ w) (hρ w)
    exact ⟨hc.1.le, hc.2.1⟩)
    (fun w k => (native_cut_margin order (x w) k.val r (ρ w) (hρ w)).2.2.2)

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z]

def diaryInput (d : Option (D → Bool)) (f : F → Bool) : Density (Basis (ClassicalWires D F Z)) :=
  match d with
  | none => (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight
  | some a => (classicalScheduleInitial (Z:=Z) a f).marginalRight

theorem original_return (r : ℕ) (order : ClassicalWires D F Z ≃ Fin (n+1))
    {L : Ω → ℕ} {depth : Ω → Fin n → ℕ} (x : ∀ w, NativeHistory order (L w) (depth w))
    (d : Ω → Option (D → Bool)) (f : Ω → F → Bool) :
    let q : Ω → Marks (n+1) → ℝ := fun w k =>
      nativePrefixPurity (physicalCut order k.val) order (x w) k.val
        (diaryInput (Z:=Z) (d w) (f w))
    ∃ δ : ℝ, 0 < δ ∧ Stable r q δ := by
  apply native_return r order x (fun w => diaryInput (Z:=Z) (d w) (f w))
  intro w
  cases d w with
  | none => exact quantum_entries (f w)
  | some a => exact classical_entries a (f w)

#print axioms one_budget
#print axioms admissible_accuracy
#print axioms Stable.cascade
#print axioms native_return
#print axioms original_return
end SixBirdsBH.Replica.Gravitational.NativePurityCone
