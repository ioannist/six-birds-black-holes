import SixBirdsBH.Replica.Gravitational.LaunchReceiving

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

open SixBirdsBH.Closure.NativeEvolution
variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    {B : Marks (n+1) → Type*} [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)]
variable {Ω : Type*} [Fintype Ω]

/-- Every temporal mark and every later terminal time on the
same clock. Binning uses the actual trace, the original finite
sampled word and any unchanged prior on history labels. -/
theorem launch (q : ℕ) (order : W ≃ Fin (n+1)) {L : Ω → ℕ} {depth : Ω → Fin n → ℕ}
    (x : ∀ w, NativeHistory order (L w) (depth w))
    (ρ : Ω → Density (Basis W)) (hρ : ∀ w, Native (ρ w).matrix) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ε < 1 ∧ 2 * ε^2 < δ ∧
    Stable q (fun w k => purity (cutState order (x w) (ρ w) k)) δ ∧
    ∀ (d : Design (n+1) ε)
      (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : Run d E)
      (B : Marks (n+1) → Type*) [∀ j, NormedAddCommGroup (B j)]
      [∀ j, InnerProductSpace ℂ (B j)] (s : Sectors r B) (p : Spectrum s)
      (t : ℝ), d.T (n+1) ≤ t →
      ∀ μ : Ω → ℝ,
      let M := fun w (k : Marks (n+1)) =>
        p.receiving (nativeSampledSchedule order (x w)) (Sectors.date d t k) (ρ w).matrix
      Agreement q μ (fun w k => purity (cutState order (x w) (ρ w) k))
        (fun w k => (Matrix.trace (M w k * M w k)).re) := by
  obtain ⟨δ,hd,h⟩ := native_return q order x ρ hρ
  obtain ⟨e,he,he1,hgap⟩ := admissible_accuracy hd
  have he' : 0 < e/2 := by linarith
  have ht' : e/2 < 1 := by linarith
  have hg : 2*(e/2)^2 < δ := by nlinarith
  refine ⟨δ,e/2,hd,he',ht',hg,h,?_⟩
  intro d E _ _ r B _ _ s p t ht μ M
  let Q := fun w k => purity (cutState order (x w) (ρ w) k)
  have heq : (fun w k => (Matrix.trace (M w k * M w k)).re) =
      stagePurity (fun _ => s.weights t) Q := by
    funext w k
    unfold M
    rw [p.raw]
    exact radiation_purity _ _ _ (fun j _ => by simp)
  rw [heq]
  exact (h.2 _ he' ht'.le hg (fun _ => s.weights t) (fun _ _ _ => sq_nonneg _)
    (fun _ _ => s.mass _) (fun _ k => s.miss k _ (Sectors.admissible ht k))).2 μ

#print axioms launch
end SixBirdsBH.Replica.Gravitational.Launch
