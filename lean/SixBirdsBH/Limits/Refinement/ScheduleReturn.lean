import SixBirdsBH.Limits.Refinement.Padding
import SixBirdsBH.Limits.Refinement.Returns

/-! Original-target returns of the actual spectator construction. The same
source law and actual schedule labels are used at BOTH times. These are joint
law and conditional-row returns, not a conclusion from one-time entropies.
The readout explicitly projects back to the original physical carrier. -/
noncomputable section
namespace SixBirdsBH.Limits.Refinement
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {I W V E Y Z : Type*} [Fintype I]
  [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : W ≃ Fin n}

theorem padding_two_time_return (μ : FiniteLaw I) (S : I → LegalSchedule order)
    (ρ : I → Density (Basis W × Basis E))
    (current : Density (Basis W × Basis E) → Y)
    (future : Density (Basis W × Basis E) → Z) (t s : ℕ) :
    μ.push (fun i =>
      (current (Padding.project (Padding.evolve (Padding.padWord (V:=V) ((S i).compiled t))
          (Padding.padSource (V:=V) (ρ i)))),
       future (Padding.project (Padding.evolve (Padding.padWord (V:=V) ((S i).compiled s))
          (Padding.padSource (V:=V) (ρ i)))))) =
    μ.push (fun i => (current ((S i).state (ρ i) t), future ((S i).state (ρ i) s))) := by
  simp_rw [Padding.schedule_state_return]

/-- The actual constructed Bayes rows return too, including their retained
zero-mass convention. A gravitational or tropical row identity is not assumed. -/
theorem padding_conditional_future_return (μ : FiniteLaw I) (S : I → LegalSchedule order)
    (ρ : I → Density (Basis W × Basis E))
    (current : Density (Basis W × Basis E) → Y)
    (future : Density (Basis W × Basis E) → Z) (t s : ℕ) (y : Y) :
    μ.conditional
      (fun i => current (Padding.project (Padding.evolve
        (Padding.padWord (V:=V) ((S i).compiled t)) (Padding.padSource (V:=V) (ρ i)))))
      (fun i => FiniteLaw.point (future (Padding.project (Padding.evolve
        (Padding.padWord (V:=V) ((S i).compiled s)) (Padding.padSource (V:=V) (ρ i)))))) y =
    μ.conditional (fun i => current ((S i).state (ρ i) t))
      (fun i => FiniteLaw.point (future ((S i).state (ρ i) s))) y := by
  simp_rw [Padding.schedule_state_return]

end SixBirdsBH.Limits.Refinement
