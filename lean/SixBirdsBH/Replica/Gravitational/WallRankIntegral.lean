import SixBirdsBH.Replica.Gravitational.WallRankRules

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {P Q : ℝ → ℝ → ℝ} {n : ℕ}

variable {p : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

def familyMean (μ : Measure ℝ) (p : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (t x : ℝ) :=
  ∫ y, mean p (P t) x y ∂μ

theorem Family.averaged (h : Family n P) (hμ : confined μ) (hp : Continuous p) :
    Family n (familyMean μ p P) := by
  have hc {P : ℝ → ℝ → ℝ} {p : ℝ → ℝ} (h : Continuous (Function.uncurry P)) (hp : Continuous p) : Continuous (Function.uncurry (familyMean μ p P)) := by
    refine hμ.cont (F := fun u : ℝ × ℝ => fun y => mean p (P u.1) u.2 y) ?_
    refine on_seg.cont (F := fun v : (ℝ × ℝ) × ℝ =>
      fun t => p t * P v.1.1 (line v.1.2 v.2 t)) ?_
    exact (hp.comp continuous_snd).mul (h.comp (show Continuous
      (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
        (z.1.1.1,line z.1.1.2 z.1.2 z.2)) by unfold line;fun_prop))
  induction n generalizing P p with
  | zero => exact hc h.cont hp
  | succ n ih =>
    let w (t : ℝ) := p t * (1-t)
    have hw : Continuous w := by unfold w;fun_prop
    have h₁ (t : ℝ) : ContDiff ℝ 1 (P t) := (h.fiber t).of_le (by exact_mod_cast n.succ_pos)
    have hd (t x : ℝ) :=
      hμ.diff (mean_cont hp (h₁ t).continuous)
        (mean_cont (p := w) hw ((h₁ t).continuous_deriv le_rfl))
        (mean_diff hp (h₁ t)) x
    refine ⟨hc h.cont hp,fun t x => (hd t x).differentiableAt,?_⟩
    rw [show (fun t => deriv (familyMean μ p P t)) =
      familyMean μ w (fun t => deriv (P t)) from
        funext fun t => funext fun x => (hd t x).deriv]
    exact ih h.slope hw

theorem Family.chords (h : Family (n+1) P) (hμ : confined μ) :
    Family n (fun t x => ∫ y, chord (P t) x y ∂μ) := by
  have ht := h.slope.averaged hμ (p := fun _ => 1) continuous_const
  unfold familyMean at ht
  simpa only [mean,one_mul,chord] using ht

#print axioms familyMean
#print axioms Family.averaged
#print axioms Family.chords
end SixBirdsBH.Replica.Gravitational.WallInverse
