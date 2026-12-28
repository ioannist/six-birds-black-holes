import SixBirdsBH.Replica.Gravitational.WallRankFamily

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

theorem Family.add (h : Family n P) (k : Family n Q) :
    Family n (fun t x => P t x + Q t x) := by
  induction n generalizing P Q with
  | zero => exact h.cont.add k.cont
  | succ n ih =>
    refine ⟨h.cont.add k.cont,fun t => (h.diff t).add (k.diff t),?_⟩
    rw [show (fun t => deriv (fun x => P t x + Q t x)) =
      (fun t x => deriv (P t) x + deriv (Q t) x) from
      funext fun t => funext fun x => (((h.diff t x).hasDerivAt).add
        ((k.diff t x).hasDerivAt)).deriv]
    exact ih h.slope k.slope

theorem Family.sub (h : Family n P) (k : Family n Q) :
    Family n (fun t x => P t x - Q t x) := by
  induction n generalizing P Q with
  | zero => exact h.cont.sub k.cont
  | succ n ih =>
    refine ⟨h.cont.sub k.cont,fun t => (h.diff t).sub (k.diff t),?_⟩
    rw [show (fun t => deriv (fun x => P t x - Q t x)) =
      (fun t x => deriv (P t) x - deriv (Q t) x) from
      funext fun t => funext fun x => (((h.diff t x).hasDerivAt).sub
        ((k.diff t x).hasDerivAt)).deriv]
    exact ih h.slope k.slope

theorem Family.mul (h : Family n P) (k : Family n Q) :
    Family n (fun t x => P t x * Q t x) := by
  induction n generalizing P Q with
  | zero => exact h.cont.mul k.cont
  | succ n ih =>
    refine ⟨h.cont.mul k.cont,fun t => (h.diff t).mul (k.diff t),?_⟩
    rw [show (fun t => deriv (fun x => P t x * Q t x)) =
      (fun t x => deriv (P t) x * Q t x + P t x * deriv (Q t) x) from
      funext fun t => funext fun x => (((h.diff t x).hasDerivAt).mul
        ((k.diff t x).hasDerivAt)).deriv]
    exact (ih h.slope k.lower).add (ih h.lower k.slope)

theorem Family.uniform (h : Family n P) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) 2, ∀ x, |x| ≤ b → |P t x| ≤ K := by
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 2)).prod
    (isCompact_Icc (a := -b) (b := b))).exists_bound_of_continuousOn h.cont.continuousOn
  exact ⟨max K 0,le_max_right _ _,fun t ht x hx =>
    (hK (t,x) ⟨ht,abs_le.mp hx⟩).trans (le_max_left _ _)⟩

theorem Family.lip (h : Family (n+1) P) (b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) 2, Lip b K (P t) := by
  obtain ⟨K,hk,hp⟩ := h.slope.uniform b
  exact ⟨K,hk,fun t ht => lip_diff (fun x => (h.diff t x).hasDerivAt) (hp t ht)⟩

#print axioms Family.add
#print axioms Family.sub
#print axioms Family.mul
#print axioms Family.uniform
#print axioms Family.lip
end SixBirdsBH.Replica.Gravitational.WallInverse
