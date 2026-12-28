import SixBirdsBH.Closure.Smoothness.HeldFiltered

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open NormalRecordPrices
variable {A : Type*} [Norm A] {X Y : A → ℝ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Eight successive comparisons on the same prefix. The release
cell is still vacant. The receiver term is one full joint
purification for the two rails of the specified input. -/
structure Passage (H K : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (d : ℝ) (X Y : A → ℝ) where
  s : Stage K
  e : Sectors.Occ Unit → H
  he : Orthonormal ℂ e
  off : Pair → ℂ
  rows : s.Fields e d
  L₁ : A → ℝ
  L₂ : A → ℝ
  L₃ : A → ℝ
  L₄ : A → ℝ
  L₅ : A → ℝ
  L₆ : A → ℝ
  L₇ : A → ℝ
  displacement : Variation H X L₁ (s.cost e d off)
  q : Variation H L₁ L₂ (Real.sqrt (s.control d * s.qGain))
  p : Variation H L₂ L₃ (Real.sqrt (s.control d * s.pGain))
  writer : Variation H L₃ L₄ (precision d s.profile s.profileRow * s.profile)
  propagation : Variation H L₄ L₅ (precision d s.outgoing s.outgoingRow * s.outgoing)
  capture : Variation H L₅ L₆
    (Real.sqrt (noise d s.localMoment s.response (fun i => s.entering i)))
  calibration : Variation H L₆ L₇ (dial d s.receiver * s.receiver)
  storage : Variation H L₇ Y (dial d s.travel * s.travel)

theorem one_bank (hd : 0 < d) (hu : d ≤ 1/32) (c : Passage H K d X Y) :
    Price X Y (8*d) := by
  have hw := writer_fan hd c.s.qGain c.s.pGain c.s.rowGain
  have h₁ := chain (paid c.displacement (c.s.met c.e c.he hd c.off))
    (chain (paid c.q hw.1) (chain (paid c.p hw.2.1)
      (paid c.writer (precise hd c.s.profile c.s.profileRow).2.1)))
  have h₂ := chain (paid c.propagation (precise hd c.s.outgoing c.s.outgoingRow).2.1)
    (chain (paid c.capture (c.s.entering_cost hd hu (c.s.on_code c.e c.he c.rows)))
      (chain (paid c.calibration (dial_cost hd.le _)) (paid c.storage (dial_cost hd.le _))))
  intro a ha
  linarith [chain h₁ h₂ a ha]

/-- Every passage replaces the corresponding bank in the actual
chronology. The surrounding functional includes the retained earlier
outputs, the remaining code and both references. -/
theorem serial (hd : 0 < d) (hu : d ≤ 1/32) (u : ℕ → A → ℝ)
    (p : ∀ i < m, Passage H K d (u (i+1)) (u i)) :
    Price (u m) (u 0) (m*(8*d)) := by
  induction m with
  | zero => intro a _; simp
  | succ m ih =>
    have h := chain (one_bank hd hu (p m (by omega))) (ih fun i hi => p i (by omega))
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((m:ℝ)*(8*d))]
    exact h

#print axioms one_bank
#print axioms serial
end SixBirdsBH.Closure.Smoothness.HeldDiary
