import SixBirdsBH.Closure.Smoothness.NormalProgrammeBill

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open FieldPortCalibration
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- At the actual stopped port. x is the measured ordered state
in the physical chart, before replacing the finite controls.
No purified vector or measured element is changed on another
observer branch. -/
structure Resource (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (ρ : Density (Port R)) where
  π : Algebra H
  inlet : Ports → L → H
  chart : Chart π inlet
  v : L
  w : L
  hv : ‖v‖ = 1
  hw : ‖w‖ = 1
  orthogonal : ⟪v,w⟫_ℂ = 0
  x : H
  hx : ‖x‖ = 1
  visible : ∀ A, (A*(ports ρ).matrix).trace = ⟪x,π A x⟫_ℂ
  V : Matrix (Fin 4) (Fin 4) ℝ
  V₀ : Matrix (Fin 4) (Fin 4) ℝ
  localScale : ∀ i j, |V i j - V₀ i j| < (1/400-energy V₀)/4
  p : ℕ → ℝ
  hp : ∀ i, 0 ≤ p i
  distribution : HasSum p 1
  moment : HasSum (fun i : ℕ => (i:ℝ)*p i) (energy V)
  vacuum : p 0 = (⟪x,filtered inlet v w⟫_ℂ).re^2

omit [DecidableEq R] in
theorem prepare {ρ : Density (Port R)} (a : Resource H L ρ) :
    (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20 :=
  calibrated a.π a.inlet a.chart a.v a.w a.hv a.hw a.orthogonal a.x a.hx
    (ports ρ) a.visible a.V a.V₀ a.localScale a.p a.hp a.distribution a.moment a.vacuum

theorem reduce (e : I ≃ O × J) (X Y : CMatrix I I) :
    traceNorm (partialTraceRight (relocate e X) - partialTraceRight (relocate e Y)) ≤
      traceNorm (X-Y) := by
  apply le_trans _ (partial_traceNorm_le e (X-Y))
  apply le_of_eq
  congr 1
  ext i j
  simp [partialTraceRight,relocate,Finset.sum_sub_distrib]

/-- This second state is the actual completed source with both flags.
The reference is retained up to the port restriction. -/
theorem stopped {ρ σ : Density (Port R)} (a : Resource H L ρ)
    (h : Carries N σ ρ) :
    traceNorm ((ports σ).matrix-source.matrix) ≤ 1/10 + 2*allowance ∧
    traceNorm ((outer (ports σ)).matrix-bBlock.matrix) ≤ 33/250 ∧
    1199/1620 - allowance < mass completedRecords (blocks (test R) σ) := by
  have hr : traceNorm ((ports σ).matrix - (ports ρ).matrix) ≤ 2*allowance :=
    (reduce (Equiv.prodComm _ _) σ.matrix ρ.matrix).trans (prices h)
  have hc := prepare a
  have h₁ := three _ _ _ hr
    (show traceNorm ((ports ρ).matrix-source.matrix) ≤ 1/10 by linarith)
  have he := contract (test R) σ.matrix ρ.matrix
  have hh := (abs_le.mp (mass_stability completedRecords (blocks (test R) σ)
    (blocks (test R) ρ) ((normalized _ _).trans (normalized _ _).symm))).1
  have ht : halfDistance (blocks (test R) σ) (blocks (test R) ρ) ≤ allowance :=
    he.trans (by linarith [prices h])
  rw [marginal ρ] at hh
  refine ⟨by linarith, (outer_bound _).trans (h₁.trans (by norm_num [allowance])),?_⟩
  linarith [ideal_mass (ports ρ) hc]

#print axioms prepare
#print axioms reduce
#print axioms stopped
end SixBirdsBH.Closure.Smoothness.NormalProgramme
