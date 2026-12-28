import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryOrdinary

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open scoped FourierTransform
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {Ω η : ℝ}

variable [CompleteSpace H]

/-- At the specified time and for all admissible polar completions,
all the tests refer to the same unconditioned ordinary radiation state.
There is no dimension factor, cutoff on outgoing photons or finite entropy
assumption. -/
theorem one_bit (hk : 0 < κ) (hb : 0 < β) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ μ in atTop, ∀ o : Ordinary H F κ β η μ,
      |o.vacuum-1/2| ≤ ε ∧
      (∀ (c : Cross o.d) (r : ℂ), ‖r‖ ≤ 1 → ‖o.coherence c r‖ ≤ ε) ∧
      (∀ i, o.eigen i ≤ 1/2+ε) ∧
      ENNReal.ofReal (1-ε) ≤ entropy o.eigen := by
  let a := min (ε/2) (ε*log 2/4)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ha : 0 < a := by unfold a;positivity
  have ha₁ : a ≤ ε/2 := min_le_left _ _
  have ha₂ : a ≤ ε*log 2/4 := min_le_right _ _
  filter_upwards [eventually_ge_atTop (1:ℝ),final_span hk hb hη,
    survival (H := H) (F := F) hk hb hη ha,
    (leakage_zero hη κ β).eventually (gt_mem_nhds ha)] with μ hm ht hs hg
  intro o
  have hp := one_pos.trans_le hm
  have ht' : 0 ≤ duration κ β η μ := (by positivity : 0 ≤ μ^8).trans ht
  have hh : 1-share μ ≤ leakage κ β η μ := le_add_of_nonneg_left (by positivity)
  have hi := hs o.p
  have hu (i : ℕ) : o.eigen i ≤ 1/2+(a+a) :=
    (o.eigen_bound hm ht' hi i).trans (by linarith)
  refine ⟨o.vacuum_bound hm |>.trans (by linarith),
    fun c r hr => (o.cross_bound hm ht' c r hr).trans (by linarith),
    fun i => (hu i).trans (by linarith),?_⟩
  apply le_trans _ (bit o.positive o.trace hu)
  apply ENNReal.ofReal_le_ofReal
  rw [sub_le_sub_iff_left,div_le_iff₀ hl]
  linarith

#print axioms one_bit
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
