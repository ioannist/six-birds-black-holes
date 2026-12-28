import SixBirdsBH.Replica.Gravitational.ThermalMarkVolume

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
variable {x y u h s a b d φ κ β C : ℝ}
variable {i j : ℕ}

/-- Momentum endpoints for the original v = V(2√μ), with Φ = βμ. -/
def vol (μ : ℝ) := V (2*√μ)
theorem vol_pos (hm : 0 < μ) : 0 < vol μ := V_pos (by positivity)

theorem endpoint_exists (a : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ V t = max 0 a := by
  let t := (max 0 a * (8*π^4) + 1)/(2*π)
  have ht : 0 < t := by unfold t; positivity
  have he : 2*π*t-1 = max 0 a * (8*π^4) := by unfold t;field_simp;ring
  have hu : max 0 a ≤ V t := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 8*π^4 by positivity)
    apply le_trans _ (V_bounds ht.le).1
    rw [he]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
  obtain ⟨z,hz,hv⟩ := intermediate_value_Icc ht.le V_cont.continuousOn
    (show max 0 a ∈ Set.Icc (V 0) (V t) from ⟨by rw [V_zero];apply le_max_left,hu⟩)
  exact ⟨z,hz.1,hv⟩

def point (μ : ℝ) (i : ℕ) := (endpoint_exists (i * vol μ)).choose
def slot (μ s : ℝ) := ⌊V s / vol μ⌋₊

theorem point_nonneg (μ : ℝ) (i : ℕ) : 0 ≤ point μ i :=
  (endpoint_exists _).choose_spec.1

theorem point_value (hm : 0 < μ) (i : ℕ) : V (point μ i) = i*vol μ := by
  have hv := vol_pos hm
  exact (endpoint_exists _).choose_spec.2.trans (max_eq_right (by positivity))

theorem point_order (hm : 0 < μ) : StrictMono (point μ) := by
  intro i j hi
  rw [← V_inc.lt_iff_lt (point_nonneg _ _) (point_nonneg _ _),point_value hm,point_value hm]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi) (vol_pos hm)

theorem bracket_slot (hm : 0 < μ) (hs : 0 ≤ s) :
    point μ (slot μ s) ≤ s ∧ s < point μ (slot μ s+1) := by
  have hv := vol_pos hm
  have hl := (le_div_iff₀ hv).mp (Nat.floor_le (div_nonneg (V_nonneg hs) hv.le))
  have hu := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (V s/vol μ))
  rw [← V_inc.le_iff_le (point_nonneg _ _) hs,← V_inc.lt_iff_lt hs (point_nonneg _ _),
    point_value hm,point_value hm,Nat.cast_succ]
  exact ⟨hl,hu⟩

theorem pair_contains (hm : 0 < μ) (hs : 2*√μ ≤ s) :
    s ≤ point μ (2*slot μ s) ∧ point μ (2*slot μ s+2) ≤ s+1 := by
  have hn : 0 ≤ s := le_trans (by positivity) hs
  have hv := vol_pos hm
  have hl : 1 ≤ slot μ s :=
    Nat.le_floor (by
      rw [Nat.cast_one]
      exact (one_le_div hv).mpr (V_inc.monotoneOn (show 0 ≤ 2*√μ by positivity) hn hs))
  obtain ⟨h0,h1⟩ := bracket_slot hm hn
  refine ⟨h1.le.trans ((point_order hm).monotone (by omega)),?_⟩
  apply (V_inc.le_iff_le (point_nonneg _ _) (show 0 ≤ s+1 by linarith)).mp
  apply le_trans _ (V_next hn)
  have he := V_inc.monotoneOn (point_nonneg _ _) hn h0
  rw [point_value hm] at he
  rw [point_value hm]
  push_cast
  have h' : (1:ℝ) ≤ slot μ s := by exact_mod_cast hl
  nlinarith

#print axioms vol
#print axioms vol_pos
#print axioms endpoint_exists
#print axioms point
#print axioms slot
#print axioms point_nonneg
#print axioms point_value
#print axioms point_order
#print axioms bracket_slot
#print axioms pair_contains
end SixBirdsBH.Replica.Gravitational.ThermalMark
