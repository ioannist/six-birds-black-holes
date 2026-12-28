import SixBirdsBH.Replica.Gravitational.WallWidthInverse

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

variable {j : ℕ} {u v : Fin d}
variable {C : Type*} {E : C → Type*} {σ : (Σ k, E k) ≃ Fin d}

def newSlot (j : ℕ) (u : Fin d) := u.val / (d/j)

def Aligned (σ : (Σ k, E k) ≃ Fin d) (j : ℕ) :=
  ∀ k (i r : E k), newSlot j (σ ⟨k,i⟩) = newSlot j (σ ⟨k,r⟩)

theorem index_spread (hj : 0 < j) (hjd : j ≤ d) (he : newSlot j u = newSlot j v) :
    (u.val:ℝ) - v.val ≤ ((d/j:ℕ):ℝ) := by
  have hh : 0 < d/j := Nat.div_pos hjd hj
  have hu := Nat.mod_add_div u.val (d/j)
  have hv := Nat.mod_add_div v.val (d/j)
  have hm := Nat.mod_lt u.val hh
  unfold newSlot at he
  rw [he] at hu
  rw [_root_.sub_le_iff_le_add]
  exact_mod_cast (show u.val ≤ d/j+v.val by omega)

theorem cell_gap (hj : 0 < j) (hjd : j ≤ d) (he : newSlot j u = newSlot j v) :
    |((u.val:ℝ)+1)/d - ((v.val:ℝ)+1)/d| ≤ (j:ℝ)⁻¹ := by
  have hd := hj.trans_le hjd
  have hh : ((d/j:ℕ):ℝ)*(j:ℝ) ≤ d := by exact_mod_cast Nat.div_mul_le_self d j
  have hw : ((d/j:ℕ):ℝ)/(d:ℝ) ≤ (j:ℝ)⁻¹ := by
    rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hh
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (d:ℝ))]
  apply le_trans _ hw
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (by positivity)
  · linarith [index_spread hj hjd he.symm]
  · linarith [index_spread hj hjd he]

include hl hm hf in
theorem rank_spread (hj : 0 < j) (hjd : j ≤ d) (he : newSlot j u = newSlot j v) :
    |classicalLocation hl u - classicalLocation hl v| ≤
      ((lowerScale lam m)⁻¹)^(2/3:ℝ) * (j:ℝ)^((-2:ℝ)/3) := by
  exact inverse_width hl hm hf (raw_locations hl v).1 (raw_locations hl u).1 (by positivity)
    (by rw [(raw_locations hl v).2.1,(raw_locations hl u).2.1];exact cell_gap hj hjd he)

#print axioms newSlot
#print axioms Aligned
#print axioms index_spread
#print axioms cell_gap
#print axioms rank_spread
end SixBirdsBH.Replica.Gravitational.WallInverse
