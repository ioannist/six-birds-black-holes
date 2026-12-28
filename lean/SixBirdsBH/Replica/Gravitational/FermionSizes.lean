import SixBirdsBH.Replica.Gravitational.FermionPhysical

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory


variable (Q : Fin 2 → Fin 2 → ℝ)
  (hQ : ∀ i j, Q i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

variable {N p : ℕ → ℕ} {l : ℝ}

def width (i : ℕ) := 2*(i+1)
def count (l : ℝ) (i : ℕ) := ⌊(width i : ℝ)^2 / l⌋₊ + width i + 1

theorem widths : Tendsto width atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  unfold width;omega

theorem sizes (hl : 0 < l) : Sizes (count l) width l := by
  refine ⟨?_,fun i => by unfold width;omega,fun i => even_two_mul _,
    fun i => by unfold count;omega,widths,?_⟩
  · intro i j hij
    have hh : width i < width j := by unfold width;omega
    have hc : ⌊(width i : ℝ)^2 / l⌋₊ ≤ ⌊(width j : ℝ)^2 / l⌋₊ :=
      Nat.floor_mono (by gcongr)
    unfold count;omega
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp widths
  have hz : Tendsto (fun i => (width i : ℝ)⁻¹) atTop (𝓝 0) := ht.inv_tendsto_atTop
  have hU := (hz.add (hz.pow 2)).const_add (1/l)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,add_zero] at hU
  have hd : Tendsto (fun i => (count l i : ℝ) / (width i:ℝ)^2) atTop (𝓝 (1/l)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU ?_ ?_
    · intro i
      have hp : (0:ℝ) < width i := by unfold width; positivity
      rw [le_div_iff₀ (by positivity)]
      simp only [count,Nat.cast_add,Nat.cast_one]
      rw [div_mul_eq_mul_div,one_mul]
      linarith [Nat.lt_floor_add_one ((width i : ℝ)^2 / l)]
    · intro i
      have hp : (0:ℝ) < width i := by unfold width; positivity
      rw [div_le_iff₀ (by positivity)]
      simp only [count,Nat.cast_add,Nat.cast_one]
      have he : (1/l + ((width i:ℝ)⁻¹ + ((width i:ℝ)⁻¹)^2))*(width i:ℝ)^2 =
          (width i:ℝ)^2/l + width i + 1 := by field_simp;ring
      rw [he]
      linarith [Nat.floor_le (by positivity : 0 ≤ (width i:ℝ)^2/l)]
  simpa only [inv_div,div_one] using hd.inv₀ (by positivity)

#print axioms sizes
end SixBirdsBH.Replica.Gravitational.Fermion
