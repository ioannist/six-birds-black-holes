import SixBirdsBH.Access.TomographyEffects
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace SixBirdsBH.Architecture

/-- N equal probability cells, with an extra exact upper endpoint. N=0 is
the total one-value coarse observation. This acts on laws, not samples. -/
def probabilityBin (N : ℕ) (p : ℝ) : Fin (N+1) :=
  ⟨min N ⌊(N : ℝ)*p⌋₊,lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.lt_succ_self _)⟩

def binValue {N : ℕ} (b : Fin (N+1)) : ℝ := (b.val : ℝ)/N

theorem probability_bin_zero (N : ℕ) : probabilityBin N 0=0 := by
  apply Fin.ext
  simp [probabilityBin]

theorem probability_bin_one (N : ℕ) : (probabilityBin N 1).val=N := by
  simp [probabilityBin]

theorem probability_bin_coarse (p : ℝ) : probabilityBin 0 p=0 := by
  apply Fin.ext
  simp [probabilityBin]

theorem probability_bin_val (N : ℕ) (p : ℝ) (hp : p≤1) :
    (probabilityBin N p).val=⌊(N : ℝ)*p⌋₊ := by
  have hh : ⌊(N : ℝ)*p⌋₊≤N := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) N])
  exact Nat.min_eq_right hh

theorem probability_bin_interval (N : ℕ) (hN : 0<N) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    binValue (probabilityBin N p)≤p ∧ p<binValue (probabilityBin N p)+1/(N : ℝ) := by
  have hn : 0<(N : ℝ) := by exact_mod_cast hN
  have hl := Nat.floor_le (show 0≤(N : ℝ)*p from mul_nonneg (le_of_lt hn) hp)
  have hu := Nat.lt_floor_add_one ((N : ℝ)*p)
  unfold binValue
  rw [probability_bin_val N p hp1]
  constructor
  · apply (div_le_iff₀ hn).mpr
    simpa only [mul_comm] using hl
  · have he : p<((⌊(N : ℝ)*p⌋₊ : ℝ)+1)/(N : ℝ) := by
      apply (lt_div_iff₀ hn).mpr
      simpa only [mul_comm] using hu
    simpa only [add_div,one_div] using he

theorem probability_bin_error (N : ℕ) (hN : 0<N) (p : ℝ) (hp : 0≤p) (hp1 : p≤1) :
    0≤p-binValue (probabilityBin N p) ∧ p-binValue (probabilityBin N p)<1/(N : ℝ) := by
  have h := probability_bin_interval N hN p hp hp1
  constructor <;> linarith

theorem same_bin_probability_close (N : ℕ) (hN : 0<N) (p q : ℝ)
    (hp : 0≤p) (hp1 : p≤1) (hq : 0≤q) (hq1 : q≤1)
    (he : probabilityBin N p=probabilityBin N q) : |p-q|<1/(N : ℝ) := by
  have ha := probability_bin_interval N hN p hp hp1
  have hb := probability_bin_interval N hN q hq hq1
  rw [he] at ha
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end SixBirdsBH.Architecture
