import SixBirdsBH.Replica.Gravitational.LaunchDrift

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Design
variable (d : Design N ε)

/-- Previous lead in the isolated comparison. No earlier edge
acts on either of the two occupied body sectors. -/
def inverse (contact : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0,_ => 0
  | i+1,t => d.g i * contact i (d.L i+t)

/-- The interaction picture uses the *one actual* inverse propagator
applied to the comparison. The first row at 0 is the ideal vector
at the preceding cut. The last row is the isolated emission tail.
Admit the one-lead spectral estimates, not the cascade accuracy. -/
structure Flight (i : ℕ) {u : ℝ} (hu : d.Permitted i u)
    (contact : ℕ → ℝ → ℂ) (v z : E) where
  path : ℝ → E
  lower : ℝ → E
  upper : ℝ → E
  zero : path 0 = v
  below : ∀ t ∈ Ico 0 u, ‖lower t‖ ≤ 1
  above : ∀ t ∈ Ico 0 u, ‖upper t‖ ≤ 1
  equation : ∀ t ∈ Icc 0 u, HasDerivAt path
    (d.inverse contact i t • lower t + (d.forward i:ℂ) • upper t) t
  isolated : ‖z-path u‖ ≤ d.emit i u

variable {d} {contact : ℕ → ℝ → ℂ}
def PacketTail (d : Design N ε) (contact : ℕ → ℝ → ℂ) :=
  ∀ i t, 0 < t → ‖contact i t‖ ≤ |d.cross (d.g i)| / t^2

theorem inverse_le (h : d.PacketTail contact) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖d.inverse contact i t‖ ≤ d.bill i / (d.age i+t)^2 := by
  cases i with
  | zero => simp [inverse,bill]
  | succ i =>
    have hl := d.length i
    rw [inverse,norm_mul,Complex.norm_real,Real.norm_eq_abs,bill,age,recoil,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h i _ (by linarith)) (abs_nonneg _)

theorem flight {i : ℕ} {u : ℝ} {hu : d.Permitted i u} {v z : E}
    (h : d.PacketTail contact) (r : d.Flight i hu contact v z) :
    ‖z - v‖ ≤ 3*d.share := by
  rw [← r.zero]
  refine d.segment i hu _ (fun t => d.inverse contact i t • r.lower t)
    (fun t => (d.forward i:ℂ) • r.upper t) z r.equation ?_ ?_ r.isolated
  · intro t ht
    rw [norm_smul]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (r.below t ht))
      (inverse_le h i ht.1)
  · intro t ht
    have hg : 0 ≤ d.forward i := by
      unfold forward
      split
      · exact (d.power _).1.le
      · exact le_rfl
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    exact mul_le_of_le_one_right hg (r.above t ht)
end Design

#print axioms Design.inverse
#print axioms Design.Flight
#print axioms Design.PacketTail
#print axioms Design.inverse_le
#print axioms Design.flight
end SixBirdsBH.Replica.Gravitational.Launch
