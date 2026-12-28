import SixBirdsBH.Replica.Gravitational.LaunchHierarchy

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

namespace Design
variable (d : Design N ε)

def emit (i : ℕ) (u : ℝ) :=
  |d.deriv (d.g i)| * (1/u^2+|d.g i|/u)

def recoil (i : ℕ) := |d.g i| * |d.cross (d.g i)|

theorem lengths (i : ℕ) :
    |d.deriv (d.g i)| * (1+|d.g i|) ≤ d.share*d.L i ∧
    d.recoil i ≤ d.share*d.L i := by
  have hp := d.room
  let c := |d.deriv (d.g i)| * (1+|d.g i|)
  have eq : d.share * d.L i = d.share + (c+d.recoil i) := by
    change d.share * (1 + (c+d.recoil i)/d.share) = _
    field_simp
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : 0 ≤ d.recoil i := by unfold recoil; positivity
  rw [eq]
  exact ⟨by change c ≤ _; linarith, by linarith⟩

theorem emit_small (i : ℕ) {u : ℝ} (hu : d.L i ≤ u) : d.emit i u ≤ d.share := by
  have hr := d.length i
  have h : 0 < u := by linarith
  calc d.emit i u
    _ ≤ |d.deriv (d.g i)| * (1/u+|d.g i|/u) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (one_div_le_one_div_of_le h (by nlinarith)) _) (abs_nonneg _)
    _ = (|d.deriv (d.g i)| * (1+|d.g i|))/u := by ring
    _ ≤ d.share := (div_le_iff₀ h).mpr ((d.lengths i).1.trans
      (mul_le_mul_of_nonneg_left hu d.room.le))

def age : ℕ → ℝ
  | 0 => 1
  | i+1 => d.L i

def bill : ℕ → ℝ
  | 0 => 0
  | i+1 => d.recoil i

def forward (i : ℕ) : ℝ := if i+1 < N then d.g (i+1) else 0

def Permitted (i : ℕ) (u : ℝ) :=
  d.L i ≤ u ∧ (i+1 < N → u = d.L i)

theorem aged (i : ℕ) : 0 < d.age i ∧ 0 ≤ d.bill i ∧ d.bill i / d.age i ≤ d.share := by
  cases i with
  | zero => simp [age,bill,d.room.le]
  | succ i =>
    have h : 0 < d.L i := by linarith [d.length i]
    exact ⟨h,by change 0 ≤ d.recoil i; unfold recoil; positivity,
      (div_le_iff₀ h).mpr (d.lengths i).2⟩

theorem premature (i : ℕ) {u : ℝ} (hu : d.Permitted i u) :
    d.forward i*u ≤ d.share := by
  unfold forward
  split
  next h =>
    rw [hu.2 h]
    have hp := d.power (i+1)
    exact le_trans (mul_le_mul_of_nonneg_left (by rw [d.tick]; linarith [d.start i])
      hp.1.le) hp.2.2.2
  next => rw [zero_mul]; exact d.room.le

theorem three (i : ℕ) {u : ℝ} (hu : d.Permitted i u) :
    d.emit i u + d.bill i / d.age i + d.forward i*u ≤ 3*d.share := by
  linarith [d.emit_small i hu.1,(d.aged i).2.2,d.premature i hu]

end Design

#print axioms Design.lengths
#print axioms Design.emit_small
#print axioms Design.aged
#print axioms Design.premature
#print axioms Design.three
end SixBirdsBH.Replica.Gravitational.Launch
