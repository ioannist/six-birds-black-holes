import SixBirdsBH.Closure.Smoothness.RetimedSwitched

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open scoped Topology
variable {W D M a c γ : ℝ} {T : Form} {N : ℕ}

inductive Axis where
  | kk
  | nn
  | pressure
  | angular (i j : Fin 2)
  | k (j : Fin 4) (h : j ∈ ({2,3} : Finset (Fin 4)))
  | n (j : Fin 4) (h : j ∈ ({2,3} : Finset (Fin 4)))

def Axis.raw : Axis → Form → ℝ
  | .kk, E => E 0 0
  | .nn, E => E 1 1
  | .pressure, E => Sphere.joint E
  | .angular i j, E => alAnisotropy E i j
  | .k j _, E => E 0 j
  | .n j _, E => E 1 j

def Axis.scale (W D γ : ℝ) : Axis → ℝ
  | .kk | .k .. => W
  | .nn => W+D
  | .n .. => root (W+D) W
  | .pressure | .angular .. => angles γ W D

def Axis.read (W D γ : ℝ) (i : Axis) (T : Form) :=
  i.raw T / scale W D γ i

theorem Axis.pos (hw : 0 < W) (hd : 0 ≤ D) (i : Axis) : 0 < scale W D γ i := by
  cases i <;> simp only [scale,root] <;> first | exact (mixed hw hd).1 | positivity

theorem Axis.linear (i : Axis) (X Y : Form) : i.raw (X+Y) = i.raw X + i.raw Y := by
  cases i with
  | angular i j =>
    fin_cases i <;> fin_cases j <;> simp [raw,alAnisotropy,alAngularTrace] <;> ring
  | _ => simp [raw,Sphere.joint,alAngularTrace] <;> ring

theorem Axis.norm (hw : 0 < W) (hd : 0 ≤ D)
    (ht : Bounds W (W+D) (angles γ W D) a T) (i : Axis) :
    |i.read W D γ T| ≤ a := by
  have hp := Axis.pos (γ:=γ) hw hd i
  rw [read,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  cases i with
  | kk => exact ht.kk
  | nn => exact ht.nn
  | pressure => exact ht.pressure
  | angular i j => exact ht.tf i j
  | k j h => exact ht.k j h
  | n j h => exact ht.n j h
end Source

#print axioms Source.Axis.pos
#print axioms Source.Axis.linear
#print axioms Source.Axis.norm
end SixBirdsBH.Closure.Smoothness.NarrowStation
