import SixBirdsBH.Replica.Gravitational.HardFilterOriginal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G) (c : Chart X K) (P : Fin 2 → Poly k)

def joint (R : ℕ) :
    Matrix (Fin 2 × (Option (Fin c.N) × Box k K)) (Fin 2) ℂ :=
  Matrix.of fun t j => ∑ n, filterRow R K (P t.1) t.2.2 n * input X c (t.2.1,n) j

def wanted :
    Matrix (Fin 2 × (Option (Fin c.N) × Box k K)) (Fin 2) ℂ :=
  Matrix.of fun t j => if t.1 = j then target X c t.2 else 0

def miss (R : ℕ) := joint X c P R - wanted X c

theorem absent (i j : Fin 2) (m : Box k K) :
    miss X c P R (i,none,m) j = -(if i = j then balance X K m else 0) := by
  simp [miss,joint,input,wanted,target]

theorem present (h : ∀ i, R + degree (P i) ≤ K) (i j : Fin 2)
    (b : Fin c.N) (m : Box k K) :
    miss X c P R (i,some b,m) j =
      c.f b (defect X (fun j => leftCut R (applied (P i) (X j))) i j m.val) := by
  change (∑ n : Box k K, filterRow R K (P i) m n * c.f b (X j n.val)) -
    (if i = j then c.f b (X 0 m.val) else 0) = _
  rw [filter_at (P i) (X j) m (h i) (c.f b),defect,map_sub]
  by_cases hij : i = j <;> simp [ideal,hij]

theorem extra (h : HasSum (fun m => ‖X 0 m‖^2) 1) (i j : Fin 2) :
    ∑ m, ‖miss X c P R (i,none,m) j‖^2 ≤ 1 - mass K (X 0) := by
  simp_rw [absent,norm_neg]
  by_cases hij : i = j
  · simp [hij,reserve X h]
  · simpa [hij] using sub_nonneg.mpr (mass_le h K)

theorem row_error (h : HasSum (fun m => ‖X 0 m‖^2) 1)
    (hc : ∀ i, R + degree (P i) ≤ K) (i j : Fin 2) :
    ∑ u, ‖miss X c P R (i,u) j‖^2 ≤
      mass K (defect X (fun j => applied (P i) (X j)) i j) + 1 - mass R (X 0) := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  let A := fun j => applied (P i) (X j)
  let Y := defect X (fun j => leftCut R (A j)) i j
  have he : ∑ b, ∑ m, ‖miss X c P R (i,some b,m) j‖^2 ≤ mass K Y := by
    rw [Finset.sum_comm]
    simp_rw [present X c P hc]
    exact Finset.sum_le_sum fun m _ => c.small (Y m.val)
  refine (add_le_add (extra X c P h i j) he).trans ?_
  have hy : mass K Y ≤ mass K (defect X A i j) + mass K (X 0) - mass R (X 0) :=
    exhaust_error X A i j ((Nat.le_add_right R _).trans (hc i))
  change _ ≤ mass K (defect X A i j) + 1 - mass R (X 0)
  linarith

#print axioms joint
#print axioms wanted
#print axioms miss
#print axioms absent
#print axioms present
#print axioms extra
#print axioms row_error
end SixBirdsBH.Replica.Gravitational.HardFilter
