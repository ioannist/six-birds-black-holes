import SixBirdsBH.Replica.Gravitational.HardFilterCoefficients

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G)

def samples (K : ℕ) (u : Fin 2 × Box k K) := X u.1 u.2.val

abbrev Chart (K : ℕ) := Coordinates (samples X K)
variable (c : Chart X K)

def zeroBox (k K : ℕ) : Box k K := ⟨0,by simp [number]⟩
def balance (K : ℕ) (m : Box k K) :=
  if m = zeroBox k K then (↑(Real.sqrt (1-mass K (X 0))) : ℂ) else 0

/-- Only the coordinates seen on the input side of the success
matrix. The extra direction is reserved for the original residual
outside this box. The failure operation is identity there. -/
def input : Matrix (Option (Fin c.N) × Box k K) (Fin 2) ℂ :=
  Matrix.of fun t j => match t.1 with
    | none => 0
    | some b => c.f b (X j t.2.val)

def target : EuclideanSpace ℂ (Option (Fin c.N) × Box k K) :=
  WithLp.toLp 2 fun t => match t.1 with
    | none => balance X K t.2
    | some b => c.f b (X 0 t.2.val)

omit [InnerProductSpace ℂ G] in
theorem reserve (h : HasSum (fun m => ‖X 0 m‖^2) 1) (K : ℕ) :
    ∑ m, ‖balance X K m‖^2 = 1 - mass K (X 0) := by
  rw [Finset.sum_eq_single (zeroBox k K)]
  · rw [balance,if_pos rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (sub_nonneg.mpr (mass_le h _))]
  · intro j _ hj
    simp [balance,hj]
  · simp

theorem unit_target (h : HasSum (fun m => ‖X 0 m‖^2) 1) :
    ‖target X c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_option,one_pow]
  change (∑ m, ‖balance X K m‖^2) + (∑ b, ∑ m : Box k K, ‖c.f b (X 0 m.val)‖^2) = 1
  rw [reserve X h,Finset.sum_comm]
  have he (m : Box k K) : ∑ b, ‖c.f b (X 0 m.val)‖^2 = ‖X 0 m.val‖^2 :=
    c.exact_at (0,m)
  simp_rw [he]
  exact sub_add_cancel _ _

#print axioms samples
#print axioms zeroBox
#print axioms balance
#print axioms input
#print axioms target
#print axioms reserve
#print axioms unit_target
end SixBirdsBH.Replica.Gravitational.HardFilter
