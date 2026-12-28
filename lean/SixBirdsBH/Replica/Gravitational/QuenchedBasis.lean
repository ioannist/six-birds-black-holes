import SixBirdsBH.Replica.Gravitational.FermionSupport
import SixBirdsBH.Replica.Gravitational.FrozenReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

abbrev dim (n : ℕ) := Fintype.card (Basis (Fin n))

@[simp] theorem dimension (n : ℕ) : dim n = 2^n := by simp [dim]

def index (n : ℕ) : Fin (dim n) ≃ Basis (Fin n) :=
  Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))

def shift (X : Mat n) : Coupling (dim n) := X.submatrix (index n) (index n)

def avg (X : Coupling D) := X.trace.re / D

def diag (u : ListOf D) : Coupling D := diagonal (fun i => (u i:ℂ))

def rows (X : Mat n) (hx : X.IsHermitian) : ListOf (dim n) := hx.eigenvalues ∘ index n

theorem sorted (X : Mat n) (hx : X.IsHermitian) : Monotone (rows X hx) := by
  intro i j hij
  simp only [rows,index,Function.comp_apply,Equiv.trans_apply,IsHermitian.eigenvalues,
    Equiv.symm_apply_apply]
  exact hx.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

theorem shift_mul (X Y : Mat n) : shift (X*Y) = shift X * shift Y :=
  (submatrix_mul_equiv X Y _ (index n) _).symm

theorem shift_one : shift (1:Mat n) = 1 := submatrix_one_equiv _

theorem shift_trace (X : Mat n) : avg (shift X) = τ X := by
  have he : (shift X).trace = X.trace := (index n).sum_comp (fun i => X i i)
  rw [avg,he]; rfl

def basis (X : Mat n) (hx : X.IsHermitian) : Matrix.unitaryGroup (Fin (dim n)) ℂ :=
  ⟨shift hx.eigenvectorUnitary.val,mem_unitaryGroup_iff.mpr (by
    change shift _ * shift (star hx.eigenvectorUnitary.val) = _
    rw [←shift_mul,hx.eigenvectorUnitary.property.2,shift_one])⟩

theorem decompose (X : Mat n) (hx : X.IsHermitian) :
    shift X = (basis X hx).val * diag (rows X hx) * (basis X hx).valᴴ := by
  have he : X = hx.eigenvectorUnitary.val * diagonal (RCLike.ofReal ∘ hx.eigenvalues) *
      hx.eigenvectorUnitary.valᴴ := hx.spectral_theorem
  conv_lhs => rw [he,shift_mul,shift_mul]
  have hd : shift (diagonal (RCLike.ofReal ∘ hx.eigenvalues)) = diag (rows X hx) :=
    submatrix_diagonal_equiv _ (index n)
  rw [hd];rfl

#print axioms dimension
#print axioms sorted
#print axioms shift_trace
#print axioms decompose
end SixBirdsBH.Replica.Gravitational.Quenched
