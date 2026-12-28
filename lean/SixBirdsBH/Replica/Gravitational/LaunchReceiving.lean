import SixBirdsBH.Replica.Gravitational.LaunchPropagation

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

open SixBirdsBH.Closure.NativeEvolution
variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    {B : Marks (n+1) → Type*} [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)]
variable {ε' : ℝ} {d : Design (n+1) ε'} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : Run d E} {s : Sectors r B}

def arrange {I P H : Type*} (e : I ≃ P × H) (M : CMatrix I I) :=
  M.submatrix e.symm id

theorem deposit {I P H : Type*} [Fintype I] [Fintype H] (e : I ≃ P × H) (M X : CMatrix I I) :
    partialTraceRight (arrange e M * X * (arrange e M)ᴴ) =
    partialTraceRight ((M * X * Mᴴ).submatrix e.symm e.symm) := by
  ext i j
  simp [partialTraceRight,arrange, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.mul_apply]

variable {L : ℕ} {depth : Fin n → ℕ}

namespace Spectrum
variable (p : Spectrum s)

def receiving (S : NativeSchedule order) (t : ℝ) (X : CMatrix (Basis W) (Basis W)) :=
  reduce (P:=fun j => Basis (Radiation order j.val)) (H:=fun j => Basis (Hole order j.val))
    (fun j => arrange (cutBasisEquiv (physicalCut order j.val)) (p.clockMatrix S t j)) X

theorem raw (order : W ≃ Fin (n+1)) (x : NativeHistory order L depth) (t : ℝ)
    (ρ : Density (Basis W)) :
    p.receiving (nativeSampledSchedule order x) t ρ.matrix =
      radiation (s.weight t) (fun _ (_ : Unit) => 1) (cutState order x ρ) := by
  unfold receiving radiation
  rw [traced]
  apply congrArg Matrix.blockDiagonal'
  funext j
  rw [deposit,p.block]
  ext ⟨a,u⟩ ⟨b,v⟩
  simp [cutState, nativePrefixDensity,Density.encode,Density.marginalRight,
    Density.reindex, partialTraceRight, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, smul_eq_mul,Finset.mul_sum]
end Spectrum

#print axioms arrange
#print axioms deposit
#print axioms Spectrum.receiving
#print axioms Spectrum.raw
end SixBirdsBH.Replica.Gravitational.Launch
