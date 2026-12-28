import SixBirdsBH.Replica.Gravitational.LaunchBodyTrace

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

def phase (t : ℝ) (m : ℕ) := (-Complex.I * (t:ℂ))^m / (m.factorial:ℂ)

/-- Scalar spectral evolution on the bounded chain of the
unchanged physical Hamiltonian. This asks for no logical
factorization, densities or estimates on the actual orbit. -/
structure Spectrum (s : Sectors r B) where
  h : Blocks B
  evolve : ∀ t j, HasSum (fun m => phase t m •
    (scalar (nearest h))^[m] (s.ψ 0) j) (s.ψ t j)

namespace Spectrum
variable (p : Spectrum s)

theorem entrance (j : Marks (n+1)) (h : j ≠ 0) : s.ψ 0 j = 0 := by
  have hh : Run.At d 0 0 := ⟨Nat.zero_le _,le_rfl,fun _ => rfl⟩
  exact s.support 0 0 hh j h

def propagated (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (i a : Basis W) : B j :=
  ∑' m, phase t m • (physical (nearest p.h) (edges S))^[m] (incoming (s.ψ 0) i) j a

theorem transport (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (i a : Basis W) :
    p.propagated S t j i a = S.prefixMatrix j.val a i • s.ψ t j :=
  (native_series S p.h _ (entrance (s:=s)) _ _ (p.evolve t) i j a).tsum_eq

def clockMatrix (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1)) :=
  readColumn (s.ψ t j) (p.propagated S t j)

theorem complete (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1)) (i a : Basis W) :
    p.clockMatrix S t j a i • ray (s.ψ t j) = p.propagated S t j i a :=
  (read_all _ _ _ (p.transport S t j)).2 i a

theorem block (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (X : CMatrix (Basis W) (Basis W)) :
    p.clockMatrix S t j * X * (p.clockMatrix S t j)ᴴ =
      (s.weight t j:ℂ) • (S.prefixMatrix j.val * X * (S.prefixMatrix j.val)ᴴ) :=
  dyad _ _ _ (p.transport S t j) X

theorem inverse (S : NativeSchedule order) (t : ℝ) (j : Marks (n+1))
    (X : CMatrix (Basis W) (Basis W)) :
    let V := nativeListMatrix (nativeInverseWord (S.prefixWord j.val))
    V * (p.clockMatrix S t j * X * (p.clockMatrix S t j)ᴴ) * Vᴴ =
      (s.weight t j:ℂ) • X := by
  intro V
  have h : V * S.prefixMatrix j.val = 1 := (S.prefix_inverse j.val).1
  have ha := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] at ha
  rw [p.block, Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,h,Matrix.one_mul, Matrix.mul_assoc,ha,Matrix.mul_one]
end Spectrum

#print axioms phase
#print axioms Spectrum
#print axioms Spectrum.entrance
#print axioms Spectrum.propagated
#print axioms Spectrum.transport
#print axioms Spectrum.clockMatrix
#print axioms Spectrum.complete
#print axioms Spectrum.block
#print axioms Spectrum.inverse
end SixBirdsBH.Replica.Gravitational.Launch
