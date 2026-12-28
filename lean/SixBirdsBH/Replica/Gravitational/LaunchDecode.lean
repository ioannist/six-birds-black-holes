import SixBirdsBH.Replica.Gravitational.LaunchFlagSlots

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

def lastBit (order : W ≃ Fin (n+1)) (a : Basis W) :=
  (cutBasisEquiv (physicalCut order (n+1)) a).1

omit [Fintype W] [DecidableEq W] in
theorem no_hole (order : W ≃ Fin (n+1)) :
    Subsingleton (Basis (Hole order (n+1))) :=
  ⟨fun _ _ => funext fun w => (Nat.not_le_of_lt (order w.val).isLt w.property).elim⟩

namespace Spectrum
variable (p : Spectrum s)

theorem final_read (S : NativeSchedule order) (t : ℝ)
    (X : CMatrix (Basis W) (Basis W)) :
    let j := Fin.last (n+1)
    (p.stage S t j X).submatrix (lastBit order) (lastBit order) =
      p.clockMatrix S t j * X * (p.clockMatrix S t j)ᴴ := by
  intro j
  let e := cutBasisEquiv (physicalCut order (n+1))
  letI := no_hole order
  unfold stage
  dsimp only
  rw [deposit]
  ext a b
  let M := p.clockMatrix S t j * X * (p.clockMatrix S t j)ᴴ
  change ∑ h, M (e.symm ((e a).1,h)) (e.symm ((e b).1,h)) = M a b
  rw [Finset.sum_eq_single (e a).2]
  · have hb : ((e b).1, (e a).2) = e b := by
      exact Prod.ext rfl (Subsingleton.elim _ _)
    rw [hb,Prod.mk.eta,e.symm_apply_apply,e.symm_apply_apply]
  · exact fun h _ hn => (hn (Subsingleton.elim _ _)).elim
  · simp

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Success is read only from the actual terminal radiation. -/
def success (S : NativeSchedule order) (t : ℝ)
    (X : CMatrix (R × Basis W) (R × Basis W)) :
    CMatrix (R × Basis W) (R × Basis W) :=
  fun a b =>
    let j := Fin.last (n+1)
    let V := nativeListMatrix (nativeInverseWord (S.prefixWord j.val))
    let out := p.stage S t j (slice X a.1 b.1)
    (V * out.submatrix (lastBit order) (lastBit order) * Vᴴ) a.2 b.2

def failure (S : NativeSchedule order) (t : ℝ) (u : Basis W)
    (X : CMatrix (R × Basis W) (R × Basis W)) :
    CMatrix (R × Basis W) (R × Basis W) :=
  fun a b => if a.2=u ∧ b.2=u then
    ∑ k ∈ Finset.univ.erase (Fin.last (n+1)), (p.stage S t k (slice X a.1 b.1)).trace
  else 0

omit [Fintype R] [DecidableEq R] in
theorem succeeded (S : NativeSchedule order) (t : ℝ)
    (X : CMatrix (R × Basis W) (R × Basis W)) :
    p.success S t X = (s.weight t (Fin.last (n+1)):ℂ) • X := by
  ext ⟨r,a⟩ ⟨r',b⟩
  unfold success
  dsimp only
  rw [p.final_read,p.inverse]
  rfl

theorem failed (S : NativeSchedule order) (t : ℝ) (u : Basis W)
    (X : CMatrix (R × Basis W) (R × Basis W)) :
    p.failure S t u X = ((1-s.weight t (Fin.last (n+1)):ℝ):ℂ) •
      krausMap ((dummy u).withReference R).op X := by
  ext ⟨r,a⟩ ⟨r',b⟩
  unfold failure
  rw [Matrix.smul_apply,replace_ref, p.wrong,smul_eq_mul,mul_ite,mul_zero]
end Spectrum

#print axioms lastBit
#print axioms no_hole
#print axioms Spectrum.final_read
#print axioms Spectrum.success
#print axioms Spectrum.failure
#print axioms Spectrum.succeeded
#print axioms Spectrum.failed
end SixBirdsBH.Replica.Gravitational.Launch
