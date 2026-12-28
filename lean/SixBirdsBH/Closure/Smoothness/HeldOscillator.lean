import SixBirdsBH.Closure.Smoothness.HeldProducts

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

namespace Sectors
variable {B : Type} [Fintype B] [DecidableEq B]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : Occ B → H} (he : Orthonormal ℂ e)

/-- Numerators of Q and P. The common factor of 1/2 on quadratic
forms below is the square of the canonical normalization. -/
def axis (e : Occ Unit → H) (r j a : Qubit) :=
  let L := acted e false () r (fun _ => a)
  let U := acted e true () r (fun _ => a)
  if j = 0 then L+U else Complex.I • (U-L)

def square (e : Occ Unit → H) (r j : Qubit) : Mat Qubit :=
  fun a b => ⟪axis e r j a,axis e r j b⟫_ℂ / 2

def moment (e : Occ Unit → H) (r j : Qubit) (ρ : Mat Qubit) :=
  ((square e r j * ρ).trace).re

variable {v : Occ Unit → H} (hv : Orthonormal ℂ v)
include hv

theorem entry (r j a b : Qubit) :
    square v r j a b = if a=b then (bit a r : ℂ) + 1/2 else 0 := by
  have heq : ((fun _ : Unit => a) = (fun _ => b)) ↔ a=b := by
    exact ⟨fun h => congrFun h (),by rintro rfl; rfl⟩
  unfold square axis
  split <;> simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,both hv,heq,Complex.conj_I,diag] <;>
    by_cases h : a=b <;> simp [h] <;> ring_nf
  norm_num [Complex.I_sq]

theorem weighted (r j : Qubit) (ρ : Mat Qubit) :
    moment v r j ρ = (ρ r r).re + 1/2 * ρ.trace.re := by
  fin_cases r <;>
    norm_num [moment,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,entry hv,bit,
      Fin.sum_univ_two,Complex.mul_re,Complex.add_re,Complex.div_re,Complex.div_im] <;> ring

theorem ordinary (r j : Qubit) (ρ : Density Qubit) :
    moment v r j ρ.matrix = (ρ.matrix r r).re + 1/2 := by
  rw [weighted hv,ρ.trace_one,Complex.one_re,mul_one]

theorem filtered (r j : Qubit) (ρ : Mat Qubit) :
    moment v r j ρ = 3/2*(ρ r r).re + 1/2*(ρ.trace.re - (ρ r r).re) := by
  rw [weighted hv]; ring

end Sectors

#print axioms Sectors.entry
#print axioms Sectors.weighted
#print axioms Sectors.ordinary
#print axioms Sectors.filtered
end SixBirdsBH.Closure.Smoothness.HeldDiary
