import SixBirdsBH.Closure.Smoothness.HeldReference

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

open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev RawCut (F R : Type) (n : ℕ) := (Qubit × R) × Rails F n

def inlet (n : ℕ) (u : Data F R) : RawCut F R n := (u.1, occupy u.2)

omit [DecidableEq F] [Fintype R] in
theorem inlet_basis :
    lift (Qubit × R) (occupy (F:=F) (n:=n)) = basisEncoding (inlet (F:=F) (R:=R) n) := by
  ext ⟨r,y⟩ ⟨s,x⟩
  by_cases h : r = s <;>
    simp [lift,Matrix.kroneckerMap_apply,basisEncoding,inlet,h]

/-- Pull back a joint normal test to all the original code coefficients. -/
def source (z : Data F R → G) (X : Mat (Data F R)) (u : Tests Unit G) :=
  ((pull z (u ()).toLinearMap * X).trace).re

theorem initial {e : RawCut F R n → G} (he : Orthonormal ℂ e)
    (z : Data F R → G) (hz : ∀ i, e (inlet n i) = z i)
    (X : Mat (Data F R)) (T : Mat (RawCut F R n)) :
    let U := lift (Qubit × R) (occupy (F:=F) (n:=n))
    source z X (installed e he (fun _ => T)) = ((T * (U * X * Uᴴ)).trace).re := by
  intro U
  have hc : pull z (extend e he T).toLinearMap = Uᴴ * T * U := by
    have hh := compression e he T
    rw [show U = _ from inlet_basis,basisEncoding_compression]
    conv_rhs => rw [← hh]
    ext i j
    simp only [pull,Matrix.submatrix_apply,hz]
    rfl
  change ((pull z (extend e he T).toLinearMap * X).trace).re = _
  rw [hc,← Matrix.mul_assoc T (U * X) _,Matrix.trace_mul_comm (T * (U * X))]
  simp only [Matrix.mul_assoc]

theorem compression_price {e : RawCut F R n → G} (he : Orthonormal ℂ e)
    (z : Data F R → G) (hz : ∀ i, e (inlet n i) = z i)
    (X : Mat (Data F R)) (μ : Tests Unit G →ₗ[ℂ] ℂ)
    (hp : Price (fun u => (μ u).re) (source z X) d) :
    let U := lift (Qubit × R) (occupy (F:=F) (n:=n))
    traceNorm (density e he μ () - U * X * Uᴴ) ≤ 2*d := by
  intro U
  obtain ⟨T,hT,ht⟩ := traceNorm_attained (density e he μ () - U * X * Uᴴ)
  have he' := hp (installed e he (fun _ => T)) (installed_bound _ he _ (fun _ => hT))
  dsimp only at he'
  rw [evaluated,initial he z hz,prob,Fintype.sum_unique] at he'
  rw [← ht,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  exact he'

#print axioms inlet_basis
#print axioms initial
#print axioms compression_price
end SixBirdsBH.Closure.Smoothness.HeldDiary
