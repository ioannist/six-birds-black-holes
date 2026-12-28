import SixBirdsBH.Closure.Smoothness.HeldSerial
import SixBirdsBH.Closure.Smoothness.HeldReadout
import SixBirdsBH.Closure.Smoothness.HeldBellTest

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

abbrev Full (F R : Type) := (Qubit × R) × (Option F → Qubit → ℕ)

def forget (n : ℕ) (u : RawCut F R n) : Full F R :=
  (u.1,fun i j => (u.2 i j).val)

omit [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R] in
theorem inject (n : ℕ) : Function.Injective (forget (F:=F) (R:=R) n) := by
  intro u v huv
  exact Prod.ext (congrArg (fun z : Full F R => z.1) huv)
    (funext fun i => funext fun j => Fin.ext (congrFun (congrFun (congrArg (fun z : Full F R => z.2) huv) i) j))

variable {basis : Full F R → G} (h : Orthonormal ℂ basis)

omit [Fintype F] [Fintype R] [DecidableEq F] [DecidableEq R] [NormedAddCommGroup G] [InnerProductSpace ℂ G] in
theorem code_fixed (n : ℕ) (i : Data F R) :
    (basis ∘ forget n) (inlet n i) = (basis ∘ forget 0 ∘ inlet 0) i := by
  simp only [Function.comp_apply,forget,inlet,occupy,apply_ite Fin.val]
  simp

/-- Occupation cutoff for all the rails, including off-code words. -/
def cut (μ : Tests Unit G →ₗ[ℂ] ℂ) (n : ℕ) : Mat (RawCut F R n) :=
  density (basis ∘ forget n) (h.comp _ (inject n)) μ ()

def completed (μ : Tests Unit G →ₗ[ℂ] ℂ) (f r : Word F) (n : ℕ) : Mat Pair :=
  pair (read (actual f r (cut h μ n)))

def banks (F : Type) [Fintype F] := Fintype.card (Option F)

/-- The chart is frozen before the exhaustion. No renormalization. -/
theorem every_cut (σ : Density (Side F R)) (μ : Tests Unit G →ₗ[ℂ] ℂ)
    (u : ℕ → Tests Unit G → ℝ)
    (start : u 0 = source (basis ∘ forget 0 ∘ inlet 0) (bellInput σ.matrix))
    (stop : u (banks F) = fun a => (μ a).re)
    (p : ∀ i < banks F, Passage H K (budget (banks F)) (u (i+1)) (u i))
    (f r : Word F) (n : ℕ) :
    1 - yes (completed h μ f r n) ≤ 2 * (banks F * (8 * budget (banks F))) := by
  have hp := serial (budget_pos _) (small _) u p
  rw [start,stop] at hp
  exact (at_cut σ f r (cut h μ n)).trans
    (compression_price (h.comp _ (inject n)) _ (code_fixed n) _ μ hp)

#print axioms inject
#print axioms code_fixed
#print axioms every_cut
end SixBirdsBH.Closure.Smoothness.HeldDiary
