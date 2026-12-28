import SixBirdsBH.Closure.Smoothness.JTStripDecoder

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

namespace Loader
open Real
def bin (a b : ℕ) := Real.sqrt ((a+b).choose b)
def amp (s : ℝ) (a b : ℕ) :=
  bin a b * Real.cos s ^ a * Real.sin s ^ b

theorem swap (a b : ℕ) : bin b a = bin a b := by
  unfold bin
  rw [Nat.add_comm b,← Nat.choose_symm (show b ≤ a+b by omega),Nat.add_sub_cancel]

/-- The nonzero ladder entry, with b logical excitations and
a still in the ground mode. -/
def edge (a b : ℕ) := Real.sqrt (((a:ℝ)+1) * b)

theorem weight (a b : ℕ) :
    edge a b * bin (a+1) (b-1) = b * bin a b := by
  cases b with
  | zero => simp [edge]
  | succ b =>
    apply (sq_eq_sq₀ (by unfold edge bin; positivity) (by unfold bin; positivity)).mp
    have hc : ((a + (b+1)).choose (b+1):ℝ) * (b+1:ℝ) =
        ((a+1+b).choose b:ℝ) * (a+1:ℝ) := by
      exact_mod_cast (show (a+(b+1)).choose (b+1) * (b+1) = (a+1+b).choose b * (a+1) by
        convert Nat.choose_succ_right_eq (a+(b+1)) b using 2 <;> congr 1 <;> omega)
    simp only [edge,bin,Nat.succ_sub_one,Nat.cast_succ,mul_pow]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith only [congrArg (fun z : ℝ => z * (b+1)) hc]

def left (s : ℝ) (a b : ℕ) := edge a b * amp s (a+1) (b-1)
def right (s : ℝ) (a b : ℕ) := edge b a * amp s (a-1) (b+1)

/-- In the basis rotated by (-i)^b, Schrödinger evolution has
this real skew generator. The formula includes both endpoints. -/
theorem solves (s : ℝ) (a b : ℕ) :
    HasDerivAt (fun t => amp t a b) (left s a b - right s a b) s := by
  have hd := (((Real.hasDerivAt_cos s).pow a).const_mul (bin a b)).mul
    ((Real.hasDerivAt_sin s).pow b)
  convert hd using 1
  unfold left right amp
  rw [← mul_assoc,← mul_assoc,weight,← mul_assoc (edge b a),← mul_assoc (edge b a),
    swap (b+1),weight,swap b a,pow_succ,pow_succ]
  simp only [Pi.pow_apply]
  ring

def phase (b : ℕ) := (-Complex.I)^b
def started (s : ℝ) (a b : ℕ) := phase b * (amp s a b : ℂ)
theorem restoration (b : ℕ) : Complex.I ^ b * phase b = 1 := by
  rw [phase,← mul_pow]
  simp

theorem endpoints (a b : ℕ) :
    started 0 a b = (if b = 0 then 1 else 0) ∧
    Complex.I^b * started (Real.pi/2) a b = (if a = 0 then 1 else 0) := by
  simp only [started,← mul_assoc,restoration,one_mul]
  constructor
  · cases b <;> simp [amp,bin,phase]
  · cases a <;> simp [amp,bin]

theorem supported (L a b : ℕ) (h : a+b ≤ L) :
    (edge a b ≠ 0 → a+1+(b-1) = a+b ∧ b-1 ≤ L) ∧
    (edge b a ≠ 0 → (a-1)+(b+1) = a+b ∧ b+1 ≤ L) := by
  constructor
  · intro hn
    have : b ≠ 0 := by intro hb; simp [edge,hb] at hn
    omega
  · intro hn
    have : a ≠ 0 := by intro ha; simp [edge,ha] at hn
    omega
end Loader

#print axioms Loader.bin
#print axioms Loader.amp
#print axioms Loader.swap
#print axioms Loader.edge
#print axioms Loader.weight
#print axioms Loader.left
#print axioms Loader.right
#print axioms Loader.solves
#print axioms Loader.phase
#print axioms Loader.started
#print axioms Loader.restoration
#print axioms Loader.endpoints
#print axioms Loader.supported
end SixBirdsBH.Closure.Smoothness.JTCollector
