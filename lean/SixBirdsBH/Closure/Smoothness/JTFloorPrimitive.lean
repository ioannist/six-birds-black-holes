import SixBirdsBH.Closure.Smoothness.JTFloorUniform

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
open PhysicalRealizationGeometry
open Real
namespace Floor

/-- y is distance from the *near boundary* on either half-strip.
u and q are the cosine and sine of that half-length divided by two. -/
def green (u y : ℝ) := u^2*(1-cos y)
def opening (u q : ℝ) := 2*u^2*q^2
def mass (u q y : ℝ) := opening u q / (opening u q + green u y)
def price (u q y : ℝ) :=
  green u y - (u^2*sin y)^2/(opening u q + green u y) + opening u q

def primitive (u q y : ℝ) :=
  2*q/root u * arctan ((root u*sin (y/2))/(q*cos (y/2)))

theorem derivative {u q y : ℝ} (hu : 0 < u) (hq : 0 < q)
    (unit : u^2+q^2=1) (hy : 0 ≤ y) (ht : y < Real.pi) :
    HasDerivAt (primitive u q) (mass u q y) y := by
  let r := root u
  have hr : r^2 = 1+q^2 := by
    unfold r root
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg q])]
    linarith
  have hp : 0 < r := pos (domain hu.le hq.le unit).1
  have hc : 0 < cos (y/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith⟩
  have he := (hasDerivAt_id' y).div_const 2
  have hd := (((he.sin.const_mul r).div (he.cos.const_mul q)
    (mul_pos hq hc).ne').arctan.const_mul (2*q/r))
  convert hd using 1
  dsimp only
  have hs := sin_sq_add_cos_sq (y/2)
  have hh : cos y = 1 - 2*sin (y/2)^2 := by
    have h₂ := Real.cos_two_mul' (y/2)
    rw [show (2:ℝ)*(y/2) = y by ring] at h₂
    linarith only [hs,h₂]
  have hm : mass u q y = q^2/(q^2+sin (y/2)^2) := by
    unfold mass opening green
    rw [hh]
    ring_nf
    <;> field_simp
    <;> ring
  rw [hm]
  simp only [Pi.div_apply]
  field_simp
  <;> linear_combination sin (y/2)^2 * hr - sin (y/2)^2 * hs

theorem endpoints {u q t : ℝ} (hu : 0 < u) (hq : 0 < q)
    (unit : u^2+q^2=1) (hc : cos (t/2) = u) (hs : sin (t/2) = q) :
    primitive u q 0 = 0 ∧ primitive u q t = side u q := by
  have hr := pos (domain hu.le hq.le unit).1
  refine ⟨by simp [primitive],?_⟩
  unfold primitive side factor angle
  rw [hc,hs,show root u*q / (q*u) = (u/root u)⁻¹ by field_simp,
    Real.arctan_inv_of_pos (div_pos hu hr)]
  ring

theorem weighted {u q : ℝ} (hu : 0 < u) (hq : 0 < q) (y : ℝ) :
    price u q y = -2*u^2*cos y + (2*u^2+opening u q)*mass u q y := by
  have hh : 0 < opening u q + green u y :=
    add_pos_of_pos_of_nonneg (by unfold opening; positivity)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _)))
  unfold price mass
  field_simp
  unfold green opening
  linear_combination -u^4 * Real.sin_sq_add_cos_sq y

end Floor

#print axioms Floor.green
#print axioms Floor.opening
#print axioms Floor.mass
#print axioms Floor.price
#print axioms Floor.primitive
#print axioms Floor.derivative
#print axioms Floor.endpoints
#print axioms Floor.weighted
end SixBirdsBH.Closure.Smoothness.JTCollector
