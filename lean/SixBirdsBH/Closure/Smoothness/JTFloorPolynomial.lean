import SixBirdsBH.Closure.Smoothness.JTArrival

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

/-- s = sin θ + cos θ, t = sin θ cos θ. -/
def lowR (s t : ℝ) := 41/20*s*(1+t) - (1+2*t^2)/2
def lowS (s t : ℝ) := 41/20*s - t
def loss := (2-Real.sqrt (41/50))^2

theorem k_bound : Real.pi^2 * loss ≤ 237/20 := by
  have hw : (Real.sqrt (41/50))^2 = (41:ℝ)/50 := Real.sq_sqrt (by norm_num)
  have he : 0 ≤ Real.sqrt (41/50) := Real.sqrt_nonneg _
  have hs : 905/1000 ≤ Real.sqrt (41/50) := by nlinarith
  have hu : Real.sqrt (41/50) ≤ 2 := by nlinarith
  have hk : loss ≤ (1095/1000:ℝ)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) _
  exact (mul_le_mul (pow_le_pow_left₀ Real.pi_pos.le Calendar.pi_bounds.2.le 2)
    hk (sq_nonneg _) (sq_nonneg _)).trans (by norm_num)

/-- A positive quadratic minorant on the full short interval.
There is no exceptional interval next to either endpoint. -/
theorem polynomial {s t : ℝ} (hl : 1 ≤ s) (hu : s ≤ 17/12)
    (ht : s^2 = 1+2*t) :
    2 ≤ lowS s t ∧ 237/20*t < (lowR s t-11/10)*lowS s t := by
  let v := s-1
  have hv : 0 ≤ v := sub_nonneg.mpr hl
  have hh : v ≤ 5/12 := by unfold v; linarith
  have ha : s = 1+v := by unfold v; ring
  have hb : t = ((1+v)^2-1)/2 := by rw [← ha]; linarith
  have h₄ : v^4 ≤ (5/12:ℝ)^2*v^2 := by
    rw [show v^4 = v^2 * v^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hh _) (sq_nonneg v)
  have h₅ : v^5 ≤ (5/12:ℝ)^3*v^2 := by
    rw [show v^5 = v^3 * v^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hh _) (sq_nonneg v)
  have hq : 0 < 2*v^2-3*v+369/400 := by
    have hh' : 0 ≤ (5/12-v)*(3-2*(v+5/12)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  rw [ha,hb]
  unfold lowS lowR
  constructor
  · nlinarith
  · linarith only [hq,h₄,h₅,hv,pow_nonneg hv 2,pow_nonneg hv 3,pow_nonneg hv 6]

theorem domain {u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (unit : u^2+q^2=1) :
    u ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
    1 ≤ u+q ∧ u+q ≤ 17/12 ∧ (u+q)^2 = 1+2*(u*q) :=
  ⟨⟨hu,by nlinarith [sq_nonneg q]⟩,⟨hq,by nlinarith [sq_nonneg u]⟩,
    by nlinarith,by nlinarith [sq_nonneg (u-q)],by nlinarith⟩

end Floor

#print axioms Floor.lowR
#print axioms Floor.lowS
#print axioms Floor.loss
#print axioms Floor.k_bound
#print axioms Floor.polynomial
#print axioms Floor.domain
end SixBirdsBH.Closure.Smoothness.JTCollector
