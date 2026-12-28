import SixBirdsBH.Closure.Smoothness.JTFloorPrimitive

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

theorem totals {u q t : ℝ} (hu : 0 < u) (hq : 0 < q)
    (unit : u^2+q^2=1) (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hc : cos (t/2) = u) (hs : sin (t/2) = q) :
    (∫ y in (0:ℝ)..t, mass u q y) = side u q ∧
    (∫ y in (0:ℝ)..t, price u q y) =
      -2*u^2*sin t + (2*u^2+opening u q)*side u q := by
  have hh (y : ℝ) : opening u q + green u y ≠ 0 :=
    (add_pos_of_pos_of_nonneg (by unfold opening; positivity)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _)))).ne'
  have hm : Continuous (mass u q) := by
    unfold mass
    exact continuous_const.div (by unfold green; fun_prop) hh
  have hp : Continuous (price u q) := by
    unfold price
    exact ((show Continuous (green u) by unfold green; fun_prop).sub
      (Continuous.div (by fun_prop) (by unfold green; fun_prop) hh)).add continuous_const
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) t, HasDerivAt (primitive u q) (mass u q x) x := by
    intro x hx
    rw [Set.uIcc_of_le ht.1.le] at hx
    exact derivative hu hq unit hx.1 (hx.2.trans_lt ht.2)
  obtain ⟨hl,hr⟩ := endpoints hu hq unit hc hs
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hm.intervalIntegrable 0 t),hr,hl,sub_zero]
  · let f := fun y => -2*u^2*sin y + (2*u^2+opening u q)*primitive u q y
    have he : ∀ x ∈ Set.uIcc (0:ℝ) t, HasDerivAt f (price u q x) x := by
      intro x hx
      rw [weighted hu hq]
      exact ((Real.hasDerivAt_sin x).const_mul _).add ((hd x hx).const_mul _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (hp.intervalIntegrable 0 t)]
    simp [f,hr,hl]

def sl (s : ℝ) := Real.pi/2+s
def sr (s : ℝ) := Real.pi/2-s
def U (s : ℝ) := cos (sl s/2)
def Q (s : ℝ) := sin (sl s/2)

theorem chart {s : ℝ} (h : s ∈ Set.Ioo (-Real.pi/2) (Real.pi/2)) :
    sl s ∈ Set.Ioo (0:ℝ) Real.pi ∧ sr s ∈ Set.Ioo (0:ℝ) Real.pi ∧
    0 < U s ∧ 0 < Q s ∧ cos (sr s /2) = Q s ∧ sin (sr s /2) = U s ∧
    U s ^ 2 + Q s ^ 2 = 1 ∧ cos s = 2*U s*Q s ∧
    2*U s ^ 2 = 1-sin s ∧ 2*Q s ^ 2 = 1+sin s ∧
    sin (sl s) = cos s ∧ sin (sr s) = cos s := by
  have hl : sl s ∈ Set.Ioo (0:ℝ) Real.pi :=
    ⟨by unfold sl; linarith [h.1],by unfold sl; linarith [h.2]⟩
  have hr : sr s ∈ Set.Ioo (0:ℝ) Real.pi :=
    ⟨by unfold sr; linarith [h.2],by unfold sr; linarith [h.1]⟩
  refine ⟨hl,hr,cos_pos_of_mem_Ioo ⟨by linarith [hl.1,Real.pi_pos],by linarith [hl.2]⟩,
    sin_pos_of_pos_of_lt_pi (by linarith [hl.1]) (by linarith [hl.1,hl.2]),?_⟩
  have h₀ : sr s/2 = Real.pi/2-sl s/2 := by unfold sr sl; ring
  have hs : sin (sl s) = cos s := by simp [sl,Real.sin_add]
  have hc : cos (sl s) = -sin s := by simp [sl,Real.cos_add]
  have h₁ := Real.sin_two_mul (sl s/2)
  have h₂ := Real.cos_two_mul' (sl s/2)
  rw [show (2:ℝ)*(sl s/2) = sl s by ring,hs] at h₁
  rw [show (2:ℝ)*(sl s/2) = sl s by ring,hc] at h₂
  rw [h₀,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
  have h₃ := Real.sin_sq_add_cos_sq (sl s/2)
  unfold U Q
  exact ⟨rfl,rfl,by linarith,by linarith,by linarith,by linarith,hs,Real.sin_pi_div_two_sub _⟩

end Floor

#print axioms Floor.totals
#print axioms Floor.sl
#print axioms Floor.sr
#print axioms Floor.U
#print axioms Floor.Q
#print axioms Floor.chart
end SixBirdsBH.Closure.Smoothness.JTCollector
