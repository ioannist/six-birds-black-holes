import SixBirdsBH.Closure.Smoothness.JTFloorSides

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

def alpha (s : ℝ) := cos s ^ 2 / 2
def arch (s x : ℝ) := alpha s/(alpha s+jtGreen s x)
def adjusted (s x b : ℝ) :=
  jtGreen s x - (b*cos x/2)^2/(alpha s+jtGreen s x) + alpha s

/-- Sbar and g−I+aπ. The derivative is taken separately on
each half. It has a jump at the common endpoint. -/
def span (s : ℝ) := (∫ x in (-π/2)..s, arch s x) + ∫ x in s..(π/2), arch s x
def integral (s : ℝ) :=
  (∫ x in (-π/2)..s, adjusted s x (1-sin s)) +
    ∫ x in s..(π/2), adjusted s x (-(1+sin s))

theorem left {s x : ℝ} (h : s ∈ Set.Ioo (-π/2) (π/2)) (hx : x ≤ s) :
    arch s x = mass (U s) (Q s) (π/2+x) ∧
    adjusted s x (1-sin s) = price (U s) (Q s) (π/2+x) := by
  obtain ⟨_,_,_,_,_,_,_,hc,hu,_⟩ := chart h
  have ha : alpha s = opening (U s) (Q s) := by unfold alpha opening; rw [hc]; ring
  have hg : jtGreen s x = green (U s) (π/2+x) := by
    rw [jtGreen,if_pos hx,green,Real.cos_add,← hu]
    simp
    <;> ring
  unfold arch adjusted price mass
  rw [ha,hg,← hu,Real.sin_add]
  simp
  <;> ring

theorem right {s x : ℝ} (h : s ∈ Set.Ioo (-π/2) (π/2)) (hx : s ≤ x) :
    arch s x = mass (Q s) (U s) (π/2-x) ∧
    adjusted s x (-(1+sin s)) = price (Q s) (U s) (π/2-x) := by
  obtain ⟨_,_,_,_,_,_,_,hc,_,hq,_⟩ := chart h
  have ha : alpha s = opening (Q s) (U s) := by unfold alpha opening; rw [hc]; ring
  have hg : jtGreen s x = green (Q s) (π/2-x) := by
    have hh : jtGreen s x = (1+sin s)*(1-sin x)/2 := by
      unfold jtGreen
      split_ifs with he
      · rw [le_antisymm hx he]; ring
      · rfl
    rw [hh,green,Real.cos_pi_div_two_sub,← hq]
    ring
  unfold arch adjusted price mass
  rw [ha,hg,← hq,Real.sin_pi_div_two_sub]
  exact ⟨rfl,by ring⟩

theorem exact_green {s : ℝ} (h : s ∈ Set.Ioo (-π/2) (π/2)) :
    span s = S (U s) (Q s) ∧ integral s = cos s * (-2+radial (U s) (Q s)) := by
  obtain ⟨hl,hr,hu,hq,hc,hs,hh,ha,_,_,hl',hr'⟩ := chart h
  have pl (f : ℝ → ℝ) (g : ℝ → ℝ) (e : ∀ x ≤ s, f x = g (π/2+x)) :
      (∫ x in (-π/2)..s, f x) = ∫ y in (0:ℝ)..sl s, g y := by
    have h₀ : (∫ x in (-π/2)..s, f x) = ∫ x in (-π/2)..s, g (π/2+x) :=
      intervalIntegral.integral_congr fun x hx =>
        e x (by rw [Set.uIcc_of_le h.1.le] at hx; exact hx.2)
    rw [h₀,intervalIntegral.integral_comp_add_left,show π/2 + -π/2 = 0 by ring]
    rfl
  have pr (f : ℝ → ℝ) (g : ℝ → ℝ) (e : ∀ x ≥ s, f x = g (π/2-x)) :
      (∫ x in s..(π/2), f x) = ∫ y in (0:ℝ)..sr s, g y := by
    have h₀ : (∫ x in s..(π/2), f x) = ∫ x in s..(π/2), g (π/2-x) :=
      intervalIntegral.integral_congr fun x hx =>
        e x (by rw [Set.uIcc_of_le h.2.le] at hx; exact hx.1)
    rw [h₀,intervalIntegral.integral_comp_sub_left,sub_self]
    rfl
  obtain ⟨ml,el⟩ := totals hu hq hh hl rfl rfl
  obtain ⟨mr,er⟩ := totals hq hu (by linarith) hr hc hs
  constructor
  · rw [span,pl _ _ (fun x hx => (left h hx).1),pr _ _ (fun x hx => (right h hx).1),ml,mr]
    rfl
  · rw [integral,pl _ (price (U s) (Q s)) (fun x hx => (left h hx).2),
      pr _ (price (Q s) (U s)) (fun x hx => (right h hx).2),el,er,hl',hr',ha]
    unfold side opening radial
    linear_combination -4 * U s * Q s * hh

end Floor

#print axioms Floor.alpha
#print axioms Floor.arch
#print axioms Floor.adjusted
#print axioms Floor.span
#print axioms Floor.integral
#print axioms Floor.left
#print axioms Floor.right
#print axioms Floor.exact_green
end SixBirdsBH.Closure.Smoothness.JTCollector
