import SixBirdsBH.Closure.Smoothness.JTFloorPolynomial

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

def cost (x : ℝ) := (4/(1+x)^2-1)/2
def energy (x : ℝ) := cost x + 4*x/(1+x)^2 - 9/50

theorem charges {x : ℝ} (hx : 0 ≤ x) :
    cost x = (1-x)*(3+x)/(2*(1+x)^2) ∧
    energy x = 41/50+(1-x)*(1+3*x)/(2*(1+x)^2) := by
  unfold energy cost
  constructor <;> field_simp <;> ring

def numerator (x w : ℝ) :=
  ((3+x)*w^2+(1+3*x))*(1+x*w)*(1+w)-8*w^2*(1+x)^2

/-- The two opening terms vanish together on w=1 in the relaxed
wire comparison. The identity is uniform in the whole wire. -/
theorem square {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    0 ≤ numerator x w := by
  have he : numerator x w = (w-1)^2*
      (w^2*x^2+3*w^2*x+3*w*x^2+10*w*x+3*w+3*x+1) := by
    unfold numerator; ring
  rw [he]
  positivity

theorem eliminate {x w : ℝ} (hx : 0 ≤ x) (he : x ≤ 1) (hw : 0 < w) :
    -loss ≤ cost x*w + energy x/w - 4/(1+x*w) := by
  have h := realization2_jt_strip_green_and_dilaton_positivity.2.2.2.2.1
    (41/50) w (by norm_num) hw
  refine le_trans h ?_
  rw [← sub_nonneg]
  have hi : cost x*w + energy x/w - 4/(1+x*w) - (41/50/w - 4/(1+w)) =
      (1-x)*numerator x w/(2*w*(1+x)^2*(1+x*w)*(1+w)) := by
    rw [(charges hx).1,(charges hx).2]
    unfold numerator
    field_simp
    <;> ring
  rw [hi]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr he) (square hx hw)) (by positivity)

def c₀ (ℓ : ℝ) := Real.pi/2*(4*Real.pi^2/(Real.pi+ℓ)^2-1)
def rate (ℓ : ℝ) := c₀ ℓ + 4*Real.pi^2*ℓ/(Real.pi+ℓ)^2 - 9*Real.pi/50
def wire (ℓ v a S : ℝ) :=
  c₀ ℓ*v*(1+a) + a*rate ℓ/v - 4*Real.pi^2*a/(S+ℓ*v)

theorem normalized {ℓ v a S : ℝ} (hl : 0 < ℓ) (hu : ℓ ≤ Real.pi) (hv : 0 < v)
    (hs : 0 < S) (ha : 0 < a) (hh : Real.pi^2*a ≤ (1+a)*S^2) :
    -(Real.pi^2 * a / S)*loss ≤ wire ℓ v a S := by
  let x := ℓ/Real.pi
  let w := Real.pi*v/S
  have hx : 0 ≤ x := by unfold x; positivity
  have hw : 0 < w := by unfold w; positivity
  have he : x ≤ 1 := (div_le_one Real.pi_pos).mpr hu
  have hc : 0 ≤ cost x := by
    rw [(charges hx).1]
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  have hc' : c₀ ℓ = Real.pi*cost x := by
    unfold c₀ cost x
    field_simp
    <;> ring
  have hr : rate ℓ = Real.pi*energy x := by
    rw [rate,hc',energy]
    unfold x
    field_simp
    <;> ring
  let b := Real.pi^2*a/S
  have hb : b ≤ (1+a)*S := by
    rw [show b = Real.pi^2*a/S from rfl,div_le_iff₀ hs]
    linarith
  have heq : wire ℓ v a S = (1+a)*S*(cost x*w)+b*(energy x/w-4/(1+x*w)) := by
    rw [wire,hc',hr]
    have h₁ : Real.pi*v = w*S := by unfold w; field_simp
    have h₂ : S+ℓ*v = S*(1+x*w) := by unfold x w; field_simp
    have h₃ : a*(Real.pi*energy x)/v = b*(energy x/w) := by
      unfold b w
      field_simp
    have h₄ : 4*Real.pi^2*a/(S+ℓ*v) = b*(4/(1+x*w)) := by
      rw [h₂]
      unfold b
      field_simp
    rw [h₃,h₄]
    linear_combination (1+a)*cost x*h₁
  rw [heq,neg_mul,← mul_neg]
  refine (mul_le_mul_of_nonneg_left (eliminate hx he hw) (show 0 ≤ b by unfold b; positivity)).trans ?_
  rw [add_sub_assoc, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) le_rfl

end Floor

#print axioms Floor.cost
#print axioms Floor.energy
#print axioms Floor.charges
#print axioms Floor.numerator
#print axioms Floor.square
#print axioms Floor.eliminate
#print axioms Floor.c₀
#print axioms Floor.rate
#print axioms Floor.wire
#print axioms Floor.normalized
end SixBirdsBH.Closure.Smoothness.JTCollector
