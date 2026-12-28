import SixBirdsBH.Singularity.FormingRayExistence
import SixBirdsBH.Singularity.JordanFormationBand

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

/-- BA.2, including the actual removed diffuse stock. -/
structure Plant where
  S : ℝ
  B : ℝ × ℝ → ℝ
  a : ℝ
  L : ℝ
  P : ℝ → ℝ
  total : ℝ
  Q : ℝ → ℝ
  cut : ℝ → ℝ
  stock : ℝ
  diffuse : ℝ → ℝ
  retained : ℝ → ℝ
  incoming : ℝ → ℝ
  b : ℝ≥0
  l : ℝ

namespace Plant
variable (p : Plant)
def first := p.S-4
def mark := p.S+8
def last := p.S+9
def calendar := Icc p.first p.last
def tube := Icc 0 ((p.b : ℝ)*(p.last-p.first))
def removed (d : ℝ) := (1-d)*p.a*p.total/2
def core (d r : ℝ) := (1-d)*p.a*p.P (r/p.a)/2
def regular (d t r : ℝ) := p.retained t*(p.diffuse r - p.removed d*p.cut r) +
    (p.incoming t + (1-p.retained t)*(p.stock - p.removed d))*p.Q r
def M (d t r : ℝ) := p.core d r + p.regular d t r
def C (d : ℝ) (q : ℝ × ℝ) := 1-2*p.M d q.1 q.2/q.2
def G (d t r : ℝ) := p.B (t,r)*p.C d (t,r)/2
def mix (t r : ℝ) := p.retained t*p.cut r + (1-p.retained t)*p.Q r
def slope (q : ℝ × ℝ) := p.G 1 q.1 q.2-p.G 0 q.1 q.2

theorem clocks : p.first < p.mark ∧ p.mark < p.last ∧ p.mark-p.first = 12 ∧ p.last-p.first = 13 := by
  unfold first mark last
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring

theorem affine (d t r : ℝ) : p.G d t r = p.G 0 t r + d*p.slope (t,r) := by
  simp only [slope,G,C,M,core,regular,removed,div_eq_mul_inv]
  ring

theorem shift (d t r : ℝ) :
    p.M d t r - p.M 1 t r = p.core d r - p.removed d*p.mix t r := by
  unfold M core regular removed mix
  ring

theorem speed_change (d t r : ℝ) :
    p.G d t r-p.G 1 t r =
      -(p.B (t,r))*(p.core d r-p.removed d*p.mix t r)/r := by
  rw [← p.shift]
  simp only [G,C,div_eq_mul_inv]
  ring

theorem center (d t : ℝ) : p.G d t 0 = p.B (t,0)/2 := by simp [G,C]

def Track (d : ℝ) (u : ℝ → ℝ) : Prop :=
  u p.first = 0 ∧ Differentiable ℝ u ∧ MonotoneOn u p.calendar ∧
  ∀ t ∈ p.calendar, u t ∈ Icc 0 (p.b * (t-p.first)) ∧ HasDerivAt u (p.G d t (u t)) t

variable {p} {d t : ℝ} {u : ℝ → ℝ}
theorem Track.atTube (x : p.Track d u) (ht : t ∈ p.calendar) : u t ∈ p.tube :=
  ⟨(x.2.2.2 t ht).1.1,(x.2.2.2 t ht).1.2.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) p.b.coe_nonneg)⟩

theorem Track.ode (x : p.Track d u) (ht : t ∈ p.calendar) :
    deriv u t = p.G d t (u t) := (x.2.2.2 t ht).2.deriv

end Plant

#print axioms Plant.clocks
#print axioms Plant.affine
#print axioms Plant.shift
#print axioms Plant.speed_change
#print axioms Plant.center
#print axioms Plant.Track.atTube
#print axioms Plant.Track.ode
end SixBirdsBH.Singularity.Formation
