import SixBirdsBH.Closure.Smoothness.NormalCollarPatch

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

def conformal (b : ℝ) := -Real.log (1-b^2)/2
def slope (b : ℝ) := b/(1-b^2)
def areaLog (δ t r : ℝ) := conformal (localB δ t r) + Real.log r

theorem conformal_rate (h : 1-b^2 ≠ 0) : HasDerivAt conformal (slope b) b := by
  convert (((((hasDerivAt_id' b).pow 2).const_sub 1).log h).neg).div_const 2 using 1
  simp only [slope,Pi.pow_apply]
  ring

theorem slope_rate : HasDerivAt slope (20/9) (1/2) := by
  have hi := hasDerivAt_id' (1/2:ℝ)
  convert hi.div ((hi.pow 2).const_sub 1) (by norm_num) using 1
  norm_num

def vT (δ t r : ℝ) := slope (localB δ t r)*Btime δ t r
def vR (δ t r : ℝ) := slope (localB δ t r)*Bspace δ t + 1/r

theorem directions (δ t : ℝ) (hr : 0 < r) (hb : 1 - (localB δ t r)^2 ≠ 0) :
    HasDerivAt (fun x => areaLog δ x r) (vT δ t r) t ∧
    HasDerivAt (areaLog δ t) (vR δ t r) r := by
  refine ⟨((conformal_rate hb).comp t (time_jet δ t r)).add_const _,?_⟩
  exact ((conformal_rate hb).comp r (space_jet δ t r)).add ((hasDerivAt_id' r).log hr.ne')

variable (δ : ℝ) (α β : ℝ → ℝ)
def plus (t r : ℝ) := vT δ t r / α r + vR δ t r / β r
def minus (t r : ℝ) := vT δ t r / α r - vR δ t r / β r

@[simp] theorem center (r : ℝ) : localB δ 0 r = 1/2 := by simp [localB,base]
@[simp] theorem vT0 (r : ℝ) : vT δ 0 r = -4*profile δ r := by
  rw [vT,center,Btime,slope]
  ring
@[simp] theorem vR0 (r : ℝ) : vR δ 0 r = 1/r := by simp [vR,Bspace,base]

theorem boundary (hr : 0 < r) (ha : 0 < α r) (hb : 0 < β r)
    (h : 4*β r*r*profile δ r = α r) :
    plus δ α β 0 r = 0 ∧ minus δ α β 0 r < 0 := by
  have ht : vT δ 0 r / α r = -(vR δ 0 r / β r) := by
    rw [vT0,vR0]
    field_simp
    linarith
  rw [plus,minus,ht,vR0]
  have hq : 0 < 1 / r / β r := by positivity
  exact ⟨by ring,by linarith⟩

#print axioms conformal_rate
#print axioms slope_rate
#print axioms directions
#print axioms center
#print axioms vT0
#print axioms vR0
#print axioms boundary
end SixBirdsBH.Closure.Smoothness.NormalCollar
