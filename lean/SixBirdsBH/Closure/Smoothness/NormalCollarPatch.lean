import SixBirdsBH.Closure.Smoothness.NormalCollarRoot

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

def globalB (δ t r : ℝ) :=
  1/2+6*δ*pulse (t/δ)*ramp ((r-1)/δ)

def base (δ t : ℝ) := -6*t-3*t^2/δ
def localB (δ t r : ℝ) := 1/2+base δ t*profile δ r

theorem agree (h : 0 < δ) (ht : |t/δ| ≤ 1/4) (hr : (r-1)/δ ∈ Icc (1/8:ℝ) (33/100)) :
    globalB δ t r = localB δ t r := by
  rw [globalB,localB,pulse_middle _ ht,middle _ hr,base,profile]
  field_simp
  ring

theorem patch (h : 0 < δ) (hr : (r-1)/δ ∈ Icc (1/6:ℝ) (13/40)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,r), globalB δ p.1 p.2 = localB δ p.1 p.2 := by
  have ht : ContinuousAt (fun p : ℝ × ℝ => |p.1/δ|) (0,r) := by fun_prop
  have hu : ContinuousAt (fun p : ℝ × ℝ => (p.2-1)/δ) (0,r) := by fun_prop
  have hm : (r-1)/δ ∈ Ioo (1/8:ℝ) (33/100) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  filter_upwards [ht (gt_mem_nhds (show |(0:ℝ)/δ| < 1/4 by norm_num)),
    hu (isOpen_Ioo.mem_nhds hm)] with p ht' hu'
  exact agree h (le_of_lt ht') (Ioo_subset_Icc_self hu')

def Btime (δ t r : ℝ) := (-6-6*t/δ)*profile δ r
def Bspace (δ t : ℝ) := base δ t*(-3/δ)

theorem base_rate (δ t : ℝ) :
    HasDerivAt (base δ) (-6-6*t/δ) t := by
  have hi := hasDerivAt_id' t
  convert (hi.const_mul (-6)).sub (((hi.pow 2).const_mul 3).div_const δ) using 1
  ring

theorem radial_rate (δ r : ℝ) :
    HasDerivAt (profile δ) (-3/δ) r := by
  convert ((((hasDerivAt_id' r).sub_const 1).div_const δ).const_mul 3).const_sub 1 using 1
  ring

theorem time_jet (δ t r : ℝ) :
    HasDerivAt (fun x => localB δ x r) (Btime δ t r) t :=
  ((base_rate δ t).mul_const _).const_add (1/2)

theorem space_jet (δ t r : ℝ) :
    HasDerivAt (localB δ t) (Bspace δ t) r :=
  ((radial_rate δ r).const_mul _).const_add (1/2)

#print axioms agree
#print axioms patch
#print axioms base_rate
#print axioms radial_rate
#print axioms time_jet
#print axioms space_jet
end SixBirdsBH.Closure.Smoothness.NormalCollar
