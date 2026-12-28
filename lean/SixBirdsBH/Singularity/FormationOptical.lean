import SixBirdsBH.Singularity.FormationReady
import SixBirdsBH.Singularity.FormationCap

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
structure Pad (p : Plant) where
  lapse : ∀ r ∈ window, p.B (p.mark,r) ∈ Ico (999/1000:ℝ) 1
  radial : ∀ r ∈ window, ∃ d ≥ 0, HasDerivAt (fun z => p.B (p.mark,z)) d r
  weak : ∀ r ∈ window, ∃ e ≤ 1/1000, HasDerivAt p.diffuse e r
  filled : p.incoming p.mark = 1

namespace Stock
variable {p : Plant} {c K t r d : ℝ} (s : Stock p)
variable (b : Blend p) (f : Family p) (g : Front p) (a : Pad p)

def hold (p : Plant) (d x : ℝ) := p.retained p.mark*(p.diffuse x-p.removed d)
def weight (p : Plant) (d : ℝ) := 1+(1-p.retained p.mark)*(p.stock-p.removed d)
theorem marked (p : Plant) : p.mark ∈ p.calendar :=
  ⟨p.clocks.1.le,p.clocks.2.1.le⟩

include s a
theorem literal (h : s.Ready f c K) (hr : r ∈ window) (d : ℝ) :
    ∀ᶠ z in 𝓝 r, p.M d p.mark z =
      p.removed d + hold p d z + weight p d*p.Q z := by
  have ha := h.2.2.2.1
  have hs : p.L*p.a ≤ 1/4 :=
    h.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.2.1
  filter_upwards [lt_mem_nhds (show (1:ℝ) < r by linarith [hr.1])] with z hz
  have hl := s.constant (z/p.a) ((le_div_iff₀ ha).mpr (by linarith))
  rw [M,core,hl,regular,s.beyond z hz.le,a.filled]
  unfold hold weight removed
  ring

include b
theorem slope (h : s.Ready f c K) (hr : r ∈ window) (hd : d ∈ p.trials c K) :
    ∃ z, 1/16 < z ∧ HasDerivAt (fun x => p.C d (p.mark,x)/x) z r := by
  obtain ⟨hl,hh⟩ := (f.held p.mark (marked p)).1
  obtain ⟨he,hq,hn⟩ := s.paid h.2.2.2.1 (s.interval f h hd) (s.window_in hr)
  obtain ⟨e,he',hh'⟩ := a.weak r hr
  rw [s.beyond r (by linarith [hr.1]),mul_one] at hn
  have hx : 0 ≤ p.removed d+hold p d r := add_nonneg he (mul_nonneg hl hn)
  have hw : 1 ≤ weight p d :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hq))
  have hs : p.retained p.mark*e ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left he' hl).trans (mul_le_of_le_one_left (by norm_num) hh)
  have hh'' : HasDerivAt (hold p d) (p.retained p.mark*e) r :=
    (hh'.sub_const (p.removed d)).const_mul _
  obtain ⟨z,hz,hz'⟩ := cap_at b hr hh'' hx hs hw
  refine ⟨z,hz,hz'.congr_of_eventuallyEq ?_⟩
  filter_upwards [s.literal f a h hr d] with x hx
  simp only [C,hx]

include g
theorem optical (h : s.Ready f c K) (hr : r ∈ window) (hd : d ∈ p.trials c K) :
    0 < p.C d (p.mark,r) ∧ ∃ z, 1/20 < z ∧
    HasDerivAt (fun x => p.B (p.mark,x)*p.C d (p.mark,x)/x) z r := by
  have hc := ((s.setting b f g h).positive_C hd (marked p) (s.window_in hr)).1
  obtain ⟨z,hz,hz'⟩ := s.slope b f a h hr hd
  obtain ⟨u,hu,hu'⟩ := a.radial _ hr
  have hp : 0 < r := by linarith [hr.1]
  refine ⟨hc,_,?_,(hu'.mul hz').congr_of_eventuallyEq ?_⟩
  · have hh := mul_le_mul (a.lapse _ hr).1 hz.le (by norm_num)
      (by linarith [(a.lapse _ hr).1])
    linarith only [hh,mul_nonneg hu (div_pos hc hp).le]
  · filter_upwards with x
    simp only [Pi.mul_apply,mul_div_assoc]

end Stock
end Plant

#print axioms Plant.Stock.marked
#print axioms Plant.Stock.literal
#print axioms Plant.Stock.slope
#print axioms Plant.Stock.optical
end SixBirdsBH.Singularity.Formation
