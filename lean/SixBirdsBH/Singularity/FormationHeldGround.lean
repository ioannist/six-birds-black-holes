import SixBirdsBH.Singularity.FormationHeldLapse

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Held
variable {f : FrontData} {μ w a t r : ℝ} (e : Held f μ)

theorem tube (hx : r ∈ (e.plant a).tube) : r ∈ Icc (0:ℝ) 16 := by
  refine ⟨hx.1,?_⟩
  have hh := hx.2
  rw [(e.plant a).clocks.2.2.2] at hh
  change r ≤ ((1:ℝ≥0):ℝ)*13 at hh
  norm_num at hh
  linarith

theorem upper (h : f.legal w μ) (hr : r ∈ Icc (0:ℝ) 16) :
    0 ≤ μ*f.s.mass r ∧ μ*f.s.mass r ≤ μ*f.s.amount ∧
    μ*f.s.mass r ≤ f.D*(μ*f.s.amount)*r^3 := by
  have hh := h.1
  have hx := hr.1
  refine ⟨mul_nonneg hh.le (f.s.mass_zero.symm.le.trans (f.s.mass_mono hx)),?_,?_⟩
  · have hs : 0 < f.s.tailMass := by
      have := f.s.slow.1
      unfold Profile.tailMass
      positivity
    exact mul_le_mul_of_nonneg_left ((f.s.mass_mono hr.2).trans
      (le_add_of_nonneg_right hs.le)) hh.le
  · have hz := (div_le_iff₀ f.s.stock_pos).mp
      (show 1/f.s.amount ≤ f.D from le_max_right _ _)
    have hw := (le_abs_self _).trans (f.s.abs_mass r)
    rw [abs_of_nonneg hx] at hw
    linarith only [mul_le_mul_of_nonneg_left hw hh.le,
      mul_le_mul_of_nonneg_right hz (show 0 ≤ μ*r^3 by positivity)]

def ground (a : ℝ) (hw : f.width w) (h : f.legal w μ) : Ground (e.plant a) := by
  have he := h.1
  have hr : (1/4:ℝ) ∈ Icc (0:ℝ) 16 := by norm_num
  have hz := mul_pos he (f.s.nonzero (show (0:ℝ)<1/4 by norm_num))
  refine ⟨repaired f.s.L f.s.large,average f.s.L f.s.large,rfl,rfl,rfl,
    low_pos,?_,le_rfl,fun x _ => cut_bounds x,fun _ hx => cut_full hx,f.D,f.wide,
    mul_pos he f.s.stock_pos,fun _ hx => upper h (e.tube hx),μ*f.s.mass (1/4),
    hz,(upper h hr).2.1,?_,w,hw.1,hw.2.1,hw.2.2.1,h.2.2.1,
    fun _ ht => e.pre ht.2,?_,hw.2.2.2⟩
  · intro t ht x hx
    exact Ico_subset_Icc_self (e.paid h ht (e.tube hx))
  · intro x _ hx
    have hu : 1/4 ≤ x := le_of_not_ge (fun hu => hx.ne' (cut_small hu))
    exact mul_le_mul_of_nonneg_left (f.s.mass_mono hu) he.le
  · intro t ht x hx
    have hv : t ∈ Icc (f.S-4) (f.S+9) := ⟨ht.1,(show t ≤ f.S from ht.2).trans (by linarith)⟩
    exact (sub_le_sub_left (min_le_right _ _) _).trans (e.lapse h hv (e.tube hx)).1

def pad (a : ℝ) (h : f.legal w μ) : Pad (e.plant a) := by
  have hv : f.S+8 ∈ Icc (f.S-4) (f.S+9) := ⟨by linarith, by linarith⟩
  have hx (x : ℝ) (hr : x ∈ window) : x ∈ Icc (0:ℝ) 16 :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  refine ⟨fun x hr => e.paid h hv (hx x hr),?_,?_,f.H.late le_rfl⟩
  · intro x hr
    exact ⟨_,mul_nonneg ((low_pos.trans_le (e.paid h hv (hx x hr)).1).le)
      (mul_nonneg (mul_pos e.small.1 h.1).le
        (mul_nonneg (hx x hr).1 (f.s.shape_bounds _).1.le)),e.derivative_B (f.S+8) x⟩
  · intro x _
    exact ⟨_,(mul_le_of_le_one_right h.1.le (f.s.diluted x)).trans h.2.1,
      (f.s.dm x).const_mul μ⟩

end Held

end Source
end Plant

#print axioms Plant.Source.Held.tube
#print axioms Plant.Source.Held.upper
#print axioms Plant.Source.Held.ground
#print axioms Plant.Source.Held.pad
end SixBirdsBH.Singularity.Formation
