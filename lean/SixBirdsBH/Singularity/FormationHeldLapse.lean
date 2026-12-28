import SixBirdsBH.Singularity.FormationHeldData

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

theorem continuous_B : Continuous e.B :=
  (e.cont.comp continuous_fst |>.sub
    (continuous_const.mul (continuous_const.sub (f.s.loss_cont.comp continuous_snd)))).rexp

theorem derivative_B (t r : ℝ) :
    HasDerivAt (fun x => e.B (t,x)) (e.B (t,r)*(e.ζ*μ*(r*f.s.shape r))) r := by
  have hh := ((((f.s.dl r).const_sub f.s.debit).const_mul (e.ζ*μ)).const_sub (e.y t)).exp
  refine hh.congr_deriv ?_
  unfold B Profile.due
  ring

theorem lapse (h : f.legal w μ) (ht : t ∈ Icc (f.S-4) (f.S+9)) (hr : r ∈ Icc (0:ℝ) 16) :
    1-FrontData.margin w ≤ e.B (t,r) ∧ e.B (t,r) < 1 := by
  have hn := mul_pos e.small.1 h.1
  obtain ⟨hl,hu⟩ := abs_le.mp (e.distant _ ht)
  obtain ⟨hl',hu'⟩ := f.s.charge hr
  have ht' := mul_pos hn f.s.beyond
  have hc := (mul_le_of_le_one_left h.1.le e.small.2)
  constructor
  · have hs := (mul_le_mul_of_nonneg_right hc f.reserve_pos.le).trans h.2.2.2
    unfold FrontData.reserve at hs
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [hs,hl,mul_le_mul_of_nonneg_left hu' hn.le]
  · rw [B, Real.exp_lt_one_iff]
    linarith only [ht',hu,mul_le_mul_of_nonneg_left hl' hn.le]

theorem paid (h : f.legal w μ) (ht : t ∈ Icc (f.S-4) (f.S+9))
    (hr : r ∈ Icc (0:ℝ) 16) : e.B (t,r) ∈ Ico low 1 := by
  have hh := e.lapse h ht hr
  refine ⟨le_trans ?_ hh.1,hh.2⟩
  unfold low
  linarith only [show FrontData.margin w ≤ 1/1000 from min_le_left _ _]

theorem time : Continuous e.remain :=
  continuous_const.sub ((continuous_const.mul f.H.cont).add (e.h.cont.div_const _))

theorem interval (v : ℝ) : e.remain v ∈ Icc (0:ℝ) 1 := by
  have h := f.H.limits v
  have g := e.h.limits v
  have hn := mul_nonneg e.part.1 h.1
  have hu := (mul_le_of_le_one_right e.part.1 h.2).trans e.part.2
  unfold remain
  constructor <;> linarith [g.1,g.2]

theorem pre (ht : t ≤ f.S) : f.H.value t = 0 ∧ e.remain t = 1 := by
  simp [remain,f.H.early ht,e.h.early ht]

end Held

end Source
end Plant

#print axioms Plant.Source.Held.continuous_B
#print axioms Plant.Source.Held.derivative_B
#print axioms Plant.Source.Held.lapse
#print axioms Plant.Source.Held.paid
#print axioms Plant.Source.Held.time
#print axioms Plant.Source.Held.interval
#print axioms Plant.Source.Held.pre
end SixBirdsBH.Singularity.Formation
