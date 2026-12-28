import SixBirdsBH.Singularity.MatchedSourceExterior
import SixBirdsBH.Singularity.MatchedSourceOpticalShell
import SixBirdsBH.Singularity.MatchedSourceJordan
import SixBirdsBH.Singularity.MatchedSourceAbsorber

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

open Sphere
/-- Site tracks the three tensors separately. Sites are numbered
from zero, P1 through P10. Material and geometry cannot be swapped
between the sides of any overlap. -/
inductive Site : Fin 10 → Form → Form → Form → ℝ → Prop where
  | optical {R E : Form} {b c l d h C : ℝ} (m : Shoulder.Optical R E b c l d h C) :
      Site 0 eta R E (shifted coupling b d h)
  | train {r s y x c p t : ℝ} {E : Form} (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (radial : c/4 ≤ (r+s)/2-c/2-|y|) (flux : y^2/((r+s)/2-c/2) ≤ c/4)
      (angular : 15*c/8-c/4 ≤ r+x)
      (bg : t < 1 → ∀ v, c/2*dotProduct v v ≤ test (kinetic eta (spherical r y s x) p) v)
      (a : Charges E (c/4)) :
      Site 1 eta (spherical r y s x) E (t*upper r y s c + (1-t)*p)
  | old {i : Fin 10} {g R E : Form} {c p : ℝ} (h : 2 ≤ i.val) (h' : i.val ≤ 5)
      (hc : 0 < c) (geo : ∀ v, c*dotProduct v v ≤ test (kinetic g R p) v)
      (a : Charges E (c/2)) : Site i g R E p
  | advance {i : Fin 10} {b c H m x w ρ W r R s t : ℝ} {E : Form}
      (whereOn : i = 3 ∨ i = 9) (a : Ingress.Pad b c H m x w ρ W r R s t E) :
      Site i nullMetric4D (block r R s t)
        (rev nullMetric4D nullMetric4D (Ingress.source (Ingress.dust b H w ρ)+E))
        ((block r R s t - rev nullMetric4D nullMetric4D (Ingress.source (Ingress.dust b H w ρ)+E)) 0 1)
  | forming {A S : Form} {f r R s t c C m z h k n : ℝ}
      (w : Pulse.Forming A S f r R s t c C m z h k n) :
      Site 3 (f⁻¹ • nullMetric4D) A S (f^2*(block r R s t - Pulse.dust k n - w.E) 0 1)
  | outer {i : Fin 10} {r s R t c W D γ : ℝ} {T : Form} (h : 6 ≤ i.val)
      (e : ExteriorData T W D c γ) (hc : 0 < c) (hw : 0 < W) (hd : 0 ≤ D)
      (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hr : c*W ≤ r) (hs : c*(W+D) ≤ s) (ht : c*W ≤ t+R) :
      Site i nullMetric4D (block r R s t) (rev nullMetric4D nullMetric4D T)
        (step (block r R s t - rev nullMetric4D nullMetric4D T) γ)
  | chart {i : Fin 10} {g R E : Form} {p : ℝ} (J U : Form) (hj : U*J = 1)
      (h : Site i g R E p) : Site i (Jᵀ*g*J) (Jᵀ*R*J) (Jᵀ*E*J) p
  | overlap {i : Fin 10} {g R E : Form} {a p q : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
      (hp : 0 < a → Site i g R E p) (hq : a < 1 → Site i g R E q) :
      Site i g R E (a*p+(1-a)*q)

theorem Site.strict {i : Fin 10} {g R E : Form} {p : ℝ} (s : Site i g R E p)
    (id : Shoulder.Contract) : Positive (kinetic g (R-E) p) := by
  induction s with
  | optical m => exact (m.floor id).2
  | train hc ht ht' radial flux angular bg a => exact train_pad hc ht ht' radial flux angular bg a
  | old _ _ hc geo a => exact compact_pad hc geo a
  | advance _ a => exact a.returned
  | forming w => exact w.real
  | outer _ e hc hw hd hg hg' hr hs ht => exact e.actual hc hw hd hg hg' hr hs ht
  | @chart i g R E p J U hj _ ih =>
    have hh := labels ih J U hj
    simpa [kinetic,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul] using hh
  | overlap ha hb _ _ a b => exact shared ha hb a b

/-- Only the weighted potential needs to extend across the boundary
of a patch. Its value need not be regular across a replay front. -/
structure Regions (g R E : Form) where
  w : Fin 10 → ℝ
  p : Fin 10 → ℝ
  pos : ∀ i, 0 ≤ w i
  partition : ∑ i, w i = 1
  covered : ∀ i, 0 < w i → Site i g R E (p i)

variable {g R E : Form}
def Regions.shift (r : Regions g R E) : ℝ := ∑ i, r.w i * r.p i

theorem Regions.paid (r : Regions g R E) (id : Shoulder.Contract) :
    Positive (kinetic g (R-E) r.shift) :=
  combine g (R-E) r.w r.p r.pos r.partition fun i hi => (r.covered i hi).strict id

#print axioms Site.strict
#print axioms Regions.paid
end SixBirdsBH.Singularity.MatchedSource
