import SixBirdsBH.Singularity.FormationHeldGround

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
abbrev Joint := ℝ → ℝ → ℝ → ℝ
def joint (u : Joint) (q : ℝ × ℝ × ℝ) := u q.1 q.2.1 q.2.2
def Regular (u : Joint) : Prop :=
  Continuous (joint u) ∧ ∃ g : Joint, Continuous (joint g) ∧ ∀ d t r, HasDerivAt (u d t) (g d t r) r

namespace Regular
variable {u v : Joint}

theorem add (hu : Regular u) (hv : Regular v) :
    Regular (fun d t r => u d t r+v d t r) := by
  obtain ⟨hc,f,hf,he⟩ := hu
  obtain ⟨hd,g,hg,hh⟩ := hv
  exact ⟨hc.add hd,fun d t r => f d t r+g d t r,hf.add hg,fun d t r => (he d t r).add (hh d t r)⟩

theorem sub (hu : Regular u) (hv : Regular v) :
    Regular (fun d t r => u d t r-v d t r) := by
  obtain ⟨hc,f,hf,he⟩ := hu
  obtain ⟨hd,g,hg,hh⟩ := hv
  exact ⟨hc.sub hd,fun d t r => f d t r-g d t r,hf.sub hg,fun d t r => (he d t r).sub (hh d t r)⟩

theorem mul (hu : Regular u) (hv : Regular v) :
    Regular (fun d t r => u d t r*v d t r) := by
  obtain ⟨hc,f,hf,he⟩ := hu
  obtain ⟨hd,g,hg,hh⟩ := hv
  exact ⟨hc.mul hd,fun d t r => f d t r*v d t r + u d t r*g d t r,
    (hf.mul hd).add (hc.mul hg),fun d t r => (he d t r).mul (hh d t r)⟩

theorem const (a : ℝ) : Regular (fun _ _ _ => a) :=
  ⟨continuous_const,fun _ _ _ => 0,continuous_const,fun _ _ r => hasDerivAt_const _ _⟩

theorem parameter : Regular (fun d _ _ => d) :=
  ⟨continuous_fst,fun _ _ _ => 0,continuous_const,fun _ _ r => hasDerivAt_const _ _⟩

theorem advance {f : ℝ → ℝ} (h : Continuous f) : Regular (fun _ t _ => f t) :=
  ⟨h.comp continuous_snd.fst,fun _ _ _ => 0,continuous_const,fun _ _ r => hasDerivAt_const _ _⟩

theorem radius {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) : Regular (fun _ _ r => f r) :=
  ⟨h.continuous.comp continuous_snd.snd,fun _ _ => deriv f,
    (contDiff_one_iff_deriv.mp h).2.comp continuous_snd.snd,
    fun _ _ r => ((contDiff_one_iff_deriv.mp h).1 r).hasDerivAt⟩

end Regular

end Source
end Plant

#print axioms Plant.Source.Regular.add
#print axioms Plant.Source.Regular.sub
#print axioms Plant.Source.Regular.mul
#print axioms Plant.Source.Regular.const
#print axioms Plant.Source.Regular.parameter
#print axioms Plant.Source.Regular.advance
#print axioms Plant.Source.Regular.radius
end SixBirdsBH.Singularity.Formation
