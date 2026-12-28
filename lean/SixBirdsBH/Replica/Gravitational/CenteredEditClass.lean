import SixBirdsBH.Replica.Gravitational.CenteredEditInputs
import SixBirdsBH.Replica.Gravitational.CenteredEditNormalize
import SixBirdsBH.Replica.Gravitational.CenteredEditInverse

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable (s : Setup) {f g : Action}
local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

def eval (s : Setup) (f : Action) (v : Edited.Side) (d : ℕ) (w : World) :=
  f d (Edited.level s v d w) (v.B (Edited.frame s d w))
def ref (s : Setup) (f : Action) (d : ℕ) := f d (refE s d) (refB s d)
def darkRef (s : Setup) (f : Action) (d : ℕ) :=
  f d (darkBohrEnergy (refE s d)) (darkBohrCoupling (refB s d))

abbrev Cost := ℕ → World → ℝ

/-- An estimate on four actual evaluations. Real caps and series
are constructed by the closure rules below. -/
structure Paid (s : Setup) (f : Action) (c : Cost) : Prop where
  meas : ∀ v d, Measurable (eval s f v d)
  price : Price (μ s) c
  estimate : ∀ d, 2 ≤ d → ∀ w : World, w.2 ∈ Icc 1 2 → ∀ p : Bool,
    Stable (eval s f .base d w) (ref s f d) (eval s f (side p) d w)
      (darkRef s f d) (c d w) (width s d w)
  speed : ∀ d, 2 ≤ d → ∀ w : World, w.2 ∈ Icc 1 2 →
    ‖eval s f .plus d w - eval s f .dark d w‖ ≤ c d w * plusBohrEpsilon d

def Covered (s : Setup) (f : Action) := ∃ c, Paid s f c

def plus (f g : Action) : Action := fun d E B => f d E B + g d E B
def times (f g : Action) : Action := fun d E B => f d E B * g d E B
def average (f : Action) : Action := fun d E B => flat (f d E B)

variable {s : Setup} {c t : Cost}

theorem eps_nonneg (d : ℕ) : 0 ≤ plusBohrEpsilon d := by
  unfold plusBohrEpsilon
  positivity

theorem Paid.sides (hf : Paid s f c) (d : ℕ) (hd : 2 ≤ d)
    (w : World) (hw : w.2 ∈ Icc 1 2) :
    Near (eval s f .plus d w) (eval s f .dark d w) (c d w) (plusBohrEpsilon d) :=
  ⟨(hf.estimate d hd w hw true).edit.live,(hf.estimate d hd w hw false).edit.live,
    hf.speed d hd w hw⟩

theorem Paid.plus (hf : Paid s f c) (hg : Paid s g t) :
    Paid s (plus f g) (fun d w => c d w + t d w) :=
  ⟨fun v d => (hf.meas v d).add (hg.meas v d),hf.price.add hg.price,
    fun d hd w hw p => (hf.estimate d hd w hw p).add (hg.estimate d hd w hw p),
    fun d hd w hw => ((hf.sides d hd w hw).add (hg.sides d hd w hw)).change⟩

theorem Paid.times (hf : Paid s f c) (hg : Paid s g t) :
    Paid s (times f g) (fun d w => 4*c d w*t d w) :=
  ⟨fun v d => (hf.meas v d).mul (hg.meas v d),
    ((Price.const (by norm_num : (0:ℝ) ≤ 4)).mul hf.price).mul hg.price,
    fun d hd w hw p => (hf.estimate d hd w hw p).mul (hg.estimate d hd w hw p) (width_nn s d w),
    fun d hd w hw => (((hf.sides d hd w hw).mul (hg.sides d hd w hw)).weaken
      (eps_nonneg d) (show 2*c d w*t d w ≤ 4*c d w*t d w from by
        nlinarith [mul_nonneg (hf.price.nn d w) (hg.price.nn d w)])).change⟩

theorem measurable_trace {M : W → Coupling D} (hm : Measurable M) :
    Measurable (fun w => (M w).trace) :=
  Finset.measurable_sum _ fun i _ => (RecordKernel.entry i i).comp hm

theorem Paid.average (hf : Paid s f c) : Paid s (average f) c := by
  refine ⟨fun v d => ?_,hf.price,fun d hd w hw p =>
    (hf.estimate d hd w hw p).flat (by omega),
    fun d hd w hw => ((hf.sides d hd w hw).flat (by omega)).change⟩
  exact ((measurable_trace (hf.meas v d)).div_const (d:ℂ)).smul
    (measurable_const (a:=(1:Coupling d)))

theorem Covered.plus (hf : Covered s f) (hg : Covered s g) : Covered s (plus f g) :=
  hf.elim fun _ h => hg.elim fun _ k => ⟨_,h.plus k⟩

theorem Covered.times (hf : Covered s f) (hg : Covered s g) : Covered s (times f g) :=
  hf.elim fun _ h => hg.elim fun _ k => ⟨_,h.times k⟩

theorem Covered.average (hf : Covered s f) : Covered s (average f) :=
  hf.elim fun _ h => ⟨_,h.average⟩

#print axioms eval
#print axioms ref
#print axioms darkRef
#print axioms Paid
#print axioms Covered
#print axioms plus
#print axioms times
#print axioms average
#print axioms eps_nonneg
#print axioms Paid.sides
#print axioms Paid.plus
#print axioms Paid.times
#print axioms measurable_trace
#print axioms Paid.average
#print axioms Covered.plus
#print axioms Covered.times
#print axioms Covered.average
end SixBirdsBH.Replica.Gravitational.CenteredEdit
