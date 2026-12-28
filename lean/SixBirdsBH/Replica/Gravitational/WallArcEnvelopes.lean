import SixBirdsBH.Replica.Gravitational.WallArcScore

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {v V : ℝ → ℝ} {D : ℕ} {l r t : ℝ}

@[fun_prop] theorem chord_apply {X : Type*} [TopologicalSpace X] {u w : X → ℝ}
    (hu : Continuous u) (hw : Continuous w) (hv : ContDiff ℝ 1 v) :
    Continuous (fun x => chord v (u x) (w x)) :=
  (chord_cont hv).comp (hu.prodMk hw)

@[fun_prop] theorem raw_cont (hV : Continuous V) :
    Continuous (bohrRawDensityWeight (D := D) V) := by
  unfold bohrRawDensityWeight bohrRawVandermonde
  fun_prop

theorem shifted_cont (hv : ContDiff ℝ 1 v) (hV : Continuous V) (t : ℝ) :
    Continuous (shifted (D := D) V v t) := by
  have hc := hv.continuous
  unfold shifted factors factor walk bohrRawVandermonde
  fun_prop

theorem change_cont (hv : ContDiff ℝ 1 v) (hV : ContDiff ℝ 1 V) :
    Continuous (Function.uncurry (changeWeight (D := D) V v)) := by
  have hc := hv.continuous
  have hd := hV.continuous_deriv le_rfl
  have he := hV.continuous
  unfold Function.uncurry changeWeight factorSum factors factor slopeSum walk bohrRawVandermonde
  fun_prop

def box (D : ℕ) (l r : ℝ) := {x : Fin D → ℝ | ∀ i, x i ∈ Icc l r}

theorem box_compact (D : ℕ) (l r : ℝ) : IsCompact (box D l r) :=
  isCompact_pi_infinite (fun _ => isCompact_Icc)

theorem box_int {F : (Fin D → ℝ) → ℝ} (h : Continuous F) :
    IntegrableOn F (bohrOrderedSpectrum D l r) :=
  (ContinuousOn.integrableOn_compact (box_compact D l r) h.continuousOn).mono_set
    fun _ hx => hx.2

theorem finite_box (D : ℕ) (l r : ℝ) :
    IsFiniteMeasure (volume.restrict (bohrOrderedSpectrum D l r)) := by
  constructor
  rw [restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (show bohrOrderedSpectrum D l r ⊆ box D l r
    from fun _ hx => hx.2)) (box_compact D l r).measure_lt_top

#print axioms chord_apply
#print axioms raw_cont
#print axioms shifted_cont
#print axioms change_cont
#print axioms box
#print axioms box_compact
#print axioms box_int
#print axioms finite_box
end SixBirdsBH.Replica.Gravitational.WallInverse
