import SixBirdsBH.Replica.Gravitational.WallArcSplit

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {a x y t : ℝ} {f f' g : ℝ → ℝ}

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable (hf : ContDiff ℝ 1 f)

def A (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, chord f x y ∂arc a

include hf

theorem A_cont (a : ℝ) : Continuous (A a f) :=
  (on_arc a).cont (chord_cont hf)

theorem cancellation (a : ℝ) :
    (∫ x, A a (fun z => W a z*f z) x ∂arc a) = 0 := by
  let G (x y : ℝ) := ∫ t, L a f x y t ∂seg
  let H (x y : ℝ) := ∫ t, R a f x y t ∂seg
  have hc := hf.continuous_deriv le_rfl
  have he := hf.continuous
  have hg : Continuous (Function.uncurry G) :=
    on_seg.cont (F := fun p : ℝ × ℝ => L a f p.1 p.2)
      (by unfold Function.uncurry L W line;fun_prop)
  have hh : Continuous (Function.uncurry H) :=
    on_seg.cont (F := fun p : ℝ × ℝ => R a f p.1 p.2)
      (by unfold Function.uncurry R W line;fun_prop)
  have eq (x : ℝ) : A a (fun z => W a z*f z) x = ∫ y, G x y ∂arc a := by
    unfold A
    simp_rw [split hf]
    change (∫ y, G x y + H x y ∂arc a) = _
    have cG : Continuous (G x) := hg.comp (continuous_const.prodMk continuous_id)
    have cH : Continuous (H x) := hh.comp (continuous_const.prodMk continuous_id)
    rw [integral_add ((on_arc a).int cG) ((on_arc a).int cH)]
    have hz : (∫ y, H x y ∂arc a) = 0 := R_average hf a x
    rw [hz,add_zero]
  simp_rw [eq]
  rw [(on_arc a).swap (on_arc a) hg]
  have hz (y : ℝ) : (∫ x, G x y ∂arc a) = 0 := L_average hf a y
  simp_rw [hz]
  simp

#print axioms A
#print axioms A_cont
#print axioms cancellation
end SixBirdsBH.Replica.Gravitational.WallInverse
