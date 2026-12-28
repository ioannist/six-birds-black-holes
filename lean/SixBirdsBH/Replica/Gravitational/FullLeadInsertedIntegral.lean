import SixBirdsBH.Replica.Gravitational.FullLeadResonantCoordinate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)

def finiteWave (b : Bool) (T r q : ℝ) :=
  ∫ s in Ioo 0 T, kernel q s * p.amp (some b) none (some b) s r T

def finalWave (d : Gap) (T q : ℝ) :=
  ∫ s in Ioo 0 T, kernel q s * timeProfile d T s

theorem inserted_cont (b : Bool) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (fun s => p.amp (some b) none (some b) s r T) :=
  continuous_const.inner (p.moving hr continuous_const continuous_id
    (p.visiting r (some b) continuous_id
      (p.moving hr continuous_id continuous_const continuous_const)))

theorem inserted_bound (b : Bool) (T r q : ℝ) (s : ℝ) :
    ‖kernel q s * p.amp (some b) none (some b) s r T‖ ≤ 2 := by
  rw [norm_mul,kernel_norm,one_mul]
  exact p.amp_bound _ _ _ _ _ _

theorem inserted_int (b : Bool) (T : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    IntegrableOn (fun s => kernel q s * p.amp (some b) none (some b) s r T) (Ioo 0 T) :=
  ((Continuous.mul (by unfold kernel phase; fun_prop : Continuous (kernel q))
    (p.inserted_cont b T hr)).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem wave_cont (b : Bool) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (p.finiteWave b T r) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
    (Eventually.of_forall fun x => (p.inserted_int b T hr x).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall (p.inserted_bound b T r x))
    (integrableOn_const measure_Ioo_lt_top.ne)
    (Eventually.of_forall fun s =>
      (show Continuous (fun x => kernel x s * p.amp (some b) none (some b) s r T)
        by unfold kernel phase; fun_prop).tendsto q)

theorem wave_bound (b : Bool) (T : ℝ) {r : ℝ} (hr : 0 < r) (q : ℝ) :
    ‖p.finiteWave b T r q‖ ≤ ∫ _ in Ioo 0 T, (2:ℝ) :=
  (norm_integral_le_integral_norm _).trans (integral_mono
    (p.inserted_int b T hr q).norm (integrableOn_const measure_Ioo_lt_top.ne)
    (p.inserted_bound b T r q))

theorem wave_limit (h : p.Field) (b : Bool) (T q : ℝ) :
    Tendsto (fun r => p.finiteWave b T r q) (𝓝[>] (0:ℝ)) (𝓝 (finalWave d T q)) := by
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
    (hp.mono fun r hr => (p.inserted_int b T hr q).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall (p.inserted_bound b T r q))
    (integrableOn_const measure_Ioo_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (p.inserted h b hs.1.le hs.2.le).const_mul _
end Flow

#print axioms Flow.inserted_cont
#print axioms Flow.inserted_bound
#print axioms Flow.inserted_int
#print axioms Flow.wave_cont
#print axioms Flow.wave_bound
#print axioms Flow.wave_limit
end SixBirdsBH.Replica.Gravitational.FullLead
