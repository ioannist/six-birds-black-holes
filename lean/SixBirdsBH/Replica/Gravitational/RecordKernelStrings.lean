import SixBirdsBH.Replica.Gravitational.RecordKernelGaps

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

omit [DecidableEq I] in
theorem strings (E : W → I → ℝ) (hE : Measurable E)
    (R : W → (Fin n → Option ℝ) → ℝ) (hR : Sections R) :
    Measurable (fun w => ∑ f : BohrRadiation (E w) n,
      R w (fun m => (f m).map Subtype.val)) := by
  induction n with
  | zero =>
    have h := hR (fun _ => false) (fun _ _ => 0) measurable_const
    convert h using 1
    ext w
    rw [Fintype.sum_unique]
    exact congrArg (R w) (Subsingleton.elim _ _)
  | succ n ih =>
    let T (b : Bool) (z : W → ℝ) (w : W) (x : Fin n → Option ℝ) :=
      R w (Fin.cons (if b then some (z w) else none) x)
    have ht (b : Bool) (z : W → ℝ) (hz : Measurable z) : Sections (T b z) := by
      intro p x hx
      simp only [T, cons_mask]
      exact hR _ _ (cons_meas hz hx)
    let L (w : W) (y : Option ℝ) := ∑ f : BohrRadiation (E w) n,
      R w (Fin.cons y (fun m => (f m).map Subtype.val))
    have hm : Measurable (fun w => L w none +
        ∑ y : EmissionFrequency (E w), L w (some y.val)) := by
      refine Measurable.add (ih _ (ht false (fun _ => 0) measurable_const)) ?_
      exact gap_sum E hE (fun w y => L w (some y)) (fun y hy => ih _ (ht true y hy))
    convert hm using 1
    ext w
    let e : Option (EmissionFrequency (E w)) × BohrRadiation (E w) n ≃
        BohrRadiation (E w) (n+1) :=
      Fin.consEquiv (fun _ : Fin (n+1) => Option (EmissionFrequency (E w)))
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have he (k : Option (EmissionFrequency (E w))) (f : BohrRadiation (E w) n) :
        (fun m : Fin (n+1) => (e (k,f) m).map Subtype.val) =
        Fin.cons (k.map Subtype.val) (fun m => (f m).map Subtype.val) := by
      ext i
      cases i using Fin.cases <;> simp [e, Fin.consEquiv]
    simp_rw [he]
    rw [Fintype.sum_option]
    rfl

theorem lipschitz_borel {L : ℝ} {f : (Fin n → Option ℝ) → ℝ}
    (hL : 0 ≤ L) (hf : IsBohrRecordLipschitz L f) : Borel f := by
  intro p
  apply Continuous.measurable
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun y : Fin n → ℝ => L * ∑ i, |y i - x i|) := by fun_prop
  have hz : Tendsto (fun y : Fin n → ℝ => L * ∑ i, |y i - x i|) (𝓝 x) (𝓝 0) := by
    simpa using (hc.continuousAt (x := x)).tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun y => dist_nonneg) (fun y => ?_) hz
  rw [Real.dist_eq]
  have hp (i : Fin n) : (mask p y i).isSome = (mask p x i).isSome := by
    unfold mask
    split <;> rfl
  refine (hf _ _ hp).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hL)
  unfold mask
  split <;> simp [bohrOptFreqDist]

#print axioms strings
#print axioms lipschitz_borel
end SixBirdsBH.Replica.Gravitational.RecordKernel
