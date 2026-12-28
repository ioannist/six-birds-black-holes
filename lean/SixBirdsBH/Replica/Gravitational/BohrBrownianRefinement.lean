import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Dyadic midpoint construction for the Brownian comparison. Every old
increment is split using its own fresh Gaussian coordinate. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

private def childSign (b : Bool) : ℝ := if b then -1 else 1

/-- The false coordinate is the old increment and the true coordinate
is the independent midpoint correction, with the same variance. -/
def splitIncrement {Ω I : Type*} (X : I × Bool → Ω → ℝ) (i : I × Bool) (ω : Ω) : ℝ :=
  (1/2) * (X (i.1,false) ω + childSign i.2 * X (i.1,true) ω)

theorem splitIncrement_false {Ω I : Type*} (X : I × Bool → Ω → ℝ) (i : I) (ω : Ω) :
    splitIncrement X (i,false) ω = (1/2) * (X (i,false) ω + X (i,true) ω) := by
  simp [splitIncrement, childSign]

theorem splitIncrement_true {Ω I : Type*} (X : I × Bool → Ω → ℝ) (i : I) (ω : Ω) :
    splitIncrement X (i,true) ω = (1/2) * (X (i,false) ω - X (i,true) ω) := by
  simp [splitIncrement, childSign, sub_eq_add_neg]

/-- The child increments agree with the old endpoints, pointwise. -/
theorem split_add_children {Ω I : Type*} (X : I × Bool → Ω → ℝ) (i : I) (ω : Ω) :
    splitIncrement X (i,false) ω + splitIncrement X (i,true) ω = X (i,false) ω := by
  simp [splitIncrement, childSign]
  ring

/-- One complete dyadic refinement preserves the independent centered
Gaussian law at the new variance while keeping the parent increment. -/
theorem split_independent_gaussian {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0}
    (X : I × Bool → Ω → ℝ) (hX : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = gaussianReal 0 v) :
    iIndepFun (splitIncrement X) μ ∧ ∀ i, μ.map (splitIncrement X i) = gaussianReal 0 (v/2) := by
  classical
  have hG i : HasGaussianLaw (X i) μ := ⟨by rw [hLaw]; infer_instance⟩
  have hS i : MemLp (X i) 2 μ := (hG i).memLp_two
  have hMean i : ∫ ω, X i ω ∂μ = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := v), ← hLaw i,
      integral_map (hG i).aemeasurable (by fun_prop)]
  have hCov (i j : I × Bool) : cov[X i, X j; μ] = if i = j then (v : ℝ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, covariance_self (hG i).aemeasurable,
        ← variance_id_map (hG i).aemeasurable, hLaw i, variance_id_gaussianReal]
    · rw [if_neg h]
      exact (hX.indepFun h).covariance_eq_zero (hS i) (hS j)
  let L : ((I × Bool) → ℝ) →L[ℝ] (I × Bool) → ℝ := ContinuousLinearMap.pi fun i =>
    (1/2 : ℝ) • (ContinuousLinearMap.proj (i.1,false) + childSign i.2 • ContinuousLinearMap.proj (i.1,true))
  have hnew : HasGaussianLaw (fun ω i => splitIncrement X i ω) μ :=
    (hX.hasGaussianLaw hG).map_fun L
  have hCovNew (i j : I × Bool) : cov[splitIncrement X i, splitIncrement X j; μ] =
      if i = j then (v : ℝ) / 2 else 0 := by
    rcases i with ⟨i,b⟩
    rcases j with ⟨j,d⟩
    change cov[(1/2 : ℝ) • (X (i,false) + childSign b • X (i,true)),
      (1/2 : ℝ) • (X (j,false) + childSign d • X (j,true)); μ] = _
    have hXi := hS (i,false)
    have hXj := hS (j,false)
    have hYi : MemLp (childSign b • X (i,true)) 2 μ := (hS (i,true)).const_smul _
    have hYj : MemLp (childSign d • X (j,true)) 2 μ := (hS (j,true)).const_smul _
    rw [covariance_smul_left, covariance_smul_right,
      covariance_add_left hXi hYi (hXj.add hYj), covariance_add_right hXi hXj hYj,
      covariance_add_right hYi hXj hYj]
    simp only [covariance_smul_left, covariance_smul_right, hCov, Prod.mk.injEq]
    by_cases hij : i = j
    · subst j
      cases b <;> cases d <;> norm_num [childSign] <;> ring
    · simp [hij]
  refine ⟨hnew.iIndepFun_of_covariance_eq_zero (fun i j h => by rw [hCovNew, if_neg h]), fun i => ?_⟩
  have hChild := hnew.eval i
  have hChildMean : ∫ ω, splitIncrement X i ω ∂μ = 0 := by
    simp only [splitIncrement, integral_const_mul]
    rw [integral_add (hG _).integrable ((hG _).integrable.const_mul _), integral_const_mul,
      hMean, hMean, mul_zero, add_zero, mul_zero]
  rw [hChild.isGaussian_map.eq_gaussianReal,
    variance_id_map hChild.aemeasurable, ← covariance_self hChild.aemeasurable, hCovNew, if_pos rfl]
  have hI : ((μ.map (splitIncrement X i))[id]) = 0 := by
    rw [integral_map hChild.aemeasurable (by fun_prop)]
    exact hChildMean
  rw [hI]
  congr 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div, NNReal.coe_ofNat]

/-- Refinement of a countable or arbitrary family is independent on every
finite subfamily, using both siblings of every selected parent. -/
theorem split_independent_gaussian_family {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0}
    (X : I × Bool → Ω → ℝ) (hX : iIndepFun X μ)
    (hLaw : ∀ i, μ.map (X i) = gaussianReal 0 v) :
    iIndepFun (splitIncrement X) μ ∧ ∀ i, μ.map (splitIncrement X i) = gaussianReal 0 (v/2) := by
  classical
  have hBlock (s : Finset I) :
      let Y (i : s × Bool) := X (i.1.val,i.2)
      iIndepFun (splitIncrement Y) μ ∧ ∀ i, μ.map (splitIncrement Y i) = gaussianReal 0 (v/2) := by
    let f (i : s × Bool) : I × Bool := (i.1.val,i.2)
    have hf : Function.Injective f := by
      intro a b hab
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hab))
        (congrArg (fun z : I × Bool => z.2) hab)
    exact split_independent_gaussian (fun i => X (f i)) (hX.precomp hf) (fun i => hLaw (f i))
  constructor
  · rw [iIndepFun_iff_finset]
    intro s
    let parents := s.image Prod.fst
    let f (i : s) : parents × Bool :=
      (⟨i.val.1, Finset.mem_image_of_mem Prod.fst i.property⟩,i.val.2)
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : parents × Bool => z.1.val) hab)
        (congrArg (fun z : parents × Bool => z.2) hab)
    have h := iIndepFun.precomp (g := f) hf (hBlock parents).1
    exact h
  · intro i
    exact (hBlock {i.1}).2 (⟨i.1,Finset.mem_singleton_self _⟩,i.2)

#print axioms split_add_children
#print axioms split_independent_gaussian
#print axioms split_independent_gaussian_family

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
