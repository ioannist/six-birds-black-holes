import SixBirdsBH.Replica.Gravitational.SourceLimitGaussian

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open ProbabilityTheory

theorem pair_cond (h : 0 < l) (ha : 0 < a) (t : ListOf D) (i j : Fin D) (p : ℕ) :
    let y (z : Seeds D) := draw (features h ha t) z.2 (i,j)
    Integrable (fun z => ‖y z‖^p) (noises D) ∧
      (∫ z, ‖y z‖^p ∂noises D) ≤ price (pairVariance l a) p := by
  intro y
  let F (z : Pair D → ℝ) := draw (features h ha t) z (i,j)
  have hm : Measurable F := Finset.measurable_sum _ fun k _ =>
    (measurable_pi_apply k).const_mul _
  have law : (noises D).map y =
      gaussianReal 0 ⟨‖features h ha t (i,j)‖^2,sq_nonneg _⟩ := by
    change ((iid (Fin D)).prod (iid (Pair D))).map (F ∘ Prod.snd) = _
    rw [← Measure.map_map hm measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
    exact component _ _
  exact marginal _ y (hm.comp measurable_snd) law (feature_variance h ha t (i,j)) p

theorem pair_all (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) (i j : Fin D) (p : ℕ) :
    Integrable (fun w => ‖field w i j‖^p) (law h ha D) ∧
      (∫ w, ‖field w i j‖^p ∂law h ha D) ≤ price (pairVariance l a) p := by
  haveI := wall_prob h hd
  let v := diagonalVector h ha (Nat.zero_lt_two.trans_le hd)
  let f (w : Sample) := ‖field w i j‖^p
  let g (x : Trial D) := f (gather h ha v x)
  let b := price (pairVariance l a) p
  have hm : Measurable f := (coeff_meas (i.val,j.val)).norm.pow_const _
  have hg : Measurable g := hm.comp (gather_meas h ha v)
  have hp (x : Trial D) : 0 ≤ g x := pow_nonneg (norm_nonneg _) _
  have hx (t : ListOf D) : Integrable (fun z => g (t,z)) (noises D) ∧
      (∫ z, g (t,z) ∂noises D) ≤ b := by
    have he (z : Seeds D) : g (t,z) = ‖draw (features h ha t) z.2 (i,j)‖ ^ p := by
      unfold g f
      rw [(gathered h ha v (t,z)).2.2 i j]
    simp_rw [he]
    exact pair_cond h ha t i j p
  have hi : Integrable g (prior l D) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨.of_forall fun t => (hx t).1,?_⟩
    refine (integrable_const b).mono'
      (hg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable) ?_
    refine .of_forall fun t => ?_
    simp only [Real.norm_of_nonneg (hp _),Real.norm_of_nonneg (integral_nonneg (fun z => hp (t,z)))]
    exact (hx t).2
  change Integrable f (law h ha D) ∧ (∫ w, f w ∂law h ha D) ≤ b
  rw [law,dif_pos hd,selected,integrable_map_measure hm.aestronglyMeasurable
    (gather_meas h ha v).aemeasurable,integral_map
      (gather_meas h ha v).aemeasurable hm.aestronglyMeasurable]
  refine ⟨hi,?_⟩
  change (∫ x, g x ∂(wallLaw l D).prod (noises D)) ≤ b
  rw [integral_prod g hi]
  exact (integral_mono hi.integral_prod_left (integrable_const b) (fun t => (hx t).2)).trans_eq
    (by simp)

#print axioms pair_cond
#print axioms pair_all
end SixBirdsBH.Replica.Gravitational.SourceLimit
