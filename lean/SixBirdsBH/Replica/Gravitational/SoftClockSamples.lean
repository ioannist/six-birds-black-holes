import SixBirdsBH.Replica.Gravitational.SoftClockGather

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {l a : ℝ} {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The diagonal block still has its original Gaussian law under the
whole experiment. -/
theorem diag_law (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) (v : Fin D → E) (i : Fin D) :
    (selected h ha v).map (ηAt i) = gaussianReal 0 ⟨‖v i‖^2,sq_nonneg _⟩ := by
  haveI := wall_prob h hd
  let f (z : ListOf D) := draw v z i
  have hm : Measurable f := Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _
  have he : ηAt i ∘ gather h ha v = (f ∘ Prod.fst) ∘ Prod.snd :=
    funext fun w => (gathered h ha v w).2.1 _
  rw [selected,Measure.map_map (η_meas i) (gather_meas h ha v),he,prior,
    ← Measure.map_map (hm.comp measurable_fst) measurable_snd,Measure.map_snd_prod,
    measure_univ,one_smul,noises,← Measure.map_map hm measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul]
  exact component v i

theorem pair_moment (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D) (v : Fin D → E)
    (i j : Fin D) :
    (∫⁻ w, ENNReal.ofReal ((field w i j)^2) ∂selected h ha v) ≤
      ENNReal.ofReal (pairVariance l a) := by
  haveI := wall_prob h hd
  let F (w : Sample) := ENNReal.ofReal (field w i j ^ 2)
  have hm : Measurable F := ENNReal.measurable_ofReal.comp
    ((coeff_meas (i.val,j.val)).pow_const 2)
  have he : (∫⁻ w, F w ∂selected h ha v) =
      ∫⁻ t, ∫⁻ z, F (gather h ha v (t,z)) ∂noises D ∂wallLaw l D := by
    rw [selected,lintegral_map hm (gather_meas h ha v),prior]
    exact lintegral_prod _ (hm.comp (gather_meas h ha v)).aemeasurable
  refine he.trans_le ?_
  have hh (t : ListOf D) : (∫⁻ z, F (gather h ha v (t,z)) ∂noises D) ≤
      ENNReal.ofReal (pairVariance l a) := by
    let B (z : Pair D → ℝ) := ENNReal.ofReal ((draw (features h ha t) z (i,j))^2)
    have hB : Measurable B := by unfold B draw; fun_prop
    have heq : (fun z => F (gather h ha v (t,z))) = B ∘ Prod.snd := by
      funext z
      unfold F
      rw [(gathered h ha v (t,z)).2.2 i j]
      rfl
    rw [heq,noises]
    have hi := lintegral_map hB (show Measurable (Prod.snd : Seeds D → _) from measurable_snd)
      (μ := noises D)
    unfold noises at hi
    rw [Measure.map_snd_prod,measure_univ,one_smul] at hi
    exact hi.symm.trans_le ((draw_moment _ _).trans_le
      (ENNReal.ofReal_le_ofReal (feature_variance h ha t (i,j))))
  exact (lintegral_mono hh).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

#print axioms diag_law
#print axioms pair_moment
end SixBirdsBH.Replica.Gravitational.SoftClock
