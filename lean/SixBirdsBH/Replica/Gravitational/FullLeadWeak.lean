import SixBirdsBH.Replica.Gravitational.FullLeadPartial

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap (adjoint)

/-- Weak matrix elements against all vectors suffice because
the limit preserves norm. Only eventual contractivity is used. -/
theorem weak_unit (v : Λ → G) (u : G) (hn : ∀ᶠ r in l, ‖v r‖ ≤ ‖u‖)
    (hw : ∀ y, Tendsto (fun r => ⟪v r,y⟫_ℂ) l (𝓝 ⟪u,y⟫_ℂ)) :
    Tendsto v l (𝓝 u) := by
  have he : Tendsto (fun r => (⟪v r,u⟫_ℂ).re) l (𝓝 (‖u‖^2)) := by
    simpa only [Function.comp_def,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (hw u)
  have ht : Tendsto (fun r => ‖v r - u‖^2) l (𝓝 0) := by
    have hu : Tendsto (fun r => ‖u‖^2 - 2 * (⟪v r,u⟫_ℂ).re + ‖u‖^2) l (𝓝 0) := by
      convert ((tendsto_const_nhds (x := ‖u‖^2)).sub
        ((tendsto_const_nhds (x := (2:ℝ))).mul he)).add
        (tendsto_const_nhds (x := ‖u‖^2)) using 2
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hn] with r hr
    rw [norm_sub_sq (𝕜 := ℂ)]
    exact add_le_add (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) hr _) le_rfl) le_rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp ht

theorem fiber_bound (J : G →L[ℂ] H) (h : Partial J)
    (U : H ≃ₗᵢ[ℂ] H) (Q : G ≃ₗᵢ[ℂ] G) (x : G) :
    ‖Q (adjoint J (U (J x)))‖ ≤ ‖x‖ := by
  rw [Q.norm_map]
  refine ((adjoint J).le_opNorm _).trans ?_
  rw [U.norm_map,adjoint.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) (partial_bound J h)).trans
    ((J.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (partial_bound J h)))

#print axioms weak_unit
#print axioms fiber_bound
end SixBirdsBH.Replica.Gravitational.FullLead
