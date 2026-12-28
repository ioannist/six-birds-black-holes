import SixBirdsBH.Singularity.Localization.Balanced
import SixBirdsBH.Singularity.Localization.Frame

/-! The independent balanced projector is the actual Gram projector of an
explicit orthonormal two-column frame. This binds its computed 2/K capacity
to the source's actual rank/trace/diagonal symmetricCapacity, without a free μ.
-/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR
variable (K : Nat) [NeZero K]

def balancedFrame : CMatrix (Grid K) (Fin 2) := fun p s =>
  if p.2=s then (Real.sqrt (K : ℝ) : ℂ)⁻¹ else 0

theorem balanced_sqrt_sq : (Real.sqrt (K : ℝ) : ℂ)^2=(K : ℂ) := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ)≤K by positivity)

theorem balanced_sqrt_coefficient_sq :
    ((Real.sqrt (K : ℝ) : ℂ)⁻¹)^2=(K : ℂ)⁻¹ := by
  rw [inv_pow,balanced_sqrt_sq]

theorem balanced_frame_orthonormal : (balancedFrame K)ᴴ*balancedFrame K=1 := by
  have hk : (K : ℂ)≠0 := by exact_mod_cast NeZero.ne K
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [balancedFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,ite_mul,mul_ite,←pow_two,balanced_sqrt_sq,hk]

theorem balanced_frame_projector : frameProjector (balancedFrame K)=balancedProjection K := by
  ext ⟨r,s⟩ ⟨t,u⟩
  fin_cases s <;> fin_cases u <;>
    simp [frameProjector,balancedFrame,balancedProjection,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_succ,←pow_two,balanced_sqrt_sq]

theorem balanced_frame_space : frameSpace (balancedFrame K)=balancedSpace K := by
  ext v
  rw [←frame_projector_fixes_iff _ (balanced_frame_orthonormal K) v,
    balanced_frame_projector,balanced_projection_fixed_iff]

theorem balanced_actual_symmetric_capacity :
    symmetricCapacity (balancedFrame K) K=balancedCapacity K := by
  have hk : (K : ℝ)≠0 := by exact_mod_cast NeZero.ne K
  have hs : ((K : ℝ)*2)/(K : ℝ)=2 := by field_simp [hk]
  simp only [symmetricCapacity,Fintype.card_fin,Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat,
    balanced_frame_projector]
  rw [hs]
  rfl

theorem balanced_actual_trace_capacity :
    cellTraceCapacity (balancedFrame K) (gridCell K)=2/(K : ℝ) := by
  apply le_antisymm
  · apply csSup_le (show (traceCandidates (balancedFrame K) (gridCell K)).Nonempty from
      ⟨0,Or.inl rfl⟩)
    rintro x (rfl|⟨r,rfl⟩)
    · positivity
    · rw [balanced_frame_projector,balanced_cell_trace]
  · apply le_csSup (trace_candidates_bounded _ (balanced_frame_orthonormal K) (gridCell K))
    refine Or.inr ⟨0,?_⟩
    rw [balanced_frame_projector,balanced_cell_trace]

theorem balanced_actual_clipped_capacity :
    localizationIndex (balancedSpace K) (gridCell K)≤ min 1 (balancedCapacity K) := by
  have hK : 0<Fintype.card (Fin K) := by simpa using Nat.pos_of_ne_zero (NeZero.ne K)
  have hN : 0<Fintype.card (Grid K) := by
    simpa [Grid] using Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne K)) (by decide : 0<2)
  have hs : Fintype.card (Fin K)*2=Fintype.card (Grid K) := by simp [Grid]
  simpa only [Fintype.card_fin,balanced_frame_space,balanced_actual_symmetric_capacity] using
    actual_localization_clipped_capacity (balancedFrame K) (balanced_frame_orthonormal K)
      (gridCell K) 2 hK hN (grid_cell_card K) hs

/-- Every route-index type is allowed, including empty or infinite families.
The original algebraic constancy condition earns coherent-span containment. -/
theorem balanced_all_routes_actual_capacity {R : Type*}
    (routes : R → Submodule ℂ (Grid K → ℂ)) (hr : ∀r,routes r≤balancedSpace K) :
    localizationIndex (⨆r,routes r) (gridCell K)≤ min 1 (balancedCapacity K) ∧
    ∀r,localizationIndex (routes r) (gridCell K)≤ min 1 (balancedCapacity K) := by
  have hUnion : (⨆r,routes r)≤balancedSpace K := iSup_le hr
  have hb := (localization_monotone _ _ (gridCell K) hUnion).trans
    (balanced_actual_clipped_capacity K)
  exact ⟨hb,fun r => (route_span_ledger routes (gridCell K) r).trans hb⟩

/-- The explicitly constructed nonempty two-route family realizes the full
actual frame/projector/capacity instance of the arbitrary-route span ledger. -/
theorem balanced_explicit_span_ledger :
    (∀s : Fin 2,localizationIndex (balancedRoute K s) (gridCell K)≤
      localizationIndex (⨆t : Fin 2,balancedRoute K t) (gridCell K)) ∧
    localizationIndex (⨆t : Fin 2,balancedRoute K t) (gridCell K)≤
      cellTraceCapacity (balancedFrame K) (gridCell K) ∧
    cellTraceCapacity (balancedFrame K) (gridCell K)≤symmetricCapacity (balancedFrame K) K := by
  have hK : 0<Fintype.card (Fin K) := by simpa using Nat.pos_of_ne_zero (NeZero.ne K)
  have hN : 0<Fintype.card (Grid K) := by
    simpa [Grid] using Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne K)) (by decide : 0<2)
  have hs : Fintype.card (Fin K)*2=Fintype.card (Grid K) := by simp [Grid]
  simpa only [Fintype.card_fin] using actual_full_route_span_capacity
    (balancedRoute K) (balancedFrame K) (balanced_frame_orthonormal K)
    ((balanced_frame_space K).trans (balanced_explicit_route_union K).symm)
    (gridCell K) 2 hK hN (grid_cell_card K) hs

end SixBirdsBH.Singularity.Localization
