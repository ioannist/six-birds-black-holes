import SixBirdsBH.Singularity.Localization.UnionFrame
import SixBirdsBH.Singularity.Localization.RouteCapacity

/-! Actual union trace-capacity ledger and strict/clipped boundaries for the
constructed coherent counterroute family. Every quantity is the true frame
projector of the complex Bool-iSup, not a per-route or mixture surrogate. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR

theorem union_cell_trace (j : Nat) (r : Fin (cellCount j)) :
    (∑p∈routeCell j r,(frameProjector (unionFrame j) p p).re)=
      if r.val=0 then 1+1/(cellCount j : ℝ) else 1/(cellCount j : ℝ) := by
  simp_rw [union_frame_diagonal]
  have he : r.val=0 ↔ r=0 := by
    constructor
    · intro h;exact Fin.ext h
    · rintro rfl;rfl
  by_cases hr : r=0 <;>
    simp [routeCell,needle,he,hr,Finset.sum_product,Fin.sum_univ_succ] <;> ring

theorem union_actual_trace_capacity (j : Nat) :
    cellTraceCapacity (unionFrame j) (routeCell j)=1+1/(cellCount j : ℝ) := by
  have hk : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
  apply le_antisymm
  · apply csSup_le (show (traceCandidates (unionFrame j) (routeCell j)).Nonempty from ⟨0,Or.inl rfl⟩)
    rintro x (rfl|⟨r,rfl⟩)
    · positivity
    · rw [union_cell_trace]
      split_ifs <;> linarith
  · apply le_csSup (trace_candidates_bounded _ (union_frame_orthonormal j) (routeCell j))
    refine Or.inr ⟨0,?_⟩
    simp [union_cell_trace]

theorem union_actual_projection_trace (j : Nat) : Matrix.trace (frameProjector (unionFrame j))=2 := by
  simpa using frame_trace (unionFrame j) (union_frame_orthonormal j)

theorem actual_counterroute_span_ledger (j : Nat) :
    (∀plus : Bool,localizationIndex (routeSpace j plus) (routeCell j)≤
      localizationIndex (routeUnion j) (routeCell j)) ∧
    localizationIndex (routeUnion j) (routeCell j)≤cellTraceCapacity (unionFrame j) (routeCell j) ∧
    cellTraceCapacity (unionFrame j) (routeCell j)≤symmetricCapacity (unionFrame j) (cellCount j) := by
  have hK : 0<Fintype.card (Fin (cellCount j)) := by simpa using cellCount_pos j
  have hN : 0<Fintype.card (Sites j) := by
    simpa [Sites] using Nat.mul_pos (cellCount_pos j) (by decide : 0<2)
  have hs : Fintype.card (Fin (cellCount j))*2=Fintype.card (Sites j) := by simp [Sites]
  simpa only [Fintype.card_fin,routeUnion] using actual_full_route_span_capacity
    (routeSpace j) (unionFrame j) (union_frame_orthonormal j) (union_frame_space j)
    (routeCell j) 2 hK hN (route_cell_card j) hs

theorem union_capacity_strictly_above_one (j : Nat) :
    1<symmetricCapacity (unionFrame j) (cellCount j) := by
  have h := (actual_counterroute_span_ledger j).2.2
  rw [union_actual_trace_capacity] at h
  have hk : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
  have hp : (0 : ℝ)<1/(cellCount j : ℝ) := by positivity
  linarith

theorem union_clipped_capacity_is_one (j : Nat) :
    min 1 (symmetricCapacity (unionFrame j) (cellCount j))=1 :=
  min_eq_left (le_of_lt (union_capacity_strictly_above_one j))

end SixBirdsBH.Singularity.Localization
