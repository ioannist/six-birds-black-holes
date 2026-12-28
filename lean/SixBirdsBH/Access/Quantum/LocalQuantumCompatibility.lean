import SixBirdsBH.Instruments.Record
import SixBirdsBH.Decoding.QuantumOneSource

/-! Canonical Actual complete disjoint local quantum output compatibility. Whole recorded-N and coherent-D ports retain every external-reference block on arbitrary entangled inputs. Only external R is untouched; N owns its physical input including B. No gate-cost conclusion is inferred.
Source author /root/tightness_recovery; elaboration checked/repaired by Root. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.QuantumAccess.LocalQuantumCompatibility
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding

/-- Exchange two physical ports, retaining the external reference coordinate. -/
def middleSwap (R A B : Type*) : ((R × A) × B) ≃ ((R × B) × A) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Move J beside the reference while I is acted on first. -/
def inputChart (R I J : Type*) : (R × (I × J)) ≃ ((R × J) × I) :=
  (Equiv.prodAssoc R I J).symm.trans (middleSwap R I J)

section Spectator
variable {R S I O K : Type*}
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]

/-- A local channel commutes with tracing a spectator, including every
possibly off-diagonal external-reference block. Completeness is carried by M;
no independence or product-state premise is used. -/
theorem spectator_trace_commutes (M : KrausFamily I O K)
    (σ : Density ((R × S) × I)) :
    (((M.withReference (R × S)).apply σ).reindex (middleSwap R S O)).marginalRight =
      (M.withReference R).apply ((σ.reindex (middleSwap R S I)).marginalRight) := by
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  change (∑ j,((M.withReference (R × S)).apply σ).matrix ((r,j),o) ((s,j),p)) = _
  simp only [KrausFamily.withReference_entry]
  change (∑ j,∑ k,∑ a,∑ b,M.op k o a*σ.matrix ((r,j),a) ((s,j),b)*star (M.op k p b)) =
    ∑ k,∑ a,∑ b,M.op k o a*(∑ j,σ.matrix ((r,j),a) ((s,j),b))*star (M.op k p b)
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm
end Spectator

section Recorded
variable {R I J O V Ω K L : Type*}
  [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype V] [DecidableEq V]
  [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype K] [Fintype L]

/-- The source port on which N acts, retaining R and tracing J. -/
def sourceN (ρ : Density (R × (I × J))) : Density (R × I) :=
  (ρ.reindex (Equiv.prodAssoc R I J).symm).marginalRight

/-- The source port on which D acts, retaining R and tracing I. -/
def sourceD (ρ : Density (R × (I × J))) : Density (R × J) :=
  (ρ.reindex (inputChart R I J)).marginalRight

/-- First N records its whole output, with R and J untouched. -/
def afterN (N : Instrument I O Ω K) (ρ : Density (R × (I × J))) :
    Density ((R × (Ω × O)) × J) :=
  (((N.recorded.withReference (R × J)).apply
    (ρ.reindex (inputChart R I J))).reindex (middleSwap R J (Ω × O)))

/-- Actual complete sequential construction: N on I followed by D on J.
Both applications use complete Kraus families. Hidden K and L are summed;
visible Ω, the whole O output, V, and external R are retained. -/
def jointOutput (N : Instrument I O Ω K) (D : KrausFamily J V L)
    (ρ : Density (R × (I × J))) : Density ((R × (Ω × O)) × V) :=
  (D.withReference (R × (Ω × O))).apply (afterN N ρ)

/-- The entire N-recorded quantum port is its actual isolated local output,
with the same external R, even on an entangled input. -/
theorem recorded_port_return (N : Instrument I O Ω K) (D : KrausFamily J V L)
    (ρ : Density (R × (I × J))) :
    (jointOutput N D ρ).marginalRight =
      (N.recorded.withReference R).apply (sourceN ρ) := by
  rw [jointOutput,quantum_reference_marginal]
  unfold afterN
  rw [spectator_trace_commutes]
  have hchart :
      (ρ.reindex (inputChart R I J)).reindex (middleSwap R J I) =
        ρ.reindex (Equiv.prodAssoc R I J).symm := by
    apply density_ext
    rfl
  rw [hchart]
  rfl

/-- D's whole quantum output, with the same external R, is its actual isolated
local output; N's entire recorded port is traced only at this endpoint. -/
theorem quantum_port_return (N : Instrument I O Ω K) (D : KrausFamily J V L)
    (ρ : Density (R × (I × J))) :
    ((jointOutput N D ρ).reindex (middleSwap R (Ω × O) V)).marginalRight =
      (D.withReference R).apply (sourceD ρ) := by
  unfold jointOutput
  rw [spectator_trace_commutes]
  have hchart :
      (afterN N ρ).reindex (middleSwap R (Ω × O) J) =
        (N.recorded.withReference (R × J)).apply (ρ.reindex (inputChart R I J)) := by
    apply density_ext
    rfl
  rw [hchart,quantum_reference_marginal]
  rfl

/-- One actual joint density witnesses both port equalities simultaneously.
The same ρ,N,D appear on both sides; there is no supplied coupling density. -/
theorem local_quantum_compatibility (N : Instrument I O Ω K) (D : KrausFamily J V L)
    (ρ : Density (R × (I × J))) :
    ∃ τ : Density ((R × (Ω × O)) × V),
      τ.marginalRight = (N.recorded.withReference R).apply (sourceN ρ) ∧
      (τ.reindex (middleSwap R (Ω × O) V)).marginalRight =
        (D.withReference R).apply (sourceD ρ) :=
  ⟨jointOutput N D ρ,recorded_port_return N D ρ,quantum_port_return N D ρ⟩

end Recorded
end SixBirdsBH.QuantumAccess.LocalQuantumCompatibility
