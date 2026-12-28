import SixBirdsBH.Evaporation.FinalChannelSource.Law

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin (n+1)}

def radiationPart {R : Type*} [Fintype R] [DecidableEq R] (σ : Density (Basis E × R)) : Density R :=
  (σ.reindex (Equiv.prodComm _ _)).marginalRight

/-- Trace Ref/E_F only AFTER the already proved joint source return. -/
theorem retained_radiation_return (ρ : Density (Basis P × Basis E)) (t : ℕ) :
    radiationPart (retainedAt (order:=order) t ρ)=
      (ρ.reindex (LegalSchedule.chart order t)).marginalRight := by
  apply density_ext
  ext r s
  simp only [radiationPart,retainedAt,retainedChart,Density.reindex,Density.marginalRight,
    partialTraceRight,Matrix.submatrix_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

def pathEntropy (path : RadiationPath order E) : Fin (n+2)→ℝ :=
  fun t=>renyiTwoBits (radiationPart (path t))

theorem original_entropy_path (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    pathEntropy (actualPath S ρ)=(fun t : Fin (n+2)=>S.entropy ρ t.val) := by
  funext t
  change renyiTwoBits (radiationPart (retainedAt (order:=order) t.val (S.state ρ t.val)))=_
  rw [retained_radiation_return]
  unfold LegalSchedule.entropy
  rw [show min t.val (n+1)=t.val by have := t.isLt; omega]
  rfl

/-- The original entropy trajectory's ENTIRE finite-observation law, including
all multi-time events, returned to ONE uniform final physical channel. -/
theorem original_entropy_path_law {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : Density (Basis P × Basis E)) (observe : (Fin (n+2)→ℝ)→B) :
    (scheduleLaw (order:=order)).push (fun x=>observe (fun t : Fin (n+2)=>(sampledSchedule (order:=order) x.1 x.2).entropy ρ t.val))=
      (uniformChannelLaw (W:=P)).push (fun C=>observe (pathEntropy (finalPath (order:=order) C ρ))) := by
  have h := all_clock_observation_law (order:=order) ρ (fun p=>observe (pathEntropy p))
  simpa only [original_entropy_path] using h

#print axioms retained_radiation_return
#print axioms original_entropy_path
#print axioms original_entropy_path_law
end SixBirdsBH.Evaporation.FinalChannelSource
