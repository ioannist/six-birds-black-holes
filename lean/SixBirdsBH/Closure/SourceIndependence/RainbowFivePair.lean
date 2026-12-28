import SixBirdsBH.Closure.SourceIndependence.RainbowFiveOriginal
import SixBirdsBH.Closure.Translation.Smoothness

/-! Literal outgoing B1 / interior A3 pairState return on the original n5
source. Complement coordinates are physical0,2,4 and the original Ref5.
The tagged-source return uses the actual full state/coord transport. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Closure.SourceIndependence.RainbowFivePair
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Prediction
open SixBirdsBH.Closure.Translation.Smoothness
set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

def clock : Fin 6 := 1
def outgoing : Radiation RainbowFive.order clock.val := ⟨RainbowFive.B1,by decide⟩
def interior : Hole RainbowFive.order clock.val := ⟨RainbowFive.A1,by decide⟩

theorem pair_labels : outgoing.val=1 ∧ interior.val=3 ∧
    pairSet clock outgoing interior=({1,3} : Finset (Fin 5)) := by decide

private abbrev Rest := Unselected (pairSet clock outgoing interior)
private def restWire : Rest ≃ Fin 3 where
  toFun p := if p.val=0 then 0 else if p.val=2 then 1 else 2
  invFun q := ⟨![0,2,4] q,by fin_cases q <;> decide⟩
  left_inv p := by
    rcases p with ⟨p,hp⟩
    apply Subtype.ext
    fin_cases p <;> simp_all
    · exact hp (by decide)
    · exact hp (by decide)
  right_inv q := by fin_cases q <;> rfl
private def restBasis : Basis Rest ≃ (Qubit × (Qubit × Qubit)) :=
  (wireBasisEquiv restWire).trans Rainbow.localChart
private def refBasis : Basis (Fin 1) ≃ Qubit where
  toFun e := e 0
  invFun e := fun _ => e
  left_inv e := by funext q; fin_cases q; rfl
  right_inv _ := rfl
private def regroup : ((Qubit × (Qubit × Qubit)) × Qubit) ≃
    ((Qubit × Qubit) × (Qubit × Qubit)) where
  toFun p := ((p.2,p.1.1),p.1.2)
  invFun p := ((p.1.2,p.2),p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
private def remainder : (Basis Rest × Basis (Fin 1)) ≃
    ((Qubit × Qubit) × (Qubit × Qubit)) :=
  (Equiv.prodCongr restBasis refBasis).trans regroup

private theorem physical_word (a : Qubit × Qubit) (z : Basis Rest) :
    (pairChart clock outgoing interior).symm (a,z) =
      ![z ⟨0,by decide⟩,a.1,z ⟨2,by decide⟩,a.2,z ⟨4,by decide⟩] := by
  funext q
  fin_cases q <;>
    simp [pairChart, outputChart, pairBasis, wireBasisEquiv, selectedPairEquiv,
      twoBasisEquiv, outgoing, interior, pairSet, clock, RainbowFive.B1, RainbowFive.A1]

private theorem point_lift (a : Qubit × Qubit) (z : Basis Rest) (e : Basis (Fin 1)) :
    RainbowFive.wholeChart.symm
      (((e 0,z ⟨0,by decide⟩),a),(z ⟨2,by decide⟩,z ⟨4,by decide⟩)) =
      ((pairChart clock outgoing interior).symm (a,z),e) := by
  apply Prod.ext
  · rw [physical_word]
    funext q
    fin_cases q <;> rfl
  · funext q
    fin_cases q
    rfl

private theorem full_source_entry (a b : Qubit × Qubit) (z : Basis Rest) (e : Basis (Fin 1)) :
    (RainbowFive.schedule.state RainbowFive.quantumInput 1).matrix
      ((pairChart clock outgoing interior).symm (a,z),e)
      ((pairChart clock outgoing interior).symm (b,z),e) =
    (oneEncodedBell [.h]).matrix (e 0,z ⟨0,by decide⟩) (e 0,z ⟨0,by decide⟩) *
      (bellDensity Qubit).matrix a b *
      (bellDensity Qubit).matrix (z ⟨2,by decide⟩,z ⟨4,by decide⟩)
        (z ⟨2,by decide⟩,z ⟨4,by decide⟩) := by
  have h := congrArg (fun rho : Density
      (((Qubit × Qubit) × (Qubit × Qubit)) × (Qubit × Qubit)) =>
    rho.matrix (((e 0,z ⟨0,by decide⟩),a),(z ⟨2,by decide⟩,z ⟨4,by decide⟩))
      (((e 0,z ⟨0,by decide⟩),b),(z ⟨2,by decide⟩,z ⟨4,by decide⟩)))
      (RainbowFive.quantum_whole 1 (by omega))
  simpa only [RainbowFive.quantumWhole, Density.reindex, Matrix.submatrix_apply,
    point_lift, Density.tensor, Matrix.kronecker_apply] using h

private theorem numeric_pair_bell :
    pairState RainbowFive.schedule RainbowFive.quantumInput clock outgoing interior=bellDensity Qubit := by
  apply density_ext
  ext a b
  change (∑ z : Basis Rest, ∑ e : Basis (Fin 1),
    (RainbowFive.schedule.state RainbowFive.quantumInput 1).matrix
      ((pairChart clock outgoing interior).symm (a,z),e)
      ((pairChart clock outgoing interior).symm (b,z),e)) = _
  simp_rw [full_source_entry]
  let f : (Basis Rest × Basis (Fin 1)) → ℂ := fun p =>
    (oneEncodedBell [.h]).matrix (p.2 0,p.1 ⟨0,by decide⟩) (p.2 0,p.1 ⟨0,by decide⟩) *
      (bellDensity Qubit).matrix a b *
      (bellDensity Qubit).matrix (p.1 ⟨2,by decide⟩,p.1 ⟨4,by decide⟩)
        (p.1 ⟨2,by decide⟩,p.1 ⟨4,by decide⟩)
  change (∑ z, ∑ e, f (z,e))=_
  rw [← Fintype.sum_prod_type, ← remainder.symm.sum_comp]
  change (∑ p : (Qubit × Qubit) × (Qubit × Qubit),
    (oneEncodedBell [.h]).matrix p.1 p.1 * (bellDensity Qubit).matrix a b *
      (bellDensity Qubit).matrix p.2 p.2)=_
  have he (p : (Qubit × Qubit) × (Qubit × Qubit)) :
      (oneEncodedBell [.h]).matrix p.1 p.1 * (bellDensity Qubit).matrix a b *
        (bellDensity Qubit).matrix p.2 p.2 =
      ((oneEncodedBell [.h]).matrix p.1 p.1 * (bellDensity Qubit).matrix p.2 p.2) *
        (bellDensity Qubit).matrix a b := by ring
  simp_rw [he]
  rw [← Finset.sum_mul]
  change Matrix.trace ((oneEncodedBell [.h]).tensor (bellDensity Qubit)).matrix * _ = _
  rw [((oneEncodedBell [.h]).tensor (bellDensity Qubit)).trace_one, one_mul]

/-- Exact ORIGINAL numeric pair selector equals the frozen named AB source. -/
theorem pair_state_return :
    pairState RainbowFive.schedule RainbowFive.quantumInput clock outgoing interior=RainbowFive.namedAB := by
  rw [numeric_pair_bell, RainbowFive.named_AB_bell]
theorem pair_state_bell :
    pairState RainbowFive.schedule RainbowFive.quantumInput clock outgoing interior=bellDensity Qubit :=
  numeric_pair_bell
theorem numeric_fidelity : fidelity RainbowFive.schedule RainbowFive.quantumInput clock outgoing interior=1 := by
  unfold fidelity
  rw [pair_state_return, RainbowFive.named_AB_overlap]
theorem numeric_threshold :
    Threshold RainbowFive.schedule RainbowFive.quantumInput clock outgoing interior (3/10) := by
  unfold Threshold
  rw [numeric_fidelity]
  norm_num

def originalOutgoing : Radiation RainbowFiveOriginal.order clock.val :=
  ⟨.inr (.inr 0),by decide⟩
def originalInterior : Hole RainbowFiveOriginal.order clock.val :=
  ⟨.inr (.inr 2),by decide⟩
private abbrev OriginalRest := Unselected (pairSet clock originalOutgoing originalInterior)
private def restCoord : OriginalRest ≃ Rest where
  toFun p := ⟨RainbowFiveOriginal.coord p.val,by
    have hp := p.property
    simpa only [pairSet, Finset.mem_insert, Finset.mem_singleton,
      ← RainbowFiveOriginal.coord.injective.eq_iff] using hp⟩
  invFun p := ⟨RainbowFiveOriginal.coord.symm p.val,by
    have hp := p.property
    simpa only [pairSet, Finset.mem_insert, Finset.mem_singleton,
      ← RainbowFiveOriginal.coord.symm.injective.eq_iff] using hp⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

private theorem original_pair_diagram :
    (wireBasisEquiv RainbowFiveOriginal.coord).trans (pairChart clock outgoing interior) =
      (pairChart clock originalOutgoing originalInterior).trans
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv restCoord)) := by
  apply Equiv.ext
  intro p
  apply Prod.ext
  · apply Prod.ext <;> rfl
  · funext q
    rfl

theorem original_pair_state_return :
    pairState RainbowFiveOriginal.schedule
      (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation)
        clock originalOutgoing originalInterior=RainbowFive.namedAB := by
  have hp : ((RainbowFiveOriginal.schedule.state
      (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation) 1).marginalRight).reindex
        (wireBasisEquiv RainbowFiveOriginal.coord) =
      (RainbowFive.schedule.state RainbowFive.quantumInput 1).marginalRight := by
    have h := congrArg Density.marginalRight (RainbowFiveOriginal.quantum_state_transport 1)
    rw [RainbowFiveOriginal.fullChart, density_marginal_reindex_prod] at h
    exact h
  have hpair : pairState RainbowFive.schedule RainbowFive.quantumInput clock outgoing interior =
      pairState RainbowFiveOriginal.schedule
        (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation)
          clock originalOutgoing originalInterior := by
    unfold pairState
    simp only [show clock.val=1 from rfl]
    rw [← hp, density_reindex_trans, original_pair_diagram,
      ← density_reindex_trans, density_marginal_reindex_prod]
    apply density_ext
    rfl
  rw [← hpair, pair_state_return]

theorem original_fidelity : fidelity RainbowFiveOriginal.schedule
    (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation)
      clock originalOutgoing originalInterior=1 := by
  unfold fidelity
  rw [original_pair_state_return, RainbowFive.named_AB_overlap]
theorem original_threshold : Threshold RainbowFiveOriginal.schedule
    (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 4) RainbowFiveOriginal.formation)
      clock originalOutgoing originalInterior (3/10) := by
  unfold Threshold
  rw [original_fidelity]
  norm_num

#print axioms pair_labels
#print axioms pair_state_return
#print axioms pair_state_bell
#print axioms numeric_fidelity
#print axioms numeric_threshold
#print axioms original_pair_state_return
#print axioms original_fidelity
#print axioms original_threshold
end SixBirdsBH.Closure.SourceIndependence.RainbowFivePair
