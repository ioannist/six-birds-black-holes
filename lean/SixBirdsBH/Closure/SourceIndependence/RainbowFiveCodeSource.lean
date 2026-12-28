import SixBirdsBH.Closure.SourceIndependence.RainbowFive
import SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope

/-! Actual original n5 cut3 source for arbitrary-cap native zero codes.
Ref5 is retained; native wire0=D0,1=B1,2=B2. Only A3/A4 are traced.
All complex Ref blocks and all output choices survive the source return. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Closure.SourceIndependence.RainbowFiveCodeSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

abbrev Whole := ((Qubit × Qubit) × (Qubit × Qubit)) × (Qubit × Qubit)

/-- ((Ref5,D0),(B1,A3)),(B2,A4) -> (Ref5,(D0,B1,B2)),(A3,A4). -/
def radiationChart : Whole ≃ ((Basis Unit × Basis (Fin 3)) × (Qubit × Qubit)) where
  toFun p := ((fun _ => p.1.1.1, ![p.1.1.2,p.1.2.1,p.2.1]),(p.1.2.2,p.2.2))
  invFun p := (((p.1.1 (),p.1.2 0),(p.1.2 1,p.2.1)),(p.1.2 2,p.2.2))
  left_inv p := by rcases p with ⟨⟨⟨r,d⟩,⟨b,a⟩⟩,⟨c,e⟩⟩; rfl
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext u; cases u; rfl
      · funext q; fin_cases q <;> rfl
    · rfl

def source : Density (Basis Unit × Basis (Fin 3)) :=
  ((RainbowFive.quantumWhole 3).reindex radiationChart).marginalRight

/-- Native labels name the actual original emitted wires, not their emission rank. -/
def emittedWireEquiv : Fin 3 ≃ Radiation RainbowFive.order 3 where
  toFun q := ⟨Fin.castLE (by decide : 3≤5) q,by fin_cases q <;> decide⟩
  invFun p := ⟨p.val.val,by
    rcases p with ⟨q,hq⟩
    fin_cases q
    · change (0 : ℕ)<3; decide
    · change (1 : ℕ)<3; decide
    · change (2 : ℕ)<3; decide
    · change (3 : ℕ)<3 at hq; omega
    · change (4 : ℕ)<3 at hq; omega⟩
  left_inv q := by apply Fin.ext; rfl
  right_inv p := by apply Subtype.ext; apply Fin.ext; rfl

/-- Full reference-block identity obtained from the actual original full state. -/
theorem source_entry (r s : Basis Unit) (a b : Basis (Fin 3)) :
    source.matrix (r,a) (s,b)=
      (oneEncodedBell [.h]).matrix (r (),a 0) (s (),b 0) *
        (maximallyMixed Qubit).matrix (a 1) (b 1) *
        (maximallyMixed Qubit).matrix (a 2) (b 2) := by
  rw [source, RainbowFive.quantum_whole 3 (by omega)]
  change (∑ t : Qubit × Qubit,
    (oneEncodedBell [.h]).matrix (r (),a 0) (s (),b 0) *
      (bellDensity Qubit).matrix (a 1,t.1) (b 1,t.1) *
      (bellDensity Qubit).matrix (a 2,t.2) (b 2,t.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  change _ * (bellDensity Qubit).marginalRight.matrix (a 1) (b 1) *
    (bellDensity Qubit).marginalRight.matrix (a 2) (b 2)=_
  rw [bellDensity_marginal]

private def other (q : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if q=2 then 1 else 2) else (if q=0 then 1 else 0)
private def complementEquiv (q : Fin 3) : Unselected ({q} : Finset (Fin 3)) ≃ Bool where
  toFun p := decide (p.val=other q true)
  invFun b := ⟨other q b,by fin_cases q <;> cases b <;> decide⟩
  left_inv p := by
    rcases p with ⟨w,hw⟩
    apply Subtype.ext
    fin_cases q <;> fin_cases w <;> simp_all [other]
    all_goals exact hw (Finset.mem_singleton_self _)
  right_inv b := by fin_cases q <;> cases b <;> decide

private theorem physical_entry {R : Type*} [Fintype R] [DecidableEq R]
    (q : Fin 3) (rho : Density (R × Basis (Fin 3)))
    (r s : R) (a b : Basis Unit) :
    (physicalOutput q rho).matrix (r,a) (s,b)=
      ∑ t : Qubit × Qubit,
        rho.matrix (r,fun w => if w=q then a () else if w=other q false then t.1 else t.2)
          (s,fun w => if w=q then b () else if w=other q false then t.1 else t.2) := by
  rw [physicalOutput, output_reference]
  let e := (wireBasisEquiv (complementEquiv q)).trans twoBasisEquiv
  change (∑ u : Basis (Unselected ({q} : Finset (Fin 3))),
    rho.matrix (r,(outputChart {q}).symm
      ((wireBasisEquiv (singletonWireEquiv q)).symm a,u))
      (s,(outputChart {q}).symm
        ((wireBasisEquiv (singletonWireEquiv q)).symm b,u)))=_
  calc
    _ = ∑ t : Qubit × Qubit,
      rho.matrix (r,(outputChart {q}).symm
        ((wireBasisEquiv (singletonWireEquiv q)).symm a,e.symm t))
        (s,(outputChart {q}).symm
          ((wireBasisEquiv (singletonWireEquiv q)).symm b,e.symm t)) :=
      (e.symm.sum_comp _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      apply congrArg₂ (fun x y => rho.matrix x y)
      · refine Prod.ext rfl ?_
        funext w
        fin_cases q <;> fin_cases w <;>
          simp [outputChart, wireBasisEquiv, singletonWireEquiv, e,
            complementEquiv, other, twoBasisEquiv]
      · refine Prod.ext rfl ?_
        funext w
        fin_cases q <;> fin_cases w <;>
          simp [outputChart, wireBasisEquiv, singletonWireEquiv, e,
            complementEquiv, other, twoBasisEquiv]

theorem D_output : physicalOutput (0 : Fin 3) source=unitQuantumSource := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [physical_entry]
  simp_rw [source_entry]
  change (∑ t : Qubit × Qubit,
    (oneEncodedBell [.h]).matrix (r (),a ()) (s (),b ()) *
      (maximallyMixed Qubit).matrix t.1 t.1 *
      (maximallyMixed Qubit).matrix t.2 t.2)=_
  have htr : (∑ u : Qubit, (maximallyMixed Qubit).matrix u u)=1 :=
    (maximallyMixed Qubit).trace_one
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, htr, mul_one]
  rw [← Finset.mul_sum, htr, mul_one]
  change _=oneTerminalSource.matrix (r (),a ()) (s (),b ())
  rw [oneTerminalSource_encoded]

private theorem h_reference : (oneEncodedBell [.h]).marginalRight=maximallyMixed Qubit := by
  rw [oneEncodedBell, oneRun, oneWordChannel, isometryFamily_reference]
  change (interiorEvolution (bellDensity Qubit) (oneWordMatrix [.h])
    (oneWordMatrix_isometry [.h])).marginalRight=_
  rw [interiorEvolution_marginal, bellDensity_marginal]

private theorem spectator_entry (q : Fin 3) (hq : q≠0)
    (r s a b : Basis Unit) :
    (physicalOutput q source).matrix (r,a) (s,b)=
      (oneEncodedBell [.h]).marginalRight.matrix (r ()) (s ()) *
        (maximallyMixed Qubit).matrix (a ()) (b ()) := by
  fin_cases q
  · exact (hq rfl).elim
  all_goals
    rw [physical_entry]
    simp_rw [source_entry]
  · change (∑ t : Qubit × Qubit,
      (oneEncodedBell [.h]).matrix (r (),t.1) (s (),t.1) *
        (maximallyMixed Qubit).matrix (a ()) (b ()) *
        (maximallyMixed Qubit).matrix t.2 t.2)=_
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    change (∑ x, (oneEncodedBell [.h]).matrix (r (),x) (s (),x) *
      (maximallyMixed Qubit).matrix (a ()) (b ()) * Matrix.trace (maximallyMixed Qubit).matrix)=_
    rw [(maximallyMixed Qubit).trace_one]
    simp only [mul_one]
    rw [← Finset.sum_mul]
    rfl
  · change (∑ t : Qubit × Qubit,
      (oneEncodedBell [.h]).matrix (r (),t.1) (s (),t.1) *
        (maximallyMixed Qubit).matrix t.2 t.2 *
        (maximallyMixed Qubit).matrix (a ()) (b ()))=_
    have he (p : Qubit × Qubit) :
        (oneEncodedBell [.h]).matrix (r (),p.1) (s (),p.1) *
          (maximallyMixed Qubit).matrix p.2 p.2 *
          (maximallyMixed Qubit).matrix (a ()) (b ()) =
        (oneEncodedBell [.h]).matrix (r (),p.1) (s (),p.1) *
          (maximallyMixed Qubit).matrix (a ()) (b ()) *
          (maximallyMixed Qubit).matrix p.2 p.2 := by ring
    simp_rw [he]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    change (∑ x, (oneEncodedBell [.h]).matrix (r (),x) (s (),x) *
      (maximallyMixed Qubit).matrix (a ()) (b ()) * Matrix.trace (maximallyMixed Qubit).matrix)=_
    rw [(maximallyMixed Qubit).trace_one]
    simp only [mul_one]
    rw [← Finset.sum_mul]
    rfl

theorem B_output (q : Fin 3) (hq : q≠0) : physicalOutput q source=
    (maximallyMixed (Basis Unit)).tensor (maximallyMixed (Basis Unit)) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [spectator_entry q hq, h_reference]
  have he (x y : Basis Unit) : x=y ↔ x ()=y () := by
    constructor
    · intro h; exact congrFun h ()
    · intro h; funext u; cases u; exact h
  simp [maximallyMixed, Density.tensor, Matrix.diagonal_apply, Qubit, he]

theorem reference_marginal : source.marginalRight=maximallyMixed (Basis Unit) := by
  have h : (physicalOutput (0 : Fin 3) source).marginalRight=source.marginalRight := by
    rw [physicalOutput, density_marginal_reindex_prod, quantum_reference_marginal]
    rfl
  rw [← h, D_output, unit_source_reference]

theorem D_fidelity : quantumBellFidelity (physicalOutput (0 : Fin 3) source)=0 := by
  rw [D_output, unit_source_fidelity_zero]
theorem B_fidelity (q : Fin 3) (hq : q≠0) :
    quantumBellFidelity (physicalOutput q source)=1/4 := by
  rw [B_output q hq, unit_bell_fidelity_chart]
  norm_num [oneBellFidelity, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Density.reindex, Density.tensor, maximallyMixed,
    Matrix.diagonal_apply, bell_density_entry, unitBasisEquiv, funext_iff, Fintype.card_fun, Qubit]
theorem wire_fidelity_bound (q : Fin 3) : quantumBellFidelity (physicalOutput q source)≤1/4 := by
  by_cases hq : q=0
  · subst q; rw [D_fidelity]; norm_num
  · exact le_of_eq (B_fidelity q hq)

theorem all_cap_zero_bound (cap : ℕ) (c : QuantumCode (Fin 3) Unit cap 0) :
    quantumBellFidelity (quantumCodeRun c source)≤1/4 :=
  zero_code_fidelity_le_quarter source reference_marginal wire_fidelity_bound c
theorem no_zero_exact (cap : ℕ) : ¬QuantumExactAt source cap 0 :=
  no_zero_code_exact source reference_marginal wire_fidelity_bound
theorem no_zero_approx (cap : ℕ) {epsilon : ℝ} (hepsilon : epsilon<3/4) :
    ¬QuantumApproxAt source cap 0 epsilon :=
  no_zero_code_approx source reference_marginal wire_fidelity_bound hepsilon
theorem coherent_zero_bound (cap : ℕ) (c : CoherentCircuit.Code (Fin 3) Unit cap 0) :
    quantumBellFidelity (CoherentCircuit.run c source)≤1/4 :=
  coherent_zero_fidelity_le_quarter source reference_marginal wire_fidelity_bound c

#print axioms source_entry
#print axioms D_output
#print axioms B_output
#print axioms reference_marginal
#print axioms D_fidelity
#print axioms B_fidelity
#print axioms wire_fidelity_bound
#print axioms all_cap_zero_bound
#print axioms no_zero_exact
#print axioms no_zero_approx
#print axioms coherent_zero_bound
end SixBirdsBH.Closure.SourceIndependence.RainbowFiveCodeSource
