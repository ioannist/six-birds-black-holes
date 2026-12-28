import SixBirdsBH.Decoding.QuantumEmptyOutput
import SixBirdsBH.Decoding.CoherentCircuit
import SixBirdsBH.Closure.SourceIndependence.Rainbow

/-! All-cap, all-reference zero-instruction output classification.
The source wire type is arbitrary; Unit names only the ONE output wire.
Fresh ancillas are actual zeros and output charts only rename wires.
No fixed-output OneGate minimum is used to classify this larger language. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding

set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

variable {W R : Type*} [Fintype W] [DecidableEq W]
  [Fintype R] [DecidableEq R]

/-- The actual physical one-wire marginal, with every external-reference block. -/
def physicalOutput (q : W) (rho : Density (R × Basis W)) : Density (R × Basis Unit) :=
  (((outputFamily ({q} : Finset W)).withReference R).apply rho).reindex
    (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv q)))

/-- Scoped arbitrary-W version; the older singletonQuantumOutput is Unit-only. -/
def singletonOutput (a : ℕ) (q : AncillaWires W a)
    (rho : Density (R × Basis W)) : Density (R × Basis Unit) :=
  (realizedQuantum a [] {q} rho).reindex
    (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (singletonWireEquiv q)))

/-- General reference type, same literal code, same output selector. -/
def referenceRun {cap depth : ℕ} (c : QuantumCode W Unit cap depth)
    (rho : Density (R × Basis W)) : Density (R × Basis Unit) :=
  (realizedQuantum c.1.1.val c.1.2.1.val c.1.2.2.1 rho).reindex
    (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv c.2))

theorem referenceRun_quantum {cap depth : ℕ} (c : QuantumCode W Unit cap depth)
    (rho : Density (Basis Unit × Basis W)) :
    referenceRun c rho=quantumCodeRun c rho := rfl

theorem singleton_zero (q : W) (rho : Density (R × Basis W)) :
    singletonOutput 0 q rho=physicalOutput q rho := by
  rw [singletonOutput,realized_quantum_empty,zero_ancilla_reference]
  rfl

private def physicalComplement (q : W) (a : ℕ) :
    Unselected ({Sum.inl q} : Finset (W ⊕ Fin a)) ≃
      Unselected ({q} : Finset W) ⊕ Fin a where
  toFun p := match p with
    | ⟨.inl w,hw⟩ => .inl ⟨w,by simpa using hw⟩
    | ⟨.inr i,_⟩ => .inr i
  invFun p := match p with
    | .inl w => ⟨.inl w.val,by simpa using w.property⟩
    | .inr i => ⟨.inr i,by simp⟩
  left_inv p := by
    rcases p with ⟨p,hp⟩
    cases p <;> rfl
  right_inv p := by cases p <;> rfl

private def complementBasis (q : W) (a : ℕ) :=
  (wireBasisEquiv (physicalComplement q a)).trans
    (sumBasisEquiv (Unselected ({q} : Finset W)) (Fin a))

private theorem physical_join (q : W) (a : ℕ) (b : Basis Unit)
    (u : Basis (Unselected ({q} : Finset W))) (z : Basis (Fin a)) :
    (outputChart ({Sum.inl q} : Finset (W ⊕ Fin a))).symm
      ((wireBasisEquiv (singletonWireEquiv (Sum.inl q))).symm b,
        (complementBasis q a).symm (u,z)) =
      Sum.elim ((outputChart ({q} : Finset W)).symm
        ((wireBasisEquiv (singletonWireEquiv q)).symm b,u)) z := by
  funext w
  cases w with
  | inl w =>
    by_cases hw : w=q
    · subst w
      simp [outputChart,wireBasisEquiv,singletonWireEquiv]
    · simp [outputChart,wireBasisEquiv,singletonWireEquiv,hw,
        complementBasis,physicalComplement,sumBasisEquiv]
  | inr i =>
    simp [outputChart,wireBasisEquiv,singletonWireEquiv,
      complementBasis,physicalComplement,sumBasisEquiv]

/-- The NEW physical preparation, on arbitrary complex reference matrix entries. -/
theorem prepared_entry (n : ℕ) (rho : Density (R × Basis W))
    (r s : R) (f g : Basis (W ⊕ Fin (n+1))) :
    (((ancillaPrepare (W:=W) (n+1)).withReference R).apply rho).matrix (r,f) (s,g) =
      rho.matrix (r,fun w=>f (.inl w)) (s,fun w=>g (.inl w))*
        (basisState (zeroWord (Fin (n+1)))).matrix
          (fun i=>f (.inr i)) (fun i=>g (.inr i)) := by
  have h := congrArg (fun sigma : Density ((R × Basis W) × Basis (Fin (n+1))) =>
    sigma.matrix ((r,fun w=>f (.inl w)),fun i=>f (.inr i))
      ((s,fun w=>g (.inl w)),fun i=>g (.inr i)))
    (appendBasisFamily_reference (R:=R) (sumBasisEquiv W (Fin (n+1)))
      (zeroWord (Fin (n+1))) rho)
  have hf : Sum.elim (fun w=>f (.inl w)) (fun i=>f (.inr i))=f := by
    funext w; cases w <;> rfl
  have hg : Sum.elim (fun w=>g (.inl w)) (fun i=>g (.inr i))=g := by
    funext w; cases w <;> rfl
  change (((ancillaPrepare (W:=W) (n+1)).withReference R).apply rho).matrix
      (r,Sum.elim (fun w=>f (.inl w)) (fun i=>f (.inr i)))
      (s,Sum.elim (fun w=>g (.inl w)) (fun i=>g (.inr i))) = _ at h
  rw [hf,hg] at h
  exact h

/-- Any number of unused fresh zeros leaves the selected PHYSICAL marginal unchanged. -/
theorem singleton_physical (n : ℕ) (q : W) (rho : Density (R × Basis W)) :
    singletonOutput (n+1) (Sum.inl q) rho=physicalOutput q rho := by
  rw [singletonOutput,realized_quantum_empty,physicalOutput,output_reference,
    output_reference]
  apply density_ext
  ext ⟨r,b⟩ ⟨s,c⟩
  let tau := ((ancillaPrepare (W:=W) (n+1)).withReference R).apply rho
  change (∑ t : Basis (Unselected ({Sum.inl q} : Finset (W ⊕ Fin (n+1)))),
    tau.matrix (r,(outputChart {Sum.inl q}).symm
      ((wireBasisEquiv (singletonWireEquiv (Sum.inl q))).symm b,t))
      (s,(outputChart {Sum.inl q}).symm
        ((wireBasisEquiv (singletonWireEquiv (Sum.inl q))).symm c,t))) =
    ∑ u : Basis (Unselected ({q} : Finset W)),
      rho.matrix (r,(outputChart {q}).symm
        ((wireBasisEquiv (singletonWireEquiv q)).symm b,u))
        (s,(outputChart {q}).symm
          ((wireBasisEquiv (singletonWireEquiv q)).symm c,u))
  rw [← (complementBasis q (n+1)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [physical_join]
  dsimp only [tau]
  simp_rw [prepared_entry]
  change (∑ u : Basis (Unselected ({q} : Finset W)),
    ∑ z : Basis (Fin (n+1)),
      rho.matrix (r,(outputChart {q}).symm
        ((wireBasisEquiv (singletonWireEquiv q)).symm b,u))
        (s,(outputChart {q}).symm
          ((wireBasisEquiv (singletonWireEquiv q)).symm c,u)) *
        (basisState (zeroWord (Fin (n+1)))).matrix z z) = _
  simp_rw [← Finset.mul_sum]
  change (∑ u : Basis (Unselected ({q} : Finset W)),
    rho.matrix (r,_) (s,_) * Matrix.trace
      (basisState (zeroWord (Fin (n+1)))).matrix) = _
  rw [(basisState (zeroWord (Fin (n+1)))).trace_one]
  simp

private theorem prepared_zero (n : ℕ) (rho : Density (R × Basis W))
    (r s : R) (f g : Basis (W ⊕ Fin (n+1))) (j : Fin (n+1))
    (h : f (.inr j)≠0 ∨ g (.inr j)≠0) :
    (((ancillaPrepare (W:=W) (n+1)).withReference R).apply rho).matrix (r,f) (s,g)=0 := by
  rw [prepared_entry]
  rcases h with h | h
  · have hz : (fun i=>f (.inr i))≠zeroWord (Fin (n+1)) := by
      intro he; exact h (congrFun he j)
    simp [basisState,Density.pure,Matrix.vecMulVec,hz]
  · have hz : (fun i=>g (.inr i))≠zeroWord (Fin (n+1)) := by
      intro he; exact h (congrFun he j)
    simp [basisState,Density.pure,Matrix.vecMulVec,hz]

private theorem zero_support_product (omega : Density (R × Basis Unit))
    (hzero : ∀ (r s : R) (a b : Basis Unit),
      a≠zeroWord Unit ∨ b≠zeroWord Unit → omega.matrix (r,a) (s,b)=0) :
    omega=omega.marginalRight.tensor (basisState (zeroWord Unit)) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  by_cases ha : a=zeroWord Unit
  · subst a
    by_cases hb : b=zeroWord Unit
    · subst b
      have hs : (∑ u : Basis Unit,omega.matrix (r,u) (s,u))=
          omega.matrix (r,zeroWord Unit) (s,zeroWord Unit) := by
        apply Finset.sum_eq_single (zeroWord Unit)
        · intro u _ hu; exact hzero r s u u (Or.inl hu)
        · simp
      change _=(∑ u : Basis Unit,omega.matrix (r,u) (s,u))*
        (basisState (zeroWord Unit)).matrix (zeroWord Unit) (zeroWord Unit)
      rw [hs]
      simp [basisState,Density.pure,Matrix.vecMulVec]
    · rw [hzero r s _ b (Or.inr hb)]
      simp [Density.tensor,basisState,Density.pure,Matrix.vecMulVec,hb]
  · rw [hzero r s a b (Or.inl ha)]
    simp [Density.tensor,basisState,Density.pure,Matrix.vecMulVec,ha]

/-- A fresh output is genuinely a reset zero, with the ORIGINAL reference marginal. -/
theorem singleton_fresh [Nonempty R] (n : ℕ) (j : Fin (n+1))
    (rho : Density (R × Basis W)) :
    singletonOutput (n+1) (Sum.inr j) rho=
      rho.marginalRight.tensor (basisState (zeroWord Unit)) := by
  let omega := singletonOutput (n+1) (Sum.inr j) rho
  have hz (r s : R) (a b : Basis Unit)
      (hab : a≠zeroWord Unit ∨ b≠zeroWord Unit) : omega.matrix (r,a) (s,b)=0 := by
    change (singletonOutput (n+1) (Sum.inr j) rho).matrix (r,a) (s,b)=0
    rw [singletonOutput,realized_quantum_empty,output_reference]
    change (∑ t : Basis (Unselected ({Sum.inr j} : Finset (W ⊕ Fin (n+1)))),
      (((ancillaPrepare (W:=W) (n+1)).withReference R).apply rho).matrix
        (r,(outputChart {Sum.inr j}).symm
          ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm a,t))
        (s,(outputChart {Sum.inr j}).symm
          ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm b,t)))=0
    apply Finset.sum_eq_zero
    intro t _
    apply prepared_zero n rho r s _ _ j
    have hfa : (outputChart ({Sum.inr j} : Finset (W ⊕ Fin (n+1)))).symm
        ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm a,t) (.inr j)=a () := by
      simp [outputChart,wireBasisEquiv,singletonWireEquiv]
    have hfb : (outputChart ({Sum.inr j} : Finset (W ⊕ Fin (n+1)))).symm
        ((wireBasisEquiv (singletonWireEquiv (Sum.inr j))).symm b,t) (.inr j)=b () := by
      simp [outputChart,wireBasisEquiv,singletonWireEquiv]
    rw [hfa,hfb]
    rcases hab with ha | hb
    · exact Or.inl (fun h=>ha ((unit_zero_iff a).mpr h))
    · exact Or.inr (fun h=>hb ((unit_zero_iff b).mpr h))
  have href : omega.marginalRight=rho.marginalRight := by
    dsimp only [omega]
    rw [singletonOutput,realized_quantum_empty,density_marginal_reindex_prod,
      quantum_reference_marginal,quantum_reference_marginal]
    apply density_ext
    rfl
  change omega=rho.marginalRight.tensor (basisState (zeroWord Unit))
  rw [zero_support_product omega hz,href]

/-- Uniform in ALL source/reference matrices; output choice depends on code only.
The result covers arbitrary cap, actual chosen fresh count, and every output chart. -/
theorem zero_code_reference_scope [Nonempty R] {cap : ℕ}
    (c : QuantumCode W Unit cap 0) :
    (∃ q : W, ∀ rho : Density (R × Basis W),
      referenceRun c rho=physicalOutput q rho) ∨
    (∀ rho : Density (R × Basis W), referenceRun c rho=
      rho.marginalRight.tensor (basisState (zeroWord Unit))) := by
  rcases c with ⟨⟨a,⟨w,hw⟩,out,decode⟩,e⟩
  have hw0 : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
    ((mem_multiBoundedWords (W:=AncillaWires W a.val) w 0).mp hw))
  subst w
  obtain ⟨q,rfl⟩ := unit_output_singleton out e
  rw [singleton_wire_chart_unique q e]
  rcases a with ⟨a,ha⟩
  cases a with
  | zero => exact Or.inl ⟨q,fun rho=>singleton_zero q rho⟩
  | succ n =>
    rcases q with q | j
    · exact Or.inl ⟨q,fun rho=>singleton_physical n q rho⟩
    · exact Or.inr (fun rho=>singleton_fresh n j rho)

/-- Immediate source consumer: no variable output/fresh count can evade the bound. -/
theorem zero_code_fidelity_le_quarter {cap : ℕ}
    (rho : Density (Basis Unit × Basis W))
    (href : rho.marginalRight=maximallyMixed (Basis Unit))
    (hwire : ∀ q : W, quantumBellFidelity (physicalOutput q rho)≤1/4)
    (c : QuantumCode W Unit cap 0) :
    quantumBellFidelity (quantumCodeRun c rho)≤1/4 := by
  rcases zero_code_reference_scope (R:=Basis Unit) c with ⟨q,hq⟩ | hf
  · rw [← referenceRun_quantum, hq rho]
    exact hwire q
  · rw [← referenceRun_quantum, hf rho, href, unit_fresh_output_fidelity]

theorem no_zero_code_exact {cap : ℕ} (rho : Density (Basis Unit × Basis W))
    (href : rho.marginalRight=maximallyMixed (Basis Unit))
    (hwire : ∀ q : W, quantumBellFidelity (physicalOutput q rho)≤1/4) :
    ¬QuantumExactAt rho cap 0 := by
  rintro ⟨c,hc⟩
  have h := zero_code_fidelity_le_quarter rho href hwire c
  rw [hc,quantum_bell_fidelity_one] at h
  norm_num at h

theorem no_zero_code_approx {cap : ℕ} (rho : Density (Basis Unit × Basis W))
    (href : rho.marginalRight=maximallyMixed (Basis Unit))
    (hwire : ∀ q : W, quantumBellFidelity (physicalOutput q rho)≤1/4)
    {epsilon : ℝ} (hepsilon : epsilon<3/4) :
    ¬QuantumApproxAt rho cap 0 epsilon := by
  rintro ⟨c,hc⟩
  have h := zero_code_fidelity_le_quarter rho href hwire c
  linarith [hc.2.2]

/-- Gate-only coherent circuits inherit the bound from the LARGER native class. -/
theorem coherent_zero_fidelity_le_quarter {cap : ℕ}
    (rho : Density (Basis Unit × Basis W))
    (href : rho.marginalRight=maximallyMixed (Basis Unit))
    (hwire : ∀ q : W, quantumBellFidelity (physicalOutput q rho)≤1/4)
    (c : CoherentCircuit.Code W Unit cap 0) :
    quantumBellFidelity (CoherentCircuit.run c rho)≤1/4 :=
  zero_code_fidelity_le_quarter rho href hwire c.val

section ActualRainbow

/-- Ref,D,B retained and A traced; Bool false is the ORIGINAL D, true is B. -/
def rainbowRadiationChart : ((Qubit × Qubit) × (Qubit × Qubit)) ≃
    ((Basis Unit × Basis Bool) × Qubit) where
  toFun p := ((fun _=>p.1.1,fun w=>if w then p.2.1 else p.1.2),p.2.2)
  invFun p := ((p.1.1 (),p.1.2 false),(p.1.2 true,p.2))
  left_inv p := by rcases p with ⟨⟨r,d⟩,⟨b,a⟩⟩; rfl
  right_inv p := by
    rcases p with ⟨⟨r,b⟩,a⟩
    apply Prod.ext
    · apply Prod.ext
      · funext u; cases u; rfl
      · funext w; cases w <;> rfl
    · rfl

def rainbowRadiation : Density (Basis Unit × Basis Bool) :=
  ((Rainbow.quantumWhole 2).reindex rainbowRadiationChart).marginalRight

/-- Derived from the literal original source, including OFF-DIAGONAL Ref blocks. -/
theorem rainbow_radiation_entry (r s : Basis Unit) (a b : Basis Bool) :
    rainbowRadiation.matrix (r,a) (s,b)=
      (oneEncodedBell [.h]).matrix (r (),a false) (s (),b false)*
        (maximallyMixed Qubit).matrix (a true) (b true) := by
  rw [rainbowRadiation,Rainbow.quantum_whole 2 (by omega)]
  change (∑ t : Qubit,
    (oneEncodedBell [.h]).matrix (r (),a false) (s (),b false)*
      (bellDensity Qubit).matrix (a true,t) (b true,t)) = _
  rw [← Finset.mul_sum]
  change _ * (bellDensity Qubit).marginalRight.matrix (a true) (b true)=_
  rw [bellDensity_marginal]

private def boolComplement (q : Bool) : Unselected ({q} : Finset Bool) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨!q,by cases q <;> simp⟩
  left_inv p := by
    rcases p with ⟨w,hw⟩
    apply Subtype.ext
    cases q <;> cases w
    · exact (hw (Finset.mem_singleton_self _)).elim
    · rfl
    · rfl
    · exact (hw (Finset.mem_singleton_self _)).elim
  right_inv _ := rfl

private theorem bool_physical_entry (q : Bool) (rho : Density (R × Basis Bool))
    (r s : R) (a b : Basis Unit) :
    (physicalOutput q rho).matrix (r,a) (s,b)=
      ∑ t : Qubit,
        rho.matrix (r,fun w=>if w=q then a () else t)
          (s,fun w=>if w=q then b () else t) := by
  rw [physicalOutput,output_reference]
  let e := (wireBasisEquiv (boolComplement q)).trans unitBasisEquiv
  change (∑ u : Basis (Unselected ({q} : Finset Bool)),
    rho.matrix (r,(outputChart {q}).symm
      ((wireBasisEquiv (singletonWireEquiv q)).symm a,u))
      (s,(outputChart {q}).symm
        ((wireBasisEquiv (singletonWireEquiv q)).symm b,u))) = _
  calc
    _ = ∑ t : Qubit,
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
        cases q <;> cases w <;>
          simp [outputChart,wireBasisEquiv,singletonWireEquiv,e,boolComplement,unitBasisEquiv]
      · refine Prod.ext rfl ?_
        funext w
        cases q <;> cases w <;>
          simp [outputChart,wireBasisEquiv,singletonWireEquiv,e,boolComplement,unitBasisEquiv]

theorem rainbow_D_output : physicalOutput false rainbowRadiation=unitQuantumSource := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [bool_physical_entry]
  simp_rw [rainbow_radiation_entry]
  change (∑ t : Qubit,
    (oneEncodedBell [.h]).matrix (r (),a ()) (s (),b ()) *
      (maximallyMixed Qubit).matrix t t)=_
  rw [← Finset.mul_sum]
  change _ * Matrix.trace (maximallyMixed Qubit).matrix = _
  rw [(maximallyMixed Qubit).trace_one,mul_one]
  change _=oneTerminalSource.matrix (r (),a ()) (s (),b ())
  rw [oneTerminalSource_encoded]

private theorem h_encoded_reference :
    (oneEncodedBell [.h]).marginalRight=maximallyMixed Qubit := by
  rw [oneEncodedBell,oneRun,oneWordChannel,isometryFamily_reference]
  change (interiorEvolution (bellDensity Qubit) (oneWordMatrix [.h])
    (oneWordMatrix_isometry [.h])).marginalRight=_
  rw [interiorEvolution_marginal,bellDensity_marginal]

theorem rainbow_B_output : physicalOutput true rainbowRadiation=
    (maximallyMixed (Basis Unit)).tensor (maximallyMixed (Basis Unit)) := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [bool_physical_entry]
  simp_rw [rainbow_radiation_entry]
  change (∑ t : Qubit,
    (oneEncodedBell [.h]).matrix (r (),t) (s (),t) *
      (maximallyMixed Qubit).matrix (a ()) (b ()))=_
  rw [← Finset.sum_mul]
  change (oneEncodedBell [.h]).marginalRight.matrix (r ()) (s ()) * _ = _
  rw [h_encoded_reference]
  have he (x y : Basis Unit) : x=y ↔ x ()=y () := by
    constructor
    · intro h; exact congrFun h ()
    · intro h; funext u; cases u; exact h
  simp [maximallyMixed,Density.tensor,Matrix.diagonal_apply,Fintype.card_fun,Qubit,he]

theorem rainbow_reference :
    rainbowRadiation.marginalRight=maximallyMixed (Basis Unit) := by
  have h : (physicalOutput false rainbowRadiation).marginalRight=
      rainbowRadiation.marginalRight := by
    rw [physicalOutput,density_marginal_reindex_prod,quantum_reference_marginal]
    rfl
  rw [← h,rainbow_D_output,unit_source_reference]

theorem rainbow_wire_fidelities :
    quantumBellFidelity (physicalOutput false rainbowRadiation)=0 ∧
      quantumBellFidelity (physicalOutput true rainbowRadiation)=1/4 := by
  constructor
  · rw [rainbow_D_output,unit_source_fidelity_zero]
  · rw [rainbow_B_output,unit_bell_fidelity_chart]
    norm_num [oneBellFidelity,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Density.reindex,Density.tensor,maximallyMixed,
      Matrix.diagonal_apply,bell_density_entry,unitBasisEquiv,funext_iff,Fintype.card_fun,Qubit]

/-- Actual emitted B,D state: ANY ancilla cap and ANY variable output at depth0. -/
theorem rainbow_all_cap_zero_bound (cap : ℕ) (c : QuantumCode Bool Unit cap 0) :
    quantumBellFidelity (quantumCodeRun c rainbowRadiation)≤1/4 := by
  apply zero_code_fidelity_le_quarter rainbowRadiation rainbow_reference
  intro q
  cases q
  · rw [rainbow_wire_fidelities.1]; norm_num
  · exact le_of_eq rainbow_wire_fidelities.2

theorem rainbow_no_zero_exact (cap : ℕ) :
    ¬QuantumExactAt rainbowRadiation cap 0 := by
  apply no_zero_code_exact rainbowRadiation rainbow_reference
  intro q
  cases q
  · rw [rainbow_wire_fidelities.1]; norm_num
  · exact le_of_eq rainbow_wire_fidelities.2

theorem rainbow_no_zero_approx (cap : ℕ) {epsilon : ℝ} (hepsilon : epsilon<3/4) :
    ¬QuantumApproxAt rainbowRadiation cap 0 epsilon := by
  apply no_zero_code_approx rainbowRadiation rainbow_reference _ hepsilon
  intro q
  cases q
  · rw [rainbow_wire_fidelities.1]; norm_num
  · exact le_of_eq rainbow_wire_fidelities.2

end ActualRainbow

#print axioms singleton_physical
#print axioms singleton_fresh
#print axioms zero_code_reference_scope
#print axioms zero_code_fidelity_le_quarter
#print axioms no_zero_code_exact
#print axioms no_zero_code_approx
#print axioms coherent_zero_fidelity_le_quarter
#print axioms rainbow_radiation_entry
#print axioms rainbow_wire_fidelities
#print axioms rainbow_all_cap_zero_bound
#print axioms rainbow_no_zero_exact
#print axioms rainbow_no_zero_approx

end SixBirdsBH.Closure.SourceIndependence.ZeroCodeScope
