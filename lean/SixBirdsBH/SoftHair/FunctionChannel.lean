import SixBirdsBH.Recovery.QuantumChannel
import SixBirdsBH.Horizon.NativeArea
/-! Constructive OPEN-interface function actions. The input-label record is
fresh and is explicitly traced. The original closed-unitary terminal future
class is not silently changed. Identity/composition are catalog-action laws;
F_id is dephasing on general quantum densities, rather than their identity.
This scratch is not a five-class classifier completion certificate. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.SoftHair.FunctionChannel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Horizon
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The second factor is a NEW record of the input computational basis label. -/
def functionGraph (f : K → K) : CMatrix (K × K) K :=
  fun p h => if h=p.2 then if p.1=f h then 1 else 0 else 0

theorem function_graph_column (f : K → K) (p : K × K) (h : K) :
    functionGraph f p h=if p=(f h,h) then 1 else 0 := by
  rcases p with ⟨a,b⟩
  by_cases hb : h=b <;> by_cases ha : a=f h <;>
    simp [functionGraph,Prod.mk.injEq,hb,ha,eq_comm]

theorem function_graph_isometry (f : K → K) : IsEncoding (functionGraph f) := by
  ext h j
  by_cases hj : h=j
  · subst j
    simp [IsEncoding,functionGraph,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,Matrix.one_apply]
  · simp [IsEncoding,functionGraph,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,Matrix.one_apply,hj,Ne.symm hj]

def graphState (f : K → K) (ρ : Density K) : Density (K × K) :=
  ρ.encode (functionGraph f) (function_graph_isometry f)

theorem function_graph_basis (f : K → K) (h : K) :
    graphState f (basisState h)=basisState (f h,h) := by
  apply density_ext
  ext a b
  change ((basisState h).encode (functionGraph f) (function_graph_isometry f)).matrix a b=_
  rw [rectangular_basis_encoded_matrix]
  by_cases ha : a=(f h,h) <;> by_cases hb : b=(f h,h) <;>
    simp [function_graph_column,basisState,Density.pure,Matrix.vecMulVec,ha,hb]

theorem function_graph_entry (f : K → K) (ρ : Density K) (a h b j : K) :
    (graphState f ρ).matrix (a,h) (b,j)=
      if a=f h then if b=f j then ρ.matrix h j else 0 else 0 := by
  by_cases ha : a=f h <;> by_cases hb : b=f j <;>
    simp [graphState,Density.encode,functionGraph,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite,ha,hb]

/-- No distinguishability is erased if the new record is retained. -/
theorem graph_state_injective (f : K → K) : Function.Injective (graphState f) := by
  intro ρ σ he
  apply density_ext
  ext h j
  have hh := congrArg (fun τ : Density (K × K) => τ.matrix (f h,h) (f j,j)) he
  simpa only [function_graph_entry,ite_true] using hh

/-- A total operator for EVERY input basis value. There is no postselection
or source-index argument to the physical channel. -/
def functionOp (f : K → K) (h : K) : CMatrix K K :=
  fun i j => if j=h then if i=f h then 1 else 0 else 0

def functionFamily (f : K → K) : KrausFamily K K K where
  op := functionOp f
  complete := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [functionOp,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        ite_mul,mul_ite,Matrix.one_apply]
    · simp [functionOp,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        ite_mul,mul_ite,Matrix.one_apply,hij,Ne.symm hij]

def functionChannel (f : K → K) : Density K → Density K := (functionFamily f).apply

theorem function_channel_entry (f : K → K) (ρ : Density K) (a b : K) :
    (functionChannel f ρ).matrix a b=
      ∑ h,if a=f h then if b=f h then ρ.matrix h h else 0 else 0 := by
  simp [functionChannel,KrausFamily.apply,krausMap,functionFamily,functionOp,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite,apply_ite]
  apply Finset.sum_congr rfl
  intro h _
  split_ifs <;> simp_all

/-- The Stinespring graph isometry and the complete Kraus implementation
agree on ALL densities after the new record is traced. -/
theorem function_graph_trace (f : K → K) (ρ : Density K) :
    (graphState f ρ).marginalRight=functionChannel f ρ := by
  apply density_ext
  ext a b
  change (∑ h,(graphState f ρ).matrix (a,h) (b,h))=_
  simp_rw [function_graph_entry]
  exact (function_channel_entry f ρ a b).symm

theorem function_channel_basis (f : K → K) (h : K) :
    functionChannel f (basisState h)=basisState (f h) := by
  rw [← function_graph_trace,function_graph_basis,← basisState_tensor,density_tensor_marginal]

/-- The hidden-record implementation of the identity LABEL action dephases.
No unital all-quantum-state representation is claimed. -/
theorem function_channel_identity_diagonal (ρ : Density K) :
    (functionChannel id ρ).matrix=Matrix.diagonal (fun h => ρ.matrix h h) := by
  ext a b
  rw [function_channel_entry]
  by_cases he : a=b
  · subst b
    simp
  · simp [he,Ne.symm he,Matrix.diagonal_apply]

theorem function_channel_composition (f g : K → K) (h : K) :
    functionChannel g (functionChannel f (basisState h))=
      functionChannel (g ∘ f) (basisState h) := by
  simp only [function_channel_basis,Function.comp_apply]

theorem function_channel_catalog_identity (h : K) :
    functionChannel id (basisState h)=basisState h := function_channel_basis id h

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The physical operation acts only on the hole K. R may contain the whole
old radiation and any old inaccessible references, all acted on by identity. -/
def referenceFunction (f : K → K) (ρ : Density (R × K)) : Density (R × K) :=
  ((functionFamily f).withReference R).apply ρ

theorem reference_function_entry (f : K → K) (ρ : Density (R × K))
    (r s : R) (a b : K) :
    (referenceFunction f ρ).matrix (r,a) (s,b)=
      ∑ h,if a=f h then if b=f h then ρ.matrix (r,h) (s,h) else 0 else 0 := by
  rw [referenceFunction,KrausFamily.withReference_entry]
  simp [functionFamily,functionOp,ite_mul,mul_ite,apply_ite]
  apply Finset.sum_congr rfl
  intro h _
  split_ifs <;> simp_all

/-- Old radiation is preserved on every joint density, not merely on the
catalog's classical marginal. No gate on an old register is introduced. -/
theorem reference_function_old_marginal (f : K → K) (ρ : Density (R × K)) :
    (referenceFunction f ρ).marginalRight=ρ.marginalRight := by
  apply density_ext
  ext r s
  change (∑ a,(referenceFunction f ρ).matrix (r,a) (s,a))=
    ∑ h,ρ.matrix (r,h) (s,h)
  simp_rw [reference_function_entry]
  rw [Finset.sum_comm]
  simp

theorem reference_function_basis (f : K → K) (r : R) (h : K) :
    referenceFunction f (basisState (r,h))=basisState (r,f h) := by
  apply density_ext
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [reference_function_entry,Finset.sum_eq_single h]
  · simp [basisState,Density.pure,Matrix.vecMulVec,Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro x _ hxh
    simp [basisState,Density.pure,Matrix.vecMulVec,Prod.mk.injEq,hxh]
  · simp

/-- The old exterior is q(h), held in its ACTUAL tensor factor. The function
f receives no h argument at execution time: one fixed channel works for all h. -/
theorem reference_function_sector_catalog (q : K → R) (f : K → K)
    (hf : ∀ h,q (f h)=q h) (h : K) :
    referenceFunction f ((sectorCatalog q h).reindex (Equiv.prodComm K R))=
      (sectorCatalog q (f h)).reindex (Equiv.prodComm K R) := by
  rw [sector_catalog_basis,sector_catalog_basis,basisState_reindex,basisState_reindex,
    reference_function_basis]
  rw [hf h]
  rfl

/-- Every retained output test depends only on the channel output. Equal
post-reset densities therefore give equal outcomes for every future CPTP test
in this explicitly traced-record class. The record is absent from its domain. -/
theorem retained_future_test_factors {T : Type*} (f : K → K)
    (test : Density K → T) (ρ σ : Density K)
    (he : functionChannel f ρ=functionChannel f σ) :
    test (functionChannel f ρ)=test (functionChannel f σ) := congrArg test he

/-- A reset can erase a catalog distinction only in the retained-output class;
the full Stinespring outputs still distinguish the input labels. -/
theorem record_essential_control (f : K → K) (h j : K) (hne : h≠j) (hf : f h=f j) :
    functionChannel f (basisState h)=functionChannel f (basisState j) ∧
      graphState f (basisState h)≠graphState f (basisState j) := by
  constructor
  · simp only [function_channel_basis,hf]
  · intro he
    exact hne (SixBirdsBH.Recovery.basisState_injective (graph_state_injective f he))

/- Native total completion: every computational word, including the entire
out-of-one-hot-code complement, has an assigned ordinary output and record. -/
def nativeFunction (f : K → K) (b : Basis K) : Basis K :=
  if h : ∃ k,b=oneHotBasis k then oneHotBasis (f (Classical.choose h)) else b

theorem native_function_one_hot (f : K → K) (h : K) :
    nativeFunction f (oneHotBasis h)=oneHotBasis (f h) := by
  rw [nativeFunction,dif_pos ⟨h,rfl⟩]
  congr 1
  apply congrArg f
  apply one_hot_basis_injective
  exact (Classical.choose_spec (show ∃ k,oneHotBasis h=oneHotBasis k from ⟨h,rfl⟩)).symm

def nativeFunctionChannel (f : K → K) : Density (Basis K) → Density (Basis K) :=
  functionChannel (nativeFunction f)

theorem native_channel_catalog (f : K → K) (h : K) :
    nativeFunctionChannel f (basisState (oneHotBasis h))=basisState (oneHotBasis (f h)) := by
  rw [nativeFunctionChannel,function_channel_basis,native_function_one_hot]

/-- An arbitrary quantum state on the COMPLETE native qubit register has a
well-defined normalized output. No completion premise is stored as a field. -/
theorem native_total_completion (f : K → K) (ρ : Density (Basis K)) :
    Matrix.trace (nativeFunctionChannel f ρ).matrix=1 := (nativeFunctionChannel f ρ).trace_one

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- Explicit physical chart: old sector radiation first, active hole second. -/
def nativeControlChart : Basis (K ⊕ S) ≃ (Basis S × Basis K) :=
  (sumBasisEquiv K S).trans (Equiv.prodComm (Basis K) (Basis S))

/-- The still-active hole wires at the sector-first cut are exactly K. -/
def nativeHoleWire : Hole (sectorEmissionOrder (K:=K) (S:=S)) (Fintype.card S) ≃ K where
  toFun p := by
    rcases p with ⟨p,hp⟩
    cases p with
    | inl k => exact k
    | inr t =>
      rw [sector_order_sector] at hp
      exact False.elim (Nat.not_le_of_lt (Fintype.equivFin S t).isLt hp)
  invFun k := ⟨.inl k,by rw [sector_order_diary]; omega⟩
  left_inv p := by
    rcases p with ⟨p,hp⟩
    cases p with
    | inl k => rfl
    | inr t =>
      rw [sector_order_sector] at hp
      exact False.elim (Nat.not_le_of_lt (Fintype.equivFin S t).isLt hp)
  right_inv _ := rfl

theorem native_actual_cut_chart :
    (cutBasisEquiv (physicalCut (sectorEmissionOrder (K:=K) (S:=S)) (Fintype.card S))).trans
      (Equiv.prodCongr (wireBasisEquiv sectorRadiationWire) (wireBasisEquiv nativeHoleWire))=
        nativeControlChart (K:=K) (S:=S) := by
  apply Equiv.ext
  intro b
  apply Prod.ext
  · funext t
    rfl
  · funext k
    rfl

theorem native_actual_current_chart (ρ : Density (Basis (K ⊕ S))) :
    (SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) ρ).reindex
      (wireBasisEquiv sectorRadiationWire)=(ρ.reindex nativeControlChart).marginalRight := by
  unfold SixBirdsBH.Architecture.radiationOfPhysical
  rw [← native_actual_cut_chart,← density_reindex_trans,density_marginal_reindex_prod]

def nativeOpenControl (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    Density (Basis (K ⊕ S)) :=
  (referenceFunction (nativeFunction f) (ρ.reindex nativeControlChart)).reindex nativeControlChart.symm

theorem native_control_reindex_inverse (ρ : Density (Basis S × Basis K)) :
    (ρ.reindex (nativeControlChart (K:=K) (S:=S)).symm).reindex nativeControlChart=ρ := by
  simpa only [Equiv.symm_symm] using
    (density_reindex_symm ρ (nativeControlChart (K:=K) (S:=S)).symm)

theorem native_open_chart_old_radiation (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    ((nativeOpenControl f ρ).reindex nativeControlChart).marginalRight=
      (ρ.reindex nativeControlChart).marginalRight := by
  rw [nativeOpenControl,native_control_reindex_inverse]
  exact reference_function_old_marginal _ _

/-- Complete physical old radiation at the ORIGINAL fixed cut is preserved,
including every off-diagonal entry. No radiation wire is dropped or advanced. -/
theorem native_open_actual_old_radiation (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) (nativeOpenControl f ρ)=
      SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) ρ := by
  apply density_reindex_injective (wireBasisEquiv sectorRadiationWire)
  rw [native_actual_current_chart,native_actual_current_chart]
  exact native_open_chart_old_radiation f ρ

theorem native_prepared_chart (q : K → S) (h : K) :
    (basisState (preparedBit q h)).reindex nativeControlChart=
      basisState (oneHotBasis (q h),oneHotBasis h) := by
  rw [basisState_reindex]
  congr 1

/-- Actual native horizon source return through a single source-independent
open hole control, at the SAME cut and with the old radiation untouched. -/
theorem native_open_catalog_return (q : K → S) (f : K → K)
    (hf : ∀ h,q (f h)=q h) (h : K) :
    nativeOpenControl f (basisState (preparedBit q h))=basisState (preparedBit q (f h)) := by
  apply density_reindex_injective nativeControlChart
  rw [nativeOpenControl,native_control_reindex_inverse,native_prepared_chart,native_prepared_chart,
    reference_function_basis,native_function_one_hot,hf h]

/-- Native source provenance is returned from its original legal preparation;
this control itself is an expressly open fixed-cut move, not an emission step. -/
theorem native_original_source_return (q : K → S) (f : K → K)
    (hf : ∀ h,q (f h)=q h) (h : K) :
    nativeOpenControl f (SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder
      (sectorSchedule q) (sectorInitial (S:=S) h) (Fintype.card S))=
      SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder
        (sectorSchedule q) (sectorInitial (S:=S) (f h)) (Fintype.card S) := by
  rw [sector_physical_return,sector_physical_return]
  exact native_open_catalog_return q f hf h

/- The uneven native T1 instance: one singleton sector and a triplet. These
are actual channel realizers for the rank-dropping and reversible generators;
the eventual five-type claim must still use the canonical source classifier. -/
def tripletReset : Fin 4 → Fin 4 := fun h => ![0,1,1,1] h
def tripletSwapA : Fin 4 → Fin 4 := fun h => ![0,2,1,3] h
def tripletSwapB : Fin 4 → Fin 4 := fun h => ![0,1,3,2] h

theorem triplet_reset_preserves (h : Fin 4) :
    unevenSector (tripletReset h)=unevenSector h := by
  fin_cases h <;> decide

theorem triplet_swapA_preserves (h : Fin 4) :
    unevenSector (tripletSwapA h)=unevenSector h := by
  fin_cases h <;> decide

theorem triplet_swapB_preserves (h : Fin 4) :
    unevenSector (tripletSwapB h)=unevenSector h := by
  fin_cases h <;> decide

theorem triplet_reset_idempotent : tripletReset ∘ tripletReset=tripletReset := by
  funext h
  fin_cases h <;> decide

theorem triplet_reset_image_card : (Finset.univ.image tripletReset).card=2 := by decide

theorem triplet_swapA_order_two : tripletSwapA ∘ tripletSwapA=id := by
  funext h
  fin_cases h <;> decide

theorem triplet_swaps_noncommute : tripletSwapA ∘ tripletSwapB≠tripletSwapB ∘ tripletSwapA := by
  intro he
  have hh := congrFun he (1 : Fin 4)
  exact (by decide : tripletSwapA (tripletSwapB 1)≠tripletSwapB (tripletSwapA 1)) hh

/-- A nonempty actual native coalescence, with old radiation and cut fixed. -/
theorem triplet_reset_native_coalesces :
    nativeOpenControl tripletReset (basisState (preparedBit unevenSector (1 : Fin 4)))=
      nativeOpenControl tripletReset (basisState (preparedBit unevenSector (2 : Fin 4))) := by
  rw [native_open_catalog_return unevenSector tripletReset triplet_reset_preserves,
    native_open_catalog_return unevenSector tripletReset triplet_reset_preserves]
  rfl

/-- The same reset has distinguishable full outputs when its fresh record is
retained, so the effective erasure depends on the declared trace operation. -/
theorem triplet_reset_record_retained :
    graphState tripletReset (basisState (1 : Fin 4))≠
      graphState tripletReset (basisState (2 : Fin 4)) :=
  (record_essential_control tripletReset 1 2 (by decide) (by decide)).2

end SixBirdsBH.SoftHair.FunctionChannel
