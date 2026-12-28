import SixBirdsBH.Access.PreparedSchedules

noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

abbrev InfallWires := (Unit ⊕ Unit) ⊕ Unit
abbrev ExteriorWires := Unit ⊕ (Unit ⊕ Unit)

def infallSourceOrder : InfallWires ≃ Fin 3 :=
  (Fintype.equivFin _).trans (finCongr (by simp [InfallWires]))
def exteriorSourceOrder : ExteriorWires ≃ Fin 3 :=
  (Fintype.equivFin _).trans (finCongr (by simp [ExteriorWires]))

def pairUnitChart : Basis (Unit ⊕ Unit) ≃ (Qubit × Qubit) :=
  (sumBasisEquiv Unit Unit).trans (Equiv.prodCongr unitBasisEquiv unitBasisEquiv)

def infallSourceChart : Basis InfallWires ≃ ThreeQubits :=
  ((sumBasisEquiv (Unit ⊕ Unit) Unit).trans
    (Equiv.prodCongr pairUnitChart unitBasisEquiv)).trans (Equiv.prodAssoc Qubit Qubit Qubit)

def exteriorSourceChart : Basis ExteriorWires ≃ ThreeQubits :=
  (sumBasisEquiv Unit (Unit ⊕ Unit)).trans (Equiv.prodCongr unitBasisEquiv pairUnitChart)

def infallWireFamily (s : Qubit) : Density (Basis InfallWires) :=
  wireTensor (bellWireDensity Unit) (basisState (fun _ : Unit => s))
def exteriorWireFamily (s : Qubit) : Density (Basis ExteriorWires) :=
  wireTensor (basisState (fun _ : Unit => s)) (bellWireDensity Unit)

theorem infall_wire_family_return (s : Qubit) :
    (infallWireFamily s).reindex infallSourceChart=infallFamily s := by
  apply density_ext
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  simp [infallWireFamily,infallFamily,wireTensor,bellWireDensity,Density.reindex,Density.tensor,
      Matrix.kronecker_apply,infallSourceChart,pairUnitChart,sumBasisEquiv,unitBasisEquiv,
      basisState,Density.pure,Matrix.vecMulVec,bell_density_entry,Qubit,Fintype.card_fun,funext_iff]

theorem exterior_wire_family_return (s : Qubit) :
    (exteriorWireFamily s).reindex exteriorSourceChart=exteriorFamily s := by
  apply density_ext
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  simp [exteriorWireFamily,exteriorFamily,wireTensor,bellWireDensity,Density.reindex,Density.tensor,
      Matrix.kronecker_apply,exteriorSourceChart,pairUnitChart,sumBasisEquiv,unitBasisEquiv,
      basisState,Density.pure,Matrix.vecMulVec,bell_density_entry,Qubit,Fintype.card_fun,funext_iff]

/-- The witnesses are reached by actual original all-zero classical catalog
preparations and legal finite H/CX/X schedules, with only wire charts returned. -/
def OriginalPatchSource (ρ : Density ThreeQubits) : Prop :=
  (∃ w : List (CliffordGate InfallWires),
    (catalogPreparedRadiation infallSourceOrder w).reindex infallSourceChart=ρ) ∨
  (∃ w : List (CliffordGate ExteriorWires),
    (catalogPreparedRadiation exteriorSourceOrder w).reindex exteriorSourceChart=ρ)

theorem infall_family_original (s : Qubit) : OriginalPatchSource (infallFamily s) := by
  have hp := unit_bell_prepared.tensor (unit_basis_prepared s)
  obtain ⟨w,hw⟩ := prepared_original_source infallSourceOrder (infallWireFamily s) hp (by norm_num)
  exact Or.inl ⟨w,(congrArg (Density.reindex infallSourceChart) hw).trans (infall_wire_family_return s)⟩

theorem exterior_family_original (s : Qubit) : OriginalPatchSource (exteriorFamily s) := by
  have hp := (unit_basis_prepared s).tensor unit_bell_prepared
  obtain ⟨w,hw⟩ := prepared_original_source exteriorSourceOrder (exteriorWireFamily s) hp (by norm_num)
  exact Or.inr ⟨w,(congrArg (Density.reindex exteriorSourceChart) hw).trans (exterior_wire_family_return s)⟩

abbrev OriginalPatchHistory := {ρ : Density ThreeQubits // OriginalPatchSource ρ}

def OriginalSinglePatch {K : Type*} (j : OriginalPatchHistory → K) : Prop :=
  (∃ f : Density (Qubit × Qubit) → K,∀ h,j h=f (infallView h.val)) ∨
  (∃ g : Density (Qubit × Qubit) → K,∀ h,j h=g (exteriorView h.val))

def OriginalCarriesBoth {K : Type*} (j : OriginalPatchHistory → K) : Prop :=
  ∃ a b : K → Density (Qubit × Qubit),∀ h,a (j h)=infallView h.val ∧ b (j h)=exteriorView h.val

theorem original_single_patch_split {K : Type*} (j : OriginalPatchHistory → K) (hj : OriginalSinglePatch j) :
    ∃ h k,j h=j k ∧ (infallView h.val≠infallView k.val ∨ exteriorView h.val≠exteriorView k.val) := by
  rcases hj with ⟨f,hf⟩ | ⟨g,hg⟩
  · refine ⟨⟨infallFamily 0,infall_family_original 0⟩,⟨infallFamily 1,infall_family_original 1⟩,?_,
      Or.inr infall_family_exterior_split⟩
    rw [hf,hf]; exact congrArg f ((infall_family_same 0).trans (infall_family_same 1).symm)
  · refine ⟨⟨exteriorFamily 0,exterior_family_original 0⟩,⟨exteriorFamily 1,exterior_family_original 1⟩,?_,
      Or.inl exterior_family_infall_split⟩
    rw [hg,hg]; exact congrArg g ((exterior_family_same 0).trans (exterior_family_same 1).symm)

theorem original_single_patch_non_joint {K : Type*} (j : OriginalPatchHistory → K)
    (hj : OriginalSinglePatch j) : ¬OriginalCarriesBoth j := by
  obtain ⟨h,k,he,ha | hb⟩ := original_single_patch_split j hj
  · rintro ⟨a,b,hp⟩
    apply ha
    rw [← (hp h).1,← (hp k).1,he]
  · rintro ⟨a,b,hp⟩
    apply hb
    rw [← (hp h).2,← (hp k).2,he]

end SixBirdsBH.Access
