import SixBirdsBH.Evaporation.WordPreparation
import SixBirdsBH.Access.TomographyEffects

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem product_density_relabel (ρ : W → Density Qubit) (e : W ≃ V) :
    (FiniteTensor.density ρ).reindex (wireBasisEquiv e)=
      FiniteTensor.density (fun v => ρ (e.symm v)) := by
  apply density_ext
  ext a b
  change (∏ w : W,(ρ w).matrix (a (e w)) (b (e w)))=
    ∏ v : V,(ρ (e.symm v)).matrix (a v) (b v)
  simpa using (e.prod_comp (fun v => (ρ (e.symm v)).matrix (a v) (b v)))

theorem product_density_sum (ρ : W → Density Qubit) (σ : V → Density Qubit) :
    FiniteTensor.density (Sum.elim ρ σ)=wireTensor (FiniteTensor.density ρ) (FiniteTensor.density σ) := by
  apply density_ext
  ext a b
  change (∏ q : W ⊕ V,(Sum.elim ρ σ q).matrix (a q) (b q))=
    (∏ w : W,(ρ w).matrix (a (.inl w)) (b (.inl w)))*
      (∏ v : V,(σ v).matrix (a (.inr v)) (b (.inr v)))
  exact Fintype.prod_sum_type _

theorem product_density_unit (ρ : Density Qubit) :
    FiniteTensor.density (fun _ : Unit => ρ)=ρ.reindex unitBasisEquiv.symm := by
  apply density_ext
  ext a b
  simp [FiniteTensor.density,FiniteTensor.matrix,Density.reindex,unitBasisEquiv]

/-- Actual finite tensor/relabel composition of local preparation words.
The induction produces a full-density word witness, including zero wires.
No generic efficient word extractor or preparation-cost theorem is asserted. -/
theorem product_has_clifford_preparation (ρ : W → Density Qubit)
    (hρ : ∀ w,HasCliffordPreparation ((ρ w).reindex unitBasisEquiv.symm)) :
    HasCliffordPreparation (FiniteTensor.density ρ) := by
  classical
  let P := fun A : Type _ => ∀ [Fintype A] [DecidableEq A],∀ ρ : A → Density Qubit,
    (∀ a,HasCliffordPreparation ((ρ a).reindex unitBasisEquiv.symm)) →
      HasCliffordPreparation (FiniteTensor.density ρ)
  have hP : P W := by
    apply Finite.induction_empty_option (P:=P)
    · intro A B e hA _ _ σ hσ
      letI : Fintype A := Fintype.ofEquiv B e.symm
      have hp := (hA (fun a => σ (e a)) (fun a => hσ (e a))).relabel e
      rw [product_density_relabel] at hp
      simpa only [Equiv.apply_symm_apply] using hp
    · intro _ _ σ hσ
      have he : FiniteTensor.density σ=basisState (zeroWord PEmpty) := by
        apply density_ext
        ext a b
        have ha : a=zeroWord PEmpty := Subsingleton.elim _ _
        have hb : b=zeroWord PEmpty := Subsingleton.elim _ _
        simp [FiniteTensor.density,FiniteTensor.matrix,basisState,Density.pure,Matrix.vecMulVec,ha,hb]
      rw [he]
      exact HasCliffordPreparation.zero
    · intro A _ hA _ _ σ hσ
      have hu : HasCliffordPreparation (FiniteTensor.density (fun _ : Unit => σ none)) := by
        rw [product_density_unit]
        exact hσ none
      have hp := (hu.tensor (hA (fun a => σ (some a)) (fun a => hσ (some a)))).relabel (optionSplit A)
      rw [← product_density_sum,product_density_relabel] at hp
      have he : (fun v => Sum.elim (fun _ : Unit => σ none) (fun a => σ (some a)) ((optionSplit A).symm v))=σ := by
        funext v
        cases v <;> rfl
      rwa [he] at hp
  exact hP ρ hρ

theorem unit_single_matrix (g : SingleClifford) :
    cliffordCircuitMatrix [CliffordGate.single g ()]=relocate unitBasisEquiv.symm (g.matrix hadamardCoefficient) := by
  ext a b
  have he : (fun w : {w : Unit // w≠()} => a w.val)=(fun w => b w.val) := by
    funext w
    exact (w.property (Subsingleton.elim _ _)).elim
  simp [cliffordCircuitMatrix,singleGate_matrix_apply,he,relocate,unitBasisEquiv]

theorem unit_prepared_evolve (ρ : Density Qubit)
    (hρ : HasCliffordPreparation (ρ.reindex unitBasisEquiv.symm)) (g : SingleClifford) :
    HasCliffordPreparation ((ρ.encode (g.matrix hadamardCoefficient)
      (g.isometry _ hadamardCoefficient_norm)).reindex unitBasisEquiv.symm) := by
  have hp := hρ.evolve [CliffordGate.single g ()]
  rw [density_reindex_encode]
  simpa only [unit_single_matrix] using hp

end SixBirdsBH.Architecture
