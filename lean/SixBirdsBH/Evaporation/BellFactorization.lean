import SixBirdsBH.Evaporation.FiniteBell

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]

theorem bellDensity_matrix (a b : I × I) :
    (bellDensity I).matrix a b =
      if a.1=a.2 ∧ b.1=b.2 then (Fintype.card I : ℂ)⁻¹ else 0 := by
  by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2 <;>
    simp [bellDensity,Density.pure,Matrix.vecMulVec,bellKet,ha,hb,bellCoefficient_sq]

theorem bellDensity_reindex (e : I ≃ J) :
    (bellDensity I).reindex (Equiv.prodCongr e e)=bellDensity J := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,d⟩
  change (bellDensity I).matrix (e.symm a,e.symm b) (e.symm c,e.symm d)=_
  simp only [bellDensity_matrix,e.symm.injective.eq_iff,Fintype.card_congr e]

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem bellWire_matrix (a b : Basis (W ⊕ W)) :
    (bellWireDensity W).matrix a b =
      if (fun w => a (.inl w))=(fun w => a (.inr w)) ∧
        (fun w => b (.inl w))=(fun w => b (.inr w))
      then (Fintype.card (Basis W) : ℂ)⁻¹ else 0 :=
  bellDensity_matrix _ _

theorem bellWire_relabel (e : W ≃ V) :
    (bellWireDensity W).reindex (wireBasisEquiv (Equiv.sumCongr e e))=bellWireDensity V := by
  unfold bellWireDensity
  rw [density_reindex_trans]
  apply density_reindex_injective (sumBasisEquiv V V)
  rw [density_reindex_trans,density_reindex_trans]
  simp only [Equiv.symm_trans_self]
  have he : ((sumBasisEquiv W W).symm.trans (wireBasisEquiv (Equiv.sumCongr e e))).trans
      (sumBasisEquiv V V) = Equiv.prodCongr (wireBasisEquiv e) (wireBasisEquiv e) := by
    apply Equiv.ext
    intro p
    rfl
  rw [he,bellDensity_reindex]
  apply density_ext
  rfl

def bellPairRegroup (W V : Type*) : ((W ⊕ V) ⊕ (W ⊕ V)) ≃ ((W ⊕ W) ⊕ (V ⊕ V)) where
  toFun
    | .inl (.inl w) => .inl (.inl w)
    | .inl (.inr v) => .inr (.inl v)
    | .inr (.inl w) => .inl (.inr w)
    | .inr (.inr v) => .inr (.inr v)
  invFun
    | .inl (.inl w) => .inl (.inl w)
    | .inl (.inr w) => .inr (.inl w)
    | .inr (.inl v) => .inl (.inr v)
    | .inr (.inr v) => .inr (.inr v)
  left_inv w := by rcases w with (w | v) | (w | v) <;> rfl
  right_inv w := by rcases w with (w | w) | (v | v) <;> rfl

/-- Full maximally entangled density factorization across disjoint named
registers, with both reference copies retained and explicitly regrouped. -/
theorem bellWire_sum :
    (bellWireDensity (W ⊕ V)).reindex (wireBasisEquiv (bellPairRegroup W V)) =
      wireTensor (bellWireDensity W) (bellWireDensity V) := by
  apply density_ext
  ext a b
  change (bellWireDensity (W ⊕ V)).matrix (a ∘ bellPairRegroup W V) (b ∘ bellPairRegroup W V) =
    (bellWireDensity W).matrix (fun w => a (.inl w)) (fun w => b (.inl w)) *
      (bellWireDensity V).matrix (fun v => a (.inr v)) (fun v => b (.inr v))
  rw [bellWire_matrix,bellWire_matrix,bellWire_matrix]
  have hd : Fintype.card (Basis (W ⊕ V))=Fintype.card (Basis W)*Fintype.card (Basis V) := by
    simp [Basis,Qubit,pow_add]
  have hsplit (v : Basis ((W ⊕ W) ⊕ (V ⊕ V))) :
      ((fun w : W ⊕ V => (v ∘ bellPairRegroup W V) (.inl w)) =
        (fun w => (v ∘ bellPairRegroup W V) (.inr w))) ↔
      ((fun w => v (.inl (.inl w)))=(fun w => v (.inl (.inr w)))) ∧
        ((fun x => v (.inr (.inl x)))=(fun x => v (.inr (.inr x)))) := by
    constructor
    · intro h
      exact ⟨funext (fun w => congrFun h (.inl w)),funext (fun x => congrFun h (.inr x))⟩
    · rintro ⟨hw,hv⟩
      funext w
      cases w with
      | inl w => exact congrFun hw w
      | inr v => exact congrFun hv v
  simp only [hsplit a,hsplit b,hd,Nat.cast_mul]
  by_cases haW : (fun w => a (.inl (.inl w)))=(fun w => a (.inl (.inr w))) <;>
    by_cases haV : (fun v => a (.inr (.inl v)))=(fun v => a (.inr (.inr v))) <;>
    by_cases hbW : (fun w => b (.inl (.inl w)))=(fun w => b (.inl (.inr w))) <;>
    by_cases hbV : (fun v => b (.inr (.inl v)))=(fun v => b (.inr (.inr v))) <;>
    simp [haW,haV,hbW,hbV,mul_inv_rev,mul_comm]

theorem bellWire_empty [IsEmpty W] : bellWireDensity W=basisState (zeroWord (W ⊕ W)) := by
  apply density_ext
  ext a b
  have ha : a=zeroWord (W ⊕ W) := Subsingleton.elim _ _
  have hb : b=zeroWord (W ⊕ W) := Subsingleton.elim _ _
  subst a
  subst b
  simp [bellWire_matrix,Basis,Qubit,basisState,Density.pure,Matrix.vecMulVec,zeroWord]

end SixBirdsBH.Evaporation
