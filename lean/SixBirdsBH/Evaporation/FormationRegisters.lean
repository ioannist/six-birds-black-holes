import SixBirdsBH.Evaporation.FormationPurification
import SixBirdsBH.Evaporation.ReferenceReturn

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {I J K L : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] in
/-- Relabeling a traced-out register cannot change the retained density. -/
theorem density_marginal_reindex_prod (ρ : Density (I × J)) (e : I ≃ K) (f : J ≃ L) :
    (ρ.reindex (Equiv.prodCongr e f)).marginalRight = ρ.marginalRight.reindex e := by
  apply density_ext
  ext i j
  change (∑ c : L, ρ.matrix (e.symm i, f.symm c) (e.symm j, f.symm c)) = _
  exact Equiv.sum_comp f.symm (fun c => ρ.matrix (e.symm i,c) (e.symm j,c))

variable [Nonempty I] [Nonempty J]

theorem maximallyMixed_tensor :
    (maximallyMixed I).tensor (maximallyMixed J) = maximallyMixed (I × J) := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp [Density.tensor, maximallyMixed, hac, hbd, Fintype.card_prod, mul_comm]

/-- The second copy of I is Ref and the final J is E_F. The other three
coordinates are physical diary, formation and fixed spectator. -/
def formationReferenceRegroup (I J K : Type*) :
    ((((I × I) × K) × J) × J) ≃ ((I × J) × (I × (J × K))) where
  toFun p := ((p.1.1.1.2,p.2),(p.1.1.1.1,(p.1.2,p.1.1.2)))
  invFun p := ((((p.2.1,p.1.1),p.2.2.2),p.2.2.1),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq K] in
theorem formationPurified_reference (σ : Density K) :
    ((formationPurified (F:=J) ((bellDensity I).tensor σ)).reindex
      (formationReferenceRegroup I J K)).marginalRight = maximallyMixed (I × J) := by
  rw [← maximallyMixed_tensor]
  apply density_ext
  ext ⟨r,e⟩ ⟨s,g⟩
  change (∑ p : I × (J × K),
    ((bellDensity I).matrix (p.1,r) (p.1,s) * σ.matrix p.2.2 p.2.2) *
      (bellDensity J).matrix (p.2.1,e) (p.2.1,g)) =
    (maximallyMixed I).matrix r s * (maximallyMixed J).matrix e g
  have hi : (∑ d, (bellDensity I).matrix (d,r) (d,s)) = (maximallyMixed I).matrix r s := by
    have h := congrArg (fun τ : Density I => τ.matrix r s) (bellDensity_marginal I)
    have hs := congrArg (fun τ : Density (I × I) => τ.marginalRight.matrix r s)
      (bellDensity_swap I)
    exact hs.trans h
  have hj : (∑ f, (bellDensity J).matrix (f,e) (f,g)) = (maximallyMixed J).matrix e g := by
    have h := congrArg (fun τ : Density J => τ.matrix e g) (bellDensity_marginal J)
    have hs := congrArg (fun τ : Density (J × J) => τ.marginalRight.matrix e g)
      (bellDensity_swap J)
    exact hs.trans h
  have ht : (∑ z, σ.matrix z z) = 1 := σ.trace_one
  calc
    _ = ∑ d, ∑ f, ∑ z,
        ((bellDensity I).matrix (d,r) (d,s) * (bellDensity J).matrix (f,e) (f,g)) *
          σ.matrix z z := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = (∑ d, (bellDensity I).matrix (d,r) (d,s)) *
        (∑ f, (bellDensity J).matrix (f,e) (f,g)) * (∑ z, σ.matrix z z) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hi,hj,ht,mul_one]

theorem maximallyMixed_qubit_product_entropy (D F : Type*)
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] :
    renyiTwoBits (maximallyMixed (Basis D × Basis F)) =
      (Fintype.card D : ℝ) + Fintype.card F := by
  rw [maximallyMixed_entropy, Fintype.card_prod]
  have hd : Fintype.card (Basis D) = 2 ^ Fintype.card D := by simp [Basis, Qubit]
  have hf : Fintype.card (Basis F) = 2 ^ Fintype.card F := by simp [Basis, Qubit]
  rw [hd,hf,← pow_add, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [hlog, Nat.cast_add]

end SixBirdsBH.Evaporation
