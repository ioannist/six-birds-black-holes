import SixBirdsBH.Recovery.ResponseObstruction
import SixBirdsBH.Evaporation.PauliArithmetic

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R A : Type*} [Fintype R] [DecidableEq R] [Nonempty R] [Fintype A] [DecidableEq A]

def referenceEncode (ρ : Density (R × A)) (U : CMatrix R R) (hU : IsEncoding U) : Density (R × A) :=
  ρ.encode (U ⊗ₖ (1 : CMatrix A A)) (local_product_isometry U 1 hU (by simp [IsEncoding]))

theorem referenceEncode_entry (ρ : Density (R × A)) (U : CMatrix R R) (hU : IsEncoding U)
    (r s : R) (a b : A) :
    (referenceEncode ρ U hU).matrix (r,a) (s,b)=
      ∑ i,∑ j,U r i*ρ.matrix (i,a) (j,b)*star (U s j) := by
  simp [referenceEncode,Density.encode,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite,Finset.sum_mul]
  exact Finset.sum_comm (f:=fun j i : R => U r i*ρ.matrix (i,a) (j,b)*star (U s j))

private theorem sum_four_swap (f : R → R → R → R → ℂ) :
    (∑ r,∑ s,∑ i,∑ j,f r s i j)=∑ i,∑ j,∑ r,∑ s,f r s i j := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s:=(Finset.univ : Finset (R × R))) (t:=Finset.univ)
      (f:=fun p q : R × R => f p.1 p.2 q.1 q.2))

/-- A reference symmetry acts on the logical input by the transposed matrix.
The conjugation and transpose are retained, including Y phases. -/
theorem encodedOperator_referenceEncode (ρ : Density (R × A)) (U : CMatrix R R)
    (hU : IsEncoding U) (P : CMatrix R R) :
    encodedOperator (referenceEncode ρ U hU) P=encodedOperator ρ (Uᵀ*P*(Uᵀ)ᴴ) := by
  ext a b
  simp only [encodedOperator,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,referenceBlock,
    referenceEncode_entry]
  congr 1
  calc
    (∑ r,∑ s,P r s*(∑ i,∑ j,U r i*ρ.matrix (i,a) (j,b)*star (U s j)))=
        ∑ i,∑ j,∑ r,∑ s,P r s*(U r i*ρ.matrix (i,a) (j,b)*star (U s j)) := by
      simp only [Finset.mul_sum]
      exact sum_four_swap _
    _=∑ i,∑ j,(Uᵀ*P*(Uᵀ)ᴴ) i j*ρ.matrix (i,a) (j,b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- An injective logical response excludes every nonscalar symmetry on Ref. -/
theorem reference_symmetry_scalar (ρ : Density (R × A))
    (hinj : Function.Injective (encodedOperator ρ)) (U : CMatrix R R) (hU : IsEncoding U)
    (hs : referenceEncode ρ U hU=ρ) : ∃ c : ℂ,U=Matrix.scalar R c := by
  have hv : (Uᵀ)ᴴ*Uᵀ=1 := by
    change Uᴴᵀ*Uᵀ=1
    rw [← Matrix.transpose_mul,mul_eq_one_comm.mp hU,Matrix.transpose_one]
  have hc (P : CMatrix R R) : Uᵀ*P*(Uᵀ)ᴴ=P := by
    apply hinj
    have hh := congrArg (fun σ : Density (R × A) => encodedOperator σ P) hs
    dsimp only at hh
    rwa [encodedOperator_referenceEncode] at hh
  have hcomm (i j : R) : Commute (Matrix.single i j (1 : ℂ)) Uᵀ := by
    have hh := congrArg (fun M : CMatrix R R => M*Uᵀ) (hc (Matrix.single i j 1))
    simpa only [Matrix.mul_assoc,hv,Matrix.mul_one] using hh.symm
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr hcomm
  refine ⟨c,?_⟩
  change Matrix.diagonal (fun _ : R => c)=Uᵀ at hc
  have hh := congrArg Matrix.transpose hc
  change U=Matrix.diagonal (fun _ : R => c)
  simpa only [Matrix.diagonal_transpose,Matrix.transpose_transpose] using hh.symm

theorem pauli_scalar_trivial {W : Type*} [Fintype W] [DecidableEq W] (p : Pauli W)
    (h : ∃ c : ℂ,p.matrix=Matrix.scalar (Basis W) c) : p.TrivialBits := by
  obtain ⟨c,hc⟩ := h
  by_contra hn
  have ht : Matrix.trace p.matrix=0 := by rw [Pauli.trace,if_neg hn]
  have hd : (Fintype.card (Basis W) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : (Fintype.card (Basis W) : ℂ)*c=0 := by
    simpa [hc,Matrix.trace,Matrix.scalar_apply,nsmul_eq_mul] using ht
  have hcz : c=0 := (mul_eq_zero.mp hz).resolve_left hd
  have hp : p.matrix=0 := by simpa [hcz] using hc
  have hu := p.isometry
  change p.matrixᴴ*p.matrix=1 at hu
  rw [hp,Matrix.conjTranspose_zero,Matrix.zero_mul] at hu
  have he := congrArg (fun M : CMatrix (Basis W) _ => M (zeroWord W) (zeroWord W)) hu
  norm_num at he

end SixBirdsBH.Recovery
