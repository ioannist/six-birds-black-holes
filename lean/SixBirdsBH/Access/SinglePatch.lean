import SixBirdsBH.Access.MonogamyMarginals

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

def infallFamily (s : Qubit) : Density ThreeQubits :=
  ((bellDensity Qubit).tensor (basisState s)).reindex (Equiv.prodAssoc Qubit Qubit Qubit)

def exteriorFamily (s : Qubit) : Density ThreeQubits :=
  (basisState s).tensor (bellDensity Qubit)

theorem infall_family_same (s : Qubit) : infallView (infallFamily s)=bellDensity Qubit := by
  unfold infallView referenceAccess infallFamily
  rw [density_reindex_symm]
  exact density_tensor_marginal _ _

theorem exterior_family_same (s : Qubit) : exteriorView (exteriorFamily s)=bellDensity Qubit := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [exteriorView,exteriorFamily,Density.tensor,Matrix.kronecker_apply,Density.reindex,
      Density.marginalRight,partialTraceRight,basisState,Density.pure,Matrix.vecMulVec,
      Fin.sum_univ_succ,Qubit]

theorem infall_family_exterior_split : exteriorView (infallFamily 0)≠exteriorView (infallFamily 1) := by
  intro h
  have he := congrArg (fun ρ : Density (Qubit × Qubit) => ρ.matrix (0,0) (0,0)) h
  norm_num [exteriorView,infallFamily,Density.tensor,Matrix.kronecker_apply,Density.reindex,
    Density.marginalRight,partialTraceRight,basisState,Density.pure,Matrix.vecMulVec,
    Fin.sum_univ_succ,bell_density_entry,Qubit] at he

theorem exterior_family_infall_split : infallView (exteriorFamily 0)≠infallView (exteriorFamily 1) := by
  intro h
  have he := congrArg (fun ρ : Density (Qubit × Qubit) => ρ.matrix (0,0) (0,0)) h
  norm_num [infallView,referenceAccess,exteriorFamily,Density.tensor,Matrix.kronecker_apply,Density.reindex,
    Density.marginalRight,partialTraceRight,basisState,Density.pure,Matrix.vecMulVec,
    Fin.sum_univ_succ,bell_density_entry,Qubit] at he

/-- The Dictionary's declared single-patch class. Physical applicability of
this restricted class is separate from its exact non-joint-access theorem. -/
def SinglePatch {K : Type*} (j : Density ThreeQubits → K) : Prop :=
  (∃ f : Density (Qubit × Qubit) → K,∀ ρ,j ρ=f (infallView ρ)) ∨
  (∃ g : Density (Qubit × Qubit) → K,∀ ρ,j ρ=g (exteriorView ρ))

def CarriesBoth {K : Type*} (j : Density ThreeQubits → K) : Prop :=
  ∃ a b : K → Density (Qubit × Qubit),∀ ρ,a (j ρ)=infallView ρ ∧ b (j ρ)=exteriorView ρ

/-- Exact F37 split certificates for every carrier in the declared class. -/
theorem single_patch_split {K : Type*} (j : Density ThreeQubits → K) (hj : SinglePatch j) :
    ∃ ρ σ,j ρ=j σ ∧ (infallView ρ≠infallView σ ∨ exteriorView ρ≠exteriorView σ) := by
  rcases hj with ⟨f,hf⟩ | ⟨g,hg⟩
  · refine ⟨infallFamily 0,infallFamily 1,?_,Or.inr infall_family_exterior_split⟩
    rw [hf,hf,infall_family_same,infall_family_same]
  · refine ⟨exteriorFamily 0,exteriorFamily 1,?_,Or.inl exterior_family_infall_split⟩
    rw [hg,hg,exterior_family_same,exterior_family_same]

theorem single_patch_non_joint {K : Type*} (j : Density ThreeQubits → K) (hj : SinglePatch j) :
    ¬CarriesBoth j := by
  obtain ⟨ρ,σ,he,ha | hb⟩ := single_patch_split j hj
  · rintro ⟨a,b,h⟩
    apply ha
    rw [← (h ρ).1,← (h σ).1,he]
  · rintro ⟨a,b,h⟩
    apply hb
    rw [← (h ρ).2,← (h σ).2,he]

/-- With unrestricted carrier choice, the pair of actual marginals carries
both. The restricted-class theorem cannot exclude this set-theoretic pairing. -/
theorem unrestricted_joint_control :
    CarriesBoth (fun ρ => (infallView ρ,exteriorView ρ)) :=
  ⟨Prod.fst,Prod.snd,fun _ => ⟨rfl,rfl⟩⟩

theorem each_patch_attains_bell : bellOverlap (infallView (infallFamily 0))=1 ∧
    bellOverlap (exteriorView (exteriorFamily 0))=1 := by
  rw [infall_family_same,exterior_family_same]
  have hi := (show HasPureKet (bellDensity Qubit) from ⟨_,rfl⟩).idempotent
  simp only [bellOverlap,hi,(bellDensity Qubit).trace_one,Complex.one_re,and_self]

end SixBirdsBH.Access
