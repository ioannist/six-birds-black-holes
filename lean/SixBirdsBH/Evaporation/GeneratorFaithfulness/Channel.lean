import SixBirdsBH.Evaporation.GeneratorFaithfulness.Products
import SixBirdsBH.Architecture.ProcessLaws

/-! Earn actual positive product-probe outputs, then apply existing channel tomography. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeneratorFaithfulness
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access SixBirdsBH.Architecture
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem local_y_product : yMatrix=(Complex.I : ℂ) • (xMatrix*zMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [yMatrix,xMatrix,zMatrix,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ]

theorem generator_eq_placed_localPauli (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V) (q : W) (s : Fin 4) :
    conjugate U (placed q (localPauli s))=conjugate V (placed q (localPauli s)) := by
  have hx := hg.1 q
  have hz := hg.2 q
  rw [inputX_matrix] at hx
  rw [inputZ_matrix] at hz
  fin_cases s
  · change conjugate U (placed q 1)=conjugate V (placed q 1)
    rw [placed_one,conjugate_one U hU,conjugate_one V hV]
  · exact hx
  · change conjugate U (placed q yMatrix)=conjugate V (placed q yMatrix)
    rw [local_y_product,placed_smul,placed_mul,conjugate_smul,conjugate_smul,
      conjugate_mul U hU,conjugate_mul V hV,hx,hz]
  · exact hz

def probeLabel (axis : Fin 3) : Fin 4 := ⟨axis.val+1,by omega⟩

theorem preparationAxis_probeLabel (axis : Fin 3) : preparationAxis (probeLabel axis)=axis := by
  fin_cases axis <;> rfl

theorem probeLabel_nonzero (axis : Fin 3) : probeLabel axis≠0 := by
  intro h
  have hh := congrArg Fin.val h
  dsimp [probeLabel] at hh
  omega

/-- Actual positive prepared density; the Bloch expression is derived from
already-proved physical tomography effects, not supplied as a probe field. -/
theorem local_probe_expansion (axis : Fin 3) (b : Qubit) :
    (localProbeDensity axis b).matrix=(1/2 : ℂ) •
      ((1 : CMatrix Qubit Qubit)+(if b=0 then (1 : ℂ) else -1) • localPauli (probeLabel axis)) := by
  have he := local_probe_effect (probeLabel axis) b
  rw [preparationAxis_probeLabel] at he
  exact he.trans (local_tomography_effect (probeLabel axis) (probeLabel_nonzero axis) b)

theorem generator_eq_probe_output (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V)
    (axes : W → Fin 3) (b : Basis W) :
    (isometryFamily U hU).apply (logicalProbeDensity axes b)=
      (isometryFamily V hV).apply (logicalProbeDensity axes b) := by
  rw [isometryFamily_apply,isometryFamily_apply]
  apply density_ext
  change conjugate U (FiniteTensor.matrix (fun w=>(localProbeDensity (axes w) (b w)).matrix))=
    conjugate V (FiniteTensor.matrix (fun w=>(localProbeDensity (axes w) (b w)).matrix))
  apply conjugate_tensor U V hU hV
  intro q
  simp only [local_probe_expansion,placed_smul,placed_add,placed_one,conjugate_smul,
    conjugate_add,conjugate_one U hU,conjugate_one V hV,
    generator_eq_placed_localPauli U V hU hV hg]

/-- Existing all-COMPLEX-matrix tomography is the endpoint, after actual
full product-probe equality was derived from ONLY2n generator equations. -/
theorem generator_eq_all_complex (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) (hg : GeneratorImageEq U V)
    (P : CMatrix (Basis W) (Basis W)) : U*P*Uᴴ=V*P*Vᴴ := by
  have hp := probe_outputs_determine_channel (isometryFamily U hU) (isometryFamily V hV)
    (fun axes b=>generator_eq_probe_output U V hU hV hg axes b) P
  simpa only [krausMap,isometryFamily,Fintype.sum_unique] using hp

theorem generator_eq_iff_all_complex (U V : CMatrix (Basis W) (Basis W))
    (hU : IsEncoding U) (hV : IsEncoding V) :
    GeneratorImageEq U V ↔ ∀ P : CMatrix (Basis W) (Basis W),U*P*Uᴴ=V*P*Vᴴ := by
  constructor
  · exact fun hg=>generator_eq_all_complex U V hU hV hg
  · intro h
    exact ⟨fun q=>h (inputX q).matrix,fun q=>h (inputZ q).matrix⟩

/-- Empty-wire normalizer quotient has ONE actual conjugation channel. -/
theorem zero_wire_channel_unique (U V : CMatrix (Basis PEmpty) (Basis PEmpty))
    (hU : IsEncoding U) (hV : IsEncoding V) (P : CMatrix (Basis PEmpty) (Basis PEmpty)) :
    U*P*Uᴴ=V*P*Vᴴ :=
  generator_eq_all_complex U V hU hV ⟨(fun q=>nomatch q),(fun q=>nomatch q)⟩ P

#print axioms local_y_product
#print axioms generator_eq_placed_localPauli
#print axioms local_probe_expansion
#print axioms generator_eq_probe_output
#print axioms generator_eq_all_complex
#print axioms generator_eq_iff_all_complex
#print axioms zero_wire_channel_unique
end SixBirdsBH.Evaporation.GeneratorFaithfulness
