import SixBirdsBH.Replica.Gravitational.PinchBounds
import SixBirdsBH.Replica.Gravitational.QuenchedSequence

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


open SixBirdsBH.Evaporation Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles Fermion Quenched
open SourceLimit hiding X
open Polynomial
variable {N P : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)} {D : ℕ} {l : ℝ} {x : Alg} {p y : ℝ[X]}
variable (h : 0 < l) (H : Frozen N P (mixed l) F)

def dropCopy (i : Fin 3) : Fin 2 := if i=0 then 0 else 1

def realize (l : ℝ) (R : Reference D) : Alg →ₐ[ℝ] Coupling D :=
  FreeAlgebra.lift ℝ (fun i => clipped l R (dropCopy i))

theorem image (l : ℝ) (R : Reference D) (i : Fin 3) :
    realize l R (Sym i) = clipped l R (dropCopy i) := FreeAlgebra.lift_ι_apply _ _

theorem image_star (l : ℝ) (R : Reference D) (x : Alg) :
    realize l R (star x) = (realize l R x)ᴴ := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    simp only [FreeAlgebra.star_algebraMap,AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial]
  | grade1 i =>
    rw [FreeAlgebra.star_ι,image]
    exact (clipped_star _ _).symm
  | mul p q hp hq => simp [StarMul.star_mul,Matrix.conjTranspose_mul,hp,hq]
  | add p q hp hq => simp [star_add,Matrix.conjTranspose_add,hp,hq]

theorem realize_letters (l : ℝ) (R : Reference D) (w : List (Fin 3)) :
    realize l R (letters w) = Quenched.prod (clipped l R) (w.map dropCopy) := by
  simp [letters,synchronizedPolynomialWord,realize,Quenched.prod,List.map_map,Function.comp_def,
    map_list_prod]

theorem recovered (w : List (Fin 3)) (hw : Cc ∉ w) :
    (w.map dropCopy).map Fin.castSucc = w := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) (l := w) ?_).trans (List.map_id w)
  intro i hi
  have hn : i ≠ Cc := by rintro rfl; exact hw hi
  fin_cases i <;> first | rfl | exact absurd rfl hn

#print axioms image
#print axioms image_star
#print axioms realize_letters
#print axioms recovered
end SixBirdsBH.Replica.Gravitational.Pinch
