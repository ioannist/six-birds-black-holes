import SixBirdsBH.Replica.Gravitational.BohrHaarBlockRate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev U (I : Type*) [Fintype I] [DecidableEq I] := Matrix.unitaryGroup I ℂ

def size (I : Type*) [Fintype I] : ℝ := Fintype.card I
def power (x : I → ℂ) := ∑ i, Complex.normSq (x i)
def beam (x : I → ℂ) (i : I) (W : U I) := Complex.normSq (∑ k, x k * W.val k i)

theorem row (r : I) (v : EuclideanSpace ℂ I) (hv : ‖v‖ = 1) :
    ∃ V : U I, ∀ i, V.val r i = v i := by
  let e : Unit ↪ I := ⟨fun _ => r, fun _ _ _ => Subsingleton.elim _ _⟩
  have ho : Orthonormal ℂ (fun _ : Unit => v) := by
    rw [orthonormal_iff_ite]
    intro a b
    simp [Subsingleton.elim a b,hv]
  obtain ⟨f,hf⟩ := bohr_extend_register_basis e (fun _ => v) ho
  let M : Matrix I I ℂ := fun i j => f i j
  have hm : M * Mᴴ = 1 := by
    ext i j
    have hh := (orthonormal_iff_ite.mp f.orthonormal) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hh
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [eq_comm (a := j)] at hh
    rw [← hh]
    exact Finset.sum_congr rfl fun k _ => by rw [conjTranspose_apply];rfl
  exact ⟨⟨M,Matrix.mem_unitaryGroup_iff.mpr hm⟩,fun i =>
    congrArg (fun y : EuclideanSpace ℂ I => y i) (hf ())⟩

theorem direction (x : I → ℂ) (r : I) :
    ∃ V : U I, ∀ i W, beam x i W =
      power x * Complex.normSq ((V * W).val r i) := by
  let v : EuclideanSpace ℂ I := WithLp.toLp 2 x
  by_cases hv : v = 0
  · have hx : x = 0 := congrArg (fun z : EuclideanSpace ℂ I => z.ofLp) hv
    exact ⟨1,by simp [hx,power,beam]⟩
  have hn := norm_ne_zero_iff.mpr hv
  obtain ⟨V,hV⟩ := row r (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_of_nonneg
    (by positivity),inv_mul_cancel₀ hn])
  have he (k) : x k = (‖v‖ : ℂ) * V.val r k := by
    rw [hV,PiLp.smul_apply,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
      mul_inv_cancel₀ hn,Complex.ofReal_one,one_mul]
  refine ⟨V,fun i W => ?_⟩
  have hp : power x = ‖v‖ ^ 2 := by
    simp only [power,EuclideanSpace.norm_sq_eq,Complex.sq_norm];rfl
  rw [beam,show (V*W).val = V.val*W.val from rfl,Matrix.mul_apply,hp]
  simp_rw [he, mul_assoc]
  rw [←Finset.mul_sum,map_mul,Complex.normSq_ofReal,sq]

#print axioms row
#print axioms direction
end SixBirdsBH.Replica.Gravitational.Joint
