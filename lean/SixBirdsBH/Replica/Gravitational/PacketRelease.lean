import SixBirdsBH.Replica.Gravitational.PacketSchedule
import SixBirdsBH.Closure.Smoothness.PhysicalProcessor
/-! Bind the signed strokes, including the actual permutation, to the
unprojected body, label and three-bath carrier. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000


open CanonicalFormationBall CanonicalPacketFrame EulerRayJets Matrix
open scoped Matrix.Norms.L2Operator
namespace Realized

variable {J : Type} [Fintype J] [DecidableEq J]

def beside (A : CMatrix J J) := A ⊗ₖ (1 : CMatrix Bath Bath)

theorem evolve_beside (A : CMatrix J J) (t : ℝ) :
    evolve (beside A) t = beside (evolve A t) := by
  letI : NormedAlgebra ℚ (CMatrix J J) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (CMatrix (J × Bath) (J × Bath)) := NormedAlgebra.restrictScalars ℚ ℂ _
  let f : CMatrix J J →ₐ[ℂ] CMatrix (J × Bath) (J × Bath) :=
    { toFun := beside
      map_one' := one_kronecker_one
      map_mul' := by intro M N; simp only [beside,← mul_kronecker_mul,Matrix.one_mul]
      map_zero' := by simp [beside]
      map_add' := by intro M N; simp only [beside,add_kronecker]
      commutes' := fun r => by
        simp [Algebra.algebraMap_eq_smul_one,beside,smul_kronecker] }
  have hc : Continuous f :=
    continuous_matrix fun i j => (continuous_id.matrix_elem i.1 j.1).mul continuous_const
  have he (c : ℂ) : c • beside A = f (c • A) := (map_smul f c A).symm
  rw [evolve,evolve,he]
  exact (NormedSpace.map_exp (f.restrictScalars ℚ) hc _).symm

def startWord (s : Side) (F : CMatrix J Rows) (x : Draw) :
    Pulse → Stroke (Rack J)
  | .transfer t => ⟨beside (activated s F x),by
      simp [beside,IsHermitian,conjTranspose_kronecker,activated,fromBlocks_conjTranspose],t⟩
  | .phase t => ⟨beside (grading J),by
      simp [beside,IsHermitian,conjTranspose_kronecker,grading,fromBlocks_conjTranspose],t⟩

theorem wide_product (s : Side) (F : CMatrix J Rows) (x : Draw) (l : List Pulse) :
    strokeProduct (l.map (startWord s F x)) = wide F x s l := by
  induction l with
  | nil => simp [wide,physical,strokeProduct]
  | cons a l ih =>
    rw [List.map_cons,strokeProduct,ih]
    cases a <;> simp only [startWord,evolve_beside] <;>
      simp only [wide,beside,← mul_kronecker_mul,
      Matrix.mul_one,physical,evolve]

def perm (J : Type) [DecidableEq J] (j : Stage) := basisEncoding (seen (J:=J) j)

theorem perm_sq (j : Stage) : perm J j * perm J j = 1 := by
  ext i k
  unfold perm
  rw [mul_basisEncoding]
  simp [basisEncoding,Matrix.one_apply,seen_twice (J:=J) j k]

omit [Fintype J] in theorem perm_herm (j : Stage) : (perm J j).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i k
  have he : k = seen j i ↔ i = seen j k :=
    ⟨fun h => h.symm ▸ (seen_twice (J:=J) j i).symm,
      fun h => h.symm ▸ (seen_twice (J:=J) j k).symm⟩
  simp [perm,Matrix.conjTranspose_apply,basisEncoding,he]

def exchange (J : Type) [DecidableEq J] (j : Stage) : Stroke (Rack J) :=
  ⟨1-perm J j, (Matrix.isHermitian_one).sub (perm_herm j),Real.pi/2⟩

open SixBirdsBH.Closure.Smoothness in
theorem exchange_product (j : Stage) : strokeProduct [exchange J j] = perm J j := by
  have h := PhysicalProcessor.involutive (perm_sq (J:=J) j)
  simp only [strokeProduct,Matrix.one_mul,exchange,evolve]
  simpa [OccupiedContact.fire,OccupiedContact.rate,neg_div] using h

def sequenceAt (F : CMatrix J Rows) (x : Draw) (p : Program) (j : Stage) :=
  let w := p.frame.map (startWord .frame F x)
  invert w ++ [exchange J j] ++ w

theorem release_product (F : CMatrix J Rows) (x : Draw) (p : Program) (j : Stage) :
    strokeProduct (sequenceAt F x p j) = openStage F x p j := by
  unfold sequenceAt
  dsimp only
  rw [then_product,then_product,exchange_product,back_product,wide_product]
  rfl

def pulseArea : Pulse → ℝ
  | .transfer a | .phase a => a

omit [Fintype J] in theorem load_areas (s : Side) (F : CMatrix J Rows) (x : Draw) (l : List Pulse) :
    (l.map (startWord s F x)).map Stroke.area = l.map pulseArea := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> rfl

omit [Fintype J] in theorem release_areas (F : CMatrix J Rows) (x : Draw) (p : Program) (j : Stage) :
    (sequenceAt F x p j).map Stroke.area =
      (p.frame.map pulseArea).reverse.map Neg.neg ++ [Real.pi/2] ++ p.frame.map pulseArea := by
  let w := p.frame.map (startWord .frame F x)
  have he : (invert w).map Stroke.area = (w.map Stroke.area).reverse.map Neg.neg := by
    simp [invert,List.map_reverse,Function.comp_def,Stroke.back]
  unfold sequenceAt
  dsimp only
  rw [List.map_append,List.map_append,he]
  simp only [w,load_areas,List.map_cons,List.map_nil,exchange]

#print axioms evolve_beside
#print axioms wide_product
#print axioms perm_sq
#print axioms perm_herm
#print axioms exchange_product
#print axioms release_product
#print axioms load_areas
#print axioms release_areas

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
