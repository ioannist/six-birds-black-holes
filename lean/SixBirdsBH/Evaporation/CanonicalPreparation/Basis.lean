import SixBirdsBH.Evaporation.CanonicalPreparation.Blocks

noncomputable section
namespace SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation SixBirdsQGGR
open scoped Matrix Kronecker

/-- Literal optional X, with no gate when the label bit is zero. -/
def unitBasisWord (flag : Bool) : List (CliffordGate Unit) :=
  if flag then [.single .x ()] else []

def canonicalBasis (m : ℕ) (flags : Fin m → Bool) : List (CliffordGate (Fin m)) :=
  (List.finRange m).flatMap (fun q => if flags q then [.single .x q] else [])

theorem canonicalBasis_succ (m : ℕ) (flags : Fin (m+1) → Bool) :
    canonicalBasis (m+1) flags =
      ((unitBasisWord (flags 0)).map (CliffordGate.map Function.Embedding.inl) ++
        (canonicalBasis m (fun q => flags q.succ)).map (CliffordGate.map Function.Embedding.inr)).map
          (CliffordGate.map (headFin m).toEmbedding) := by
  cases h : flags 0 <;>
    simp [canonicalBasis, List.finRange_succ, List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def, unitBasisWord, h, CliffordGate.map, headFin]
  all_goals
    apply congrArg (fun f => List.flatMap f (List.finRange m))
    funext q
    by_cases hf : flags q.succ = true <;> simp [hf, CliffordGate.map, headFin]

theorem unitBasisWord_density (flag : Bool) :
    circuitZeroDensity (unitBasisWord flag) = basisState (flagWord (fun _ : Unit => flag)) := by
  cases flag with
  | false =>
    unfold unitBasisWord
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  | true =>
    apply density_reindex_injective unitBasisEquiv
    unfold circuitZeroDensity
    rw [density_reindex_encode,basisState_reindex,basisState_reindex]
    have hm : relocate unitBasisEquiv (cliffordCircuitMatrix (unitBasisWord true)) = xMatrix := by
      ext i j
      have he : (fun _ : {w : Unit // w ≠ ()} => i) = (fun _ => j) := by
        funext w
        exact (w.property (Subsingleton.elim _ _)).elim
      simp [unitBasisWord,cliffordCircuitMatrix,relocate,unitBasisEquiv,singleGate_matrix_apply,SingleClifford.matrix,he]
    apply density_ext
    rw [show ((basisState _).encode _ _).matrix =
      _ * (basisState _).matrix * (relocate unitBasisEquiv (cliffordCircuitMatrix (unitBasisWord true)))ᴴ from rfl, hm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Density.encode,basisState,Density.pure,Matrix.vecMulVec,xMatrix,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,unitBasisEquiv,
        zeroWord,flagWord,Matrix.vecHead,Matrix.vecTail]

/-- Every finite computational label is prepared by EXACT increasing-index
optional-X loop, not an existential basis-preparation witness. -/
theorem canonicalBasis_density (m : ℕ) (flags : Fin m → Bool) :
    circuitZeroDensity (canonicalBasis m flags) = basisState (flagWord flags) := by
  induction m with
  | zero =>
    rw [show canonicalBasis 0 flags = [] from rfl,
      show flagWord flags = zeroWord (Fin 0) from Subsingleton.elim _ _]
    unfold circuitZeroDensity
    exact density_encode_identity _ _
  | succ m ih =>
    rw [canonicalBasis_succ,circuitZeroDensity_map,circuitZeroDensity_tensor,
      unitBasisWord_density,ih,wireTensor_basis,basisState_reindex]
    congr 1
    funext q
    refine Fin.cases ?_ (fun q => ?_) q <;> rfl

#print axioms canonicalBasis_succ
#print axioms unitBasisWord_density
#print axioms canonicalBasis_density
end SixBirdsBH.Evaporation.CanonicalPreparation
