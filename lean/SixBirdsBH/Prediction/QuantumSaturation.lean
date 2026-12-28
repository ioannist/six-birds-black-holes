import SixBirdsBH.Evaporation.PureEvolution
import SixBirdsBH.Prediction.Saturation

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-- Saturation persists through an actual interior-unitary/emission step.
The one-bit input is derived from the full pure density, not supplied. -/
theorem quantum_emission_saturated_next {n m t : ℕ}
    (ρ : Density (Basis R × (Basis B × Qubit)))
    (Z : CMatrix (Basis R) (Basis B × Qubit))
    (hpure : ρ.matrix = IsometricCut.pureMatrix Z)
    (V : CMatrix (Basis B × Qubit) (Basis B × Qubit)) (hV : IsEncoding V)
    (hsat : (n : ℝ) - t + m - 1 ≤ renyiTwoBits ρ.marginalRight) :
    (n : ℝ) - (t + 1) + m - 1 ≤
      renyiTwoBits ((interiorEvolution ρ V hV).reindex
        (emissionRegroup (Basis R) (Basis B) Qubit)).marginalRight := by
  have hstep := (interior_one_qubit_emission_step ρ Z hpure V hV).1
  linarith

/-- The clamped Hawking successor disagrees at a saturated physical step.
B contains all remaining hole and inaccessible-reference qubits. The cardinal
identity expresses the classical (m=0) or conditioned quantum (m>0) shift. -/
theorem quantum_emission_hawking_wrong {n m t : ℕ}
    (ρ : Density (Basis R × (Basis B × Qubit)))
    (Z : CMatrix (Basis R) (Basis B × Qubit))
    (hpure : ρ.matrix = IsometricCut.pureMatrix Z)
    (V : CMatrix (Basis B × Qubit) (Basis B × Qubit)) (hV : IsEncoding V)
    (ht : t < n) (hR : Fintype.card R = t)
    (hB : Fintype.card B + (t + 1) = n + m)
    (hsat : (n : ℝ) - t + m - 1 ≤ renyiTwoBits ρ.marginalRight) :
    renyiTwoBits ((interiorEvolution ρ V hV).reindex
        (emissionRegroup (Basis R) (Basis B) Qubit)).marginalRight <
      min (renyiTwoBits ρ.marginalRight + 1) (n : ℝ) := by
  have hp := encode_pure_factorization ρ Z hpure (1 ⊗ₖ V)
    (local_product_isometry 1 V (by simp [IsEncoding]) hV)
  change (interiorEvolution ρ V hV).matrix = _ at hp
  have hafter : ((interiorEvolution ρ V hV).reindex
      (emissionRegroup (Basis R) (Basis B) Qubit)).matrix =
      IsometricCut.pureMatrix
        (fun aq b => ((1 ⊗ₖ V) *ᵥ (fun p => Z p.1 p.2)) (aq.1,(b,aq.2))) := by
    change (interiorEvolution ρ V hV).matrix.submatrix _ _ = _
    rw [hp]
    rfl
  have hc := pure_marginal_renyiTwoBits
    ((interiorEvolution ρ V hV).reindex (emissionRegroup (Basis R) (Basis B) Qubit)) _ hafter
  have hb := renyiTwoBits_le_qubits
    (((interiorEvolution ρ V hV).reindex (emissionRegroup (Basis R) (Basis B) Qubit)).reindex
      (Equiv.prodComm (Basis R × Qubit) (Basis B))).marginalRight
  rw [← hc] at hb
  have hr := renyiTwoBits_le_qubits ρ.marginalRight
  rw [hR] at hr
  have hdim : (Fintype.card B : ℝ) + (t + 1) = n + m := by exact_mod_cast hB
  have htn : (t : ℝ) + 1 ≤ n := by exact_mod_cast (show t+1 ≤ n by omega)
  apply lt_min <;> linarith

/-- A nonempty physical boundary instance: one pure qubit emitted into an
initially empty radiation register. The Hawking value is one; the entropy is
zero. No tableau, supplied spectrum or empty-domain implication is used. -/
theorem one_qubit_classical_hawking_wrong :
    let ρ := basisState (zeroWord (Fin 0), (zeroWord (Fin 0), (0 : Qubit)))
    renyiTwoBits ((interiorEvolution ρ 1 (by simp [IsEncoding])).reindex
        (emissionRegroup (Basis (Fin 0)) (Basis (Fin 0)) Qubit)).marginalRight <
      min (renyiTwoBits ρ.marginalRight + 1) (1 : ℝ) := by
  let p := (zeroWord (Fin 0), (zeroWord (Fin 0), (0 : Qubit)))
  let ρ := basisState p
  have h := quantum_emission_hawking_wrong (n:=1) (m:=0) (t:=0) ρ
    (fun a b => if (a,b)=p then 1 else 0) (by rfl) 1 (by simp [IsEncoding])
    (by omega) (by simp) (by simp)
    (by simpa using renyiTwoBits_nonneg ρ.marginalRight)
  simpa only [Nat.cast_one] using h

end SixBirdsBH.Prediction
