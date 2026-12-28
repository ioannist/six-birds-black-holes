import SixBirdsBH.Limits.UniformPurity.Original

/-! Physical reduction of the original, formation-conditioned Bell source.
Only the Bell reference is traced. Its physical diary becomes maximally
mixed, while every formation and zero-input wire stays in its given state. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Limits.IslandCriticalSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open UniformNormalizerChannels FinalChannelSource UniformPurity

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

theorem quantum_initial_physical_density (f : F → Bool) :
    (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight =
      wireTensor (maximallyMixed (Basis D)) (basisState (flagWord (formationFlags (Z:=Z) f))) := by
  apply density_ext
  ext a b
  let σ := basisState (flagWord (formationFlags (Z:=Z) f))
  let aD : Basis D := fun d => a (.inl d)
  let bD : Basis D := fun d => b (.inl d)
  let aF : Basis (F ⊕ Z) := fun x => a (.inr x)
  let bF : Basis (F ⊕ Z) := fun x => b (.inr x)
  change (∑ e : Basis D, (bellDensity (Basis D)).matrix (aD,e) (bD,e) * σ.matrix aF bF) =
    (maximallyMixed (Basis D)).matrix aD bD * σ.matrix aF bF
  rw [← Finset.sum_mul]
  exact congrArg (fun ρ : Density (Basis D) => ρ.matrix aD bD * σ.matrix aF bF)
    (bellDensity_marginal (Basis D))

/-- Read the original conditioned Bell-source trajectory through the physical
cut after the same final channel. The formation label remains fixed. -/
theorem quantum_final_path_physical_entropy (f : F → Bool) {n : ℕ}
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (t : Fin (n+2)) :
    pathEntropy (finalPath (order:=order) C (quantumScheduleInitial f)) t =
      renyiTwoBits (cutRadiation (physicalCut order t.val) C
        (wireTensor (maximallyMixed (Basis D)) (basisState (flagWord (formationFlags (Z:=Z) f))))) := by
  let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
  change renyiTwoBits (radiationPart (retainedAt (order:=order) t.val (channelSource C ρ))) = _
  rw [retained_radiation_return, ← SixBirdsBH.Architecture.radiation_of_joint order t.val,
    channelSource_physical_marginal, quantum_initial_physical_density]
  rfl

/-- Moving the fixed formation bit signs to the input Pauli frame preserves
the Rényi-2 readout at every cut under the same channel. -/
theorem quantum_physical_entropy_fixed_zero {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B] (f : F → Bool) (cut : ClassicalWires D F Z ≃ R ⊕ B)
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
    renyiTwoBits (cutRadiation cut C
      (wireTensor (maximallyMixed (Basis D)) (basisState (flagWord (formationFlags (Z:=Z) f))))) =
    renyiTwoBits (cutRadiation cut C
      (wireTensor (maximallyMixed (Basis D)) (basisState (zeroWord (F ⊕ Z))))) := by
  rw [← wireTensor_basis_frame]
  exact evolvedAtCut_frame_entropy cut (channelWord C) _ _

#print axioms quantum_initial_physical_density
#print axioms quantum_final_path_physical_entropy
#print axioms quantum_physical_entropy_fixed_zero

end SixBirdsBH.Limits.IslandCriticalSource
