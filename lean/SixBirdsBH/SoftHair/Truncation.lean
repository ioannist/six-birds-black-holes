import SixBirdsBH.SoftHair.BMS.Approximation
import SixBirdsBH.SoftHair.BMS.Protocol

/-! Original P8.BMS consuming return. The actual spherical edge family and
growing real-clock window instantiate the full minimum-rank translation group
and the SAME reversible rotational/translation protocol. Uniform decoding
returns the physical retarded-time and vacuum-field supertranslation actions.
The declared limit is C0; no charge/greybody/Einstein or continuum stationary
probability/entropy-production limit is inferred from the finite protocols.
-/
noncomputable section

namespace SixBirdsBH.SoftHair.BMS

open Filter Topology MemoryMonoid SixBirds
open scoped Manifold
attribute [local instance] Classical.propDecidable

def edgeModeCount (j : ℕ) : ℕ := Fintype.card (Edge j)

def truncationMonoid (j : ℕ) : TransformationMonoid (Carrier (Edge j) (Window.period j)) :=
  affineMonoid (sigma j) (sigma_involutive j)

def truncationMinimum (j : ℕ) : MinimumRankData (truncationMonoid j) :=
  minimumData (sigma j) (sigma_involutive j)

def truncationGroup (j : ℕ) : LocalGroupWitness (truncationMonoid j) :=
  translationGroup (sigma j) (sigma_involutive j)

theorem eastEdge_ne_westEdge (j : ℕ) : eastEdge j ≠ westEdge j := by
  intro h
  exact equatorEast_ne_west (congrArg Subtype.val h)

theorem edgeModeCount_ge_two (j : ℕ) : 2 ≤ edgeModeCount j := by
  have h : 1 < Fintype.card (Edge j) :=
    Fintype.one_lt_card_iff.mpr ⟨eastEdge j,westEdge j,eastEdge_ne_westEdge j⟩
  exact h

theorem stage_sigma_east_moved (j : ℕ) : sigma j (eastEdge j) ≠ eastEdge j := by
  rw [sigma_east]
  exact (eastEdge_ne_westEdge j).symm

/-- The entire edge function group, rather than one cyclic witness. -/
theorem truncationGroup_card (j : ℕ) :
    Fintype.card {L // (truncationGroup j).Carrier L} =
      (Window.period j)^(edgeModeCount j) :=
  translationGroup_card (sigma j) (sigma_involutive j)

theorem truncation_kernel_coherent (j : ℕ) : HasKernelGroup (truncationMinimum j) :=
  hasKernelGroup (sigma j) (sigma_involutive j) (truncationMinimum j)
    (Window.period_ge_three j) ⟨eastEdge j⟩

theorem truncation_current_trivial (j : ℕ) :
    FiberPreservingMonoid (current (I:=Edge j) (q:=Window.period j)) (truncationMonoid j) :=
  affine_preserves_current (sigma j) (sigma_involutive j)

/-- Exact dependence on the DECLARED edge-mode count, at every finite window. -/
theorem group_size_strictly_grows (j a b : ℕ) (hab : a < b) :
    (Window.period j)^a < (Window.period j)^b :=
  pow_lt_pow_right₀ (by have := Window.period_ge_three j; omega) hab

theorem truncationGroup_size_limit :
    Tendsto (fun j => ((Window.period j)^(edgeModeCount j) : ℝ)) atTop atTop := by
  have hbound (j : ℕ) : Window.scale j ≤ (Window.period j)^(edgeModeCount j) := by
    have hN := Window.scale_pos j
    have hq : Window.scale j ≤ Window.period j := by
      unfold Window.period
      nlinarith
    have hp : Window.period j < (Window.period j)^(edgeModeCount j) := by
      simpa only [pow_one] using group_size_strictly_grows j 1 (edgeModeCount j)
        (edgeModeCount_ge_two j)
    exact hq.trans hp.le
  apply tendsto_atTop_mono (f:=fun j => (Window.scale j : ℝ))
    (fun j => by
      change (Window.scale j : ℝ) ≤ ((Window.period j)^(edgeModeCount j) : ℝ)
      exact_mod_cast hbound j)
  exact Window.scale_real_limit

/-- A concrete smooth nonconstant physical parameter, beyond rigid time
translations. Its two anchor values are used by the finite fixtures. -/
def firstCoordinate : Ambient →ₗ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nonrigidParameter : SmoothSupertranslation :=
  ⟨fun x : Sphere => x.val 0, by
    change ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ⊤ (fun x : Sphere => x.val 0)
    haveI : Fact (Module.finrank ℝ Ambient = 2+1) := ⟨by simp [Ambient]⟩
    exact firstCoordinate.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere⟩

theorem nonrigidParameter_east : nonrigidParameter.val equatorEast = 1 := rfl
theorem nonrigidParameter_west : nonrigidParameter.val equatorWest = -1 := rfl

theorem nonrigidParameter_nonconstant :
    ¬ ∃ c : ℝ, ∀ x : Sphere, nonrigidParameter.val x = c := by
  rintro ⟨c,h⟩
  have he := h equatorEast
  have hw := h equatorWest
  rw [nonrigidParameter_east] at he
  rw [nonrigidParameter_west] at hw
  linarith

theorem nonrigidParameter_rotation :
    rotateParameter (smoothToContinuous nonrigidParameter) =
      -(smoothToContinuous nonrigidParameter) := by
  ext x
  rfl

/-- The finite automaton action itself, followed by the actual geometric
decoder, returns the physical vacuum-field shift. -/
theorem finite_memory_vacuum_return (f C : Supertranslation) (hard : Bool) :
    TendstoUniformly
      (fun j x => decodedParameter j
        ((translation (encodeField j f) (hard,encodeField j C)).2) x)
      (vacuumShift f C) atTop :=
  decoded_vacuum_action_return f C

theorem finite_memory_rotation_return (j : ℕ) (a : FiniteField j) (hard : Bool) (x : Sphere) :
    decodedParameter j ((angular (sigma j) (hard,a)).2) x =
      decodedParameter j a (sphereHalfTurn x) :=
  decodedParameter_rotation j a x

theorem decoded_east_unit (j : ℕ) :
    decodedParameter j (singleEdge (eastEdge j) (1 : ZMod (Window.period j))) equatorEast =
      Window.step j := by
  change decodedParameter j (singleEdge (eastEdge j) (1 : ZMod (Window.period j)))
    (eastEdge j).val = _
  rw [decodedParameter_sample]
  simp only [singleEdge, if_pos rfl]
  have hc : Window.Centered j (1 : ℤ) := by
    have hq : (3 : ℤ) ≤ Window.period j := by exact_mod_cast Window.period_ge_three j
    unfold Window.Centered
    constructor <;> omega
  simpa only [Int.cast_one, Window.step] using Window.decode_cast j 1 hc

theorem decoded_zero_east (j : ℕ) :
    decodedParameter j (0 : FiniteField j) equatorEast = 0 := by
  change decodedParameter j (0 : FiniteField j) (eastEdge j).val = 0
  rw [decodedParameter_sample]
  simp [Window.decode,ZMod.valMinAbs_zero]

/-- Current hard-sector equality and genuinely different future arrival-time
readouts on the SAME finite states. Nontrivial group labels alone do not pay
this predictive distinction. -/
theorem actual_current_predictive_split (j : ℕ) :
    current (false,(0 : FiniteField j)) =
      current (translation (singleEdge (eastEdge j) (1 : ZMod (Window.period j))) (false,0)) ∧
    (decodedNullShift j 0 (0,equatorEast)).1 = 0 ∧
    (decodedNullShift j
      ((translation (singleEdge (eastEdge j) (1 : ZMod (Window.period j))) (false,0)).2)
      (0,equatorEast)).1 = Window.step j ∧ 0 < Window.step j := by
  refine ⟨rfl,?_,?_,Window.step_pos j⟩
  · simpa only [decodedNullShift,zero_add] using decoded_zero_east j
  · simpa only [decodedNullShift,translation,add_zero,zero_add] using decoded_east_unit j

/-- P3 and P6 refer to the SAME actual affine/BMS phase mechanism and its
constructed stationary probability, for each finite stage. -/
theorem stage_protocol_return (j : ℕ) :
    Protocol.P3 (q:=Window.period j) (sigma j) (eastEdge j) = (1/2 : ℝ) ∧
    extendedEPR (Protocol.μ (I:=Edge j) (q:=Window.period j))
      (Protocol.chain (sigma j) (eastEdge j)) = 0 ∧
    ∀ T, extendedPathKL (Protocol.μ (I:=Edge j) (q:=Window.period j))
      (Protocol.chain (sigma j) (eastEdge j)) T = 0 :=
  ⟨Protocol.P3_eq_half (sigma j) (sigma_involutive j) (eastEdge j)
      (Window.period_ge_three j) (stage_sigma_east_moved j),
    Protocol.autonomous_EPR_zero (sigma j) (sigma_involutive j) (eastEdge j),
    Protocol.autonomous_path_KL_zero (sigma j) (sigma_involutive j) (eastEdge j)⟩

/-- Original action/limit and same-source protocol criterion. The physical
smooth subgroup is explicit; the finite decoder's proved topology is uniform
C0, with no claim of a normalized infinite-window stationary-law limit. -/
theorem actual_BMS_truncation_return (f C : SmoothSupertranslation) :
    (∀ j, HasKernelGroup (truncationMinimum j) ∧
      Fintype.card {L // (truncationGroup j).Carrier L} =
        (Window.period j)^(edgeModeCount j) ∧
      FiberPreservingMonoid (current (I:=Edge j) (q:=Window.period j)) (truncationMonoid j)) ∧
    Tendsto (fun j => ((Window.period j)^(edgeModeCount j) : ℝ)) atTop atTop ∧
    TendstoUniformly (fun j x => quantizedParameter j (smoothToContinuous f) x) f.val atTop ∧
    TendstoUniformly
      (fun j x => decodedParameter j
        ((translation (encodeField j (smoothToContinuous f))
          (false,encodeField j (smoothToContinuous C))).2) x)
      (vacuumShift (smoothToContinuous f) (smoothToContinuous C)) atTop ∧
    (∀ j, 0 < Protocol.P3 (q:=Window.period j) (sigma j) (eastEdge j) ∧
      extendedEPR (Protocol.μ (I:=Edge j) (q:=Window.period j))
        (Protocol.chain (sigma j) (eastEdge j)) = 0 ∧
      ∀ T, extendedPathKL (Protocol.μ (I:=Edge j) (q:=Window.period j))
        (Protocol.chain (sigma j) (eastEdge j)) T = 0) := by
  refine ⟨fun j => ⟨truncation_kernel_coherent j,truncationGroup_card j,
    truncation_current_trivial j⟩,truncationGroup_size_limit,
    smooth_supertranslation_return f,
    finite_memory_vacuum_return (smoothToContinuous f) (smoothToContinuous C) false,?_⟩
  intro j
  have h := stage_protocol_return j
  exact ⟨by rw [h.1]; norm_num,h.2.1,h.2.2⟩

#print axioms edgeModeCount
#print axioms truncationMonoid
#print axioms truncationMinimum
#print axioms truncationGroup
#print axioms eastEdge_ne_westEdge
#print axioms edgeModeCount_ge_two
#print axioms stage_sigma_east_moved
#print axioms truncationGroup_card
#print axioms truncation_kernel_coherent
#print axioms truncation_current_trivial
#print axioms group_size_strictly_grows
#print axioms truncationGroup_size_limit
#print axioms firstCoordinate
#print axioms nonrigidParameter
#print axioms nonrigidParameter_east
#print axioms nonrigidParameter_west
#print axioms nonrigidParameter_nonconstant
#print axioms nonrigidParameter_rotation
#print axioms finite_memory_vacuum_return
#print axioms finite_memory_rotation_return
#print axioms decoded_east_unit
#print axioms decoded_zero_east
#print axioms actual_current_predictive_split
#print axioms stage_protocol_return
#print axioms actual_BMS_truncation_return

end SixBirdsBH.SoftHair.BMS
