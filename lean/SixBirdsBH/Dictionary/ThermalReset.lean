import SixBirdsBH.Dictionary.ThermalPackages
import SixBirdsBH.Information.DeterministicDeficit
import SixBirdsBH.Recovery.QuantumChannel

/-! A genuine total CPTP thermal-replacement CONTROL, separate from the
original native microtrajectory. All physical wires may be reset, and its
clock is terminalized. No Clifford compilation or old-radiation retention is
claimed for this distinct procedure. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Recovery

variable {I : Type*} [Fintype I] [DecidableEq I]

def replacementOp (p : FiniteLaw I) (k : I × I) : CMatrix I I :=
  fun a b => if a=k.1 then if b=k.2 then (Real.sqrt (p.mass k.1) : ℂ) else 0 else 0

theorem replacement_sqrt_square (p : FiniteLaw I) (i : I) :
    (Real.sqrt (p.mass i) : ℂ)*(Real.sqrt (p.mass i) : ℂ)=(p.mass i : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt (p.nonneg i)

def replacementFamily (p : FiniteLaw I) : KrausFamily I I (I × I) where
  op := replacementOp p
  complete := by
    ext a b
    by_cases hab : a=b
    · subst b
      simp [replacementOp,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,ite_mul,mul_ite,replacement_sqrt_square]
      exact_mod_cast p.total
    · simp [replacementOp,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,ite_mul,mul_ite,hab,Ne.symm hab,Matrix.one_apply]

theorem replacement_entry (p : FiniteLaw I) (ρ : Density I) (a b : I) :
    ((replacementFamily p).apply ρ).matrix a b=
      if a=b then (p.mass a : ℂ)*Matrix.trace ρ.matrix else 0 := by
  by_cases hab : a=b
  · subst b
    simp [KrausFamily.apply,krausMap,replacementFamily,replacementOp,
      Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite,Matrix.trace]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ((Real.sqrt (p.mass a) : ℂ)*(Real.sqrt (p.mass a) : ℂ))*ρ.matrix j j := by ring
      _ = _ := by rw [replacement_sqrt_square]
  · simp [KrausFamily.apply,krausMap,replacementFamily,replacementOp,
      Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite,hab,Ne.symm hab]

theorem replacement_all_density (p : FiniteLaw I) (ρ : Density I) :
    (replacementFamily p).apply ρ=lawDensity p := by
  apply density_ext
  ext a b
  rw [replacement_entry,ρ.trace_one]
  simp [lawDensity,Matrix.diagonal_apply]

def terminalThermalReset := replacementFamily (canonicalNumberLaw 6 2)

theorem terminal_thermal_reset_actual (ρ : Density (Basis (Fin 6))) :
    terminalThermalReset.apply ρ=canonicalNumberDensity 6 2 :=
  replacement_all_density _ _

/-- Strictly positive Gibbs weights put the replacement outside every pure
computational-basis source state. Its extra host point is earned by the
actual density, not by the Option tag alone. -/
theorem canonical_number_not_basis (n : ℕ) (hn : 0<n) (b : Basis (Fin n)) :
    canonicalNumberDensity n 2≠basisState b := by
  have hw : zeroWord (Fin n)≠(fun _ : Fin n => (1 : Qubit)) := by
    intro h
    have hi := congrFun h (⟨0,hn⟩ : Fin n)
    exact (by decide : (0 : Qubit)≠1) hi
  obtain ⟨c,hcb⟩ : ∃c : Basis (Fin n),c≠b := by
    by_cases hb : b=zeroWord (Fin n)
    · exact ⟨(fun _ => 1),by rw [hb];exact Ne.symm hw⟩
    · exact ⟨zeroWord _,Ne.symm hb⟩
  intro he
  have hm := congrArg (fun ρ : Density (Basis (Fin n)) => (ρ.matrix c c).re) he
  have hp : 0<(canonicalNumberLaw n 2).mass c := by
    exact SixBirdsBH.Thermodynamics.GibbsDifferential.gibbs_positive _ _ _
  simp [canonicalNumberDensity,lawDensity,basisState,Density.pure,Matrix.vecMulVec,hcb] at hm
  exact (ne_of_gt hp) hm

theorem reset_outside_native_cut_six (d : Bool) :
    canonicalNumberDensity 6 2≠nativeCurrentAtFin 6 (by decide) d := by
  rw [native_cut_six]
  exact canonical_number_not_basis 6 (by decide) _

/-- The reset creates a distinct terminal mixed-state point. It is not
silently identified with either pure native cut6 source state. -/
abbrev ResetHost := Option H4Host
def resetNext (_ : ResetHost) : ResetHost := none
def resetKey : ResetHost → Fin 4
  | none => 3
  | some x => thermalKey x
def resetPrior : FiniteLaw ResetHost := (FiniteLaw.uniform H4Host).push some

def resetPhysical : ResetHost → Density (Basis (Fin 6))
  | none => canonicalNumberDensity 6 2
  | some x => nativePhysicalAtFin x.2 (actualCut x)

def resetPackage : ResetHost → NumberPackage
  | none => ⟨6,thermalNumberPackage (canonicalNumberDensity 6 2)⟩
  | some x => windowThermalPackage x

theorem terminal_package_idempotent :
    thermalNumberPackage (canonicalNumberDensity 6 2)=canonicalNumberDensity 6 2 := by
  unfold thermalNumberPackage
  rw [(canonical_number_active 6 (by decide) 2 number_six_two_active).2]

theorem reset_package_source_return (x : ResetHost) :
    resetPackage x=thermalDecode (resetKey x) := by
  cases x with
  | none => change (⟨6,thermalNumberPackage (canonicalNumberDensity 6 2)⟩ : NumberPackage)=_
            rw [terminal_package_idempotent];rfl
  | some x => exact window_thermal_source_return x

theorem reset_key_faithful (x y : ResetHost) :
    resetKey x=resetKey y ↔ resetPackage x=resetPackage y := by
  rw [reset_package_source_return,reset_package_source_return]
  exact ⟨congrArg thermalDecode,fun h => thermal_decode_injective h⟩

/-- Every transition in the distinct control host is induced by the same
complete quantum replacement map, including at its absorbing mixed point. -/
theorem reset_actual_physical_step (x : ResetHost) :
    terminalThermalReset.apply (resetPhysical x)=resetPhysical (resetNext x) :=
  terminal_thermal_reset_actual _

theorem actual_reset_process_zero :
    intrinsicDeficit resetPrior resetKey
      (fun x => FiniteLaw.point (resetKey (resetNext x)))=0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x y _ _ _
  rfl

theorem reset_native_source_return (x : H4Host) :
    terminalThermalReset.apply
      (nativePhysicalAtFin x.2 (actualCut x))=canonicalNumberDensity 6 2 :=
  terminal_thermal_reset_actual _

end SixBirdsBH.Dictionary.ThermalPackaging
