import SixBirdsBH.Dictionary.ThermalNative

/-! Actual energy-matched Gibbs packages on the original native radiation.
The four-letter alphabet is a faithful code of computed Gibbs densities;
the source bit is not an input to the packaging map. Packages are descriptions
of the ORIGINAL microtrajectory, not physical thermal replacements of it.
The entropy optimum used here is the finite energy-eigenbasis-law optimum.
-/
noncomputable section
set_option maxHeartbeats 1200000
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Horizon
open SixBirdsBH.Thermodynamics.GibbsCore SixBirdsBH.Thermodynamics.GibbsPrice
open SixBirdsBH.Thermodynamics.GibbsRegimes

abbrev NumberPackage := (n : ℕ) × Density (Basis (Fin n))

def windowThermalPackage (x : H4Host) : NumberPackage :=
  ⟨actualCut x,thermalNumberPackage (nativeWindowState x)⟩

/-- The exact finite current alphabet. Its independent meaning is supplied
by the Gibbs-object decoder and inverse/faithfulness proof below. -/
def thermalKey (x : H4Host) : Fin 4 :=
  if x.1.val=0 then 0 else if x.1.val=1 then (if x.2 then 1 else 2) else 3

def thermalDecode : Fin 4 → NumberPackage :=
  ![⟨4,canonicalNumberDensity 4 1⟩,⟨5,canonicalNumberDensity 5 1⟩,
    ⟨5,canonicalNumberDensity 5 2⟩,⟨6,canonicalNumberDensity 6 2⟩]

theorem window_thermal_source_return (x : H4Host) :
    windowThermalPackage x=thermalDecode (thermalKey x) := by
  rcases x with ⟨t,d⟩
  fin_cases t
  · change (⟨4,canonicalNumberDensity 4 (numberEnergy (nativeCurrentAtFin 4 _ d))⟩ : NumberPackage)=
      ⟨4,canonicalNumberDensity 4 1⟩
    rw [native_cut_four_energy]
  · cases d
    · change (⟨5,canonicalNumberDensity 5 (numberEnergy (nativeCurrentAtFin 5 _ false))⟩ : NumberPackage)=
        ⟨5,canonicalNumberDensity 5 2⟩
      rw [native_cut_five_energy]
      rfl
    · change (⟨5,canonicalNumberDensity 5 (numberEnergy (nativeCurrentAtFin 5 _ true))⟩ : NumberPackage)=
        ⟨5,canonicalNumberDensity 5 1⟩
      rw [native_cut_five_energy]
      rfl
  · change (⟨6,canonicalNumberDensity 6 (numberEnergy (nativeCurrentAtFin 6 _ d))⟩ : NumberPackage)=
      ⟨6,canonicalNumberDensity 6 2⟩
    rw [native_cut_six_energy]

/-- Positive finite canonical price and actual mean return at every reached
window state. This does not assert entropy maximization over arbitrary quantum
densities or a Hawking-temperature interpretation. -/
theorem window_thermal_mean_and_price (x : H4Host) :
    0< inverseMean (numberCost (actualCut x)) (numberEnergy (nativeWindowState x)) ∧
      numberEnergy (thermalNumberPackage (nativeWindowState x))=numberEnergy (nativeWindowState x) := by
  have hn : 0<actualCut x := by unfold actualCut;omega
  have ha : numberEnergy (nativeWindowState x)∈activeBudgets (numberCost (actualCut x)) := by
    rw [native_window_energy]
    rcases x with ⟨t,d⟩
    fin_cases t
    · exact number_four_one_active
    · cases d
      · exact number_five_two_active
      · exact number_five_one_active
    · exact number_six_two_active
  exact canonical_number_active (actualCut x) hn (numberEnergy (nativeWindowState x)) ha

def packageSignature (p : NumberPackage) : ℕ × ℕ := (p.1,⌊numberEnergy p.2⌋₊)
def thermalSignature : Fin 4 → ℕ × ℕ := ![(4,1),(5,1),(5,2),(6,2)]

theorem thermal_decoded_signature (m : Fin 4) :
    packageSignature (thermalDecode m)=thermalSignature m := by
  fin_cases m
  · change (4,⌊numberEnergy (canonicalNumberDensity 4 1)⌋₊)=(4,1)
    rw [(canonical_number_active 4 (by decide) 1 number_four_one_active).2]
    norm_num
  · change (5,⌊numberEnergy (canonicalNumberDensity 5 1)⌋₊)=(5,1)
    rw [(canonical_number_active 5 (by decide) 1 number_five_one_active).2]
    norm_num
  · change (5,⌊numberEnergy (canonicalNumberDensity 5 2)⌋₊)=(5,2)
    rw [(canonical_number_active 5 (by decide) 2 number_five_two_active).2]
    norm_num
  · change (6,⌊numberEnergy (canonicalNumberDensity 6 2)⌋₊)=(6,2)
    rw [(canonical_number_active 6 (by decide) 2 number_six_two_active).2]
    norm_num

theorem thermal_decode_injective : Function.Injective thermalDecode := by
  intro a b he
  have hs := congrArg packageSignature he
  rw [thermal_decoded_signature,thermal_decoded_signature] at hs
  have hi : Function.Injective thermalSignature := by
    unfold Function.Injective
    decide
  exact hi hs

theorem thermal_key_faithful (x y : H4Host) :
    thermalKey x=thermalKey y ↔ windowThermalPackage x=windowThermalPackage y := by
  rw [window_thermal_source_return,window_thermal_source_return]
  exact ⟨congrArg thermalDecode,fun h => thermal_decode_injective h⟩

theorem thermal_key_surjective : Function.Surjective thermalKey := by
  intro m
  fin_cases m
  · exact ⟨(0,false),rfl⟩
  · exact ⟨(1,true),rfl⟩
  · exact ⟨(1,false),rfl⟩
  · exact ⟨(2,false),rfl⟩

theorem thermal_cut_four_equal :
    thermalNumberPackage (nativeCurrentAtFin 4 (by decide) false)=
      thermalNumberPackage (nativeCurrentAtFin 4 (by decide) true) :=
  congrArg thermalNumberPackage native_current_equal

theorem thermal_cut_five_distinct :
    thermalNumberPackage (nativeCurrentAtFin 5 (by decide) false)≠
      thermalNumberPackage (nativeCurrentAtFin 5 (by decide) true) := by
  simp only [thermalNumberPackage,native_cut_five_energy,if_false,if_true]
  exact canonical_number_distinct 5 (by decide) 2 1 number_five_two_active number_five_one_active (by norm_num)

theorem thermal_cut_six_equal :
    thermalNumberPackage (nativeCurrentAtFin 6 (by decide) false)=
      thermalNumberPackage (nativeCurrentAtFin 6 (by decide) true) := by
  simp only [thermalNumberPackage,native_cut_six_energy]

/-- Original source-sensitive split pair for the actual thermal exterior
quotient, even after complete emission. Full native input remains recoverable
by native_full_diary_return; the Gibbs closure forgets this diary distinction. -/
theorem thermal_terminal_diary_obstruction :
    ¬∃ decode : SixBirdsQGGR.Density (Basis (Fin 6)) → Bool,∀ d,
      decode (thermalNumberPackage (nativeCurrentAtFin 6 (by decide) d))=d := by
  rintro ⟨decode,h⟩
  have he := congrArg decode thermal_cut_six_equal
  rw [h false,h true] at he
  exact Bool.false_ne_true he

/-- Actual recomputation AFTER the original native emission cannot descend
through the common current Gibbs package. A post-processing function of that
current package could not create the derived next-temperature difference. -/
theorem thermal_recomputation_not_postprocessing :
    ¬∃ next : Density (Basis (Fin 4)) → Density (Basis (Fin 5)),∀ d,
      next (thermalNumberPackage (nativeCurrentAtFin 4 (by decide) d))=
        thermalNumberPackage (nativeCurrentAtFin 5 (by decide) d) := by
  rintro ⟨next,h⟩
  exact thermal_cut_five_distinct
    ((h false).symm.trans ((congrArg next thermal_cut_four_equal).trans (h true)))

end SixBirdsBH.Dictionary.ThermalPackaging
