import SixBirdsBH.Dictionary.ThermalHost
import SixBirdsBH.Dictionary.NumberBoltzmann
import SixBirdsBH.Dictionary.ThermalPreparation
import SixBirdsBH.Dictionary.ThermalReset

/-! Finite number-Hamiltonian return on the original native source. Recomputed
Gibbs descriptions and the separate physical replacement have different laws.
Hawking/geometric recognition is not supplied by this finite construction. -/
noncomputable section
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Information SixBirdsBH.Evaporation

theorem actual_native_thermal_return :
    (∀ x : H4Host, numberEnergy (thermalNumberPackage (nativeWindowState x)) =
      numberEnergy (nativeWindowState x)) ∧
    intrinsicDeficit thermalPrior thermalKey thermalFuture =
      ENNReal.ofReal (Real.log 2 / 3) ∧
    (0 < intrinsicDeficit thermalPrior thermalKey thermalFuture) ∧
    (∀ ρ : Density (Basis (Fin 6)), terminalThermalReset.apply ρ =
      canonicalNumberDensity 6 2) ∧
    intrinsicDeficit resetPrior resetKey
      (fun x => FiniteLaw.point (resetKey (resetNext x))) = 0 :=
  ⟨fun x => (window_thermal_mean_and_price x).2, thermal_deficit_exact,
    thermal_prediction_split, terminal_thermal_reset_actual, actual_reset_process_zero⟩

end SixBirdsBH.Dictionary.ThermalPackaging
