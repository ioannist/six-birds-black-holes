import SixBirdsBH.Replica.Gravitational.ThermalWindowExact

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

/-- The two output slices of an arbitrary normal radiation-only
Stinespring isometry, retaining the entire unobserved system J.
The vacuum restriction is a fixed product on the bath factor. -/
structure Decoder {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : Flow H)
    (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℂ J] where
  D : Fin 2 → H →ₗ[ℂ] J
  iso : ∀ x, ‖D 0 x‖^2 + ‖D 1 x‖^2 = ‖x‖^2
  σ : Fin 2 → Fin 2 → ℂ
  vacuum : ∀ i j x, x ∈ f.vac → ∀ y, y ∈ f.vac →
    ⟪D i x,D j y⟫_ℂ = σ i j * ⟪x,y⟫_ℂ

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
namespace Decoder
variable {f : Flow H} (D : Decoder f J)
def bell (x y : H) := ‖D.D 0 x + D.D 1 y‖^2 / 4

def sign (x y u v : H) : ℝ :=
  (⟪D.D 0 x,D.D 1 v⟫_ℂ).re + (⟪D.D 1 y,D.D 0 u⟫_ℂ).re -
  (⟪D.D 1 x,D.D 1 u⟫_ℂ).re - (⟪D.D 0 y,D.D 0 v⟫_ℂ).re

theorem self (x y : H) :
    4*D.bell x y = D.sign x y x y + (‖x‖^2 + ‖y‖^2) := by
  unfold bell sign
  have he : (⟪D.D 1 y,D.D 0 x⟫_ℂ).re = (⟪D.D 0 x,D.D 1 y⟫_ℂ).re := by
    rw [← inner_conj_symm]
    rfl
  have hh (v : J) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [he,hh,hh,
    norm_add_sq (𝕜 := ℂ)]
  change 4*((‖D.D 0 x‖^2 + 2*(⟪D.D 0 x,D.D 1 y⟫_ℂ).re + ‖D.D 1 y‖^2)/4) = _
  linarith [D.iso x,D.iso y]
end Decoder

#print axioms Decoder
#print axioms Decoder.bell
#print axioms Decoder.sign
#print axioms Decoder.self
end SixBirdsBH.Replica.Gravitational.ThermalWindow
