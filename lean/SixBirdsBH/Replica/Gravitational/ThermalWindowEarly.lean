import SixBirdsBH.Replica.Gravitational.ThermalWindowVacuum
import SixBirdsBH.Replica.Gravitational.ThermalWindowCharged

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
namespace Decoder
variable {f : Flow H} (D : Decoder f J)

variable [CompleteSpace H] {m : Meter f} (v : Seeds m)
def overlap (T : ℝ) := D.bell (f.U T (v.ψ 0)) (f.U T (v.ψ 1))

theorem early (hT : 0 ≤ T) : D.overlap v T ≤ 1/4 + min 1 (|f.η| * T) := by
  have hn (A : H ≃ₗᵢ[ℂ] H) (i : Fin 2) : ‖A (v.ψ i)‖ = 1 :=
    (A.norm_map _).trans (v.unit i)
  have he (i : Fin 2) : ‖f.U T (v.ψ i) - f.W T (v.ψ i)‖ ≤ |f.η| * T := by
    have h := f.early (v.ψ i).property hT
    rw [show ‖(v.ψ i : H)‖ = 1 from v.unit i,mul_one] at h
    exact h
  have hw (i : Fin 2) : f.W T (v.ψ i) ∈ f.vac := f.sector _ (v.ψ i).property T
  have hh : ⟪f.W T (v.ψ 0),f.W T (v.ψ 1)⟫_ℂ = 0 := by
    rw [(f.W T).inner_map_map]
    exact v.pair
  have h0 := D.constant (hw 0) (hw 1) (hn _ _) (hn _ _) hh
  have hk := D.signed_delta (hn _ _) (hn _ _) (hn _ _) (hn _ _) (he 0) (he 1)
  rw [h0] at hk
  exact hk

theorem at_cooling (d : Family) {e : ℝ} (he : 0 < e) (hc : |f.η| = d.q e) :
    D.overlap v (d.clock e) ≤ 1/4 + √e / d.μ^22 := by
  have h := D.early v (d.clock_pos he).le
  have hq : d.q e*d.clock e = √e / d.μ^22 := by
    have := d.pos
    rw [Family.q,Family.clock]
    field_simp
    rw [sq_sqrt he.le]
  rw [hc,hq] at h
  exact h.trans (add_le_add le_rfl (min_le_right _ _))

theorem access (d : Family) {e a : ℝ} (he : 0 < e) (hc : |f.η| = d.q e)
    (ht : 0 ≤ T) (h : 1/4+a ≤ D.overlap v T) : a/e*d.μ^44 ≤ T := by
  have hx := (D.early v ht).trans (add_le_add le_rfl (min_le_right _ _))
  rw [hc,Family.q] at hx
  have := d.pos
  have hh : a ≤ e/d.μ^44*T := by linarith
  field_simp at hh ⊢
  linarith

end Decoder

#print axioms Decoder.overlap
#print axioms Decoder.early
#print axioms Decoder.at_cooling
#print axioms Decoder.access
end SixBirdsBH.Replica.Gravitational.ThermalWindow
