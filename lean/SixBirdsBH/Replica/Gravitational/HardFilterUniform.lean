import SixBirdsBH.Replica.Gravitational.HardFilterReference

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

open SixBirdsBH.Recovery
variable {D : Type*} [Fintype D] [DecidableEq D]

def Accurate (τ p : ℝ) (Φ : WithRef D → WithRef D) : Prop :=
  let u := 2*(τ/16)+(τ/16)^2
  0 < p ∧ u < τ/4 ∧ u < 1 ∧ u/(1-u) < τ ∧
  (∀ X : WithRef D, traceNorm (Φ X - (p:ℂ) • X) ≤ p*u*traceNorm X) ∧
  (∀ ρ : WithRef D, ρ.PosSemidef → ρ.trace = 1 →
    let s := (Φ ρ).trace.re
    0 < p*(1-u) ∧ p*(1-u) ≤ s ∧ s ≤ p*(1+u) ∧ (Φ ρ).trace.im = 0 ∧
    traceNorm (((s⁻¹:ℝ):ℂ) • Φ ρ - ρ)/2 ≤ u/(1-u))

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G)
variable (P : Fin 2 → Poly k)
theorem uniform {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (h : HasSum (fun m => ‖X 0 m‖^2) 1) (hp : Good X P (τ/64))
    (hr : 1 - (τ/64)^2 < mass R (X 0)) (hc : ∀ i, R + degree (P i) ≤ K) :
    Accurate (D := D) τ ((nominal P R)^2) (branch X P R) := by
  let c := chart (samples X K)
  have he : ‖((nominal P R : ℂ)⁻¹) • (full P X c R * input X c) - wanted X c‖ ≤ τ/16 := by
    rw [unscaled]
    exact stack X c P hτ h hp hr hc
  have hd : 0 ≤ τ/16 := by positivity
  have hh := thermal_heralded_diamond_and_postselected_return (Ref := D)
    (bill R (P 0)) (bill R (P 1)) (filterRow R K (P 0)) (filterRow R K (P 1))
    (input X c) (target X c) (unit_target X c h) (τ/16) hd he
  have ha := thermal_heralded_tolerance_params hτ hhalf hd le_rfl
  change Accurate (D := D) τ ((nominal P R)^2) (branch X P R)
  have eq : branch (D := D) X P R = reduced (amp X P R K) := funext fun ρ =>
    (original X P hc ρ).symm
  rw [eq]
  have hn : 0 < nominal P R := thermalHeraldScale_pos _ _
  refine ⟨sq_pos_of_pos hn,ha.1,ha.2,?_,hh.1,hh.2 ha.2⟩
  apply (div_lt_iff₀ (sub_pos.mpr ha.2)).mpr
  nlinarith [ha.1]

#print axioms Accurate
#print axioms uniform
end SixBirdsBH.Replica.Gravitational.HardFilter
