import SixBirdsBH.Closure.Smoothness.GuardedNormal

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

open scoped Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open FourDReadouts CalibratedBarePrefixes ThreeRealizations WholeRadiationChart
open OrderedBareHistory FilteredPortSource
namespace Bare

variable {I : Type} [Fintype I] [DecidableEq I] {D : ℝ}

/-- Compression of the full actual marginal, spectators included.
The comparator frame includes the column of the spectator vacuum. -/
def Readout (σ : Density I) (D p : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (A : Frame I (Fin n)) (ρ : Density (Fin n)),
    |p-purity ρ| ≤ ε ∧ (1/2:ℝ)*traceNorm (ρ.matrix-(A.push σ).matrix) ≤ D+ε

theorem transfer {σ : Density I} (h : Readout σ D p) :
    |p-purity σ| ≤ 2*D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,A,ρ,hp,hd⟩ := h (ε/3) (by linarith)
  have he := prefix_purity_trace_distance ρ (A.push σ)
  rw [preserve] at he
  apply (abs_sub_le p (purity ρ) (purity σ)).trans
  linarith

theorem purities (τ : Density Flags) (φ : Density Qubit) (hφ : purity φ = 1)
    (hτ : (1/2:ℝ)*traceNorm (τ.matrix-bBlock.matrix) < 13/200)
    (hc : D ≤ 1/256+1/1024) (h₀ : Readout (basisState ()) D x)
    (h₁ : Readout τ.marginalRight D y) (h₂ : Readout τ D z)
    (h₄ : Readout (joint τ φ).marginalRight D t) :
    2/3 < x ∧ 2/3 < y ∧ 2/3 < z ∧ 0 < t ∧ t < 15/32 := by
  have ha := measured_spectrum (b:=13/200) (by norm_num) (by norm_num)
    bData τ.marginalRight filtered_data_norm (by linarith [shorter τ])
  have hb := measured_spectrum (by norm_num) (by norm_num) bBlock τ filtered_block_norm hτ
  have h0 := transfer h₀
  rw [pure_word] at h0
  have h4 := transfer h₄
  rw [last_purity _ _ hφ] at h4
  have h1 := (abs_le.mp (transfer h₁)).1
  have h2 := (abs_le.mp (transfer h₂)).1
  refine ⟨by linarith [(abs_le.mp h0).1],by linarith [ha.1],by linarith [hb.1],
    by linarith [(abs_le.mp h4).1,hb.1],by linarith [(abs_le.mp h4).2,hb.2]⟩

end Bare

#print axioms Bare.transfer
#print axioms Bare.purities
end SixBirdsBH.Closure.Smoothness.GuardedJump
