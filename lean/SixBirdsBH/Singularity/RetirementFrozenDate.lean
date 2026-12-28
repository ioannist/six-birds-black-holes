import SixBirdsBH.Singularity.RetirementMassJet

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Frozen
variable (p : Frozen) {r : ℝ}
def τ (r : ℝ) := p.q*r^(1-2*p.k)
def c (r : ℝ) := -p.M*p.τ r
def dW (r : ℝ) := -(p.M+p.ν/2)*p.τ r^2+p.d₁*p.τ r+p.d₀
def vW (r : ℝ) := -(2*p.M+p.ν)*p.τ r+p.d₁
def s (r : ℝ) := r*p.X r

theorem z_sq (hr : 0 < r) : p.z r ^ 2 = r^(-(2*p.k)) := by
  rw [z,sq,← Real.rpow_add hr]
  ring_nf
theorem scaled (hr : 0 < r) :
    r*p.z r^2 = r^(1-2*p.k) ∧ r*p.z r^2*p.T r = 1 := by
  have he : r*p.z r^2 = r^(1-2*p.k) := by
    rw [p.z_sq hr,sub_eq_add_neg,Real.rpow_add hr,Real.rpow_one]
  rw [he,T,Real.rpow_neg hr.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne']
  exact ⟨rfl,rfl⟩

theorem normalize (hr : 0 < r) : p.c r = -r*p.A r ∧ p.dW r = -(r^2)*p.D r ∧
    p.vW r = -r*p.V r := by
  obtain ⟨h₁,h₂⟩ := p.scaled hr
  have hu : p.τ r = p.q*(r*p.z r^2) := by rw [τ,h₁]
  unfold c dW vW A D V H poly B₀
  rw [hu]
  refine ⟨by ring,?_,by field_simp; ring⟩
  have hh := congrArg (fun t => t^2) h₂
  dsimp at hh
  linear_combination -(p.d₁*p.q*r*p.z r^2)*h₂ - p.d₀*hh

theorem location (hr : 0 < r) (hb : Area.At (p.HA r) (p.HD r) (p.X r)) :
    0 < p.s r ∧ p.x r = -p.c r / p.s r^2 ∧ p.y r = -p.dW r / p.s r^3 ∧
      p.s r*(1-(p.x r+p.y r)) = r := by
  have hx := zero_lt_one.trans_le hb.1
  obtain ⟨h₁,h₂,_⟩ := p.normalize hr
  refine ⟨mul_pos hr hx,?_,?_,?_⟩
  · rw [h₁,x,HA,s,H]; field_simp
  · rw [h₂,y,HD,s,H]; field_simp
    <;> ring
  · have hh : p.X r*(1-(p.x r+p.y r)) = 1 := by
      unfold x y
      calc
        _ = p.X r-(p.HA r/p.X r+p.HD r/p.X r^2) := by field_simp
        _ = 1 := by linarith only [hb.2]
    rw [s,mul_assoc,hh,mul_one]
end Frozen

#print axioms Frozen.z_sq
#print axioms Frozen.scaled
#print axioms Frozen.normalize
#print axioms Frozen.location
end SixBirdsBH.Singularity.Retirement
