import SixBirdsBH.Singularity.MatchedSourceRows

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {w z X Z γ u a b t q : ℝ} {E : Form}

def Positive (D : Form) := ∀ v : Vec, v ≠ 0 → 0 < dotProduct v (D *ᵥ v)

theorem congruence (T D : Form) (x : Vec) :
    dotProduct x ((Tᵀ * D * T) *ᵥ x) = dotProduct (T *ᵥ x) (D *ᵥ (T *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem unscale {D : Form} (hx : 0 < X) (hz : 0 < Z)
    (h : Positive (alFrameScale X Z * D * alFrameScale X Z)) : Positive D := by
  intro v hv
  let T := alFrameScale X Z
  let x : Vec := ![Real.sqrt X*v 0,Real.sqrt Z*v 1,v 2,v 3]
  have hr : T *ᵥ x = v := by
    ext i
    fin_cases i <;> simp [T,alFrameScale,Matrix.mulVec_diagonal,x,
      (Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr hz).ne']
  have he : x ≠ 0 := by
    intro he
    rw [he,Matrix.mulVec_zero] at hr
    exact hv hr.symm
  have ht : Tᵀ = T := Matrix.diagonal_transpose _
  have hh := congruence T D x
  rw [ht,hr] at hh
  rw [← hh]
  exact h x he

theorem physical (h : Exterior w z γ u a E) (hx : w ≤ X) (hz : z ≤ Z) :
    Positive (al3Kinetic (alOriginal X Z u a E) (alPGamma X Z γ u a E)) :=
  unscale (h.hw.trans_le hx) (h.hz.trans_le hz) (scaled h hx hz)

/-- w and z are half the geometric lower reserves in the actual null
frame. Subtract the actual known entries, retaining the pressure
combination and the full trace-free angular error in Exterior. -/
theorem exterior (h : Exterior w z γ u a E) (r s : ℝ)
    (hr : 2*w ≤ r) (hs : 2*z ≤ s) (hk : |E 0 0| ≤ w) (hn : |E 1 1| ≤ z) :
    let A := (!![r,u,0,0;u,s,0,0;0,0,a,0;0,0,0,a] : Form) - E
    let P := A 0 1 + γ * Real.sqrt (A 0 0 * A 1 1) / 2
    Positive (al3Kinetic A P) := by
  have hh := physical h (show w ≤ r - E 0 0 by linarith [(abs_le.mp hk).2])
    (show z ≤ s - E 1 1 by linarith [(abs_le.mp hn).2])
  simpa [al3Kinetic,alPGamma,alOriginal,alGeometry] using hh

theorem labels {D : Form} (h : Positive D) (T U : Form) (ht : U*T = 1) :
    Positive (Tᵀ * D * T) := by
  intro v hv
  rw [congruence]
  apply h
  intro he
  have hh := congrArg (fun x => U *ᵥ x) he
  simp [Matrix.mulVec_mulVec,ht,hv] at hh

#print axioms congruence
#print axioms unscale
#print axioms physical
#print axioms exterior
#print axioms labels
end SixBirdsBH.Singularity.MatchedSource
