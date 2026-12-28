import SixBirdsBH.Singularity.MatchedSourceFrame

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {w z X Z γ u a b t q : ℝ} {E : Form}
variable {c W Z₀ s : ℝ}

/-- Price W throughout the ordinary overlap. A nonzero price step
does not by itself permit the larger pressure bound. -/
def rate (γ W Z₀ : ℝ) := if γ = 1 then Real.sqrt (W*Z₀) else W

theorem fits (hc : 0 < c) (hw : 0 < W) (hz : 0 < Z₀) (hg : 0 ≤ γ) :
    c * rate γ W Z₀ / 32 ≤ weight (c*W/2) (c*Z₀/2) γ / 8 := by
  have he : Real.sqrt (c*W/2 * (c*Z₀/2)) = c/2 * Real.sqrt (W*Z₀) := by
    rw [show c*W/2 * (c*Z₀/2) = (c/2)^2 * (W*Z₀) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  unfold weight rate
  rw [he]
  split
  · subst γ
    linarith [mul_pos hc hw]
  · linarith [mul_pos hc hw,show 0 ≤ γ*(c/2 * Real.sqrt (W*Z₀)) by positivity]

theorem squareRows (r t x y : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hx : |x| ≤ c * Real.sqrt (r*t)/16)
    (hy : |y| ≤ c * Real.sqrt (r*t)/16) :
    x^2+y^2 ≤ (c*r/2)*(c*t/2)/16 := by
  have h0 : (c * Real.sqrt (r*t)/16)^2 = c^2*r*t/256 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hh (u : ℝ) (hu : |u| ≤ c * Real.sqrt (r*t)/16) : u^2 ≤ c^2*r*t/256 := by
    rw [← h0,← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  linarith only [hh x hx, hh y hy, sq_nonneg x, sq_nonneg y]

/-- Geometric rows (2142) and the component prices of (1765),
(AL.2), (AP.1) on the same physical E. R is the KN component.
No lower bound on a Schur complement or on an eigenvalue of the
actual sourced form is required. -/
theorem installed (r s R a : ℝ) (E : Form) (hc : 0 < c) (hw : 0 < W) (hz : 0 < Z₀)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : c*W ≤ r) (hs : c*Z₀ ≤ s) (ha : c*W ≤ a+R)
    (hm : Eᵀ = E) (hk : |E 0 0| ≤ c*W/2) (hn : |E 1 1| ≤ c*Z₀/2)
    (hp : |E 0 1 + alAngularTrace E / 2| ≤ c * rate γ W Z₀ / 32)
    (ht : ∀ i j, |alAnisotropy E i j| ≤ c * rate γ W Z₀ / 32)
    (hK : ∀ j ∈ ({2,3} : Finset (Fin 4)), |E 0 j| ≤ c*W/16)
    (hN : ∀ j ∈ ({2,3} : Finset (Fin 4)), |E 1 j| ≤ c*Real.sqrt (Z₀*W)/16) :
    let A := (!![r,R,0,0;R,s,0,0;0,0,a,0;0,0,0,a] : Form) - E
    let P := A 0 1 + γ * Real.sqrt (A 0 0 * A 1 1) / 2
    Positive (al3Kinetic A P) := by
  have f := fits hc hw hz hg
  have hk' := squareRows W W (E 0 2) (E 0 3) hw hw (c:=c)
  rw [Real.sqrt_mul_self hw.le] at hk'
  have e : Exterior (c*W/2) (c*Z₀/2) γ R a E :=
    ⟨by positivity,by positivity,hg,hg',by linarith,hm,hp.trans f,fun i j => (ht i j).trans f,
      by rw [sq (c*W/2)]; exact hk' (hK _ (by simp)) (hK _ (by simp)),
      squareRows Z₀ W _ _ hz hw (hN _ (by simp)) (hN _ (by simp))⟩
  exact exterior e r s (by linarith) (by linarith) hk hn

#print axioms fits
#print axioms squareRows
#print axioms installed
end SixBirdsBH.Singularity.MatchedSource
