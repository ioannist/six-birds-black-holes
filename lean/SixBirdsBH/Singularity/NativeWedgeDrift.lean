import SixBirdsBH.Singularity.NativeWedgeSegments

/-! Scale of the inverse integrating factor and the actual transverse
drift. The segment damping in Segment may differ on the two rays. -/
noncomputable section
open MeasureTheory Set
namespace SixBirdsBH.Singularity.NativeWedge
set_option maxHeartbeats 1300000


theorem scale {ε T J : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/4) (ht : ε*T ≤ 1/2)
    (hj : 1 ≤ J) (hl : 4*J ≤ Real.exp T) :
    J ≤ (Real.exp ((1-ε)*T) - 1)/(1-ε) := by
  have ha : 1/2 ≤ Real.exp (-ε*T) := by linarith [Real.add_one_le_exp (-ε*T)]
  rw [le_div_iff₀ (by linarith : 0 < 1-ε),show (1-ε)*T = -ε*T+T by ring,Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right ha (Real.exp_pos T).le]

theorem mixed {B A L N P w G J E v s dv p q t R D c T : ℝ}
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hl : 0 ≤ L) (hn : 0 ≤ N) (hw : 0 < w) (hg : 0 < G)
    (hcf : 0 ≤ P + Real.sqrt (L*N))
    (hbal : P + (w*L + N/w)/2 = -G * (dv + p*v + q*s) - J + E)
    (hsrc : (E-J)/G ≤ -c * Real.exp (2*(t-T)) + R) (hd : |q| ≤ D)
    (h₁ : Segment t B A (v+s)) (h₂ : Segment t B A (v-s)) :
    dv + (p + |q|)*v ≤ -c * Real.exp (2*(t-T)) + (R + D*(4*A)) +
      D*K B*Real.exp (-(7/4)*t) := by
  have hu := typeA_coframe_forcing L N P w G J E v s dv p q _
    hl hn hw hg hcf hbal (ray hb ha h₁) (ray hb ha h₂)
  have hk : 0 ≤ K B := le_trans (by positivity) (seed_price hb)
  have he := mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ K B * Real.exp (-(7/4)*t) + 4*A)
  linarith

def cost (B c D ε : ℝ) :=
  2*B + c/(2*(2+(1+ε))) + D*K B / ((7/4)*((7/4)-(1+ε)))

def invIntegral (a : ℝ → ℝ) (T : ℝ) :=
  let F (t : ℝ) := ∫ x in (0 : ℝ)..t, a x
  ∫ t in (0 : ℝ)..T, (Real.exp (F t - F T))⁻¹

theorem drift (g v dv a : ℝ → ℝ) {T ε c R B D J : ℝ}
    (ht : 0 < T) (he : 0 ≤ ε) (he' : ε ≤ 1/4) (hs : ε*T ≤ 1/2)
    (hj : 1 ≤ J) (hl : 4*J ≤ Real.exp T)
    (hc : 0 ≤ c) (hr : 0 ≤ R) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (ha : Continuous a) (hv : ContinuousOn v (Icc 0 T))
    (hcoeff : ∀ t ∈ Icc 0 T, 1-ε ≤ a t ∧ a t ≤ 1+ε)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (v t) t)
    (hdv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    (hf : ∀ t ∈ Icc 0 T, dv t + a t * v t ≤
      -c * Real.exp (2*(t-T)) + R + D*K B*Real.exp (-(7/4)*t))
    (hspan : g T - g 0 ≤ 2*B) :
    J ≤ invIntegral a T ∧ 0 ≤ cost B c D ε ∧
    v T ≤ -c/(2+(1+ε)) + R/(1-ε) + cost B c D ε / invIntegral a T := by
  have hk : 0 ≤ K B := le_trans (by positivity) (seed_price hb)
  have ho := typeA_entering_wedge_drift_ode g v dv a T (1-ε) (1+ε) (7/4)
    c R (2*B) D (K B) ht (by linarith) (by linarith) (by linarith) hc hr
    (by positivity) hd hk ha hv hcoeff hg hdv hf hspan
  have hy : 0 < 7/4-(1+ε) := by linarith
  refine ⟨(scale he he' hs hj hl).trans ho.1,by unfold cost; positivity,?_⟩
  have h := ho.2.2
  rw [cost,show c/(2*(2+(1+ε))) = (c/(2+(1+ε)))/2 by rw [div_div,mul_comm (2+(1+ε)) 2],neg_div]
  exact h

#print axioms scale
#print axioms mixed
#print axioms drift
end SixBirdsBH.Singularity.NativeWedge
