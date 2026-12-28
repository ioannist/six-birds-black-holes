import SixBirdsBH.Singularity.HighCapPrices

/-! High-arm unit intervals inside the actual past domain, with
nonconstant lapse. The two segment velocities include their chart
multipliers, which need only have a fixed positive lower bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SixBirdsBH.Singularity.HighCap
set_option maxHeartbeats 1300000


def Leg (B s η d : ℝ) : Prop :=
  ∃ (f v h dv : ℝ → ℝ) (x a : ℝ), s ≤ a ∧ v x = a*d ∧
    AntitoneOn h (Icc (x-1) x) ∧ (∀ t ∈ Icc (x-1) x, 0 < h t) ∧
    (∀ t ∈ Icc (x-1) x, |f t| ≤ B) ∧
    (∀ t ∈ Icc (x-1) x, HasDerivAt f (v t) t) ∧
    (∀ t ∈ Icc (x-1) x, HasDerivAt (fun y => v y / h y) (dv t) t) ∧
    (∀ t ∈ Icc (x-1) x, h t * dv t ≤ η)

theorem one_side {B s η d : ℝ} (hb : 0 ≤ B) (hs : 0 < s) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (h : Leg B s η d) : d ≤ bound B s := by
  obtain ⟨f,v,h,dv,x,a,ha,he,hm,hp,hb',hf,hw,hg⟩ := h
  have ht := typeA_null_segment_slope f v h dv x B η hb hη hm hp hb' hf hw hg
  rw [he] at ht
  have hn : 0 ≤ bound B s := by unfold bound; positivity
  apply (mul_le_mul_iff_right₀ (hs.trans_le ha)).mp
  calc a*d ≤ 2*B+1 := by linarith
    _ = s*bound B s := by unfold bound; field_simp
    _ ≤ a*bound B s := mul_le_mul_of_nonneg_right ha hn

/-- All the local source and geometric data refer to the same point.
J is the Type-A term, E includes the Weyl difference. -/
def Coframe (B s η c T t v dv a : ℝ) : Prop :=
  ∃ L N P w G J E σ p q : ℝ, 0 ≤ L ∧ 0 ≤ N ∧ 0 < w ∧ 0 < G ∧
    0 ≤ P + Real.sqrt (L*N) ∧
    P + (w*L + N/w)/2 = -G * (dv + p*v + q*σ) - J + E ∧
    c * Real.exp (2*(t-T)) ≤ J/G ∧ E/G ≤ η ∧ |q| ≤ η ∧ a = p + |q| ∧
    Leg B s η (v+σ) ∧ Leg B s η (v-σ)

theorem scalar {B s η c T t v dv a : ℝ} (hb : 0 ≤ B) (hs : 0 < s)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (h : Coframe B s η c T t v dv a) :
    dv + a*v ≤ -c * Real.exp (2*(t-T)) + (η + η * bound B s) := by
  obtain ⟨L,N,P,w,G,J,E,σ,p,q,hL,hN,hw,hG,hcf,hbal,hj,he,hq,rfl,h1,h2⟩ := h
  have hu := typeA_coframe_forcing L N P w G J E v σ dv p q _ hL hN hw hG hcf hbal
    (one_side hb hs hη hη' h1) (one_side hb hs hη hη' h2)
  rw [sub_div] at hu
  have hn : 0 ≤ bound B s := by unfold bound; positivity
  linarith [mul_le_mul_of_nonneg_right hq hn]

theorem line {B s c I K η x T ε : ℝ} {g v dv a : ℝ → ℝ}
    (hb : 0 ≤ B) (hs : 0 < s) (hc : 0 < c) (h : Ready B s c I K η x)
    (hT : 0 < T) (he : 0 ≤ ε) (he' : ε ≤ η) (ht : ε*T ≤ η)
    (hd : 4*(I/Real.sqrt x) ≤ Real.exp T)
    (ha : Continuous a) (hv : ContinuousOn v (Icc 0 T))
    (hdrift : ∀ t ∈ Icc 0 T, 1-ε ≤ a t ∧ a t ≤ 1+ε)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (v t) t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    (hmean : ∀ t ∈ Icc 0 T, |g t| ≤ B)
    (hcf : ∀ t ∈ Icc 0 T, Coframe B s η c T t (v t) (dv t) (a t)) :
    v T ≤ -(c/8) := by
  have hη := h.2.1
  have hη' := h.2.2.1
  have hn : 0 ≤ bound B s := by unfold bound; positivity
  have hspan : g T - g 0 ≤ 2*B := by
    linarith [(abs_le.mp (hmean T ⟨hT.le,le_rfl⟩)).2, (abs_le.mp (hmean 0 ⟨le_rfl,hT.le⟩)).1]
  apply negative hc h he he' ht hd
  exact typeA_centre_line_endpoint g v dv a T (1-ε) (1+ε) c _ (2*B)
    hT (by linarith) (by linarith) hc.le (by positivity) (by positivity)
    ha hv hdrift hg hderiv (fun t ht' => scalar hb hs hη hη' (hcf t ht')) hspan

#print axioms one_side
#print axioms scalar
#print axioms line
end SixBirdsBH.Singularity.HighCap
