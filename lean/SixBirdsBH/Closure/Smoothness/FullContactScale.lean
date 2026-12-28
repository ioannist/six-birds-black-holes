import SixBirdsBH.Closure.Smoothness.CalibratedCommands

/-! Scale selection for the full, unprojected action bounds on each
reference sector. Time t below is χ times actual proper duration, and
δ is full-action calibration divided by χ. The four selector contacts
and two resonant exchanges use one carrier. -/
noncomputable section
open scoped Real Topology
namespace SixBirdsBH.Closure.Smoothness.FullContactScale
open Filter CalibratedPulses CalibratedCommands
set_option maxHeartbeats 1300000

def alpha (K : ℕ) (d : ℝ) := √(K+2:ℝ)/(2*d)
def beta (K : ℕ) (d : ℝ) := (K+2:ℝ)^2/(8*d^2)

/-- d = g_d/χ, D = Δ/χ = 2d². -/
theorem rescale (K : ℕ) {d χ : ℝ} (hd : 0 < d) (hc : 0 < χ) :
    let g := χ*d
    let Δ := χ*(2*d^2)
    2*g^2/Δ = χ ∧ g*√(K+2:ℝ)/Δ = alpha K d ∧
      g^4*(K+2:ℝ)^2/Δ^3 = χ*beta K d ∧
      g^2*(K+8:ℝ)/Δ = χ*(K+8:ℝ)/2 := by
  dsimp only [alpha,beta]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  ring

def spanTime (q : ℝ) := 2*π*(q+1000)

def slow (K : ℕ) (q d t : ℝ) :=
  2*alpha K d+t*(beta K d+alpha K d/q)

def raised (K : ℕ) (d : ℝ) := d*√(K+8:ℝ)

/-- (a₀+b₀+2c)/χ, with the dressing enlargement h=K+8. -/
def rate (K : ℕ) (q d : ℝ) :=
  2*(2*d^2)+(K+8:ℝ)/2+3*raised K d+1/q

def swapRaise := √(8:ℝ)/2000
def swapRate := 1/2000+3*swapRaise

def fast (c v C t : ℝ) := c/C*(2+t*v)

def action (c v C t δ : ℝ) := fast c v C t + t*δ*(1+c/C)

theorem slow_limit (K : ℕ) (q t : ℝ) :
    Tendsto (fun d : ℕ => slow K q d t) atTop (𝓝 0) := by
  have hn : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun d : ℕ => alpha K d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hn.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hb : Tendsto (fun d : ℕ => beta K d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).const_mul_atTop
      (by norm_num : (0:ℝ) < 8))
  simpa only [mul_zero,zero_div,zero_add] using
    (ha.const_mul 2).add ((hb.add (ha.div_const q)).const_mul t)

theorem fast_limit (c v t : ℝ) :
    Tendsto (fun C : ℕ => fast c v C t) atTop (𝓝 0) := by
  have hn : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun C : ℕ => c/(C:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  simpa only [zero_mul] using hc.mul_const (2+t*v)

theorem price {c v C t T δ ε : ℝ} (hc : 0 ≤ c) (hC : c < C) (hv : 0 ≤ v)
    (_ht : 0 ≤ t) (hT : t ≤ T) (hp : 0 < T) (hd : 0 ≤ δ)
    (hδ : δ ≤ ε/(48*T)) (hf : fast c v C T < ε/24) :
    action c v C t δ < ε/12 := by
  have hpos := hc.trans_lt hC
  have hs : fast c v C t ≤ fast c v C T :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hT hv) _)
      (div_nonneg hc hpos.le)
  have hg := (div_lt_one hpos).mpr hC
  have hh : t*δ*(1+c/C) ≤ T*δ*2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hT hd) (by linarith)
      (by positivity) (by positivity)
  have hu := (le_div_iff₀ (by positivity : 0 < 48*T)).mp hδ
  unfold action
  linarith

/-- All four durations may differ and both swaps may differ. The
calibration is on N<K+10 for the selector and total excitation at most
8 for the swap. Bounds concern full images, including off-band terms. -/
def costs (K : ℕ) (q d C δ ε : ℝ) :=
  (∀ t : ℝ, 0 ≤ t → t ≤ spanTime q →
    slow K q d t + action (raised K d) (rate K q d) C t δ < ε/8) ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ spanTime q → action swapRaise swapRate C t δ < ε/8

theorem choose (K : ℕ) {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ C : ℕ in atTop,
      0 < C ∧ raised K d < C ∧ swapRaise < C ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε/(48*spanTime q) → costs K q d C δ ε := by
  let T := spanTime q
  have ht : 0 < T := by unfold T spanTime; positivity
  obtain ⟨d,hd,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((slow_limit K q T).eventually (gt_mem_nhds (by positivity : 0 < ε/24)))).exists
  refine ⟨d,hd,?_⟩
  let c := raised K d
  let v := rate K q d
  have hc : 0 ≤ c := by unfold c raised; positivity
  have hv : 0 ≤ v := by unfold v rate raised; positivity
  have hn : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hn.eventually (eventually_gt_atTop c),
    hn.eventually (eventually_gt_atTop swapRaise),
    (fast_limit c v T).eventually (gt_mem_nhds (by positivity : 0 < ε/24)),
    (fast_limit swapRaise swapRate T).eventually (gt_mem_nhds (by positivity : 0 < ε/24))]
    with C hC h1 h2 h3 h4
  refine ⟨hC,h1,h2,fun δ hd₀ hδ => ⟨?_,?_⟩⟩
  · intro t htl htu
    have hu := price hc h1 hv htl htu ht hd₀ hδ h3
    have hm : slow K q d t ≤ slow K q d T :=
      add_le_add_right (mul_le_mul_of_nonneg_right htu
        (by unfold beta alpha; positivity)) _
    exact (add_lt_add (hm.trans_lt hs) hu).trans_le (by linarith)
  · intro t htl htu
    exact (price (by unfold swapRaise; positivity) h2 (by unfold swapRate swapRaise; positivity)
      htl htu ht hd₀ hδ h4).trans_le (by linarith)

#print axioms rescale
#print axioms slow_limit
#print axioms fast_limit
#print axioms price
#print axioms choose
end SixBirdsBH.Closure.Smoothness.FullContactScale
