import SixBirdsBH.Closure.Smoothness.NormalCollarExpansion

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

theorem oriented {g : ℝ → ℝ} (he : g r = 0) (h : HasDerivAt g a r)
    (ha : 0 < a) :
    ∀ᶠ x in 𝓝 r, (x < r → g x < 0) ∧ (r < x → 0 < g x) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp h
  have hh : ∀ᶠ x in 𝓝[≠] r, 0 < _root_.slope g r x := ht (lt_mem_nhds ha)
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh] with x hx
  by_cases hk : x=r
  · simp [hk]
  specialize hx (show x ∈ ({r} : Set ℝ)ᶜ from hk)
  rw [slope_def_field,he,sub_zero] at hx
  have hmul := div_mul_cancel₀ (g x) (sub_ne_zero.mpr hk)
  constructor
  · intro hn
    have hh := mul_neg_of_pos_of_neg hx (sub_neg.mpr hn)
    rwa [hmul] at hh
  · intro hn
    have hh := mul_pos hx (sub_pos.mpr hn)
    rwa [hmul] at hh

def Trapping (δ : ℝ) (α β : ℝ → ℝ) :=
  ∃ r ∈ place, out δ α β 0 r = 0 ∧ into δ α β 0 r < 0 ∧
    DifferentiableAt ℝ (fun t => out δ α β t r) 0 ∧
    DifferentiableAt ℝ (out δ α β 0) r ∧
    0 < deriv (out δ α β 0) r ∧
    deriv (fun s => out δ α β s r) 0 / α r - deriv (out δ α β 0) r / β r < 0 ∧
    ∀ᶠ x in 𝓝 r, (x < r → out δ α β 0 x < 0) ∧ (r < x → 0 < out δ α β 0 x)

variable {α β : ℝ → ℝ} {K : ℝ}
theorem trapping (H : Annulus α β K) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/2) (hu : δ ≤ 1/(16*(K+1))) : Trapping δ α β := by
  obtain ⟨r,hr,hy,he⟩ := crossing H hδ hδ'
  have hr' : 0 < r := by linarith [hr.1]
  have ha : 0 < α r := by linarith [(H.bound r hr).1]
  have hb : 0 < β r := by linarith [(H.bound r hr).2.2.1]
  obtain ⟨hz,hi⟩ := boundary δ α β hr' ha hb he
  obtain ⟨ht,hs⟩ := jets δ r α β hr' ha hb (H.lapse _ hr) (H.metric _ hr)
  have hc := on_patch δ α β hr' hδ hy
  have h₁ : (fun t => out δ α β t r) =ᶠ[𝓝 0] (fun t => plus δ α β t r) := by
    have hl : Tendsto (fun t : ℝ => (t,r)) (𝓝 0) (𝓝 (0,r)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (hl.eventually hc).mono fun _ hh => hh.1
  have h₂ : out δ α β 0 =ᶠ[𝓝 r] plus δ α β 0 := by
    have hl : Tendsto (fun x => ((0:ℝ),x)) (𝓝 r) (𝓝 (0,r)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hl.eventually hc).mono fun _ hh => hh.1
  have hu₁ := ht.congr_of_eventuallyEq h₁
  have hu₂ := hs.congr_of_eventuallyEq h₂
  obtain ⟨hp,hq⟩ := signs δ r α β H hr hδ hu he
  have hv := h₂.eq_of_nhds.trans hz
  refine ⟨r,hr,hv,lt_of_eq_of_lt hc.self_of_nhds.2 hi,hu₁.differentiableAt,hu₂.differentiableAt,
    by rwa [hu₂.deriv],?_,oriented hv hu₂ hp⟩
  rw [hu₁.deriv,hu₂.deriv]
  exact hq

#print axioms oriented
#print axioms trapping
end SixBirdsBH.Closure.Smoothness.NormalCollar
