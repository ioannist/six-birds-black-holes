import SixBirdsBH.Closure.Smoothness.NormalCollarSigns

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

def logR (δ t r : ℝ) := conformal (globalB δ t r) + Real.log r
variable (δ : ℝ) (α β : ℝ → ℝ)
def out (t r : ℝ) := deriv (fun s => logR δ s r) t / α r + deriv (logR δ t) r / β r
def into (t r : ℝ) := deriv (fun s => logR δ s r) t / α r - deriv (logR δ t) r / β r

theorem attached (hr : 0 < r) (ha : 1 - (localB δ t r)^2 ≠ 0)
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,r), globalB δ p.1 p.2 = localB δ p.1 p.2) :
    out δ α β t r = plus δ α β t r ∧ into δ α β t r = minus δ α β t r := by
  obtain ⟨ht,hs⟩ := directions δ t hr ha
  have he : (fun s => logR δ s r) =ᶠ[𝓝 t] (fun s => areaLog δ s r) := by
    have hc : Tendsto (fun s => (s,r)) (𝓝 t) (𝓝 (t,r)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hc.eventually h] with s h'
    change globalB δ s r = localB δ s r at h'
    rw [logR,areaLog,h']
  have hf : logR δ t =ᶠ[𝓝 r] areaLog δ t := by
    have hc : Tendsto (fun s => (t,s)) (𝓝 r) (𝓝 (t,r)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hc.eventually h] with s h'
    change globalB δ t s = localB δ t s at h'
    rw [logR,areaLog,h']
  rw [out,into,he.deriv_eq,hf.deriv_eq,ht.deriv,hs.deriv]
  exact ⟨rfl,rfl⟩

theorem on_patch (hr : 0 < r) (h : 0 < δ)
    (hy : (r-1)/δ ∈ Icc (1/6:ℝ) (13/40)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,r),
      out δ α β p.1 p.2 = plus δ α β p.1 p.2 ∧
      into δ α β p.1 p.2 = minus δ α β p.1 p.2 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => 1-(localB δ p.1 p.2)^2) (0,r) := by
    unfold localB base profile; fun_prop
  have he : ContinuousAt (fun p : ℝ × ℝ => p.2) (0,r) := continuousAt_snd
  have ht := patch h hy
  filter_upwards [he (lt_mem_nhds hr),
    hc (lt_mem_nhds (show 0 < 1-(localB δ 0 r)^2 by rw [center]; norm_num)),
    ht.eventually_nhds] with p hp hq hs
  exact attached δ α β hp (ne_of_gt hq) hs

#print axioms attached
#print axioms on_patch
end SixBirdsBH.Closure.Smoothness.NormalCollar
