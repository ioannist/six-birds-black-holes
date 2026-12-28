import SixBirdsBH.Replica.Gravitational.ThermalMarkWords

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem choices (he : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ∃ δ : ℝ, 0 < δ ∧ Tiny N δ ∧
    2*N*δ + 2/√(N:ℝ) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4/ε)^2)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hs : 4/ε < √(N:ℝ) := Real.lt_sqrt_of_sq_lt hN
  have hw : 2/√(N:ℝ) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ he).mp hs]
  have hc : ContinuousAt (fun d : ℝ => (1+d)^(2*N)) 0 := by fun_prop
  have hg : ContinuousAt (fun d : ℝ => 2*N*d + 2/√(N:ℝ)) 0 := by fun_prop
  have hi : ∀ᶠ d : ℝ in 𝓝[>] 0, (1+d)^(2*N) < 2 :=
    (hc.tendsto.eventually (gt_mem_nhds (show (1+(0:ℝ))^(2*N) < 2 by simp))).filter_mono
      nhdsWithin_le_nhds
  have hj : ∀ᶠ d : ℝ in 𝓝[>] 0, 2*N*d + 2/√(N:ℝ) < ε :=
    (hg.tendsto.eventually (gt_mem_nhds (show 2*N*(0:ℝ) + 2/√(N:ℝ) < ε by linarith))).filter_mono
      nhdsWithin_le_nhds
  refine ⟨N,by exact_mod_cast hn,Filter.Eventually.exists (f := 𝓝[>] (0:ℝ)) ?_⟩
  filter_upwards [hi,hj,self_mem_nhdsWithin] with d hd1 hd2 hd3
  exact ⟨hd3,⟨(show 0 < d from hd3).le,hd1.le⟩,hd2.le⟩

namespace Path
variable {c : Path H} {f g : ℝ → H}
variable (h : c.Ready)

/-- Return to the *actual* polar completion, using W S = |S|. In
particular no bound on a smallest positive singular value is required. -/
theorem Ready.approximation (h : c.Ready) (a : ∀ μ, Polar (c.B μ)) (he : 0 < ε) :
    ∃ f : ℝ → H, c.Seed f ∧ ∀ᶠ μ in atTop, ‖(a μ).W (c.B μ).e - f μ‖ ≤ ε := by
  obtain ⟨N,hN,δ,hd,hδ,hfit⟩ := choices (half_pos he)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let η := ε/(8*N)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨p,n,hp'⟩ := envelope_exists hp
  refine ⟨_,(h.trial N).poly h a p,?_⟩
  filter_upwards [h.flat (2*N) δ hd,h.flat (2*N+n) 1 zero_lt_one] with μ hx hy
  let b := c.B μ
  have hs := (a μ).approx (b.trial_mem N) hy hp' hp.le
  have hb := (b.trial_error hx hδ hN).trans hfit
  have hv := hs.trans (mul_le_mul_of_nonneg_left (b.trial_norm hx hδ hN) (by positivity))
  rw [show 2*η*(2*N) = ε/2 by unfold η; field_simp; ring] at hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a μ).W (b.S (b.trial N))) _).trans ?_
  rw [← map_sub,(a μ).iso]
  exact (add_le_add hb hv).trans (by linarith)
end Path

#print axioms choices
#print axioms Path.Ready.approximation
end SixBirdsBH.Replica.Gravitational.ThermalMark
