import SixBirdsBH.Singularity.MatchedHistoryAssembly

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory Filter Set
set_option maxHeartbeats 1300000

namespace Shell

abbrev M := canonicalSymplecticMat

/-- The second factor and its normal derivative are evaluated using
the *old* normal. In the bare frame the derivative acquires A and
the volume acquires A⁻³, so the lower left entry uses ρ/A². -/
theorem density {A : ℝ} (ha : 0 < A) (B dB ρ : ℝ) :
    M B (A*dB) (ρ/A^3) = M B dB (ρ/A^2) := by
  have he : ρ/A^3*(A*dB) = ρ/A^2*dB := by field_simp
  unfold M canonicalSymplecticMat
  rw [he]

theorem selected {F G : ℝ → ℝ} {f g x a c : ℝ} (ρ : ℝ)
    (hf : HasDerivAt F f x) (hg : HasDerivAt G g x)
    (hp : 0 < F x) (hq : 0 < G x) (ha : 0 < a) (hc : 0 < c) :
    let A := (F x)⁻¹
    let B := G x
    let Q := G x / F x
    let Q' := deriv (fun z => G z/F z) x
    let dA := deriv (fun z => (F z)⁻¹) x
    Q ≠ 0 ∧ Q⁻¹ ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
    Q' = (F x*g - G x*f)/(F x)^2 ∧
    M B (A*g) (ρ/A^3) * M A dA ρ = M Q Q' ρ ∧
    (M Q Q' ρ)ᵀ * symplecticJ2 * M Q Q' ρ = symplecticJ2 ∧
    M Q⁻¹ (-Q'/Q^2) (ρ/Q^2) * M Q Q' ρ = 1 := by
  intro A B Q Q' dA
  have hA := inv_pos.mpr hp
  have hQ : 0 < Q := div_pos hq hp
  have ht := matched_conformal_wave_and_symplectic_cocycle
    A B ρ 0 0 0 0 0 0 dA g hA.ne' hq.ne' a c ha hc
  have hs := matched_conformal_wave_and_symplectic_cocycle
    Q Q⁻¹ ρ 0 0 0 0 0 0 Q' (-Q'/Q^2) hQ.ne' (inv_ne_zero hQ.ne') a c ha hc
  have hd : Q' = (F x*g - G x*f)/(F x)^2 := by
    exact (hg.div hf hp.ne').deriv.trans (by ring)
  refine ⟨hQ.ne',inv_ne_zero hQ.ne',hA.ne',hq.ne',hd,?_,hs.2.1,?_⟩
  · have he : A*B = Q := by unfold A B Q; ring
    have hu : B*dA + A*g = Q' := by
      have hv : dA = -f/(F x)^2 := (hf.inv hp.ne').deriv
      rw [hd,hv]
      unfold A B
      field_simp
      ring
    rw [density hA]
    exact ht.2.2.1.trans (by rw [he,hu])
  · have hu : Q⁻¹*Q' + Q*(-Q'/Q^2) = 0 := by field_simp; ring
    exact hs.2.2.1.trans (by rw [mul_inv_cancel₀ hQ.ne',hu]; exact hs.2.2.2.1)

theorem endpoints {F G : ℝ → ℝ} {x : ℝ} (ρ : ℝ)
    (h : ∀ᶠ z in 𝓝 x, F z = 1 ∧ G z = 1) :
    let Q := fun z => G z / F z
    Q x = 1 ∧ deriv Q x = 0 ∧ M (Q x) (deriv Q x) ρ = 1 := by
  intro Q
  have he : Q =ᶠ[𝓝 x] fun _ => 1 :=
    h.mono fun z hz => by unfold Q; rw [hz.1,hz.2,div_one]
  have hd : deriv Q x = 0 := ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq he).deriv
  refine ⟨he.self_of_nhds,hd,?_⟩
  rw [he.self_of_nhds,hd]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M,canonicalSymplecticMat,Matrix.one_apply]

end Shell

#print axioms Shell.density
#print axioms Shell.selected
#print axioms Shell.endpoints
end SixBirdsBH.Singularity.MatchedSource
