import SixBirdsBH.Closure.Smoothness.TrainClean

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open Module
open scoped InnerProductSpace RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : ι → E} {C : ℝ}
open scoped InnerProductSpace
variable {k : ℕ} (L : E →ₗ[ℝ] (Fin k → ℝ)) (T : E →ₗ[ℝ] F)

theorem residual (x y : F) : ‖x‖^2 ≤ 2*‖y‖^2+2*‖x-y‖^2 := by
  simpa only [add_sub_cancel] using split_sq y (x-y)

theorem signal (P : F → F) (B : ι → F) (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    {t X : ℝ} (hb : ∀ i, t ≤ ‖B i‖^2)
    (ht : X ≤ (Fintype.card ι : ℝ)*t)
    (he : (∑ i, ‖B i-P (T (v i))‖^2) ≤ X/4) :
    X/4 ≤ ∑ i, ‖T (v i)‖^2 := by
  have h (i : ι) : t ≤ 2*‖T (v i)‖^2+2*‖B i-P (T (v i))‖^2 := by
    refine le_trans ((hb i).trans (residual _ (P (T (v i))))) ?_
    gcongr
    exact hp _
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum] at hs
  linarith

def energy (w : ι → F) := ∑ i, ‖w i‖^2

theorem with_seed (t u w : ι → F) (G : F → F)
    (hG : ∀ x, ‖G x‖^2 ≤ C * ‖x‖^2)
    (hs : ∀ i, w i = t i + G (u i)) :
    energy t ≤ 2*energy w + 2*C*energy u := by
  have h (i : ι) : ‖t i‖^2 ≤ 2*‖w i‖^2+2*C*‖u i‖^2 := by
    have hh := residual (t i) (w i)
    rw [hs i,sub_add_cancel_left,norm_neg] at hh
    rw [hs i]
    linarith [hG (u i)]
  unfold energy
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem clean_signal (h : Gram v) (ht : ∀ x : E, ‖x‖ = 1 → ‖T x‖^2 ≤ C)
    (hc : 0 ≤ C) (u w : Fin (finrank ℝ L.ker) → F) (G : F → F)
    (hG : ∀ x, ‖G x‖^2 ≤ C * ‖x‖^2)
    (hs : ∀ i, w i = T (clean L i) + G (u i)) :
    energy (T ∘ v) ≤ 8*energy w + 8*C*energy u + 4*(k:ℝ)*C := by
  have h₀ := retained L T h ht hc
  have h₁ := with_seed (fun i => T (clean L i)) u w G hG hs
  simp only [energy,Function.comp_apply] at *
  linarith

#print axioms residual
#print axioms signal
#print axioms energy
#print axioms with_seed
#print axioms clean_signal
end SixBirdsBH.Closure.Smoothness.CompactReader
