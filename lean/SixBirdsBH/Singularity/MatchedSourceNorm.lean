import SixBirdsBH.Singularity.MatchedSourceAtlas

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {E D : Form} {a b c : ℝ}

/-- Orthogonal-frame size, prior to applying it to any test vector. -/
def Cost (E : Form) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∑ i, ∑ j, E i j ^ 2 ≤ a ^ 2

theorem Cost.bill (h : Cost E a) : Price E a := by
  intro v
  have hh : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have aux := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    v (E *ᵥ v)
  have he : ∑ i, (E *ᵥ v) i ^ 2 ≤ a ^ 2 * dotProduct v v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.2 hh)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [sq,dotProduct,Matrix.mulVec] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) v
  have hz : (test E v) ^ 2 ≤ (a * dotProduct v v) ^ 2 := by
    rw [show (a*dotProduct v v)^2 = dotProduct v v*(a^2*dotProduct v v) by ring]
    apply le_trans _ (mul_le_mul_of_nonneg_left he hh)
    simpa only [sq,dotProduct,test] using aux
  simpa only [Real.sqrt_sq (mul_nonneg h.1 hh),Real.sqrt_sq_eq_abs] using
    le_trans (le_abs_self (test E v)) (by
      simpa only [Real.sqrt_sq (mul_nonneg h.1 hh),Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hz :
      |test E v| ≤ a * dotProduct v v)

theorem Cost.small (ha : 0 ≤ a) (h : ∀ i j, |E i j| ≤ a/4) : Cost E a := by
  refine ⟨ha,?_⟩
  have hu (i j) : E i j ^ 2 ≤ (a/4)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (a/4)^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hu i j
    _ = _ := by simp; ring

theorem Price.weaken (h : Price E a) (hab : a ≤ b) : Price E b := by
  exact fun v => (h v).trans (mul_le_mul_of_nonneg_right hab
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-- The actual finite decomposition, including any cross terms,
is added before the common member is tested. -/
theorem Cost.finite {ι : Type*} [Fintype ι] (A : ι → Form) (u : ι → ℝ)
    (hu : ∀ i, Cost (A i) (u i)) (hs : ∑ i, u i ≤ c) :
    Price (∑ i, A i) c := by
  apply Price.weaken _ hs
  intro v
  obtain ⟨L,hL⟩ := linear v
  rw [← hL,map_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [hL]; exact (hu i).bill v

theorem shared {g R E : Form} {p q t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : 0 < t → Positive (kinetic g (R-E) p))
    (hq : t < 1 → Positive (kinetic g (R-E) q)) :
    Positive (kinetic g (R-E) (t*p+(1-t)*q)) := by
  have he := combine g (R-E) ![t,1-t] ![p,q] (by
    intro i
    fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two]) (by
    intro i hi
    fin_cases i
    · exact hp hi
    · exact hq (by simpa using hi))
  simpa [Fin.sum_univ_two] using he

#print axioms Cost.bill
#print axioms Cost.small
#print axioms Price.weaken
#print axioms Cost.finite
#print axioms shared
end SixBirdsBH.Singularity.MatchedSource
