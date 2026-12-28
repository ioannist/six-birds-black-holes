import SixBirdsBH.Singularity.MatchedSourceFrame

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

def kinetic (g A : Form) (p : ℝ) := A + p • g

def test (T : Form) (v : Vec) := dotProduct v (T *ᵥ v)

theorem linear (v : Vec) : ∃ L : Form →ₗ[ℝ] ℝ, ∀ T, L T = test T v := by
  refine ⟨{ toFun := fun T => test T v
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro X Y
    simp [test,Matrix.add_mulVec,dotProduct_add]
  · intro u X
    simp [test,Matrix.smul_mulVec,dotProduct_smul]

theorem combine {D : Type*} [Fintype D] (g A : Form) (u p : D → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (h : ∀ i, 0 < u i → Positive (kinetic g A (p i))) :
    Positive (kinetic g A (∑ i, u i*p i)) := by
  have he : kinetic g A (∑ i, u i*p i) = ∑ i, u i • kinetic g A (p i) := by
    simp only [kinetic,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,hs,one_smul]
  intro v hv
  obtain ⟨L,hL⟩ := linear v
  change 0 < test _ v
  rw [← hL,he,map_sum]
  simp only [map_smul,smul_eq_mul]
  simp only [hL]
  have hp : ∃ i, 0 < u i := by
    by_contra! hle
    have hz := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => hle i)
    linarith
  obtain ⟨k,hk⟩ := hp
  refine Finset.sum_pos' ?_ ⟨k,Finset.mem_univ _,mul_pos hk (h k hk v hv)⟩
  intro i _
  rcases (hu i).eq_or_lt with hh | hh
  · simp [← hh]
  exact (mul_pos hh (h i hh v hv)).le

/-- Each contribution to this sum uses the very same A and g.
A potential on a chart with zero weight can be extended arbitrarily. -/
theorem ten (g A : Form) (u p : Fin 10 → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (h : ∀ i, 0 < u i → Positive (kinetic g A (p i))) (T U : Form) (ht : U*T = 1) :
    let K := kinetic g A (∑ i, u i*p i)
    Positive K ∧ Positive (Tᵀ*K*T) :=
  ⟨combine g A u p hu hs h, labels (combine g A u p hu hs h) T U ht⟩

theorem norm_pos (v : Vec) (hv : v ≠ 0) : 0 < dotProduct v v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem debit {T E : Form} {a b : ℝ} (h : b < a)
    (ht : ∀ v, a*dotProduct v v ≤ test T v)
    (he : ∀ v, test E v ≤ b*dotProduct v v) : Positive (T-E) := by
  intro v hv
  change 0 < test (T-E) v
  obtain ⟨L,hL⟩ := linear v
  rw [← hL,map_sub,hL,hL]
  linarith only [mul_lt_mul_of_pos_right h (norm_pos v hv),ht v,he v]

#print axioms linear
#print axioms combine
#print axioms ten
#print axioms norm_pos
#print axioms debit
end SixBirdsBH.Singularity.MatchedSource
