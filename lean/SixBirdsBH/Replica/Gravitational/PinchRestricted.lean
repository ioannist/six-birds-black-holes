import SixBirdsBH.Replica.Gravitational.PinchPatterns

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}

variable (p : SynchronizedPairing k) {s : Fin k → Fin 5}
def accepts (p : SynchronizedPairing k) (s : Fin k → Fin 5) (f : Painting) :=
  synchronizedPairMatches p (paint f ∘ s)
instance (s : Fin k → Fin 5) (f : Painting) : Decidable (accepts p s f) := by
  unfold accepts;infer_instance

theorem accepts_all {f : Painting} (hf : Uniform f) (h : accepts p s f) :
    accepts p s allB := by
  rw [accepts,matched] at h ⊢
  exact fun i => forget f hf _ _ (h i)

theorem restrict_four (hs : Four s) (h : accepts p s allB) :
    ∃ σ : Fin 4 → Fin 4, (∀ i, σ (σ i) = i ∧ σ i ≠ i) ∧
      ∀ f : Painting, accepts p s f ↔ fits σ f := by
  unfold Four at hs
  simp only [ExistsUnique] at hs
  choose z hz hu using hs
  have he (j : Fin k) (i : Fin 4) (hji : s j = i.succ) : j = z i := hu i j hji
  rw [accepts,matched] at h
  have hz0 (j : Fin k) : s (mate p j) = 0 ↔ s j = 0 := by
    have hh : Uniform allB := fun _ => by exact one_ne_zero
    rw [← unmarked hh,← unmarked hh]
    exact iff_of_eq (congrArg (· = 0) (h j))
  have hr (i : Fin 4) : ∃ t : Fin 4, s (mate p (z i)) = t.succ := by
    have hn : s (mate p (z i)) ≠ 0 := by rw [Ne,hz0,hz];simp
    exact ⟨(s (mate p (z i))).pred hn,(Fin.succ_pred _ _).symm⟩
  choose σ hσ using hr
  have hm (i) : mate p (z i) = z (σ i) := he _ _ (hσ i)
  refine ⟨σ,fun i => ⟨?_,?_⟩,fun f => ?_⟩
  · have hh := hσ (σ i)
    rw [← hm,twice,hz] at hh
    exact Fin.succ_injective _ hh.symm
  · intro hh;exact different p _ (by rw [hm,hh])
  rw [accepts,matched]
  constructor
  · intro hf i
    have hc := hf (z i)
    simp only [Function.comp_apply,hσ,hz,paint,Fin.cases_succ] at hc
    exact hc
  · intro hf j
    by_cases hj : s j = 0
    · simp [hj,(hz0 j).mpr hj]
    let i := (s j).pred hj
    rw [he j i (Fin.succ_pred _ _).symm]
    simp [paint,hσ,hz,hf i]

#print axioms accepts_all
#print axioms restrict_four
end SixBirdsBH.Replica.Gravitational.Pinch
