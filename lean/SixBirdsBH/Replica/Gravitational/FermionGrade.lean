import SixBirdsBH.Replica.Gravitational.FermionPhase

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

/-- Admissible coefficients are real, in the original sorted convention. -/
def grade (S : Finset (MajoranaLabel n)) (d : ℕ) : Submodule ℝ (Mat n) :=
  Submodule.span ℝ {Z | ∃ T ⊆ S, T.card = d ∧ Z = atom T}

theorem generator (hU : U ⊆ S) (hd : U.card = d) : atom U ∈ grade S d :=
  Submodule.subset_span ⟨U,hU,hd,rfl⟩

theorem swap_sign (h : l.Perm r) (hl : l.Nodup) :
    ∃ c : ℝ, majoranaWord l = c • majoranaWord r := by
  induction h with
  | nil => exact ⟨1,(one_smul _ _).symm⟩
  | cons a _ ih =>
    obtain ⟨c,hc⟩ := ih (List.nodup_cons.mp hl).2
    exact ⟨c,by
      simp only [majoranaWord,List.map_cons,List.prod_cons] at hc ⊢
      rw [hc,mul_smul_comm]⟩
  | swap a b t =>
    have hne : b ≠ a := fun e => (List.nodup_cons.mp hl).1 (List.mem_cons.mpr (.inl e))
    refine ⟨-1,?_⟩
    simp only [majoranaWord,List.map_cons,List.prod_cons,neg_one_smul]
    rw [←mul_assoc,majorana_anticommute b a hne,neg_mul,mul_assoc]
  | trans p q ih jh =>
    obtain ⟨c,hc⟩ := ih hl
    obtain ⟨b,hb⟩ := jh (p.nodup hl)
    exact ⟨c*b,by rw [hc,hb,smul_smul]⟩

theorem word_grade (hl : l.Nodup) (hs : ∀ a ∈ l, a ∈ S) :
    unit l ∈ grade S l.length := by
  have hp : l.Perm (order l.toFinset) :=
    List.perm_ext_iff_of_nodup hl (order_nd _) |>.mpr (by simp)
  have hc : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  obtain ⟨c,hr⟩ := swap_sign hp hl
  have he : unit l = c • atom l.toFinset := by
    rw [unit,atom,unit,order_length,hc,hr,smul_comm]
  rw [he]
  exact (grade _ _).smul_mem _ (generator (fun a ha => hs a (List.mem_toFinset.mp ha)) hc)

#print axioms generator
#print axioms swap_sign
#print axioms word_grade
end SixBirdsBH.Replica.Gravitational.Fermion
