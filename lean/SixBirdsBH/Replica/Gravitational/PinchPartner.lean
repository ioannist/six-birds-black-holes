import SixBirdsBH.Replica.Gravitational.PinchStack

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}

variable (p : SynchronizedPairing k)
abbrev ends (p : SynchronizedPairing k) := replicaPairingEndpoints p.val p.property
def mate (p : SynchronizedPairing k) (i : Fin k) :=
  ends p (((ends p).symm i).1, !((ends p).symm i).2)

theorem other (i : Fin p.val.length) (b : Bool) :
    mate p (ends p (i,b)) = ends p (i,!b) := by simp [mate]

theorem twice (i : Fin k) : mate p (mate p i) = i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (ends p).surjective i
  simp only [other,Bool.not_not]

theorem different (i : Fin k) : mate p i ≠ i := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (ends p).surjective i
  rw [other]
  intro h; have := congrArg Prod.snd ((ends p).injective h);cases b <;> contradiction

theorem matched (C : Fin k → Fin c) : synchronizedPairMatches p C ↔
    ∀ i, C (mate p i) = C i := by
  rw [synchronized_pair_matches_iff]
  constructor
  · intro h i
    obtain ⟨⟨j,b⟩,rfl⟩ := (ends p).surjective i
    rw [other]
    cases b
    · simpa [ends,replica_pairing_endpoints_false,replica_pairing_endpoints_true] using (h j).symm
    · simpa [ends,replica_pairing_endpoints_false,replica_pairing_endpoints_true] using h j
  · intro h i
    have hh := h (ends p (i,true))
    rw [other] at hh
    simpa [ends,replica_pairing_endpoints_false,replica_pairing_endpoints_true] using hh

def Four (S : Fin k → Fin 5) := ∀ j : Fin 4, ∃! i, S i = j.succ

theorem four_list (w : List (Fin 5)) (h : ∀ j : Fin 4, w.count j.succ = 1) :
    Four w.get := by
  intro j
  have he : (Finset.univ.filter fun i => w.get i = j.succ).card = 1 :=
    (Fin.card_filter_univ_eq_vector_get_eq_count j.succ (⟨w,rfl⟩ : List.Vector (Fin 5) w.length)).trans (h j)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp he
  have hs (r) : w.get r = j.succ ↔ r = i := by
    simpa using Finset.ext_iff.mp hi r
  exact ⟨i,(hs i).mpr rfl,fun x hx => (hs x).mp hx⟩

#print axioms twice
#print axioms different
#print axioms matched
#print axioms four_list
end SixBirdsBH.Replica.Gravitational.Pinch
