import SixBirdsBH.Replica.Gravitational.PinchWeights

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

theorem decompose (q : ℝ) (p : SynchronizedPairing k) {s : Fin k → Fin 5} (hs : Four s) :
    term q p s allB =
      term q p s direct + term q p s nested + term q p s crossed := by
  have hd : Uniform direct := by intro i;fin_cases i <;> decide
  have hn : Uniform nested := by intro i;fin_cases i <;> decide
  have hc : Uniform crossed := by intro i;fin_cases i <;> decide
  by_cases h : accepts p s allB
  · obtain ⟨σ,hσ,he⟩ := restrict_four p hs h
    rw [term,term,term,term,if_pos h,identical _ _ _ hd,identical _ _ _ hn,identical _ _ _ hc]
    simp only [he]
    rcases routes σ hσ with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [a,b,c]
  · simp [term,h,mt (accepts_all p hd) h,mt (accepts_all p hn) h,mt (accepts_all p hc) h]

theorem split (q : ℝ) {s : Fin k → Fin 5} (hs : Four s) :
    synchronizedMixedMoment (dye q) (paint allB ∘ s) =
      synchronizedMixedMoment (dye q) (paint direct ∘ s) +
      synchronizedMixedMoment (dye q) (paint nested ∘ s) +
      synchronizedMixedMoment (dye q) (paint crossed ∘ s) := by
  let L : List (SynchronizedPairing k) := (replicaPairings (List.finRange k)).attach
  change (L.map (fun p => term q p s allB)).sum =
    (L.map (fun p => term q p s direct)).sum + (L.map (fun p => term q p s nested)).sum +
    (L.map (fun p => term q p s crossed)).sum
  suffices hh : ∀ l : List (SynchronizedPairing k),
      (l.map (fun p => term q p s allB)).sum =
        (l.map (fun p => term q p s direct)).sum + (l.map (fun p => term q p s nested)).sum +
        (l.map (fun p => term q p s crossed)).sum from hh L
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,ih,decompose q p hs]
    ring

#print axioms decompose
#print axioms split
end SixBirdsBH.Replica.Gravitational.Pinch
