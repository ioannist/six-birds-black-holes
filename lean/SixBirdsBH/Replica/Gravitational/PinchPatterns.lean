import SixBirdsBH.Replica.Gravitational.PinchPartner

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}

abbrev Painting := Fin 4 → Fin 3
def allB : Painting := fun _ => 1
def direct : Painting := ![1,1,2,2]
def nested : Painting := ![1,2,2,1]
def crossed : Painting := ![1,2,1,2]

def paint (f : Painting) : Fin 5 → Fin 3 := Fin.cases 0 f
def Uniform (f : Painting) := ∀ j, f j ≠ 0

def fits (σ : Fin 4 → Fin 4) (f : Painting) := ∀ i, f (σ i) = f i
instance (σ : Fin 4 → Fin 4) (f : Painting) : Decidable (fits σ f) := by
  unfold fits;infer_instance

/- Only the four marked slots enter this calculation. The unmarked
intervals and the number of unmarked pairings have no size restriction. -/
set_option maxHeartbeats 1500000 in
theorem routes (σ : Fin 4 → Fin 4) (h : ∀ i, σ (σ i) = i ∧ σ i ≠ i) :
    (fits σ direct ∧ ¬fits σ nested ∧ ¬fits σ crossed) ∨
    (¬fits σ direct ∧ fits σ nested ∧ ¬fits σ crossed) ∨
    (¬fits σ direct ∧ ¬fits σ nested ∧ fits σ crossed) := by
  revert h σ
  decide +kernel

theorem unmarked {f : Painting} (hf : Uniform f) (j : Fin 5) : paint f j = 0 ↔ j = 0 := by
  cases j using Fin.cases with
  | zero => simp [paint]
  | succ i => simp [paint,hf i]

theorem forget (f : Painting) (hf : Uniform f) (i j : Fin 5)
    (he : paint f i = paint f j) : paint allB i = paint allB j := by
  have hn : i = 0 ↔ j = 0 := by rw [← unmarked hf,← unmarked hf,he]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [paint,allB]

#print axioms routes
#print axioms unmarked
#print axioms forget
end SixBirdsBH.Replica.Gravitational.Pinch
