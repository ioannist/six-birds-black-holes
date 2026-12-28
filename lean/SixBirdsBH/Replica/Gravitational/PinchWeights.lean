import SixBirdsBH.Replica.Gravitational.PinchRestricted

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

abbrev Alg := SynchronizedAlgebra 3
abbrev A : Fin 3 := 0
abbrev B : Fin 3 := 1
abbrev Cc : Fin 3 := 2

def deg (i : Fin 3) : ℕ := if i=0 then 1 else 2
def dye (q : ℝ) (i j : Fin 3) := q ^ (deg i * deg j)
abbrev state (q : ℝ) := tr (dye q)

theorem legal (hq : q ∈ Set.Icc (0:ℝ) 1) (i j) : dye q i j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨pow_nonneg hq.1 _,pow_le_one₀ hq.1 hq.2⟩
theorem symm (q : ℝ) (i j) : dye q i j = dye q j i := by rw [dye,dye,mul_comm]

theorem cyclic (hq : q ∈ Set.Icc (0:ℝ) 1) (x y : Alg) :
    state q (x*y) = state q (y*x) :=
  synchronized_trace_cyclic (dye q) (legal hq) (symm _) x y

theorem positive (hq : q ∈ Set.Icc (0:ℝ) 1) (x : Alg) :
    0 ≤ state q (star x * x) :=
  synchronized_trace_positive (dye q) (legal hq) (symm _) x

def weight (q : ℝ) (p : SynchronizedPairing k) (s : Fin k → Fin 5) (f : Painting) :=
  ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
    dye q (synchronizedPairColour p (paint f ∘ s) e.1) (synchronizedPairColour p (paint f ∘ s) e.2)

variable (q : ℝ) (p : SynchronizedPairing k) (s : Fin k → Fin 5)

theorem identical {f : Painting} (hf : Uniform f) : weight q p s f = weight q p s allB := by
  have he (i) : deg (paint f i) = deg (paint allB i) := by
    simp only [deg,unmarked hf,unmarked (show Uniform allB from fun _ => by exact one_ne_zero)]
  unfold weight
  apply Finset.prod_congr rfl
  intro e _
  simp only [dye,synchronizedPairColour,Function.comp_apply,he]

def term (f : Painting) := if accepts p s f then weight q p s f else 0

#print axioms legal
#print axioms symm
#print axioms cyclic
#print axioms positive
#print axioms identical
end SixBirdsBH.Replica.Gravitational.Pinch
