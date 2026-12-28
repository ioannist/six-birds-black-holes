import SixBirdsBH.Replica.Gravitational.QuenchedRotate

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

def prod (P : Fin 2 → Coupling D) (w : List (Fin 2)) := (w.map P).prod

theorem raw_prod (X : Fin 2 → Mat n) (hx : ∀ i, (X i)ᴴ = X i) (w : List (Fin 2)) :
    prod (rawPair (frozenRef X hx)) w =
      rot (unitary X hx 0) (shift (word X w)) := by
  induction w with
  | nil => simp [prod,shift_one,rot_one]
  | cons i w ih =>
    rw [word_cons,shift_mul,rot_mul,←raw_basis,←ih]
    rfl

theorem same_law (X : Fin 2 → Mat n) (hx : ∀ i, (X i)ᴴ = X i) (w : List (Fin 2)) :
    avg (prod (rawPair (frozenRef X hx)) w) = Fermion.law X w := by
  rw [raw_prod,rot_avg,shift_trace];rfl

theorem raw_star (i : Fin 2) : (rawPair R i)ᴴ = rawPair R i := by
  rw [rawPair];split
  · exact herm _
  rw [rot_star,herm]

def slot (H : Frozen N p (mixed l) F) (i : ℕ) := frozenRef (F i) (H.adj i)

theorem initial (H : Frozen N p (mixed l) F) (w : List (Fin 2)) :
    Tendsto (fun j => avg (prod (rawPair (slot H j)) w)) atTop (𝓝 (target (mixed l) w)) := by
  simp_rw [slot,same_law]
  exact H.moments w

def boundary (l : ℝ) (i : Fin 2) := if i=0 then bohrRawRadius l else 2*nativeB l

def clipped (l : ℝ) (R : Reference D) (i : Fin 2) : Coupling D :=
  if i=0 then diag (oldLevel l R.r) else bare l R

theorem clipped_star (i : Fin 2) : (clipped l R i)ᴴ = clipped l R i := by
  rw [clipped];split
  · exact herm _
  change (rot R.W (diag _))ᴴ = rot _ (diag _)
  rw [rot_star,herm]

#print axioms same_law
#print axioms raw_star
#print axioms initial
#print axioms clipped_star
end SixBirdsBH.Replica.Gravitational.Quenched
