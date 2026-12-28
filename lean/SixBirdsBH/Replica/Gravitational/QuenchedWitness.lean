import SixBirdsBH.Replica.Gravitational.QuenchedProducts

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
attribute [local instance] nonzero_dim
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
variable [StarRing B] [StarModule ℝ B]
variable (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B)

def Vacuum.energy (V : Vacuum l B) (x : Probe l) :=
  V.state (V.apply x * star (V.apply x))

theorem all_probes (s : Sizes N p l) :
    SourceWords hl (whole H) (fun i => dim (N i)) V.energy := by
  intro x
  have ha := in_algebra hl H V x
  have ht := extend_words _ (gen_pass hl H V) (mul_mem ha.1 ha.2)
  change Tendsto (fun j => avg ((encode hl H V x).1 j * ((encode hl H V x).1 j)ᴴ)) atTop
    (𝓝 (V.state ((encode hl H V x).2 * star (encode hl H V x).2))) at ht
  simp_rw [squared,first,second] at ht
  simp_rw [physical s]
  exact ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Identity of the GNS norm on the continuous probe algebra. -/
def Represents (V : Vacuum l B) (A : Actions l E) :=
  ∀ x : Probe l, A.mass x = V.energy x

theorem words {A : Actions l E} (s : Sizes N p l) (hv : Represents V A) :
    SourceWords hl (whole H) (fun i => dim (N i)) A.mass := by
  rw [show A.mass = V.energy from funext hv]
  exact all_probes hl H V s

theorem rows_return {A : Actions l E} (s : Sizes N p l)
    (hv : Represents V A) (hn : Native hl A) :
    DeterministicRows hl (whole H) (fun i => dim (N i)) :=
  hn.rows (increasing s).tendsto_atTop (ordered s H) (words hl H V s hv)

#print axioms all_probes
#print axioms Represents
#print axioms words
#print axioms rows_return
end SixBirdsBH.Replica.Gravitational.Quenched
