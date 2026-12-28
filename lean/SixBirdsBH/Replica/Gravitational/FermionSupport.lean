import SixBirdsBH.Replica.Gravitational.FermionQuench
import SixBirdsBH.Replica.Gravitational.FermionSizes
import SixBirdsBH.Replica.CanonicalHeatSource

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory


variable (Q : Fin 2 → Fin 2 → ℝ)
  (hQ : ∀ i j, Q i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

variable {N p : ℕ → ℕ} {l : ℝ}

open ProbabilityTheory

def mixed (l : ℝ) (i j : Fin 2) := canonicalHeatQ l ^ ((i.val+1)*(j.val+1))

theorem mixed_ok (hl : 0 < l) (i j : Fin 2) : mixed l i j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨pow_nonneg (Real.exp_pos _).le _,pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le))⟩

theorem mixed_symm (l : ℝ) (i j : Fin 2) : mixed l i j = mixed l j i := by
  rw [mixed,mixed,mul_comm]

abbrev Amplitudes (n p : ℕ) := ∀ c : Fin 2, MajoranaSupport n (degree p c) → ℝ
def gaussian (n p : ℕ) : Measure (Amplitudes n p) :=
  Measure.pi (fun c : Fin 2 => Measure.pi
    (fun _ : MajoranaSupport n (degree p c) => gaussianReal 0 1))

theorem supported (p : ℕ) (g : Amplitudes n p) (U : Set (Amplitudes n p))
    (hu : IsOpen U) (hg : g ∈ U) : 0 < gaussian n p U := by
  haveI : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold gaussian
  exact hu.measure_pos _ ⟨g,hg⟩

theorem fixed_raw (hl : 0 < l) (s : Sizes N p l) :
    ∃ G : ∀ i, Amplitudes (N i) (p i),
      (∀ i U, IsOpen U → G i ∈ U → 0 < gaussian (N i) (p i) U) ∧
      Frozen N p (mixed l) (fun i c => raw (N i) (degree (p i) c) (G i c)) := by
  obtain ⟨X,hX⟩ := freeze (mixed l) (mixed_ok hl) (mixed_symm l) s
  obtain ⟨G,hG⟩ := hX.legal
  refine ⟨G,fun i => supported (p i) (G i),?_⟩
  have hh : X = fun i c => raw (N i) (degree (p i) c) (G i c) :=
    funext fun i => funext (hG i)
  rwa [←hh]

#print axioms mixed_ok
#print axioms mixed_symm
#print axioms supported
#print axioms fixed_raw
end SixBirdsBH.Replica.Gravitational.Fermion
