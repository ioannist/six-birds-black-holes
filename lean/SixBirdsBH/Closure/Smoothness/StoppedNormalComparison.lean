import SixBirdsBH.Closure.Smoothness.StoppedIntervention
import SixBirdsBH.Closure.Smoothness.HeldPurification
import SixBirdsBH.Closure.Smoothness.NormalProgrammeEarly

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open SixBirdsBH.Instruments
open CompleteSuffix NormalRecordPrices ReadoutReplacements
  CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts NormalProgramme
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option exponentiation.threshold 1200
open CoherentSelectorWord

open scoped CStarAlgebra
local instance shell : CStarAlgebra (CMatrix O O) := {}

/-- Compare the two normal states of the queried field algebra,
including the unreduced reference. The global wall vacua need not
even be in the same representation. Only restrict after this step. -/
structure Wall (X Y : CMatrix O O → ℝ) (cost : ℝ) where
  A : Type
  alg : CStarAlgebra A
  π : letI := alg; CMatrix O O →⋆ₐ[ℂ] A
  initial : A → ℝ
  last : A → ℝ
  loss : letI := alg; Price initial last cost
  left : ∀ T, initial (π T) = X T
  right : ∀ T, last (π T) = Y T

theorem on_shell {X Y : CMatrix O O → ℝ} (v : Wall X Y d) : Price X Y d := by
  letI := v.alg
  intro T ht
  rw [← v.left, ← v.right]
  exact v.loss _ ((NonUnitalStarAlgHom.norm_apply_le v.π T).trans ht)

/-- The suffix acts after the two actual filters, including the
fallback. Truncate only the input to those unitaries. -/
theorem whole (s : ∀ n : ℕ, Trial O n) (σ y : Density O)
    (hs : Coeff (fun n => (s n).after control) (fun _ => σ.matrix))
    (hy : Coeff (fun n => (s n).after flags) (fun _ => y.matrix)) :
    traceNorm (σ.matrix-y.matrix) ≤ 2*(Real.pi/1000) := by
  let X : CQ Unit O := fun _ => σ.matrix
  let Y : CQ Unit O := fun _ => y.matrix
  have hx := vanish (fun _ => X) _ X (fun _ _ _ => tendsto_const_nhds) hs
  have he := vanish _ (fun _ => Y) Y hy (fun _ _ _ => tendsto_const_nhds)
  have hc : halfDistance X Y ≤ Real.pi/1000 := by
    have hu := (hx.add_const (Real.pi/1000)).add he
    simp only [zero_add,add_zero] at hu
    refine ge_of_tendsto' hu fun n => ?_
    exact (triangle _ _ _).trans (add_le_add (le_trans (triangle _ _ _)
      (add_le_add le_rfl (trial_price (s n)))) le_rfl)
  simp only [X,Y,halfDistance,Fintype.sum_unique] at hc
  linarith

def answer (ρ : Density O) (T : CMatrix O O) := (T * ρ.matrix).trace.re

def access : ℝ := 12 * 17^12 / 2^80
def fields : ℝ := 1/2^849+1/2^1080

/-- The wall and access inputs are full normal-field variations at
the nominal filter, before any observer chose the clock-two call. -/
theorem producer (s : ∀ n : ℕ, Trial O n) (σ y ρ : Density O)
    (hs : Coeff (fun n => (s n).after control) (fun _ => σ.matrix))
    (hy : Coeff (fun n => (s n).after flags) (fun _ => y.matrix))
    (u v : CMatrix O O → ℝ)
    (a : Wall (answer y) u (1/2^849))
    (b : Wall u v (1/2^1080))
    (g : HeldDiary.Variation H v (answer ρ) access) :
    traceNorm (σ.matrix-ρ.matrix) < 2*(3/250) := by
  have hj := chain (on_shell a)
    (chain (on_shell b) (HeldDiary.state_bound g))
  have hw : traceNorm (y.matrix-ρ.matrix) ≤ 2*(fields+access) := by
    obtain ⟨T,ht,he⟩ := traceNorm_attained (y.matrix-ρ.matrix)
    rw [← he,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
    have hu := hj T ht
    unfold answer at hu
    unfold fields
    linarith
  have hf : fields < 1 / 250 := by norm_num [fields]
  have hx : access < 1 / 250 := by norm_num [access]
  exact lt_of_le_of_lt (three _ _ _ (whole s σ y hs hy) hw) (by linarith [Real.pi_lt_four])

#print axioms whole
#print axioms answer
#print axioms access
#print axioms fields
#print axioms Wall
#print axioms on_shell
#print axioms producer
end SixBirdsBH.Closure.Smoothness.StoppedSource
