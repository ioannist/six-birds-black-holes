import SixBirdsBH.Closure.Smoothness.ReadoutReplacements
import SixBirdsBH.Closure.Smoothness.NormalRecordPrices

/-! Compare the measured endpoint after summing all the hidden labels.
Only the ordered field, true oscillator, and spacetime replacements use
a normal-state estimate. The finite controls have their own calibrated
replacement law. No exposure of the entire unused complement is needed. -/
noncomputable section
open scoped ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.InstalledReadouts
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling SixBirdsBH.Instruments
open NormalRecordPrices ReadoutReplacements CompletedFlaggedBell GroupedBellRecords
open MatchedPortReadouts FourDReadouts FilteredPortSource
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

/-- The measured algebra can be a proper subalgebra, for instance the
one leaving the spent oscillator unmeasured. Apply (3a) only to the
factors it controls. The five prices are the warm alignment, ordered
two-mode state, current acquisition, driven contact and physical
release/transport. On a bare cut the last entry includes the load,
row, ready and export prices of that cut. -/
structure Field {A : Type} [Norm A] (e : ℝ) where
  ω : ℕ → A → ℝ
  split : FiniteLaw (Fin 5)
  charges : ∀ i : Fin 5, Price (ω i.val) (ω (i.val+1)) (e * split.mass i)

theorem measured {A : Type} [Norm A] {e : ℝ} (f : Field (A:=A) e) :
    Price (f.ω 0) (f.ω 5) e := by
  intro T ht
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => f.charges i T ht)
  rw [← Finset.mul_sum, ← Finset.mul_sum,f.split.total,mul_one] at hh
  norm_num [Fin.sum_univ_succ] at hh
  linarith

variable {N : ℕ} {u e : ℝ} {C I : Type} [Fintype C] [Fintype I] [DecidableEq I]

/-- At fixed scale and on one word, pull back only the visible joint
test. The finite replacements run with the actual field and arbitrary
correlated references. The field replacements then have the ideal finite
suffix. All intermediate terms refer to the same probe. -/
def Observations (N : ℕ) (u e : ℝ) (X Y : CQ C I) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (f : Field (A:=H →L[ℂ] H) e) (π : CQ C I → (H →L[ℂ] H)),
    (∀ T, probes T → ‖π T‖ ≤ 1) ∧
    (∀ T, probes T → Exhausted N u (prob X T) (f.ω 0 (π T))) ∧
    ∀ T, f.ω 5 (π T) = prob Y T

theorem charged {X Y : CQ C I} (hu : 0 < u) (hs : u ≤ 1)
    (h : Observations N u e X Y) : halfDistance X Y ≤ u + e := by
  obtain ⟨H,hg,hi,f,π,hπ,hr,hf⟩ := h
  letI := hg
  letI := hi
  apply dual
  intro T ht
  have ha := exhausted hu hs (hr T ht)
  have hb := measured f (π T) (hπ T ht)
  rw [hf] at hb
  linarith

variable {R : Type} [Fintype R] [DecidableEq R]
def ports (ρ : Density (Port R)) := (ρ.reindex (Equiv.prodComm R Ports)).marginalRight

theorem left_trace (T : CMatrix I I) (ρ : Density (R × I)) :
    ((1 : CMatrix R R) ⊗ₖ T * ρ.matrix).trace =
      (T * (ρ.reindex (Equiv.prodComm _ _)).marginalRight.matrix).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul, Density.reindex,
    Density.marginalRight,partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simp

theorem marginal (ρ : Density (Port R)) :
    mass completedRecords (blocks (test R) ρ) =
      mass completedRecords (history fineInstrument (ports ρ)) := by
  unfold blocks
  rw [event_mass,test_effect,history_mass,fine_nominal_effect]
  exact congrArg Complex.re (left_trace nominalEffect ρ)

variable {K : Type} [Fintype K]

/-- Work directly from the two-mode equipped source through its actual
finite and field replacements. u is shared with the bare implementation.
The unused part of 7/250 needs no estimate for an unrelated apparatus. -/
theorem yes (ρ : Density (Port R))
    (hc : (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20)
    (σ : Density I) (M : Instrument I (Port R) Fine K)
    (hu : 0 < u) (hs : u ≤ 1/1024)
    (h : Observations N u (33/64000) (blocks M σ) (blocks (test R) ρ))
    (scale w ref actual : ℝ) (hM : 0 < scale)
    (hw : 8*w < 21/100) (hr : ref < 5*w) (ha : actual-ref ≤ 3*w) :
    let E := selected M completedRecords
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass completedRecords (blocks M σ) = (E*σ.matrix).trace.re ∧
    7/10 < (147559/207360:ℝ) ∧ 147559/207360 < (E*σ.matrix).trace.re ∧
    scale*actual < 21/100*scale := by
  have hp := charged hu (by linarith) h
  have hh := (abs_le.mp (mass_stability completedRecords (blocks M σ) (blocks (test R) ρ)
    ((normalized _ _).trans (normalized _ _).symm))).1
  have eq : mass completedRecords (blocks M σ) =
      (selected M completedRecords * σ.matrix).trace.re := event_mass _ _ _
  rw [marginal,eq] at hh
  refine ⟨(selected_effect _ _).1,(selected_effect _ _).2,eq,by norm_num,?_,?_⟩
  · linarith [ideal_mass (ports ρ) hc]
  · rw [mul_comm scale]
    exact mul_lt_mul_of_pos_right (by linarith) hM

#print axioms measured
#print axioms charged
#print axioms left_trace
#print axioms marginal
#print axioms yes
end SixBirdsBH.Closure.Smoothness.InstalledReadouts
