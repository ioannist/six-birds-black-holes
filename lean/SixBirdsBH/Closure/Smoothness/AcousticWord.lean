import SixBirdsBH.Closure.Smoothness.AcousticControls

/-! A finite sequence of actual signed contacts, with an open guard
for the physical area of every pulse. The length is chosen before the
area tolerances. The number of macro operations does not depend on it. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.AcousticWord
open TangentControls NormedSpace SixBirdsQGGR AcousticControls ControlledWordBounds
set_option synthInstance.maxSize 1550
set_option maxHeartbeats 1300000

theorem profile (u : Level → ℝ) : Can limit (row u) := by
  have hh (s : Finset Level) : Can limit (∑ k ∈ s, u k • single k) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨by simp,fun _ => by simp⟩
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact ((individual k).scale _).add ih closed
  convert hh Finset.univ using 1
  funext i
  simp [row,Finset.sum_apply,single]

def rotate (q : Bool) (t : ℝ) := exp (t • jc (if q then x else y))
def run {n : ℕ} (a : Fin n → Bool) (t : Fin n → ℝ) : Bank :=
  (List.ofFn fun i => rotate (a i) (t i)).prod

theorem continuous {n : ℕ} (a : Fin n → Bool) : Continuous (run a) := by
  letI : NormedAlgebra ℚ Bank := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold run
  simp only [List.ofFn_eq_map]
  refine continuous_list_prod (f:=fun i (t : Fin n → ℝ) => rotate (a i) (t i)) (List.finRange n) ?_
  intro i _
  exact exp_continuous.comp ((continuous_apply i).smul continuous_const)

theorem rotations {n : ℕ} (a : Fin n → Bool) (t : Fin n → ℝ) :
    run a t ∈ unitary Bank := by
  unfold run
  apply list_prod_mem
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  unfold rotate
  split
  · exact TangentControls.pure initial.1.skew _
  · exact TangentControls.pure initial.2.skew _

theorem parse {U : Bank} (h : U ∈ words) :
    ∃ (n : ℕ) (a : Fin n → Bool) (t : Fin n → ℝ), run a t = U := by
  obtain ⟨l,hl,rfl⟩ := Submonoid.exists_list_of_mem_closure h
  have hg (i : Fin l.length) : ∃ q t, rotate q t = l.get i := by
    have hh := hl (l.get i) (List.get_mem l i)
    rcases hh with ⟨t,hh|hh⟩
    · exact ⟨true,t,hh.symm⟩
    · exact ⟨false,t,hh.symm⟩
  choose q t he using hg
  refine ⟨l.length,q,t,?_⟩
  simp only [run,he,List.ofFn_get]

def aim (u : Level → ℝ) : Bank := exp (row u)

/-- One real word at all levels. The open tolerance covers every
area perturbation, including mutually correlated timing errors. -/
theorem finite (u : Level → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (n : ℕ) (a : Fin n → Bool) (t : Fin n → ℝ) (η : ℝ), 0 < η ∧
      ∀ r : Fin n → ℝ, ‖r-t‖ < η → ∀ i, Close (run a r i) (aim u i) b := by
  have h : aim u ∈ closure (words : Set Bank) := by
    change aim u ∈ limit
    simpa [aim] using (profile u).rotations 1
  obtain ⟨U,hu,hc⟩ := Metric.mem_closure_iff.mp h (b/2) (by positivity)
  obtain ⟨n,a,t,rfl⟩ := parse hu
  obtain ⟨η,hη,hh⟩ := Metric.continuousAt_iff.mp (continuous a).continuousAt (b/2) (by positivity)
  refine ⟨n,a,t,η,hη,?_⟩
  intro r hr i
  have hd : ‖run a r - aim u‖ ≤ b := by
    rw [← dist_eq_norm]
    have hrt := hh (show dist r t < η by rwa [dist_eq_norm])
    rw [dist_comm] at hc
    exact (dist_triangle _ (run a t) _).trans (by linarith)
  have he (v : Bank) (hv : v ∈ unitary Bank) : v i ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact congrFun (Unitary.mem_iff.mp hv).1 i
  have ha : aim u ∈ unitary Bank := by
    simpa [aim] using TangentControls.pure (profile u).skew 1
  exact ⟨he _ (rotations _ _),he _ ha,(pi_norm_le_iff_of_nonneg hb.le).mp hd i⟩

theorem on_level (u : Level → ℝ) (i : Level) : aim u i = exp (u i • x) := by
  letI : NormedAlgebra ℚ Spin := NormedAlgebra.restrictScalars ℚ ℂ _
  exact Pi.coe_exp _ _

#print axioms profile
#print axioms continuous
#print axioms rotations
#print axioms parse
#print axioms finite
#print axioms on_level
