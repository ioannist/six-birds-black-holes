import SixBirdsBH.Replica.Gravitational.CenteredEditPrimary

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable (s : Setup) {f g : Action}
local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

def multiplier (φ : ℕ → ℝ → ℂ) : Action := fun d E _ => diagOf (φ d) E
def heat (z : ℕ → ℂ) := multiplier fun d => flow (z d)

theorem e_change (d : ℕ) (w : World) : ‖baseE s d w - refE s d‖ ≤ width s d w :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (eps_nn _))

theorem diagonal_meas {φ : ℕ → ℝ → ℂ} (h : ∀ d, Continuous (φ d))
    (v : Edited.Side) (d : ℕ) : Measurable (eval s (multiplier φ) v d) := by
  apply RecordKernel.entries
  intro i j
  change Measurable (fun w => diagOf (φ d) (Edited.level s v d w) i j)
  by_cases e : i = j
  · subst j
    simp only [diagOf,Matrix.diagonal_apply_eq]
    exact (h d).measurable.comp ((measurable_pi_apply i).comp (Edited.data s v d).1)
  simp [diagOf,Matrix.diagonal_apply_ne _ e]

theorem diagonal_paid {φ : ℕ → ℝ → ℂ} (hf : ∀ d, Window (φ d) (band s) M) :
    Paid s (multiplier φ) (fun _ _ => 66*M + M*(1/(2*s.Φ))) := by
  have hh := s.hΦ
  have hm := (hf 0).nonneg
  have hl : 0 ≤ M*(1/(2*s.Φ)) := by positivity
  have hs (d : ℕ) (w : World) (hw : w.2 ∈ Icc 1 2) :
      ‖eval s (multiplier φ) .plus d w - eval s (multiplier φ) .dark d w‖ ≤
        M*(1/(2*s.Φ))*plusBohrEpsilon d := by
    have he : 0 ≤ plusBohrEpsilon d := by unfold plusBohrEpsilon; positivity
    have ha : ∀ i, |currentE s true d w i - darkBohrEnergy (baseE s d w) i| ≤
        1/(2*s.Φ)*plusBohrEpsilon d := by
      intro i
      have hu := Edited.one_shift (Edited.frame s d w) s.hΦ hw i
      exact (abs_of_nonneg hu.1).trans_le hu.2
    have ht := (hf d).diff (current_in s true hw) (current_in s false hw) (by positivity) ha
    rw [←mul_assoc] at ht
    exact ht
  refine ⟨diagonal_meas s (fun d => (hf d).cont),Price.const (by positivity),?_,
    fun d _ w hw => (hs d w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (eps_nonneg d))⟩
  intro d hd w hw p
  have h := (hf d).dark (base_in s hw) (ref_in s) (band_pos s).le (by omega)
    (width_nn s d w) (e_change s d w)
  cases p
  · exact h.weaken (width_nn s d w) (le_add_of_nonneg_right hl)
  exact h.split (by exact_mod_cast (show 1 ≤ d by omega)) (eps_width s d w) hl (hs d w hw)

theorem heat_paid {z : ℕ → ℂ} (hz : ∀ d, ‖z d‖ ≤ L) :
    Paid s (heat z) (fun _ _ => 66*flowCost (band s) L + flowCost (band s) L*(1/(2*s.Φ))) :=
  diagonal_paid s (fun d => flow_window (hz d) _)

theorem scalar_paid {z : ℕ → ℂ} (hz : ∀ d, ‖z d‖ ≤ L) :
    Paid s (multiplier (fun d _ => z d)) (fun _ _ => 66*L+L*(1/(2*s.Φ))) :=
  diagonal_paid s (fun d => Window.constant (hz d) _)

theorem energy_covered : Covered s (multiplier (fun _ => Complex.ofReal)) :=
  ⟨_,diagonal_paid s (fun _ => Window.linear (band_pos s).le)⟩

#print axioms multiplier
#print axioms heat
#print axioms e_change
#print axioms diagonal_meas
#print axioms diagonal_paid
#print axioms heat_paid
#print axioms scalar_paid
#print axioms energy_covered
end SixBirdsBH.Replica.Gravitational.CenteredEdit
