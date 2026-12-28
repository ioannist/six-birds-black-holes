import SixBirdsBH.Replica.Gravitational.WallRampRow

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

variable (hab : bohrRawRadius lam ≤ b) (hX : ∀ i, |X i| ≤ b)
  (hx : close hl X r) (hM : ceiling lam M) (hr : 0 ≤ r)

def traceRow (F : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y, F x y ∂prob hl
def pert (X : Fin D → ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) := delta hl X (F x)

include hab

theorem Kink.trace (h : Kink b K F) : Row b K (traceRow hl F) := by
  refine ⟨(on_q hl).cont h.cont,h.nn,?_,?_⟩
  · intro x hu
    rw [traceRow,←Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      ((q_band hl).mono fun y hv => h.size _ hu _ ((abs_le.mpr hv).trans hab))).trans_eq
      (by rw [probReal_univ,mul_one])
  · intro x hu x' hv
    rw [traceRow,traceRow,←integral_sub ((on_q hl).int (left h.cont _))
      ((on_q hl).int (left h.cont _)),←Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
      ((q_band hl).mono fun y hy => h.first _ ((abs_le.mpr hy).trans hab)
        _ hu _ hv)).trans_eq (by rw [probReal_univ,mul_one])

include hd hx hM hr hX

theorem Kink.perturb (h : Kink b K F) : Row b (K*toll lam M r D) (pert hl X F) := by
  have hn := (positive_cost hl).trans (cost_toll hl hd hx hM hr)
  refine ⟨delta_cont hl X h.cont,mul_nonneg h.nn hn,?_,?_⟩
  · intro x hu
    exact pay hl hd hx hM hr ⟨left h.cont _, h.nn,h.size _ hu,h.last _ hu⟩ hab hX
  · intro x hu x' hv
    rcases le_total x x' with ho|ho
    · exact h.ordered hl hd hab hX hx hM hr hu hv ho
    · rw [abs_sub_comm,abs_sub_comm x x']
      exact h.ordered hl hd hab hX hx hM hr hv hu ho

#print axioms traceRow
#print axioms pert
#print axioms Kink.trace
#print axioms Kink.perturb
end SixBirdsBH.Replica.Gravitational.WallInverse
