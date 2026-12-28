import SixBirdsBH.Replica.Gravitational.WallRampError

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

include hab

theorem Kink.population (h : Kink b A F) (k : Kink b B G) :
    |target hl F G| ≤ A*B := by
  rw [target,←Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const
    ((q_band hl).mono fun _ hz => price_mul
      ((h.trace hl hab).size _ ((abs_le.mpr hz).trans hab))
      ((k.trace hl hab).size _ ((abs_le.mpr hz).trans hab)))).trans_eq
        (by rw [probReal_univ,mul_one])

include hd hX

omit hab in
theorem Kink.observed (h : Kink b A F) (hu : |x| ≤ b) : |insideRow X F x| ≤ A :=
  sample_price hd fun i => h.size _ hu _ (hX i)

theorem Kink.difference (h : Kink b A F) (k : Kink b B G) (hu : |x| ≤ b) :
    |insideRow X F x * insideRow X G x - center hl F G x| ≤ 2*A*B*cost hl X := by
  have he : |insideRow X F x - traceRow hl F x| ≤ A*cost hl X :=
    transport hl hd hab hX (left h.cont _) h.nn (h.last _ hu)
  have hh : |insideRow X G x - traceRow hl G x| ≤ B*cost hl X :=
    transport hl hd hab hX (left k.cont _) k.nn (k.last _ hu)
  have ha := price_mul he (k.observed hd hX hu)
  have hb := price_mul ((h.trace hl hab).size _ hu) hh
  have hv := price_add ha hb
  unfold center
  rw [show insideRow X F x * insideRow X G x - traceRow hl F x * traceRow hl G x =
    (insideRow X F x - traceRow hl F x)*insideRow X G x +
      traceRow hl F x*(insideRow X G x-traceRow hl G x) by ring]
  exact hv.trans_eq (by ring)

theorem Kink.coarse (h : Kink b A F) (k : Kink b B G) :
    |shared X F G - target hl F G| ≤ 4*A*B*cost hl X := by
  have he : |shared X F G - sample X (center hl F G)| ≤ 2*A*B*cost hl X := by
    rw [shared,←sample_sub]
    exact sample_price hd fun i => h.difference hl hd hab hX k (hX i)
  have hj : Row b (2*A*B) (center hl F G) := (h.trace hl hab).mul (k.trace hl hab)
  have hk := transport hl hd hab hX hj.cont hj.nn hj.lip
  exact (abs_sub_le _ (sample X (center hl F G)) _).trans
    ((add_le_add he hk).trans_eq (by ring))

#print axioms Kink.population
#print axioms Kink.observed
#print axioms Kink.difference
#print axioms Kink.coarse
end SixBirdsBH.Replica.Gravitational.WallInverse
