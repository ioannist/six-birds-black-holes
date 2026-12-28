import SixBirdsBH.Replica.Gravitational.QuenchedWords

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

variable (R : Reference D) {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}

variable (w z : List (Fin 2))

def sample (l : ℝ) (R : Reference D) (w z : List (Fin 2)) :=
  avg (prod (rawPair R) w * prod (clipped l R) z)

theorem one_change (hl : 0 < l) (i : Fin 2) :
    |sample l R (w++[i]) z - sample l R w (i::z)| ≤
      Real.sqrt (bound l z^2 * squaredHS (prod (rawPair R) w) *
        squaredHS (rawPair R i - clipped l R i)) := by
  have he : sample l R (w++[i]) z - sample l R w (i::z) =
      avg (prod (rawPair R) w * ((rawPair R i - clipped l R i) * prod (clipped l R) z)) := by
    rw [sample,sample,append]
    simp only [prod,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      sub_mul,mul_sub,mul_assoc,avg,trace_sub,Complex.sub_re,sub_div]
  rw [he]
  exact discrepancy _ _ _ (word_norm R z hl)

theorem mixed_limit (hl : 0 < l) (H : Frozen N p (mixed l) F) :
    Tendsto (fun j => sample l (slot H j) w z) atTop (𝓝 (target (mixed l) (w++z))) := by
  induction z generalizing w with
  | nil => simpa [sample,prod] using initial H w
  | cons i z ih =>
    have hh := ((((word_cost w H).const_mul ((bound l z)^2)).mul
      (clip_cost hl H i)).sqrt)
    rw [mul_zero,Real.sqrt_zero] at hh
    have hc : Tendsto (fun j => sample l (slot H j) (w++[i]) z - sample l (slot H j) w (i::z))
        atTop (𝓝 0) := by
      exact squeeze_zero_norm (fun j => by
        rw [Real.norm_eq_abs];exact one_change (slot H j) w z hl i) hh
    have he := (ih (w++[i])).sub hc
    simpa only [List.append_assoc,List.singleton_append,sub_sub_cancel,sub_zero] using he

theorem clip_limit (hl : 0 < l) (H : Frozen N p (mixed l) F) :
    Tendsto (fun j => avg (prod (clipped l (slot H j)) w)) atTop
      (𝓝 (target (mixed l) w)) := by
  simpa [sample,prod] using mixed_limit [] w hl H

#print axioms one_change
#print axioms mixed_limit
#print axioms clip_limit
end SixBirdsBH.Replica.Gravitational.Quenched
