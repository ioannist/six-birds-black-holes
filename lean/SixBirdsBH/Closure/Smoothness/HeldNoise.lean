import SixBirdsBH.Closure.Smoothness.HeldCalibration

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

/- Squared norm of the complete row of purified quadrature vectors. -/
variable {I K H : Type} [Fintype I] [Fintype K] [NormedAddCommGroup H] [NormedSpace ℝ H]

def mass (x : I → H) := ∑ i, ‖x i‖ ^ 2
def strength (S : I → K → ℝ) := ∑ j, ∑ i, (S i j)^2

omit [NormedSpace ℝ H] in
theorem nonneg (x : I → H) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem strength_nn (S : I → K → ℝ) : 0 ≤ strength S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem covariance (S : I → K → ℝ) (x : I → H) :
    (∑ j, ‖∑ i, S i j • x i‖ ^ 2) ≤ strength S * mass x := by
  rw [strength,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hi := norm_sum_le (Finset.univ : Finset I) (fun i => S i j • x i)
  simp only [norm_smul,Real.norm_eq_abs] at hi
  refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
  simpa only [sq_abs,mass] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun i => |S i j|) (fun i => ‖x i‖)

/-- The first noise choice uses the budget and safe moment alone.
The local fanout choice also sees the shell fixed afterwards. -/
def pointer (d : ℝ) := d^2 / 10
def fan (d a v : ℝ) := min (dial (pointer d) a) (dial (d^2/2) v)

theorem fan_pos (hd : 0 < d) (a v : ℝ) : 0 < fan d a v := by
  unfold fan pointer
  exact lt_min (dial_pos (by positivity) _) (dial_pos (by positivity) _)

theorem fan_cost (hd : 0 < d) (a v : ℝ) :
    fan d a v * a ≤ pointer d ∧ fan d a v * v ≤ d^2/2 := by
  have ha := fan_pos hd a v
  constructor
  · have hh : 0 ≤ pointer d := by unfold pointer; positivity
    rcases le_total 0 a with h|h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h).trans (dial_cost hh _)
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le h).trans hh
  · rcases le_total 0 v with h|h
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h).trans (dial_cost (by positivity) _)
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le h).trans (by positivity)

def noise (d v : ℝ) (S : I → K → ℝ) (x : I → H) :=
  pointer d * mass x + fan d (strength S) v * ∑ j, ‖∑ i, S i j • x i‖ ^ 2

theorem receive (hd : 0 < d) (v : ℝ) (S : I → K → ℝ) (x : I → H) (hx : mass x ≤ 5) :
    Real.sqrt (noise d v S x) ≤ d := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hd.le,?_⟩
  have hh : 0 ≤ pointer d := by unfold pointer; positivity
  unfold noise
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hx hh)
    (mul_le_mul_of_nonneg_left (covariance S x) (fan_pos hd (strength S) v).le))
  rw [← mul_assoc]
  apply le_trans (add_le_add (le_refl _) (mul_le_mul (fan_cost hd (strength S) v).1 hx
      (nonneg x) hh))
  unfold pointer
  exact le_of_eq (by ring)

#print axioms nonneg
#print axioms strength_nn
#print axioms covariance
#print axioms fan_pos
#print axioms fan_cost
#print axioms receive
end SixBirdsBH.Closure.Smoothness.HeldDiary
