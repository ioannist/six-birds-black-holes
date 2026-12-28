import SixBirdsBH.Replica.Gravitational.ThermalUVMass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable {H : Type*} [MetricSpace H]
namespace Rates
variable (A : Rates) {V Z : Plane}

theorem step_absolute (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : ∀ s ∈ Icc 0 t, ∀ v ∈ Icc 0 u, |V (s,v)| ≤ M * Z (s,v)) :
    |A.step t u V| ≤ M * A.step t u Z := by
  have hh : A.step t u ((-M) • Z) ≤ A.step t u V := by
    refine A.step_mono ht hu (fun s hs v hv => ?_)
    rw [ContinuousMap.smul_apply,smul_eq_mul,neg_mul]
    exact (abs_le.mp (h s hs v hv)).1
  have hj : A.step t u V ≤ A.step t u (M • Z) :=
    A.step_mono ht hu (fun s hs v hv => (abs_le.mp (h s hs v hv)).2)
  rw [A.step_smul,neg_mul] at hh
  rw [A.step_smul] at hj
  exact abs_le.mpr ⟨hh,hj⟩

theorem domination (T : ℝ) (W : Writer H) {f : C(H,ℝ)} (hf : ∀ x, |f x| ≤ M)
    (k : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) (z : H) :
    |A.run T W f k ((t,z),u)| ≤ M * A.mass k (t,u) := by
  induction k generalizing t u z with
  | zero =>
    rw [run,ContinuousMap.coe_mk,A.mass_zero,abs_mul,abs_of_pos (A.stay_pos _ _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hf z) (A.stay_pos _ _).le
  | succ k ih =>
    rw [run,advance,ContinuousMap.coe_mk,A.mass_succ]
    exact A.step_absolute ht hu fun _ hs _ hv => ih hs.1 hv.1 _

theorem run_le (T : ℝ) (W : Writer H) {f : C(H,ℝ)} (hf : ∀ x, |f x| ≤ M)
    (k : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u) (z : H) :
    |A.run T W f k ((t,z),u)| ≤ M :=
  (A.domination T W hf k ht hu z).trans (mul_le_of_le_one_right
    ((abs_nonneg _).trans (hf z)) (A.mass_le k ht hu))

theorem run_one (T : ℝ) (W : Writer H) (k : ℕ) (t u : ℝ) (z : H) :
    A.run T W 1 k ((t,z),u) = A.mass k (t,u) := by
  induction k generalizing t u z with
  | zero => simp [run,A.mass_zero]
  | succ k ih =>
    have he : A.next T W k z u (A.run T W 1 k) = A.mass k := by
      ext ⟨s,v⟩
      exact ih s v _
    simp only [run,advance,ContinuousMap.coe_mk,he,A.mass_succ]

end Rates

#print axioms Rates.step_absolute
#print axioms Rates.domination
#print axioms Rates.run_le
#print axioms Rates.run_one
end SixBirdsBH.Replica.Gravitational.ThermalUV
