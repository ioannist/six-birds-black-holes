import SixBirdsBH.Closure.Smoothness.HeldReturn
import SixBirdsBH.Closure.Smoothness.HeldOscillator

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Heisenberg equations of the *one* compensated pass. The first
pair is the further travelling signal. The other four coordinates
are the first and second material pointers. -/
def shear (x p q r a b : ℝ) :=
  ((x+a,p-q), (q,r-x-a/2),(a,b-p+q/2))

/-- Fourier rotation, second gain, difference port and final
rescaling, all acting only on the two pointers. -/
def decode (v : (ℝ × ℝ) × (ℝ × ℝ)) :=
  let u := (-v.1.2,v.1.1)
  let w := (v.2.1 / 2,2*v.2.2)
  (Real.sqrt 2*((u.1-w.1)/Real.sqrt 2),
    ((u.2-w.2)/Real.sqrt 2)/Real.sqrt 2)

theorem one_pass (x p q r a b : ℝ) :
    let v := shear x p q r a b
    v.1 = (x+a,p-q) ∧ decode v.2 = (x-r,p-b) := by
  intro v
  refine ⟨rfl,?_⟩
  ext <;> simp only [v,shear,decode] <;> field_simp <;>
    norm_num [Real.sq_sqrt] <;> ring

abbrev Rail := Option Unit × Qubit × Qubit
open Sectors
open scoped ComplexOrder

/-- Side data include the actual formation purification. The
first marginal is the original diary after tracing its own Ref. -/
def formation : Side Unit R ≃ Qubit × R where
  toFun x := (x.2 (), x.1)
  invFun u := (u.2, fun _ => u.1)
  left_inv _ := rfl
  right_inv _ := rfl

def cells (σ : Density (Side Unit R)) : Option Unit → Density Qubit
  | none => (bellDensity Qubit).marginalRight
  | some _ => (σ.reindex formation).marginalRight

theorem on_pair {e : Occ Unit → G} (he : Orthonormal ℂ e) (ρ : Density Qubit) :
    (∑ u : Qubit × Qubit, moment e u.1 u.2 ρ.matrix) = 4 := by
  have ht := congrArg Complex.re ρ.trace_one
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Complex.add_re,Complex.one_re] at ht
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,ordinary he]
  linarith

theorem four_rails {e : Occ Unit → G} (he : Orthonormal ℂ e)
    (σ : Density (Side Unit R)) :
    (∑ i : Rail, moment e i.2.1 i.2.2 (cells σ i.1).matrix) = 8 := by
  rw [Fintype.sum_prod_type]
  have h (i : Option Unit) := on_pair he (cells σ i)
  simp_rw [h]
  norm_num

def strength (N : ℝ) := 2*N + 8
def price : ℝ := (1/64000)/64
def squeeze (N : ℝ) := dial price (Real.sqrt (8 * strength N))

theorem tuned (N : ℝ) :
    0 < squeeze N ∧ squeeze N * Real.sqrt (8 * strength N) ≤ price ∧
    squeeze N < 1 := by
  have h : 0 < price := by norm_num [price]
  exact ⟨dial_pos h _,dial_cost h.le _,(dial_le h.le _).trans_lt (by norm_num [price])⟩

/-- The gradients can be correlated both within each pair
and across banks. The tensor-product norm is used only across
the independent warm and source inputs. -/
theorem noise_table {e : Occ Unit → G} (he : Orthonormal ℂ e)
    (ρ : Option Unit → Density Qubit) (z : Rail → H) (p : Rail → K)
    (N : ℝ)
    (hN : (∑ i : Rail, ‖p i‖ ^ 2) ≤ strength N)
    (hz : ∀ i, ‖z i‖^2 =
      moment e i.2.1 i.2.2 (ρ i.1).matrix * ‖p i‖^2) :
    ‖squeeze N • ∑ i, z i‖ ≤ price := by
  let m (i : Rail) := moment e i.2.1 i.2.2 (ρ i.1).matrix
  have hm (i : Rail) : 0 ≤ m i := by
    unfold m
    rw [ordinary he]
    exact add_nonneg (Complex.nonneg_iff.mp
      (show 0 ≤ (ρ i.1).matrix i.2.1 i.2.1 from (ρ i.1).positive.diag_nonneg)).1 (by norm_num)
  have heq (i : Rail) : ‖z i‖ = Real.sqrt (m i) * ‖p i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (hm i),hz]
  have hs : ‖∑ i, z i‖ ≤ Real.sqrt (8 * strength N) := by
    refine (norm_sum_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
    simp_rw [heq]
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (m i)) (fun i => ‖p i‖)).trans
    simp_rw [Real.sq_sqrt (hm _)]
    unfold m
    have hh : (∑ i : Rail, moment e i.2.1 i.2.2 (ρ i.1).matrix) = 8 := by
      rw [Fintype.sum_prod_type]
      simp_rw [fun i => on_pair he (ρ i)]
      norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left hN (by norm_num)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (tuned N).1]
  exact (mul_le_mul_of_nonneg_left hs (tuned N).1.le).trans (tuned N).2.1

theorem noise {e : Occ Unit → G} (he : Orthonormal ℂ e)
    (σ : Density (Side Unit R)) (z : Rail → H) (p : Rail → K)
    (N : ℝ)
    (hN : (∑ i : Rail, ‖p i‖ ^ 2) ≤ strength N)
    (hz : ∀ i, ‖z i‖^2 =
      moment e i.2.1 i.2.2 (cells σ i.1).matrix * ‖p i‖^2) :
    ‖squeeze N • ∑ i, z i‖ ≤ price := by
  exact noise_table he (cells σ) z p N hN hz

#print axioms noise_table
#print axioms shear
#print axioms decode
#print axioms one_pass
#print axioms formation
#print axioms cells
#print axioms on_pair
#print axioms four_rails
#print axioms strength
#print axioms price
#print axioms squeeze
#print axioms tuned
#print axioms noise
end SixBirdsBH.Closure.Smoothness.JTCollector
