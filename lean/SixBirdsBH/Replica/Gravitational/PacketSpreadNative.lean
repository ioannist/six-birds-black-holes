import SixBirdsBH.Replica.Gravitational.PacketSpreadLaw

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

open CanonicalPacketFrame CanonicalPacketTilt BohrThermalEmissionContinuumReturn

def nativeBand (q : ℝ) : Band := ⟨wall q,isCompact_Icc⟩

def roots (q : ℝ) (M : ℕ) (i : Fin M) (x : ℝ) :=
  x^i.val * Real.exp ((-(M:ℝ)*bohrRawPotential q x)/2)

theorem roots_cont {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (M : ℕ) (i : Fin M) :
    Continuous (roots q M i) := by
  have hh := (bohr_raw_potential_contDiff_four h0 h1).continuous
  unfold roots
  fun_prop

theorem point_density (q : ℝ) (M : ℕ) (x : Fin M → ℝ) :
    (detAt (roots q M) x)^2 = tiltedDensity q M 0 x := by
  let R (i : Fin M) := Real.exp ((-(M:ℝ)*bohrRawPotential q (x i))/2)
  have he : Matrix.of (fun i j => roots q M i (x j)) =
      (Matrix.vandermonde x)ᵀ * diagonal R := by
    ext i j
    simp [roots, R, Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [detAt,he,det_mul,det_transpose,det_diagonal,mul_pow,← Finset.prod_pow,tiltedDensity]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  dsimp [R,tiltedWeight]
  rw [sq,← Real.exp_add,add_halves]
  simp [packetTest]

theorem whole_box (q : ℝ) (M : ℕ) :
    (nativeBand q).gas (roots q M) = nativeWallLaw q M := by
  rw [Band.gas,Band.Z,Band.joint_eq]
  simp_rw [point_density]
  rfl

def bound := ∑ j : Fin 8, (normalizer j)⁻¹
def radius := (1+bound)⁻¹

theorem bound_nn : 0 ≤ bound := Finset.sum_nonneg fun j _ => (inv_pos.2 (normalizer_positive j)).le

theorem radius_pos : 0 < radius := inv_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one bound_nn)

theorem radius_ok {s : ℝ} (hs : s ∈ ({-1,1} : Set ℝ)) : |s*radius| * bound ≤ 1 := by
  have he : |s| = 1 := by rcases hs with rfl|hs <;> simp_all
  rw [abs_mul,he,one_mul,abs_of_pos radius_pos,radius,inv_mul_le_iff₀
    (add_pos_of_pos_of_nonneg zero_lt_one bound_nn)]
  linarith

def test (q : ℝ) (j : Fin 8) (x : ℝ) := (amplitude j (max 0 (physicalEnergy q x)))^2

theorem test_cont (q : ℝ) (j : Fin 8) : Continuous (test q j) := by
  have hg : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  unfold test amplitude bump scaled physicalEnergy
  fun_prop

theorem test_range (q : ℝ) (j : Fin 8) (x : ℝ) : test q j x ∈ Icc 0 bound := by
  have hb (E : ℝ) : (bump j E)^2 ≤ 1 := by
    refine pow_le_one₀ (expNegInvGlue.nonneg _) ?_
    unfold bump expNegInvGlue
    split
    · norm_num
    · rename_i h
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (le_of_not_ge h)))
  refine ⟨sq_nonneg _,le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 8 => (normalizer i)⁻¹)
    (fun i _ => (inv_pos.2 (normalizer_positive i)).le) (Finset.mem_univ j))⟩
  change test q j x ≤ (normalizer j)⁻¹
  rw [test,amplitude,div_pow, Real.sq_sqrt (normalizer_positive j).le,← one_div]
  exact div_le_div_of_nonneg_right (hb _) (normalizer_positive j).le

def observed (q : ℝ) {M : ℕ} (j : Fin 8) (x : Fin M → ℝ) := ∑ i, test q j (x i)

theorem literal_packet (q : ℝ) {M : ℕ} (j : Fin 8) (x : Fin M → ℝ) :
    observed q j x = weights (N := 8) 1 ⟨M, fun i => max 0 (physicalEnergy q (x i))⟩ j := by
  simp [weights,observed,test]

#print axioms roots_cont
#print axioms point_density
#print axioms whole_box
#print axioms bound_nn
#print axioms radius_pos
#print axioms radius_ok
#print axioms test_cont
#print axioms test_range
#print axioms literal_packet
end SixBirdsBH.Replica.Gravitational.PacketSpread
