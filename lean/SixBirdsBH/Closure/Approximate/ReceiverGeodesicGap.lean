import SixBirdsBH.Closure.Approximate.ReceiverChart

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {h : ℝ}

def geov (M h t : ℝ) := (efGeodesic M h t).1
def geor (M h t : ℝ) := (efGeodesic M h t).2

/-- On the EF observer, the radial deficit controls the outgoing label. -/
theorem deficit (hm : 0 < M) (ht : 0 ≤ t) (hu : t ≤ M/3) (h : ℝ) :
    2*M-geor M h t ≤ 3*t/2 := by
  let z := 1-3*t/(4*M)
  have hz : 0 < z := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hl : z ≤ 1 := sub_le_self _ (by positivity)
  have hq : z ≤ (efQ M t)^2 := by
    change z ≤ (z^((1:ℝ)/3))^2
    rw [← Real.rpow_natCast,← Real.rpow_mul hz.le]
    simpa using Real.rpow_le_rpow_of_exponent_ge hz hl
      (show (1:ℝ)/3*(↑(2:ℕ):ℝ) ≤ 1 by norm_num)
  have hp := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*M)
  have he : 2*M*z = 2*M-3*t/2 := by unfold z; field_simp; ring
  change 2*M-2*M*(efQ M t)^2 ≤ _
  linarith

theorem overtake (hm : 0 < M) (ht : 0 < t) (hu : t ≤ M/3)
    (hv : (6:ℝ)/13*t < geov M h t - h) (hr : geor M h t ≤ 2*M) :
    horizon M + efOutgoingNull M h t < incoming M h (geov M h t) := by
  let z := (h - 8*M - geov M h t)/(4*M) + geor M h t/(2*M) - 1
  have he : exp z ≤ 1 := Real.exp_le_one_iff.mpr (by
    unfold z
    have hz : (h-8*M-geov M h t)/(4*M) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith [(div_le_iff₀ (show 0 < 2*M by positivity)).mpr (by linarith : geor M h t ≤ 1*(2*M))])
  have hs : efOutgoingNull M h t ≤ 3*t :=
    (mul_le_of_le_one_right (by linarith : 0 ≤ 2*(2*M-geor M h t)) he).trans
      (by linarith [deficit hm ht.le hu h])
  have hh : 0 < horizon M := by linarith [(width hm).1]
  have hw := mul_le_mul_of_nonneg_left (add_one_le_exp ((geov M h t-h)/(4*M))) hh.le
  have eq : horizon M *((geov M h t-h)/(4*M)+1) =
      exp 2 * (geov M h t-h) + horizon M := by unfold horizon; field_simp
  rw [eq] at hw
  change horizon M + _ < horizon M * exp _
  nlinarith [mul_lt_mul_of_pos_right e2.1 (show 0 < geov M h t-h by linarith)]

theorem past (h : ℝ) (ht : 0 < t) (hu : t ≤ M/3)
    (hi : geov M h 0 = h)
    (hd : ∀ v ∈ Icc 0 (M/3), HasDerivAt (geov M h) (efGeodesicDeriv M v).1 v ∧
      6/13 < (efGeodesicDeriv M v).1) :
    6/13*t < geov M h t-h := by
  have he (v : ℝ) (hv : v ∈ Icc 0 t) := hd v ⟨hv.1,hv.2.trans hu⟩
  obtain ⟨c,hc,hv⟩ := exists_hasDerivAt_eq_slope (geov M h) (fun z => (efGeodesicDeriv M z).1)
    ht (fun x hx => (he x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (he x (Ioo_subset_Icc_self hx)).1)
  rw [hi,sub_zero] at hv
  exact (lt_div_iff₀ ht).mp ((he c (Ioo_subset_Icc_self hc)).2.trans_eq hv)

#print axioms deficit
#print axioms overtake
#print axioms past
end SixBirdsBH.Closure.Approximate.ReceiverClock
