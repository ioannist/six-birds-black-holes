import SixBirdsBH.Replica.Gravitational.WallFeatureCost

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
variable (hl : 0 < lam) (h₀ : 0 < b₀) (hB : 0 < B) (hb : b ∈ Icc b₀ B)

open SoftClock

variable {l a : ℝ}

def channelBill (h : 0 < l) (a : ℝ) (p : Channel) := probeCost h a / (p.2+1:ℝ)^4
def varianceBill (h : 0 < l) (a : ℝ) := ∫ p, channelBill h a p ∂channelLaw l a

theorem channelBill_int (h : 0 < l) (a : ℝ) : Integrable (channelBill h a) (channelLaw l a) := by
  let f (n : ℕ) := probeCost h a / (n+1:ℝ)^4
  have ht : Summable (fun n : ℕ => 1 / (n+1:ℝ)^4) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow (p := 4) |>.mpr (by decide))
  have hs : Summable f := by
    simpa [f,mul_div_assoc] using ht.mul_left (probeCost h a)
  have he : Integrable f Measure.count := integrable_count_iff.mpr hs.norm
  exact he.comp_snd (volume.restrict (Icc a (lengthCap l a)))

theorem channelBill_ae (h : 0 < l) (ha : 0 < a) (x y : ℝ) :
    ∀ᵐ p ∂(channelLaw l a), (probe l a x y p)^2 ≤ channelBill h a p := by
  have hh : ∀ᵐ p ∂(channelLaw l a), p.1 ∈ Icc a (lengthCap l a) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  exact hh.mono fun _ hp => probe_sq h ha hp x y

theorem varianceBill_nn (h : 0 < l) (ha : 0 < a) : 0 ≤ varianceBill h a :=
  integral_nonneg fun p => div_nonneg (probe_nn h ha) (by positivity)

theorem probe_fixed (h : 0 < l) (ha : 0 < a) (x y : ℝ) : Measurable (probe l a x y) :=
  by
    have hm := probe_meas (W := Channel) (u := fun _ => x) (v := fun _ => y)
      (p := id) h ha measurable_const measurable_const measurable_id
    exact hm

theorem probe_lp (h : 0 < l) (ha : 0 < a) (x y : ℝ) :
    MemLp (probe l a x y) 2 (channelLaw l a) := by
  have hm := (probe_fixed h ha x y).aestronglyMeasurable (μ := channelLaw l a)
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (channelBill_int h a).mono' (hm.pow 2) ?_
  filter_upwards [channelBill_ae h ha x y] with p hp
  exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le hp

def transferVector (h : 0 < l) (ha : 0 < a) (x y : ℝ) :=
  (probe_lp h ha x y).toLp (probe l a x y)

theorem transfer_inner (h : 0 < l) (ha : 0 < a) (x y u v : ℝ) :
    inner ℝ (transferVector h ha x y) (transferVector h ha u v) =
      ∫ p, probe l a x y p * probe l a u v p ∂channelLaw l a := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(probe_lp h ha x y).coeFn_toLp,(probe_lp h ha u v).coeFn_toLp]
    with p hp hq
  simp [transferVector,hp,hq,mul_comm]

theorem transfer_sq (h : 0 < l) (ha : 0 < a) (x y : ℝ) :
    ‖transferVector h ha x y‖^2 ≤ varianceBill h a := by
  rw [← real_inner_self_eq_norm_sq,transfer_inner]
  simp_rw [← sq]
  exact integral_mono_ae ((memLp_two_iff_integrable_sq
    (probe_fixed h ha x y).aestronglyMeasurable).mp (probe_lp h ha x y))
    (channelBill_int h a) (channelBill_ae h ha x y)

#print axioms channelBill
#print axioms varianceBill
#print axioms channelBill_int
#print axioms channelBill_ae
#print axioms varianceBill_nn
#print axioms probe_fixed
#print axioms probe_lp
#print axioms transferVector
#print axioms transfer_inner
#print axioms transfer_sq
end SixBirdsBH.Replica.Gravitational.WallInverse
