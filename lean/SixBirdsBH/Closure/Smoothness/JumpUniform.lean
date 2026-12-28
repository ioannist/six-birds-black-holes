import SixBirdsBH.Closure.Smoothness.JumpPrice

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

variable {D a k E : ℝ} {b c : Block}

theorem four {f : Fin 4 → ℝ} (h : ∀ i, |f i| ≤ e) : |∑ i, f i| ≤ 4*e := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

/-- Both perspectives on a single branch. No positivity threshold
on the probability of the physical or the ideal record. -/
theorem uniform (hk : 1 ≤ k) (hu : 0 < u) :
    ∃ r : ℝ, 0 < r ∧ ∀ {b c : Block} {D a E : ℝ}, Prices b c D a k E →
      D ≤ r → a ≤ r → a*log (2+E) ≤ r →
      |b.vn-c.vn| ≤ u ∧ |b.re-c.re| ≤ u := by
  let v := u/(6+3*k)
  have hv : 0 < v := div_pos hu (by linarith)
  have vv : (6+3*k)*v = u := mul_div_cancel₀ _ (by linarith)
  obtain ⟨r,hr,hw,hc⟩ := modulus hv
  refine ⟨min v (r/2),lt_min hv (by linarith),?_⟩
  intro b c D a E h hD ha haE
  have hd : D ≤ r/2 := hD.trans (min_le_right _ _)
  have hat := h.tail.trans ha
  have ht := hat.trans (min_le_left _ _)
  have htr := hat.trans (min_le_right _ _)
  have hzero (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hr : x ≤ r) : |negMulLog x| ≤ v := by
    simpa using hw x hx 0 ⟨le_rfl,zero_le_one⟩ (by simp [abs_of_nonneg hx.1,hr])
  have ht' : b.t ∈ Icc (0:ℝ) 1 := ⟨b.tpos,b.subt.trans b.bounds.2⟩
  have hT : b.T ≤ v+k*(v+v+v) := by
    have hg := h.maximum.trans (gibbs ht' hk h.energy)
    have hm := (mul_le_mul_of_nonneg_right h.tail
      (log_nonneg (by linarith [h.energy] : (1:ℝ) ≤ 2+E))).trans
      (haE.trans (min_le_left _ _))
    have hz := (abs_le.mp (hzero _ ht' (by linarith))).2
    exact (sub_le_iff_le_add'.mp hg).trans
      (add_le_add hz (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht hm) hz)
        (by linarith)))
  have hb (i : Fin 4) : b.x i ∈ Icc (0:ℝ) 1 := ⟨b.pos i,(b.subx i).trans b.bounds.2⟩
  constructor
  · have hh := four (f:=fun i => negMulLog (b.x i)-negMulLog (c.x i)) fun i =>
      hw _ (hb i) _ ⟨c.pos i,(c.subx i).trans c.bounds.2⟩ (by linarith [h.coeff i])
    rw [Finset.sum_sub_distrib] at hh
    have hm := hw _ b.bounds _ c.bounds (by linarith [h.weight])
    unfold Block.vn
    rw [(Block.empty h.clean).2]
    rw [abs_le] at hh hm ⊢
    constructor <;> linarith [b.Tpos]
  · have hm := hc _ b.bounds _ c.bounds _ b.pur_mem _ c.pur_mem
      (by linarith [h.weight]) (by linarith [h.squares])
    rw [Block.exact (c:=c) (by rw [h.clean]; linarith [c.bounds.1])] at hm
    have hp : |b.re-clip (b.wt,b.pur)| ≤ 4*v+(v+k*(v+v+v)) := by
      by_cases good : 2*b.t ≤ b.wt
      · rw [Block.exact good,sub_self,abs_zero]
        nlinarith
      have hh := four (f:=fun i => negMulLog (b.x i)) fun i =>
        hzero _ (hb i) (by linarith [b.subx i])
      rw [abs_of_nonneg (sub_nonneg.mpr b.clipped.2)]
      apply (sub_le_self _ b.clipped.1).trans
      apply b.smaller.trans
      unfold Block.vn
      exact (sub_le_self _ (negMulLog_nonneg b.bounds.1 b.bounds.2)).trans
        (add_le_add (abs_le.mp hh).2 hT)
    exact (abs_sub_le _ (clip (b.wt,b.pur)) _).trans (by linarith)

#print axioms four
#print axioms uniform
end SixBirdsBH.Closure.Smoothness.GuardedJump
