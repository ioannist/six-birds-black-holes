import SixBirdsBH.Replica.Gravitational.WallWidthDecay

/-! Joint dyadic schedule, divisibility, interchange cell assignment, exact marginals,
and `Aligned` proof for the M3 occupied physical factory. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
set_option maxHeartbeats 650000

theorem pow_two_dvd_of_le {a b : ℕ} (h : (2 : ℕ) ^ a ≤ 2 ^ b) : 2 ^ a ∣ 2 ^ b := by
  have hab : a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
  exact Nat.pow_dvd_pow 2 hab

theorem slotsAt_eq_pow (c : ℝ) (d k : ℕ) :
    slotsAt c (2 ^ d) (2 ^ k) =
      2 ^ (k + ⌈c * (⌈12 * Real.log ((2 ^ d : ℕ) : ℝ) /
        Real.log (Real.log ((2 ^ d : ℕ) : ℝ))⌉₊ : ℝ) / Real.log 2⌉₊) := by
  unfold slotsAt
  rw [pow_add]

theorem dyadic_stages_dvd {c : ℝ} (hc : 0 < c) {d k : ℕ → ℕ}
    (hd : Tendsto (fun i => (2 ^ d i : ℕ)) atTop atTop)
    (hk : ∀ᶠ i in atTop, (1 : ℝ) ≤ (2 ^ k i : ℕ) ∧ ((2 ^ k i : ℕ) : ℝ) ≤ Real.log (2 ^ d i)) :
    ∀ᶠ i in atTop,
      0 < slotsAt c (2 ^ d i) (2 ^ k i) ∧
      2 ^ k i ∣ 2 ^ d i ∧
      slotsAt c (2 ^ d i) (2 ^ k i) ∣ 2 ^ d i ∧
      2 ^ k i ∣ slotsAt c (2 ^ d i) (2 ^ k i) := by
  have hst : Stages c (fun i => 2 ^ d i) (fun i => 2 ^ k i)
      (fun i => slotsAt c (2 ^ d i) (2 ^ k i)) (fun i => CellsAt c (2 ^ d i) (2 ^ k i)) :=
    actual_stages c (by
      filter_upwards [hk] with i hi
      exact ⟨hi.1, by simpa using hi.2⟩)
  have hroom := Stages.room hst hd hc
  filter_upwards [hroom, hk] with i hr _
  rcases hr with ⟨hjpos, hjd, hcd⟩
  have hJ₀_le_J : (2 ^ k i : ℕ) ≤ slotsAt c (2 ^ d i) (2 ^ k i) := by
    unfold slotsAt
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hJ₀_le_D : (2 ^ k i : ℕ) ≤ 2 ^ d i := hJ₀_le_J.trans hjd
  have hJ_pow : ∃ m, slotsAt c (2 ^ d i) (2 ^ k i) = 2 ^ m :=
    ⟨_, slotsAt_eq_pow c (d i) (k i)⟩
  rcases hJ_pow with ⟨m, hm⟩
  refine ⟨hjpos, pow_two_dvd_of_le hJ₀_le_D, ?_, ?_⟩
  · rw [hm]
    exact pow_two_dvd_of_le (hm ▸ hjd)
  · rw [hm]
    exact pow_two_dvd_of_le (hm ▸ hJ₀_le_J)

/-- Joint old/new cell coordinate in `CellsAt` order: `(oldCell (perm⁻¹ i), newCell i)`. -/
def jointSlot (D J₀ J : ℕ) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (i : Fin D) : Fin J₀ × Fin J :=
  if h : 0 < D ∧ J₀ ∣ D ∧ J ∣ D then
    (⟨(perm.symm i).val / (D / J₀), by
        have hq : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd h.1 h.2.1) hJ₀
        rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_div_cancel' h.2.1]
        exact (perm.symm i).isLt⟩,
     ⟨i.val / (D / J), by
        have hq : 0 < D / J := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2) hJ
        rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_div_cancel' h.2.2]
        exact i.isLt⟩)
  else
    (⟨0, hJ₀⟩, ⟨0, hJ⟩)

theorem jointSlot_oldCoord {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (i : Fin D) :
    (jointSlot D J₀ J hJ₀ hJ perm i).1.val = (perm.symm i).val / (D / J₀) := by
  simp [jointSlot, hD, hJ₀D, hJD]

theorem jointSlot_newCoord {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (i : Fin D) :
    (jointSlot D J₀ J hJ₀ hJ perm i).2.val = newSlot J i := by
  simp [jointSlot, hD, hJ₀D, hJD, newSlot]

theorem jointSlot_aligned {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) :
    Aligned (rankEquiv (jointSlot D J₀ J hJ₀ hJ perm)) J := by
  intro u i r
  have hi : jointSlot D J₀ J hJ₀ hJ perm (rankEquiv (jointSlot D J₀ J hJ₀ hJ perm) ⟨u, i⟩) = u :=
    i.property
  have hr : jointSlot D J₀ J hJ₀ hJ perm (rankEquiv (jointSlot D J₀ J hJ₀ hJ perm) ⟨u, r⟩) = u :=
    r.property
  have hi' := congrArg (fun p : Fin J₀ × Fin J => p.2.val) hi
  have hr' := congrArg (fun p : Fin J₀ × Fin J => p.2.val) hr
  dsimp only at hi' hr'
  rw [jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD] at hi' hr'
  exact hi'.trans hr'.symm

theorem jointSlot_iff_cells {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (i : Fin D)
    (a : Fin J₀) (b : Fin J) :
    jointSlot D J₀ J hJ₀ hJ perm i = (a, b) ↔
      (perm.symm i).val / (D / J₀) = a.val ∧ i.val / (D / J) = b.val := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have ha := congrArg (fun p : Fin J₀ × Fin J => p.1.val) h
      dsimp only at ha
      rwa [jointSlot_oldCoord hD hJ₀ hJ hJ₀D hJD] at ha
    · have hb := congrArg (fun p : Fin J₀ × Fin J => p.2.val) h
      dsimp only at hb
      rwa [jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD] at hb
  · rintro ⟨ha, hb⟩
    ext
    · rw [jointSlot_oldCoord hD hJ₀ hJ hJ₀D hJD]; exact ha
    · rw [jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD]; exact hb

theorem jointSlot_in_oldBlock {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (a : Fin J₀) (b : Fin J)
    (p : FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (a, b)) :
    (perm.symm p.1).val / (D / J₀) = a.val :=
  ((jointSlot_iff_cells hD hJ₀ hJ hJ₀D hJD perm p.1 a b).mp p.2).1

theorem card_fibreOf_sum {D : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (s : Fin D → C) :
    ∑ u : C, Fintype.card (FibreOf s u) = D := by
  have he : Fintype.card (Σ u, FibreOf s u) = D := by
    simpa using Fintype.card_congr (rankEquiv s)
  simpa [Fintype.card_sigma] using he

private theorem card_div_fiber (D K : ℕ) (hD : 0 < D) (hK : 0 < K) (hKD : K ∣ D) (c : Fin K) :
    Fintype.card {i : Fin D // i.val / (D / K) = c.val} = D / K := by
  let q := D / K
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hD hKD) hK
  have hKq : K * q = D := Nat.mul_div_cancel' hKD
  let e : {i : Fin D // i.val / q = c.val} ≃ Fin q :=
    { toFun := fun i => ⟨i.1.val % q, Nat.mod_lt _ hq⟩
      invFun := fun r => ⟨⟨c.val * q + r.val, by
        have hc1 : c.val + 1 ≤ K := c.isLt
        have hmul : (c.val + 1) * q ≤ K * q := Nat.mul_le_mul_right q hc1
        rw [hKq] at hmul
        nlinarith [r.isLt]⟩, by
          show (c.val * q + r.val) / q = c.val
          rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply Fin.ext
        dsimp
        have hdiv : i.1.val / q = c.val := i.2
        have hm := Nat.div_add_mod i.1.val q
        rw [hdiv, mul_comm] at hm
        exact hm
      right_inv := fun r => by
        apply Fin.ext
        dsimp
        rw [Nat.mul_add_mod_of_lt r.isLt] }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem card_new_marginal {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (b : Fin J) :
    ∑ a : Fin J₀, Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (a, b)) = D / J := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let e : (Σ a : Fin J₀, FibreOf s (a, b)) ≃ {i : Fin D // i.val / (D / J) = b.val} :=
    { toFun := fun ⟨a, i, hi⟩ => ⟨i, ((jointSlot_iff_cells hD hJ₀ hJ hJ₀D hJD perm i a b).mp hi).2⟩
      invFun := fun ⟨i, hi⟩ =>
        ⟨(s i).1, ⟨i, by
          ext
          · rfl
          · rw [jointSlot_newCoord hD hJ₀ hJ hJ₀D hJD]; exact hi⟩⟩
      left_inv := fun ⟨a, i, hi⟩ => by
        have ha : (s i).1 = a := congrArg Prod.fst hi
        subst ha
        rfl
      right_inv := fun ⟨i, _⟩ => rfl }
  calc ∑ a : Fin J₀, Fintype.card (FibreOf s (a, b))
      = Fintype.card (Σ a : Fin J₀, FibreOf s (a, b)) := (Fintype.card_sigma).symm
    _ = Fintype.card {i : Fin D // i.val / (D / J) = b.val} := Fintype.card_congr e
    _ = D / J := card_div_fiber D J hD hJ hJD b

theorem card_old_marginal {D J₀ J : ℕ} (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (hJ₀D : J₀ ∣ D) (hJD : J ∣ D) (perm : Equiv.Perm (Fin D)) (a : Fin J₀) :
    ∑ b : Fin J, Fintype.card (FibreOf (jointSlot D J₀ J hJ₀ hJ perm) (a, b)) = D / J₀ := by
  let s := jointSlot D J₀ J hJ₀ hJ perm
  let e : (Σ b : Fin J, FibreOf s (a, b)) ≃ {j : Fin D // j.val / (D / J₀) = a.val} :=
    { toFun := fun ⟨b, i, hi⟩ =>
        ⟨perm.symm i, ((jointSlot_iff_cells hD hJ₀ hJ hJ₀D hJD perm i a b).mp hi).1⟩
      invFun := fun ⟨j, hj⟩ =>
        ⟨(s (perm j)).2, ⟨perm j, by
          ext
          · rw [jointSlot_oldCoord hD hJ₀ hJ hJ₀D hJD, Equiv.symm_apply_apply]; exact hj
          · rfl⟩⟩
      left_inv := fun ⟨b, i, hi⟩ => by
        have hb : (s (perm (perm.symm i))).2 = b := by
          rw [Equiv.apply_symm_apply]; exact congrArg Prod.snd hi
        cases hb
        ext
        · rfl
        · simp [Equiv.apply_symm_apply]
      right_inv := fun ⟨j, _⟩ => by simp }
  calc ∑ b : Fin J, Fintype.card (FibreOf s (a, b))
      = Fintype.card (Σ b : Fin J, FibreOf s (a, b)) := (Fintype.card_sigma).symm
    _ = Fintype.card {j : Fin D // j.val / (D / J₀) = a.val} := Fintype.card_congr e
    _ = D / J₀ := card_div_fiber D J₀ hD hJ₀ hJ₀D a

#print axioms pow_two_dvd_of_le
#print axioms slotsAt_eq_pow
#print axioms dyadic_stages_dvd
#print axioms jointSlot
#print axioms jointSlot_oldCoord
#print axioms jointSlot_newCoord
#print axioms jointSlot_aligned
#print axioms jointSlot_iff_cells
#print axioms jointSlot_in_oldBlock
#print axioms card_fibreOf_sum
#print axioms card_new_marginal
#print axioms card_old_marginal
end SixBirdsBH.Replica.Gravitational.WallFactory
