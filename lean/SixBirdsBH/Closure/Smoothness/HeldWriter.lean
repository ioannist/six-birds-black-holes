import SixBirdsBH.Closure.Smoothness.HeldNoise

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

/-- The measured second moments of the two B rows on the actual prefix.
The same epsilon prices displacement and the translated row. -/
def epsilon (d B : ℝ) := Real.sqrt (dial (d^2) (3*|B|))

theorem epsilon_pos (hd : 0 < d) (B : ℝ) : 0 < epsilon d B :=
  Real.sqrt_pos.mpr (dial_pos (by positivity) _)

theorem write_cost (hd : 0 < d) (B : ℝ) :
    Real.sqrt (3*epsilon d B^2*B) ≤ d ∧ Real.sqrt (epsilon d B^2*B) ≤ d := by
  have he : epsilon d B ^ 2 = dial (d^2) (3*|B|) :=
    Real.sq_sqrt (dial_pos (sq_pos_of_pos hd) _).le
  have hh := dial_cost (sq_nonneg d) (3*|B|)
  rw [← he] at hh
  have ha := mul_le_mul_of_nonneg_left (le_abs_self B) (sq_nonneg (epsilon d B))
  have hb := mul_nonneg (sq_nonneg (epsilon d B)) (abs_nonneg B)
  constructor <;> apply Real.sqrt_le_iff.mpr <;> exact ⟨hd.le,by linarith⟩

/-- Two local control dispersions and the RMS gain of the combined row.
A common variance suffices for all pieces of both strokes. -/
def spread (d a b c : ℝ) := dial (d^2) (|a|+|b|+|c|)

theorem spread_pos (hd : 0 < d) (a b c : ℝ) : 0 < spread d a b c :=
  dial_pos (by positivity) _

theorem writer_fan (hd : 0 < d) (a b c : ℝ) :
    let τ := spread d a b c
    Real.sqrt (τ*a) ≤ d ∧ Real.sqrt (τ*b) ≤ d ∧ Real.sqrt (τ*c) ≤ d := by
  let v := |a|+|b|+|c|
  have h (x : ℝ) (hx : x ≤ v) : Real.sqrt (spread d a b c * x) ≤ d :=
    Real.sqrt_le_iff.mpr ⟨hd.le,
      (mul_le_mul_of_nonneg_left hx (spread_pos hd a b c).le).trans (dial_cost (sq_nonneg d) v)⟩
  dsimp only
  exact ⟨h _ (by unfold v; linarith [le_abs_self a,abs_nonneg b,abs_nonneg c]),
    h _ (by unfold v; linarith [le_abs_self b,abs_nonneg a,abs_nonneg c]),
    h _ (by unfold v; linarith [le_abs_self c,abs_nonneg b,abs_nonneg a])⟩

/-- Linear Heisenberg error and full-state error can have different gains.
Use this both for finite profile calibration and for outgoing replacement. -/
def precision (d a b : ℝ) := dial d (|a|+|b|)

theorem precise (hd : 0 < d) (a b : ℝ) :
    0 < precision d a b ∧ precision d a b * a ≤ d ∧ precision d a b * b ≤ d := by
  have hv : 0 < precision d a b := dial_pos hd _
  have h (x : ℝ) (hx : x ≤ |a|+|b|) : precision d a b * x ≤ d :=
    (mul_le_mul_of_nonneg_left hx hv.le).trans (dial_cost hd.le _)
  exact ⟨hv, h a (by linarith [le_abs_self a,abs_nonneg b]),
    h b (by linarith [le_abs_self b,abs_nonneg a])⟩

theorem safe (hd : d ≤ 1/32) (s a b c e : ℝ) (hs : 0 ≤ s)
    (h : Real.sqrt s ≤ 2+a+b+c+e)
    (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) (he : e ≤ d) :
    s ≤ 5 := by
  have hu : Real.sqrt s ≤ 2 + 3/16 := by linarith
  nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]

#print axioms epsilon_pos
#print axioms write_cost
#print axioms spread_pos
#print axioms writer_fan
#print axioms precise
#print axioms safe
end SixBirdsBH.Closure.Smoothness.HeldDiary
