import SixBirdsBH.Closure.Smoothness.CalibratedPulses

/-! Local finite operations in the observed-output telescope. Each
scalar is the expectation of the same future test at the indicated
replacement. Use one positive allowance across the entire installed
calendar, and identity steps for unused slots. -/
noncomputable section
open scoped InnerProductSpace Topology
namespace SixBirdsBH.Closure.Smoothness.ReadoutReplacements
open Filter CalibratedPulses
set_option maxHeartbeats 1300000

def share (N : ℕ) (u : ℝ) := u/((N:ℝ)+1)
def tolerance (b M : ℝ) := b/(2*(M+1))

theorem allocate (N : ℕ) {u : ℝ} (hu : 0 < u) (hs : u ≤ 1) :
    0 < share N u ∧ share N u ≤ 1 ∧ N*share N u ≤ u := by
  unfold share
  refine ⟨by positivity, (div_le_self hu.le (by linarith)).trans hs,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem simultaneous {I : Type} [Fintype I] (cap : I → ℝ)
    (hc : ∀ i, 0 < cap i) (N : ℕ) {B : ℝ} (hb : 0 < B) :
    ∃ u : ℝ, 0 < u ∧ u ≤ B ∧ u ≤ 1 ∧ ∀ i, share N u < cap i := by
  classical
  let S := insert B (insert 1 (Finset.univ.image cap))
  have hs : S.Nonempty := ⟨B,Finset.mem_insert_self _ _⟩
  let m := S.min' hs
  have hm : 0 < m := by
    have hm : m ∈ S := Finset.min'_mem _ _
    simp only [S,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hm
    rcases hm with he|he|⟨i,hi⟩
    · exact he.symm ▸ hb
    · rw [he]; norm_num
    · rw [← hi]; exact hc _
  have lt (x : ℝ) (hx : x ∈ S) : m/2 < x :=
    lt_of_lt_of_le (by linarith : m/2 < m) (Finset.min'_le S x hx)
  refine ⟨m/2, by positivity, (lt B (by simp [S])).le, (lt 1 (by simp [S])).le, ?_⟩
  intro i
  exact lt_of_le_of_lt (div_le_self (by positivity : 0 ≤ m/2) (by linarith : 1 ≤ (N:ℝ)+1))
    (lt (cap i) (by simp [S]))

theorem phase_allowance {M t b : ℝ} (hM : 0 ≤ M)
    (ht : |t| ≤ tolerance b M) : ∀ a : ℝ, |a| ≤ M → |a| * |t| ≤ b/2 := by
  intro a ha
  have h := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).mp ht
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg t),abs_nonneg t]

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype J] [DecidableEq J]

def read (T : H →L[ℂ] H) (x : H) := (⟪x,T x⟫_ℂ).re
theorem read_bound (T : H →L[ℂ] H) (x : H) (hT : ‖T‖ ≤ 1) (hx : ‖x‖ = 1) :
    |read T x| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm x (T x)).trans
  rw [hx,one_mul]
  simpa [hx] using (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))

omit [DecidableEq J] in
theorem rotated_loss (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (v : J → H) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
    (hn : ∑ j, ‖v j‖ ^ 2 = 1) {b : ℝ} (hb : 0 ≤ b)
    (a : J → ℝ) (ha : ∀ j, ‖phase (a j)-1‖ ≤ b) :
    |read T (packet (fun j => phase (a j)) v) - read T (packet (fun _ => 1) v)| ≤ 2*b := by
  classical
  exact test_loss T hT _ _ (rotated _ _ ho hn (fun i => phase_one _))
    (rotated _ _ ho hn (fun _ => norm_one)) (deviation _ _ ho hn hb ha)

/-- Restricting the field to a finite occupation bank gives these
replacements. The spectral components include the old gate phases and
all references, so the shifts below are the *relative* phases only. -/
inductive Step (b : ℝ) : ℝ → ℝ → Prop where
  | idle (x : ℝ) : Step b x x
  | faithful (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      Step b (mixture (CalibratedPulses.flip b) (read T x) (read T y)) (read T x)
  | isolated (H J : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]
      (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
      (v : J → H) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
      (hn : ∑ j, ‖v j‖ ^ 2 = 1) (a : J → ℝ) (M t : ℝ)
      (hM : 0 ≤ M) (ha : ∀ j, |a j| ≤ M) (ht : |t| ≤ tolerance b M) :
      Step b (read T (packet (fun j => phase (a j*t)) v)) (read T (packet (fun _ => 1) v))
  | select (H J : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]
      (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
      (v : J → H) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
      (hn : ∑ j, ‖v j‖ ^ 2 = 1) (n : J → ℕ) (s : J → Bool) (k : ℕ) :
      Step b (read T (packet (fun j => phase (residual (n j) k b (s j))) v))
        (read T (packet (fun _ => 1) v))

theorem step {b x y : ℝ} (hb : 0 < b) (hu : b ≤ 1) (h : Step b x y) :
    |x-y| ≤ 2*b := by
  cases h with
  | idle => simp [hb.le]
  | faithful H T hT v w hv hw =>
    exact copy _ _ _ _ (read_bound T v hT hv) (read_bound T w hT hw)
      (thermal hb hu).1.le (by unfold CalibratedPulses.flip; linarith)
  | isolated H J T hT v ho hn a M t hM ha ht =>
    exact rotated_loss T hT v ho hn hb.le (fun j => a j*t)
      (fun j => timing (phase_allowance hM ht _ (ha j)) hu)
  | select H J T hT v ho hn n s k =>
    exact rotated_loss T hT v ho hn hb.le (fun j => residual (n j) k b (s j))
      (fun j => every_selector _ _ _ hb hu)

def Run (N : ℕ) (u x y : ℝ) : Prop :=
  ∃ w : ℕ → ℝ, w 0 = x ∧ w N = y ∧ ∀ i < N, Step (share N u) (w i) (w (i+1))

theorem run {N : ℕ} {u x y : ℝ} (hu : 0 < u) (hs : u ≤ 1) (h : Run N u x y) :
    x-y ≤ 2*u := by
  obtain ⟨w,rfl,rfl,hw⟩ := h
  obtain ⟨hp,hq,hr⟩ := allocate N hu hs
  have hh (i : ℕ) (hi : i ≤ N) : w 0 - w i ≤ 2 * i * share N u := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),(abs_le.mp (step hp hq (hw i hi))).2]
  linarith [hh N le_rfl]

/-- At fixed installed settings, exhaust the occupation cutoff.
The limiting charge is independent of the number of sectors. -/
def Exhausted (N : ℕ) (u x y : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y) ∧
    ∀ᶠ i in atTop, Run N u (a i) (b i)

theorem exhausted {N : ℕ} {u x y : ℝ} (hu : 0 < u) (hs : u ≤ 1) (h : Exhausted N u x y) :
    x-y ≤ 2*u := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  exact le_of_tendsto (ha.sub hb) (h.mono fun _ hr => run hu hs hr)

#print axioms allocate
#print axioms simultaneous
#print axioms phase_allowance
#print axioms read_bound
#print axioms rotated_loss
#print axioms step
#print axioms run
#print axioms exhausted
end SixBirdsBH.Closure.Smoothness.ReadoutReplacements
