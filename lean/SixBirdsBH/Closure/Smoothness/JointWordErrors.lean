import SixBirdsBH.Closure.Smoothness.CalibratedCommands
import SixBirdsBH.Closure.Smoothness.InstalledReadouts

/-! A physical substitution is evaluated on one actual joint
preparation, through a complete suffix. Compose by identifying the
whole intermediate ensemble and all its visible records. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.JointWordErrors
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Instruments
  CompleteSuffix CalibratedCommands NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords
set_option synthInstance.maxSize 1500
set_option maxHeartbeats 1500000

variable {C O : Type} [Fintype C] [Fintype O] [DecidableEq O] {N : ℕ} {u : ℝ}

def act {R I : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    (ρ : Density (R × I)) (U : CMatrix I I) :=
  let W := (1 : CMatrix R R) ⊗ₖ U
  W * ρ.matrix * Wᴴ

/-- At each call the current ideal prefix has already been inserted.
The complete future operation remains physical. Its input can include
every spent system and all preparation, dephasing and copy registers. -/
inductive Word (p : Accuracy) : ℕ → CQ C O → CQ C O → Prop
 | idle (X : CQ C O) : Word p 0 X X
 | pulse {R I K : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype K]
     (ρ : Density (R × I)) (M : Instrument (R × I) O C K)
     {U V : CMatrix I I} (h : Issued p U V) :
     Word p 1 (deliver M (act ρ U)) (deliver M (act ρ V))
 | thermal {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
     (X Y : Density I) (M : Instrument I O C K) :
     Word p 1 (deliver M (CompleteSuffix.mix (CalibratedPulses.flip p.b) X Y))
       (deliver M X.matrix)
 | thenDo {i j : ℕ} {X Y Z : CQ C O} (h : Word p i X Y) (g : Word p j Y Z) :
     Word p (i+j) X Z

theorem cost {X Y : CQ C O} {p : Accuracy} (h : Word p N X Y) :
    halfDistance X Y ≤ N*(6*p.b) := by
  induction h with
  | idle X =>
    have zero (Z : CMatrix O O) : traceNorm (Z-Z) = 0 := by
      obtain ⟨T,_,ht⟩ := SixBirdsBH.Replica.Scrambling.traceNorm_attained (Z-Z)
      rw [← ht,sub_self, Matrix.mul_zero, Matrix.trace_zero,Complex.zero_re]
    simp only [halfDistance,zero,Finset.sum_const_zero,mul_zero,Nat.cast_zero,zero_mul,le_refl]
  | pulse ρ M h =>
    simpa [act] using reference M ρ (CalibratedCommands.bound p h)
  | thermal X Y M =>
    have hd := (CalibratedPulses.thermal p.pos p.cap).1
    refine (faithful M X Y hd.le).trans ?_
    unfold CalibratedPulses.flip
    push_cast
    linarith [p.pos]
  | thenDo h g ih ig =>
    apply (triangle _ _ _).trans
    rw [Nat.cast_add,add_mul]
    exact add_le_add ih ig

def dial (N : ℕ) {u : ℝ} (hu : 0 < u) (hs : u ≤ 1) : Accuracy where
  b := share N u / 6
  pos := div_pos (allocate N hu hs).1 (by norm_num)
  cap := by linarith [(allocate N hu hs).2.1]

theorem budget {X Y : CQ C O} {n : ℕ} (hu : 0 < u) (hs : u ≤ 1)
    (h : Word (dial N hu hs) n X Y) (hn : n ≤ N) : halfDistance X Y ≤ u := by
  have ha := allocate N hu hs
  have hh := cost h
  simp only [dial,show 6*(share N u / 6) = share N u by ring] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ N)
    ha.1.le).trans ha.2.2)

/-- Physical comparisons use normal states of the field at the named
word. The five positive charges are those of InstalledReadouts.Field.
They can precede or follow a local word. In particular swapping in
the true warm oscillator is charged on the full extension, whereas the
ordered two-mode state is used on the measured factors only. -/
def physical (X Y : CQ C O) (e : ℝ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (f : InstalledReadouts.Field (A:=H →L[ℂ] H) e)
    (π : CQ C O → (H →L[ℂ] H)),
    (∀ T, probes T → ‖π T‖ ≤ 1) ∧ (∀ T, f.ω 0 (π T) = prob X T) ∧
    ∀ T, f.ω 5 (π T) = prob Y T

theorem physical_bound {X Y : CQ C O} {e : ℝ} (h : physical X Y e) :
    halfDistance X Y ≤ e := by
  obtain ⟨H,hg,hi,f,π,ht,hx,hy⟩ := h
  letI := hg
  letI := hi
  exact restrict _ _ _ (InstalledReadouts.measured f) π ht X Y hx hy

/-- Interleave the two kinds of substitutions. A resonant exchange
comparison is made only *after* the coherent selector replacement. -/
inductive Passage (p : Accuracy) : ℕ → ℝ → CQ C O → CQ C O → Prop
 | finite {i : ℕ} {X Y : CQ C O} (h : Word p i X Y) : Passage p i 0 X Y
 | field {e : ℝ} {X Y : CQ C O} (h : physical X Y e) : Passage p 0 e X Y
 | link {i j : ℕ} {r s : ℝ} {X Y Z : CQ C O}
     (h : Passage p i r X Y) (g : Passage p j s Y Z) :
     Passage p (i+j) (r+s) X Z

theorem travel {X Y : CQ C O} {p : Accuracy} {e : ℝ} (h : Passage p N e X Y) :
    halfDistance X Y ≤ N*(6*p.b) + e := by
  induction h with
  | finite h => simpa only [add_zero] using cost h
  | field h => simpa only [Nat.cast_zero,zero_mul,zero_add] using physical_bound h
  | link h g ih ig =>
    refine (triangle _ _ _).trans ((add_le_add ih ig).trans_eq ?_)
    rw [Nat.cast_add,add_mul]
    ring

/-- At fixed actual settings, only the normal-state compression has
an arbitrarily small extra loss. The oscillator band of a selector is
fixed *before* this exhaustion. -/
def record (N : ℕ) (u e : ℝ) (X Y : CQ C O) :=
  ∃ (hu : 0 < u) (hs : u ≤ 1), ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (r : ℝ), Passage (dial N hu hs) n r X Y ∧ n ≤ N ∧ r ≤ e+ε

theorem record_bound {X Y : CQ C O} {e : ℝ} (h : record N u e X Y) :
    halfDistance X Y ≤ u + e := by
  obtain ⟨hu,hs,h⟩ := h
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,r,hf,hn,he⟩ := h ε hε
  have hh := travel hf
  simp only [dial,show 6*(share N u /6) = share N u by ring] at hh
  have ha := allocate N hu hs
  have hb := (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ N)
    ha.1.le).trans ha.2.2
  linarith

/-- Count a JC synthesis or a calibrated selector once per call.
The two oscillator contacts in each carrier echo are counted separately.
A uniform count across the finite calendar precedes the accuracy
choice. Measured physical rates can then be narrowed further. -/
theorem common {D J : Type} [Fintype D] [Fintype J] (calls : D → ℕ)
    (cap : J → ℝ) (hc : ∀ i, 0 < cap i) :
    ∃ (N : ℕ) (u : ℝ) (hu : 0 < u) (hs : u ≤ 1), u ≤ 1/1024 ∧
      (∀ j, calls j ≤ N) ∧ (∀ i, 6*(dial N hu hs).b < cap i) ∧
      ∃ d : ℝ, 0 < d ∧ 1/(1+Real.exp d) = CalibratedPulses.flip (dial N hu hs).b := by
  let N := ∑ j, calls j
  obtain ⟨u,hu,h₀,hs,hh⟩ := simultaneous cap hc N (by norm_num : (0:ℝ) < 1/1024)
  let ht := dial N hu hs
  refine ⟨N,u,hu,hs,h₀,?_,?_,(CalibratedPulses.thermal ht.pos ht.cap).2.2⟩
  · intro j
    exact Finset.single_le_sum (f:=calls) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  · intro i
    change 6*(share N u /6) < cap i
    linarith [hh i]

#print axioms physical_bound
#print axioms travel
#print axioms record_bound
#print axioms common

#print axioms cost
#print axioms budget
