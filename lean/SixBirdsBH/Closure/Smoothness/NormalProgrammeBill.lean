import SixBirdsBH.Closure.Smoothness.HeldReturn
import SixBirdsBH.Closure.Smoothness.ExecutedFaces
import SixBirdsBH.Closure.Smoothness.NormalFluxSubprefix

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

/-- One common precision for the full, padded finite calendar. -/
def allowance : ℝ := 1/4096
def tune (N : ℕ) := dial N (by norm_num [allowance] : 0 < allowance)
  (by norm_num [allowance] : allowance ≤ 1)

/-- The finite and physical substitutions are made on the actual
complete observable with the remaining suffix in place. In the
physical constructor the coefficient is a full field graph norm
or an actual material path gain. No state distance is an input. -/
inductive Route (p : Accuracy) : ℕ → CQ C O → CQ C O → Prop
 | issue {n X Y} (h : Word p n X Y) : Route p n X Y
 | pass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
     (X Y : CQ C O) (a : ℝ)
     (v : HeldDiary.Variation H (prob X) (prob Y) (HeldDiary.dial (6*p.b) a * a)) :
     Route p 1 X Y
 | pad {n X Y} (h : Route p n X Y) : Route p (n+1) X Y
 | seq {n m X Y Z} (h : Route p n X Y) (g : Route p m Y Z) : Route p (n+m) X Z

theorem travel {X Y : CQ C O} {p : Accuracy} (h : Route p n X Y) :
    halfDistance X Y ≤ n*(6*p.b) := by
  induction h with
  | issue h => exact cost h
  | pass X Y a v =>
    rw [Nat.cast_one,one_mul]
    apply dual
    intro T ht
    exact HeldDiary.paid v (HeldDiary.dial_cost (by linarith [p.pos]) a)
      T ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ht)
  | pad h ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [p.pos]
  | seq h g ih ig =>
    rw [Nat.cast_add,add_mul]
    exact (triangle _ _ _).trans (add_le_add ih ig)

/-- Continuum endpoint use allows finite-reference approximations
to have changing hidden spaces. Their visible matrices converge.
The calibration and number of physical calls stay fixed. -/
def Runs (N : ℕ) (X Y : CQ C O) :=
  ∃ X' Y' : ℕ → CQ C O, (∀ n, Route (tune N) N (X' n) (Y' n)) ∧
    Tendsto (fun n => halfDistance X (X' n)) atTop (𝓝 0) ∧
    Tendsto (fun n => halfDistance (Y' n) Y) atTop (𝓝 0)

theorem charge {X Y : CQ C O} (h : Runs N X Y) : halfDistance X Y ≤ allowance := by
  obtain ⟨X',Y',hr,hx,hy⟩ := h
  have hh (n : ℕ) : halfDistance (X' n) (Y' n) ≤ allowance := by
    have h₁ := travel (hr n)
    simp only [tune,dial,show 6*(share N allowance / 6) = share N allowance by ring] at h₁
    exact h₁.trans (allocate N (by norm_num [allowance] : 0 < allowance)
      (by norm_num [allowance])).2.2
  have hl := (hx.add (tendsto_const_nhds (x:=allowance))).add hy
  rw [zero_add,add_zero] at hl
  refine ge_of_tendsto' hl fun n => ?_
  exact (triangle X (Y' n) Y).trans (add_le_add_left
    ((triangle X (X' n) (Y' n)).trans (add_le_add_right (hh n) _)) _)

def Carries (N : ℕ) (A B : Density O) :=
  Runs N (fun _ : Unit => A.matrix) (fun _ => B.matrix)

theorem prices {A B : Density O} (h : Carries N A B) :
    traceNorm (A.matrix - B.matrix) ≤ 2 * allowance := by
  have he := charge h
  simp only [halfDistance,Fintype.sum_unique] at he
  linarith

theorem three (A B D : CMatrix O O) {a b : ℝ}
    (h : traceNorm (A-B) ≤ a) (g : traceNorm (B-D) ≤ b) :
    traceNorm (A-D) ≤ a+b := by
  rw [show A-D = A-B+(B-D) by abel]
  exact (traceNorm_add_le _ _).trans (add_le_add h g)

#print axioms travel
#print axioms charge
#print axioms prices
#print axioms three
end SixBirdsBH.Closure.Smoothness.NormalProgramme
