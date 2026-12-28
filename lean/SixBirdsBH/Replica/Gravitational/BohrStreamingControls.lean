import SixBirdsBH.Replica.Gravitational.BohrStreamingGray

/-! The exact clean-work computation used to turn all basis controls
into the single control of the phase-correct U(2) block. -/
noncomputable section

namespace SixBirdsBH.Replica.Gravitational

/-- Every step is the computational-basis action of one Toffoli with the
previous conjunction and the next data control on two distinct wires. -/
def bohrControlCompute : Bool → List Bool → List Bool → List Bool
  | seed, c :: cs, bit :: bits =>
    let b := Bool.xor bit (seed && c)
    b :: bohrControlCompute b cs bits
  | _, _, bits => bits

/-- Read the computed conjunctions before undoing their respective
Toffolis. This is the reverse chronological pass on the work wires. -/
def bohrControlUncompute : Bool → List Bool → List Bool → List Bool
  | seed, c :: cs, b :: bits =>
    let tail := bohrControlUncompute b cs bits
    Bool.xor b (seed && c) :: tail
  | _, _, bits => bits

private theorem bohr_control_xor_cancel (bit carry : Bool) :
    Bool.xor (Bool.xor bit carry) carry = bit := by cases bit <;> cases carry <;> rfl

/-- Reversing the Toffolis exactly restores all work bits, even for an
arbitrary initial work string. No relative phase is introduced by this
basis permutation. -/
theorem bohr_control_compute_uncompute (seed : Bool) (cs bits : List Bool) :
    bohrControlUncompute seed cs (bohrControlCompute seed cs bits) = bits := by
  induction cs generalizing seed bits with
  | nil => rfl
  | cons c cs ih =>
    cases bits with
    | nil => cases cs <;> rfl
    | cons b bits =>
      simp only [bohrControlCompute, bohrControlUncompute, bohr_control_xor_cancel, ih]

private def bohrControlPrefixes : Bool → List Bool → List Bool
  | _, [] => []
  | seed, c :: cs => (seed && c) :: bohrControlPrefixes (seed && c) cs

/-- With one zero per remaining control, the last accumulated bit is
the conjunction of the first data control and every remaining control.
The path uses one Toffoli per remaining control and exactly reverses it. -/
theorem bohr_control_clean_conjunction (seed : Bool) (cs : List Bool) :
    let scratch := bohrControlCompute seed cs (List.replicate cs.length false)
    scratch.length = cs.length ∧
      scratch.getLastD seed = (seed && cs.all id) ∧
      bohrControlUncompute seed cs scratch = List.replicate cs.length false := by
  have hclean : bohrControlCompute seed cs (List.replicate cs.length false) =
      bohrControlPrefixes seed cs := by
    induction cs generalizing seed with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.length_cons, List.replicate_succ, bohrControlCompute, Bool.false_xor,
        bohrControlPrefixes, ih]
  refine ⟨?_, ?_, bohr_control_compute_uncompute seed cs _⟩
  · rw [hclean]
    clear hclean
    induction cs generalizing seed with
    | nil => rfl
    | cons c cs ih => simp only [bohrControlPrefixes, List.length_cons, ih]
  · rw [hclean]
    clear hclean
    induction cs generalizing seed with
    | nil => simp [bohrControlPrefixes]
    | cons c cs ih =>
      have h := ih (seed && c)
      simp only [bohrControlPrefixes, List.all_cons, id_eq]
      rw [List.getLastD_cons, h, Bool.and_assoc]

/-- Polarity flips compute the equality guard for a controlled block
at any basis location. An absent control list requires no work. -/
theorem bohr_control_polarity (expected actual : Bool) :
    Bool.xor actual (!expected) = decide (actual = expected) := by
  cases expected <;> cases actual <;> rfl

#print axioms bohr_control_compute_uncompute
#print axioms bohr_control_clean_conjunction
#print axioms bohr_control_polarity

end SixBirdsBH.Replica.Gravitational
