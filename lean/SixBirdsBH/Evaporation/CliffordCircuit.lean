import SixBirdsBH.Evaporation.CliffordPrimitives

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def hadamardCoefficient : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem hadamardCoefficient_norm :
    star hadamardCoefficient * hadamardCoefficient = (1/2 : ℂ) := by
  have hh : (((Real.sqrt 2 : ℝ) : ℂ))^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  simp only [hadamardCoefficient, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hh]
  norm_num

variable {W : Type*} [Fintype W] [DecidableEq W]

def singleSplit (q : W) : (Unit ⊕ {w : W // w ≠ q}) ≃ W where
  toFun p := Sum.elim (fun _ => q) Subtype.val p
  invFun w := if h : w=q then .inl () else .inr ⟨w,h⟩
  left_inv p := by
    rcases p with u | w
    · cases u; simp
    · simp [w.property]
  right_inv w := by by_cases h : w=q <;> simp [h]

def pairSplit (c t : W) (hne : c ≠ t) :
    (Bool ⊕ {w : W // w ≠ c ∧ w ≠ t}) ≃ W where
  toFun p := Sum.elim (fun b => if b then t else c) Subtype.val p
  invFun w := if hc : w=c then .inl false else
    if ht : w=t then .inl true else .inr ⟨w,hc,ht⟩
  left_inv p := by
    rcases p with b | w
    · cases b <;> simp [hne, Ne.symm hne]
    · simp [w.property.1,w.property.2]
  right_inv w := by
    by_cases hc : w=c
    · simp [hc]
    · by_cases ht : w=t <;> simp [hc,ht, Ne.symm hne]

/-- The simulator's complete finite Clifford alphabet on actual named wires.
The distinct-wire proof for CX is typing, not normalizer recognition. -/
inductive CliffordGate (W : Type*) where
  | single (gate : SingleClifford) (wire : W)
  | cx (control target : W) (distinct : control ≠ target)

def CliffordGate.matrix : CliffordGate W → CMatrix (Basis W) (Basis W)
  | .single g q => relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (singleWireMatrix g hadamardCoefficient) 1)
  | .cx c t hne => relocate (wireBasisEquiv (pairSplit c t hne))
      (tensorOnSum cxWireMatrix 1)

theorem CliffordGate.isClifford (g : CliffordGate W) : IsWireClifford g.matrix := by
  cases g with
  | single g q =>
    exact isWireClifford_relabel (singleSplit q) _
      (isWireClifford_tensor _ _ (singleWire_isClifford g _ hadamardCoefficient_norm)
        identity_isWireClifford)
  | cx c t hne =>
    exact isWireClifford_relabel (pairSplit c t hne) _
      (isWireClifford_tensor _ _ cxWire_isClifford identity_isWireClifford)

/-- Words are listed in execution order; the first gate acts first. -/
def cliffordCircuitMatrix : List (CliffordGate W) → CMatrix (Basis W) (Basis W)
  | [] => 1
  | g :: gs => cliffordCircuitMatrix gs * g.matrix

theorem cliffordCircuit_isClifford (word : List (CliffordGate W)) :
    IsWireClifford (cliffordCircuitMatrix word) := by
  induction word with
  | nil => exact identity_isWireClifford
  | cons g gs ih => exact isWireClifford_mul _ _ ih g.isClifford

theorem cliffordCircuit_append (first second : List (CliffordGate W)) :
    cliffordCircuitMatrix (first ++ second) =
      cliffordCircuitMatrix second * cliffordCircuitMatrix first := by
  induction first with
  | nil => simp [cliffordCircuitMatrix]
  | cons g gs ih => simp [cliffordCircuitMatrix, ih, Matrix.mul_assoc]

variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def cliffordCutMatrix (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    CMatrix (JointBasis R B) (JointBasis R B) :=
  relocate (sumBasisEquiv R B) (relocate (wireBasisEquiv cut) (cliffordCircuitMatrix word))

/-- Recognition for every typed word, any finite labeled wire set and any
full radiation/complement partition. No normalizer hypothesis is supplied. -/
theorem cliffordCut_isClifford (cut : W ≃ (R ⊕ B)) (word : List (CliffordGate W)) :
    IsClifford (cliffordCutMatrix cut word) :=
  isWireClifford_cut _ (isWireClifford_relabel cut _ (cliffordCircuit_isClifford word))

end SixBirdsBH.Evaporation
