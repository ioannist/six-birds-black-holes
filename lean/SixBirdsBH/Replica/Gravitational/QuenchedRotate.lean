import SixBirdsBH.Replica.Gravitational.QuenchedBasis

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

abbrev U (D : ℕ) := Matrix.unitaryGroup (Fin D) ℂ
variable (W : U D)

def rot (X : Coupling D) : Coupling D := W.valᴴ * X * W.val

theorem rot_one : rot W 1 = 1 := by rw [rot,mul_one];exact W.property.1
theorem rot_mul (X Y : Coupling D) : rot W (X*Y) = rot W X * rot W Y := by
  have he : W.val * W.valᴴ = 1 := W.property.2
  simp only [rot,mul_assoc]
  rw [←mul_assoc W.val W.valᴴ,he,one_mul]

theorem rot_sub (X Y : Coupling D) : rot W (X-Y) = rot W X - rot W Y := by
  rw [rot,mul_sub,sub_mul];rfl

theorem rot_star (X : Coupling D) : (rot W X)ᴴ = rot W Xᴴ := by
  rw [rot,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,rot,mul_assoc]

theorem rot_pow (X : Coupling D) (k : ℕ) : (rot W X)^k = rot W (X^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,rot_one]
  | succ k ih => rw [pow_succ,ih,←rot_mul,pow_succ]

theorem rot_avg (X : Coupling D) : avg (rot W X) = avg X := by
  have he : W.val * W.valᴴ = 1 := W.property.2
  rw [avg,rot,trace_mul_cycle,he,one_mul];rfl

theorem herm (u : ListOf D) : (diag u)ᴴ = diag u := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [diag]
  simp [diag,diagonal_apply,hij,Ne.symm hij]

def unitary (X : Fin 2 → Mat n) (hx : ∀ i, (X i)ᴴ = X i) (i : Fin 2) :=
  basis (X i) (hx i)

def frozenRef (X : Fin 2 → Mat n) (hx : ∀ i, (X i)ᴴ = X i) : Reference (dim n) :=
  ⟨rows (X 0) (hx 0),rows (X 1) (hx 1),star (unitary X hx 1) * unitary X hx 0⟩

def rawPair (R : Reference D) (i : Fin 2) : Coupling D :=
  if i = 0 then diag R.r else rot R.W (diag R.e)

theorem raw_basis (X : Fin 2 → Mat n) (hx : ∀ i, (X i)ᴴ = X i) (c : Fin 2) :
    rawPair (frozenRef X hx) c = rot (unitary X hx 0) (shift (X c)) := by
  let V := unitary X hx
  have he (i) : shift (X i) = (V i).val * diag (rows (X i) (hx i)) * (V i).valᴴ :=
    decompose (X i) (hx i)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · have hh : (V 0).valᴴ * (V 0).val = 1 := (V 0).property.1
    change diag _ = (V 0).valᴴ * shift (X 0) * (V 0).val
    rw [he 0,mul_assoc, mul_assoc (V 0).val, mul_assoc,←mul_assoc (V 0).valᴴ,
      hh,one_mul,mul_assoc,hh,mul_one]
    rfl
  change ((V 1).valᴴ * (V 0).val)ᴴ * diag (rows (X 1) (hx 1)) * ((V 1).valᴴ * (V 0).val)
    = (V 0).valᴴ * shift (X 1) * (V 0).val
  rw [he 1,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [mul_assoc]

#print axioms rot_mul
#print axioms rot_avg
#print axioms raw_basis
end SixBirdsBH.Replica.Gravitational.Quenched
