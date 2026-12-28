import SixBirdsBH.Access.ThermalCoolingHeralded

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

abbrev Occ (k : ℕ) := Fin k → ℕ
abbrev Word (k : ℕ) := List (Fin k)
def number (m : Occ k) := ∑ b, m b

theorem single_le (m : Occ k) (b : Fin k) : m b ≤ number m :=
  Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

abbrev Box (k K : ℕ) := {m : Occ k // number m ≤ K}
def index (m : Box k K) : Fin k → Fin (K+1) :=
  fun i => ⟨m.val i,Nat.lt_succ_of_le ((single_le m.val i).trans m.property)⟩

instance boxFinite : Fintype (Box k K) :=
  Fintype.ofInjective index (by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i)))

def step (b : Fin k) (m : Occ k) : Occ k := fun i => m i + if i = b then 1 else 0

def parent : Word k → Occ k → Occ k
  | [], m => m
  | b::w, m => parent w (step b m)

def weight : Word k → Occ k → ℝ
  | [], _ => 1
  | b::w, m => Real.sqrt (m b+1 : ℝ) * weight w (step b m)

theorem number_step (b : Fin k) (m : Occ k) : number (step b m) = number m + 1 := by
  simp [step,number,Finset.sum_add_distrib]

theorem number_parent (w : Word k) (m : Occ k) :
    number (parent w m) = number m + w.length := by
  induction w generalizing m with
  | nil => simp [parent]
  | cons b w ih =>
    rw [parent,ih,number_step,List.length_cons]
    omega

theorem unique (w : Word k) : Function.Injective (parent w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons b w ih =>
    intro x y h
    have e : step b x = step b y := ih h
    exact funext fun i => Nat.add_right_cancel (congrFun e i)

def cap (R n : ℕ) := Real.sqrt (((R+n).factorial : ℝ) / R.factorial)

theorem cap_pos (R n : ℕ) : 0 ≤ cap R n := Real.sqrt_nonneg _

theorem weight_le (w : Word k) (m : Occ k) (hm : number m ≤ R) :
    ‖weight w m‖ ≤ cap R w.length := by
  induction w generalizing m R with
  | nil => simp [weight,cap,Nat.factorial_ne_zero]
  | cons b w ih =>
    have he := ih (R := R+1) (step b m) (by rw [number_step];omega)
    rw [weight,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul (Real.sqrt_le_sqrt (show (m b : ℝ)+1 ≤ (R:ℝ)+1 by
      exact_mod_cast Nat.add_le_add_right ((single_le m b).trans hm) 1)) he
      (norm_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [cap,cap,← Real.sqrt_mul (by positivity),List.length_cons,
      show R + (w.length+1) = R+1+w.length by omega, Nat.factorial_succ R]
    push_cast
    congr 1
    field_simp

#print axioms single_le
#print axioms number_step
#print axioms number_parent
#print axioms unique
#print axioms cap_pos
#print axioms weight_le
end SixBirdsBH.Replica.Gravitational.HardFilter
