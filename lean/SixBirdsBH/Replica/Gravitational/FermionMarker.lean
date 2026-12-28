import SixBirdsBH.Replica.Gravitational.FermionGrade

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

theorem move (a : MajoranaLabel n) (l : List (MajoranaLabel n)) :
    majoranaMatrix a * majoranaWord l =
      (-1:ℂ)^(l.length + l.count a) • (majoranaWord l * majoranaMatrix a) := by
  induction l with
  | nil => simp [majoranaWord]
  | cons b l ih =>
    change majoranaMatrix a * (majoranaMatrix b * majoranaWord l) =
      _ • (majoranaMatrix b * majoranaWord l * majoranaMatrix a)
    rw [←mul_assoc]
    by_cases h : a = b
    · subst b
      rw [List.count_cons_self,List.length_cons,
        show l.length+1+(l.count a+1) = l.length+l.count a+2 by omega,pow_add,
        show (-1:ℂ)^2 = 1 by norm_num,mul_one]
      conv_lhs => rw [mul_assoc,ih,mul_smul_comm]
      rw [mul_assoc]
    rw [List.count_cons_of_ne (Ne.symm h),List.length_cons,
      show l.length+1+l.count a = l.length+l.count a+1 by omega,pow_succ,
      majorana_anticommute a b h,neg_mul,mul_assoc,ih,mul_smul_comm,mul_assoc]
    simp

theorem flip (he : Even S.card) (ha : a ∈ S) :
    majoranaMatrix a * atom S = - (atom S * majoranaMatrix a) := by
  have hc := List.count_eq_one_of_mem (order_nd S) (order_mem.mpr ha)
  rw [atom,unit,Matrix.mul_smul,move,Matrix.smul_mul,hc,order_length,pow_succ,
    he.neg_one_pow]
  simp

theorem fixed (he : Even S.card) (ha : a ∉ S) :
    Commute (majoranaMatrix a) (atom S) := by
  have hc : (order S).count a = 0 := List.count_eq_zero_of_not_mem (fun h => ha (order_mem.mp h))
  rw [Commute,SemiconjBy,atom,unit,Matrix.mul_smul,move,Matrix.smul_mul,hc,order_length,
    add_zero,he.neg_one_pow,one_smul]

theorem fixed_span (hd : Even d) (ha : a ∉ S) (hx : X ∈ grade S d) :
    Commute (majoranaMatrix a) X := by
  induction hx using Submodule.span_induction with
  | mem Z hz =>
    obtain ⟨W,hw,hc,rfl⟩ := hz
    exact fixed (hc.symm ▸ hd) (fun h => ha (hw h))
  | zero => simp
  | add A B _ _ ha hb => exact ha.add_right hb
  | smul c A _ ha => exact ha.smul_right c

#print axioms move
#print axioms flip
#print axioms fixed
#print axioms fixed_span
end SixBirdsBH.Replica.Gravitational.Fermion
