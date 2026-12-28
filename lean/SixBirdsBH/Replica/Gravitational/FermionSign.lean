import SixBirdsBH.Replica.Gravitational.FermionMarker
import SixBirdsBH.Replica.Gravitational.FermionProducts

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

theorem front (f : ∀ a ∈ l, Commute (majoranaMatrix a) X) :
    Commute (majoranaWord l) X := by
  induction l with
  | nil => simp [majoranaWord]
  | cons a l ih => exact (f a (by simp)).mul_left (ih fun b hb => f b (by simp [hb]))

theorem separate (he : Even V.card) (h : Disjoint U V) :
    Commute (atom U) (atom V) := by
  exact (front (l:=order U) (fun a ha =>
    fixed he (Finset.disjoint_left.mp h (order_mem.mp ha)))).smul_left _

theorem untouched (hd : Even d) (h : Disjoint U V) (hx : X ∈ grade V d) :
    Commute (atom U) X := by
  exact (front (l:=order U) (fun a ha =>
    fixed_span hd (Finset.disjoint_left.mp h (order_mem.mp ha)) hx)).smul_left _

theorem single (hv : Even V.card) (hu : a ∈ U) (ha : a ∈ V)
    (hi : ∀ b ∈ U, b ∈ V → b=a) :
    atom U * atom V = -(atom V * atom U) := by
  obtain ⟨l,r,h⟩ := List.append_of_mem (order_mem.mpr hu)
  have hn := order_nd U
  rw [h] at hn
  obtain ⟨_,hr,hd⟩ := List.nodup_append'.mp hn
  have hl : Commute (majoranaWord l) (atom V) := by
    refine front fun b hb => fixed hv (fun h' => ?_)
    have hb' : b ∈ U := order_mem.mp (by rw [h];simp [hb])
    exact hd hb (List.mem_cons.mpr (.inl (hi b hb' h')))
  have ht : Commute (majoranaWord r) (atom V) := by
    refine front fun b hb => fixed hv (fun h' => ?_)
    have hb' : b ∈ U := order_mem.mp (by rw [h];simp [hb])
    exact (List.nodup_cons.mp hr).1 ((hi b hb' h') ▸ hb)
  have he : majoranaWord (order U) * atom V = -(atom V * majoranaWord (order U)) := by
    rw [h,majorana_word_append]
    change majoranaWord l * (majoranaMatrix a * majoranaWord r) * atom V =
      -(atom V * (majoranaWord l * (majoranaMatrix a * majoranaWord r)))
    rw [mul_assoc,mul_assoc,ht.eq,←mul_assoc (majoranaMatrix a),flip hv ha,neg_mul,
      mul_neg,←mul_assoc, ←mul_assoc,hl.eq]
    simp only [mul_assoc]
  change unit (order U) * atom V = -(atom V * unit (order U))
  rw [unit,Matrix.smul_mul,he,Matrix.mul_smul,smul_neg]

#print axioms separate
#print axioms untouched
#print axioms single
end SixBirdsBH.Replica.Gravitational.Fermion
