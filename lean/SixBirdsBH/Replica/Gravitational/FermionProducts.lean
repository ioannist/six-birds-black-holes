import SixBirdsBH.Replica.Gravitational.FermionGrade

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

theorem atom_pair (hu : Even U.card) (hv : Even V.card) (hd : Disjoint U V) :
    atom U * atom V = unit (order U ++ order V) := by
  rw [atom,atom,unit,unit,unit,List.length_append,majorana_word_append,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,order_length,order_length,←pow_add]
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  rw [show U.card/2 + V.card/2 = (U.card + V.card)/2 by omega]

theorem attach (hu : Even U.card) (hd : Even d)
    (huv : Disjoint U V) (hs : U ⊆ S) (ht : V ⊆ S) (hx : X ∈ grade V d) :
    atom U * X ∈ grade S (U.card+d) := by
  induction hx using Submodule.span_induction with
  | mem Z hz =>
    obtain ⟨W,hw,hc,rfl⟩ := hz
    have hh := huv.mono_right hw
    rw [atom_pair hu (hc.symm ▸ hd) hh]
    have hn : (order U ++ order W).Nodup := by
      refine List.nodup_append'.mpr ⟨order_nd _,order_nd _,fun a ha hb => ?_⟩
      exact Finset.disjoint_left.mp hh (order_mem.mp ha) (order_mem.mp hb)
    have hmem : ∀ a ∈ order U ++ order W, a ∈ S := by
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact hs (order_mem.mp h)
      · exact ht (hw (order_mem.mp h))
    simpa [hc] using word_grade hn hmem
  | zero => simp
  | add A B _ _ ha hb => rw [mul_add];exact (grade _ _).add_mem ha hb
  | smul c A _ ha => rw [mul_smul_comm];exact (grade _ _).smul_mem _ ha

theorem selfAdjoint (hd : Even d) (hx : X ∈ grade S d) : Xᴴ = X := by
  induction hx using Submodule.span_induction with
  | mem Z hz =>
    obtain ⟨W,hw,hc,rfl⟩ := hz
    exact hermitian (hc.symm ▸ hd)
  | zero => simp
  | add A B _ _ ha hb => simp [ha,hb]
  | smul c A _ ha => simp [ha]

#print axioms attach
#print axioms selfAdjoint
end SixBirdsBH.Replica.Gravitational.Fermion
