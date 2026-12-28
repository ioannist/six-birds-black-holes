import SixBirdsBH.Replica.Gravitational.FermionCarrier

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


variable {S U V : Finset (MajoranaLabel n)} {X Y : Mat n}
variable {l r : List (MajoranaLabel n)} {a b : MajoranaLabel n}

variable {α : Type*} {L R : α → Mat n} {w : List α}
variable {P Q A B : Mat n}

variable {D : Fin 2 → ℕ} {u v : List (Fin 2) → ℝ}

def blend (P Q : Mat n) (L R : α → Mat n) := join (blade P Q) (blade P (-Q)) L R

theorem blend_grade (hp : U.card = 2) (hq : V.card = 2)
    (hu : U ⊆ S) (hv : V ⊆ S) {W : Finset (MajoranaLabel n)} (hw : W ⊆ S)
    (hs : Disjoint U W) (ht : Disjoint V W) (he : Even d)
    (hx : X ∈ grade W d) (hy : Y ∈ grade W d) :
    blade (atom U) (atom V) * X + blade (atom U) (-atom V) * Y ∈ grade S (2+d) := by
  have ha {Z : Mat n} (hz : Z ∈ grade W d) : atom U * Z ∈ grade S (2+d) := by
    simpa [hp] using attach (U:=U) (by rw [hp];decide) he hs hu hw hz
  have hb {Z : Mat n} (hz : Z ∈ grade W d) : atom V * Z ∈ grade S (2+d) := by
    simpa [hq] using attach (U:=V) (by rw [hq];decide) he ht hv hw hz
  simp only [blade,smul_mul_assoc,add_mul,neg_mul]
  exact (grade _ _).add_mem ((grade _ _).smul_mem _ ((grade _ _).add_mem (ha hx) (hb hx)))
    ((grade _ _).smul_mem _ ((grade _ _).add_mem (ha hy) ((grade _ _).neg_mem (hb hy))))

theorem balance (hu : u ∈ bank) (hv : v ∈ bank) :
    (fun w => (u w + v w)/2) ∈ bank := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  refine ⟨max i j + 4,?_⟩
  intro n D S h
  obtain ⟨U,V,W,hU,hV,hW,hp,hq,hd,hs,ht,hr⟩ := strips h
  obtain ⟨L,hl,hlo,rfl⟩ := hi _ W (smaller hr (le_max_left _ _))
  obtain ⟨R,hr',hro,rfl⟩ := hj _ W (smaller hr (le_max_right _ _))
  have he (c) := (hr.1 c).1
  have hpu : Even U.card := by rw [hp];decide
  have hqv : Even V.card := by rw [hq];decide
  have heq (w) : law (blend (atom U) (atom V) L R) w = (law L w + law R w)/2 :=
    average (square hpu) (square hqv) (separate hqv hd)
      (fun c => compatible (untouched (he c) hs (hl c)) (untouched (he c) ht (hl c)))
      (marker hp hq hd hs ht he hl) hlo
      (fun c => compatible (untouched (he c) hs (hr' c)) (untouched (he c) ht (hr' c)).neg_left)
      (marker hp hq hd hs ht he hr') hro w
  refine ⟨blend (atom U) (atom V) L R,fun c => ?_,?_,funext heq⟩
  · have hb := blend_grade hp hq hU hV hW hs ht (he c) (hl c) (hr' c)
    have hlen : 2 + (D c - 2) = D c := by have := (h.1 c).2;omega
    rwa [hlen] at hb
  intro w hw
  rw [heq,hlo w hw,hro w hw];norm_num

#print axioms blend_grade
#print axioms balance
end SixBirdsBH.Replica.Gravitational.Fermion
