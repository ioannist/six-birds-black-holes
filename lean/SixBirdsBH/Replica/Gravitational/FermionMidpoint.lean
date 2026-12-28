import SixBirdsBH.Replica.Gravitational.FermionHalf
import SixBirdsBH.Replica.Gravitational.FermionSign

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

theorem average (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q)
    (hL : ∀ i, Commute (blade P Q) (L i)) (ht : clean P Q L) (ho : parity L)
    (hR : ∀ i, Commute (blade P (-Q)) (R i)) (hu : clean P Q R) (hv : parity R)
    (w : List α) :
    law (join (blade P Q) (blade P (-Q)) L R) w = (law L w + law R w) / 2 := by
  let Z := join (blade P Q) (blade P (-Q)) L R
  have he : join (blade P (-Q)) (blade P (-(-Q))) R L = Z := by
    funext x; simp [Z,join,add_comm]
  have hn : clean P (-Q) R := by
    intro w
    obtain ⟨hl,hr,hz⟩ := hu w
    simp [hl,hr,hz]
  have h := half (R:=R) hp hq hc hL ht ho w
  have k := half (R:=L) hp (Q:=-Q) (by simpa using hq) hc.neg_right hR hn hv w
  rw [he] at k
  have ha (X Y : Mat n) : τ (X+Y) = τ X + τ Y := by simp [τ,add_div]
  change τ (word Z w) = _
  rw [add_div,←h,←k,←ha,←add_mul,cover hp hq hc,one_mul]

theorem marker (hp : U.card = 2) (hq : V.card = 2) (hd : Disjoint U V)
    (hs : Disjoint U S) (ht : Disjoint V S)
    {d : α → ℕ} (he : ∀ i, Even (d i)) (hl : ∀ i, L i ∈ grade S (d i)) :
    clean (atom U) (atom V) L := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hu : Even U.card := by rw [hp];decide
  have hv : Even V.card := by rw [hq];decide
  intro w
  have hl' := word_comm
    (fun i => fixed_span (he i) (Finset.disjoint_left.mp hs ha) (hl i)) w
  have hr' := word_comm
    (fun i => fixed_span (he i) (Finset.disjoint_left.mp ht hb) (hl i)) w
  refine ⟨zero_marker a (flip hu ha) hl',zero_marker b (flip hv hb) hr',?_⟩
  rw [mul_assoc]
  exact zero_marker a (flip hu ha) ((fixed hv (Finset.disjoint_left.mp hd ha)).mul_right hl')

#print axioms average
#print axioms marker
end SixBirdsBH.Replica.Gravitational.Fermion
