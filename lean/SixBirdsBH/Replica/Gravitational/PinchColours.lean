import SixBirdsBH.Replica.Gravitational.PinchMarks

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

variable (q : ℝ)
theorem four_rule (p u r v : ℝ[X]) :
    four q allB p u r v =
      four q direct p u r v + four q nested p u r v + four q crossed p u r v := by
  induction p using poly with
  | plus f g hf hg =>
    simp only [four,map_add,mul_add,add_mul] at hf hg ⊢
    rw [hf,hg];ring
  | scale a f hf =>
    simp only [four,map_smul,mul_smul_comm,smul_mul_assoc,smul_eq_mul] at hf ⊢
    rw [hf];ring
  | power i =>
    induction u using poly with
    | plus f g hf hg =>
      simp only [four,map_add,mul_add,add_mul] at hf hg ⊢
      rw [hf,hg];ring
    | scale a f hf =>
      simp only [four,map_smul,mul_smul_comm,smul_mul_assoc,smul_eq_mul] at hf ⊢
      rw [hf];ring
    | power j =>
      induction r using poly with
      | plus f g hf hg =>
        simp only [four,map_add,mul_add,add_mul] at hf hg ⊢
        rw [hf,hg];ring
      | scale a f hf =>
        simp only [four,map_smul,mul_smul_comm,smul_mul_assoc,smul_eq_mul] at hf ⊢
        rw [hf];ring
      | power k =>
        induction v using poly with
        | plus f g hf hg =>
          simp only [four,map_add,mul_add,add_mul] at hf hg ⊢
          rw [hf,hg];ring
        | scale a f hf =>
          simp only [four,map_smul,mul_smul_comm,smul_mul_assoc,smul_eq_mul] at hf ⊢
          rw [hf];ring
        | power l =>
          simp only [mark_eval]
          exact split q (marked_four i j k l)

#print axioms four_rule
end SixBirdsBH.Replica.Gravitational.Pinch
