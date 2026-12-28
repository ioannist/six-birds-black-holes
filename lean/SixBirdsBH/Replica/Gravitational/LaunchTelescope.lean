import SixBirdsBH.Replica.Gravitational.LaunchEdges

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The ideal vectors are in the interaction picture of the
unchanged full Hamiltonian, parametrized by absolute time.
In particular the first vector is the actual initial source. -/
structure Run (d : Design N ε) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  ideal : ℕ → ℝ → E
  contact : ℕ → ℝ → ℂ
  packet : d.PacketTail contact
  isolated : ∀ i, i < N → ∀ u, (hu : d.Permitted i u) →
    d.Flight i hu contact (ideal i (d.T i)) (ideal (i+1) (d.T i+u))

namespace Run
variable {d : Design N ε} (r : Run d E)
def source := r.ideal 0 (d.T 0)

theorem accumulated (i : ℕ) (h : i ≤ N) :
    ‖r.ideal i (d.T i) - r.source‖ ≤ (i:ℝ)*(3*d.share) := by
  induction i with
  | zero => simp [source]
  | succ i ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (r.ideal i (d.T i)) _).trans ?_
    have hi : i < N := h
    have hstep := Design.flight r.packet
      (r.isolated i hi (d.L i) ⟨le_rfl,fun _ => rfl⟩)
    rw [d.tick, Nat.cast_succ, add_mul,one_mul,add_comm]
    exact add_le_add (ih hi.le) hstep

def At (d : Design N ε) (i : ℕ) (t : ℝ) :=
  i ≤ N ∧ d.T i ≤ t ∧ (i < N → t = d.T i)

theorem whole (i : ℕ) (t : ℝ) (ht : At d i t) :
    ‖r.ideal i t - r.source‖ ≤ ε := by
  rcases ht with ⟨hi,hlo,hmid⟩
  rcases hi.eq_or_lt with rfl | hj
  · cases i with
    | zero => exact (Nat.not_lt_zero _ d.leads).elim
    | succ i =>
      have hu : d.Permitted i (t - d.T i) := by
        rw [d.tick] at hlo
        exact ⟨by linarith,fun h => False.elim (Nat.lt_irrefl _ h)⟩
      have hh := Design.flight r.packet (r.isolated i (by omega) _ hu)
      rw [add_sub_cancel] at hh
      refine (norm_sub_le_norm_sub_add_norm_sub _ (r.ideal i (d.T i)) _).trans ?_
      apply (add_le_add hh (r.accumulated i (by omega))).trans_eq
      exact Eq.trans (b := ((i+1:ℕ):ℝ)*(3*d.share)) (by push_cast; ring) d.all_shares
  · rw [hmid hj]
    exact (r.accumulated i hj.le).trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj.le) (mul_pos (by norm_num) d.room).le).trans_eq d.all_shares)
end Run

#print axioms Run
#print axioms Run.source
#print axioms Run.accumulated
#print axioms Run.At
#print axioms Run.whole
end SixBirdsBH.Replica.Gravitational.Launch
