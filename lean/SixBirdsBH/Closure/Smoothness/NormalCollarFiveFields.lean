import SixBirdsBH.Closure.Smoothness.NormalCollarKinetic

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

variable {M ρ z F κ : ℝ}

/-- The two rank terms in the actual Einstein-frame action.
The second term uses the directional derivative of log F w.r.t. ψ. -/
def jet (F κ b : ℝ) (c : V →ₗ[ℝ] ℝ) (d : ℝ) (x : V) :=
  (d - c x)^2/F + 3/(2*κ)*(b*d)^2

def KJ (F M ρ z : ℝ) (loss : V → ℝ) (T : Form) (x : V) :=
  F*KE M ρ z loss T x

def five (F M ρ z κ b : ℝ) (c : V →ₗ[ℝ] ℝ) (loss : V → ℝ) (T : Form)
    (d : ℝ) (x : V) := jet F κ b c d x + KJ F M ρ z loss T x / F

theorem positive_five (hf : 0 < F) (hk : 0 < κ) (hm : 0 < M) (hp : 0 < ρ)
    (b : ℝ) (c : V →ₗ[ℝ] ℝ) (loss : V → ℝ) (T : Form)
    (he : ∀ x, ρ/(16*M^2)*norm2 x ≤ KE M ρ z loss T x)
    (d : ℝ) (x : V) (hne : d ≠ 0 ∨ x ≠ 0) :
    0 < five F M ρ z κ b c loss T d x := by
  unfold five jet KJ
  rw [mul_div_cancel_left₀ _ hf.ne']
  by_cases hx : x = 0
  · have hd := hne.resolve_right (not_not.mpr hx)
    have ht := norm2_nn x
    have hu : 0 ≤ KE M ρ z loss T x := le_trans (by positivity) (he x)
    rw [hx,map_zero,sub_zero] at *
    have := sq_pos_of_ne_zero hd
    positivity
  · have ht := norm2_pos x hx
    have hu : 0 < KE M ρ z loss T x := lt_of_lt_of_le (by positivity) (he x)
    positivity

/-- On the target use the very same jet, evaluated on Dψ. The
identity is exact even at a point where that derivative vanishes. -/
theorem einstein (hf : 0 < F) (b : ℝ) (c dψ : V →ₗ[ℝ] ℝ) (T : Form)
    (loss : V → ℝ) (h : ∀ x, loss x = M^2*jet F κ b c (dψ x) x)
    (hm : 0 < M) (x : V) :
    five F M ρ z κ b c loss T (dψ x) x + form T x = ricci ρ z x / M^2 := by
  unfold five KJ
  rw [mul_div_cancel_left₀ _ hf.ne', KE,h]
  field_simp
  ring

/-- Ward's identity on the Cartesian coframe dX = id. -/
theorem sourced (E : V) (rest divG : V → ℝ)
    (ward : ∀ v : V, (∑ i, E i * v i) + rest v = divG v)
    (other : ∀ v, rest v = 0) (bianchi : ∀ v, divG v = 0) : E = 0 := by
  funext i
  have he := ward (Pi.single i 1)
  rw [other,bianchi] at he
  simpa [Pi.single_apply] using he

#print axioms positive_five
#print axioms einstein
#print axioms sourced
end SixBirdsBH.Closure.Smoothness.NormalCollar
