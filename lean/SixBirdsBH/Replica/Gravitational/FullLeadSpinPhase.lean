import SixBirdsBH.Replica.Gravitational.FullLeadVacuumEvolution

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow
variable {d : Gap} (p : Flow d E G)
def symbol (d : Gap) (u : ℝ) : Atom → ℂ
  | none => 2 * phase d.val u
  | some _ => phase (-d.val) u

def pole (d : Gap) : Atom → ℂ
  | none => d.ground
  | some _ => d.excited

theorem pole_nonneg (d : Gap) (j : Atom) : 0 ≤ (pole d j).re := by
  rcases d.damping with ⟨he,h,hg⟩
  cases j
  · exact hg.ge
  · rw [pole,he]
    positivity

theorem symbol_bound (d : Gap) (u : ℝ) (j : Atom) : ‖symbol d u j‖ ≤ 2 := by
  cases j <;> simp only [symbol,norm_mul,phase_norm] <;> norm_num

theorem symbol_mem (d : Gap) (j : Atom) :
    IntegrableOn (fun u => d.correlation u * symbol d u j) (Ioi 0) := by
  cases j
  · simp only [symbol,← mul_assoc,neg_neg]
    simpa only [Gap.integrand,neg_neg,mul_left_comm,mul_comm,mul_assoc] using
      ((d.kernel_mem (-d.val)).integrableOn (s := Ioi 0)).const_mul (2:ℂ)
  · exact (d.kernel_mem d.val).integrableOn

theorem rate (d : Gap) (j : Atom) :
    (∫ u in Ioi 0, d.correlation u * symbol d u j) = pole d j := by
  cases j
  · simp only [symbol,pole,Gap.ground,Gap.shift,Gap.integrand,neg_neg]
    simp_rw [mul_left_comm (d.correlation _) (2:ℂ)]
    rw [integral_const_mul]
  · rfl

theorem opposed (a t u : ℝ) {r : ℝ} (hr : 0 < r) :
    phase a (t/r^2) * phase (-a) ((t-r^2*u)/r^2) = phase a u := by
  rw [phase,phase,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  rw [show -a * (t/r^2) + - -a * ((t-r^2*u)/r^2) = -a * u by field_simp; ring]
  rfl

def pair (r t v : ℝ) (b : Bool) (x : E) := p.spin r t b (p.spin r v b x)

theorem twice {r : ℝ} (hr : 0 < r) (t u : ℝ) (j : Atom) (x : E) :
    p.bra j (p.pair r t (t-r^2*u) true x) +
    p.bra j (p.pair r t (t-r^2*u) false x) = symbol d u j * p.bra j x := by
  have he := opposed (-d.val) t u hr
  rw [neg_neg] at he
  rcases j with _|(_|_) <;>
    simp [pair,vacuum_row,symbol,← mul_assoc,opposed _ _ _ hr,he] <;> ring
end Flow

#print axioms Flow.pole_nonneg
#print axioms Flow.symbol_bound
#print axioms Flow.symbol_mem
#print axioms Flow.rate
#print axioms Flow.opposed
#print axioms Flow.twice
end SixBirdsBH.Replica.Gravitational.FullLead
