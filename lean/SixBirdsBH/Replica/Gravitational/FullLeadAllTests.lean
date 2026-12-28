import SixBirdsBH.Replica.Gravitational.FullLeadWindows
import SixBirdsBH.Replica.Gravitational.FullLeadReservoir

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

def twinColumn : CMatrix (Atom × Bool) Atom :=
  Matrix.of fun z j => flip z.2 z.1 j

namespace Gap
variable (d : Gap)
def form (x : ℝ) : CMatrix (Atom × Bool) Atom := d.v x • twinColumn

theorem form_cont : Continuous d.form := d.v_cont.smul continuous_const

theorem silent {x : ℝ} (h : x ≤ 0) : d.form x = 0 := by
  rw [form,d.dim h,zero_smul]

/-- Contract the two matching polarization slots with an
arbitrary atomic test. Both signs of the interaction remain. -/
def contraction (S : System) (t x : ℝ) : System :=
  ∑ b, star (d.v x • flip b) * S * d.atomTime t * (phase t x • (d.v x • flip b))

theorem one_term (S : System) (t x : ℝ) (b : Bool) :
    star (d.v x • flip b) * S * d.atomTime t * (phase t x • (d.v x • flip b)) =
    (((‖d.v x‖^2 : ℝ) : ℂ) * phase t x) • (flip b * S * d.atomTime t * flip b) := by
  rw [star_smul,flip_self,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_smul,smul_smul,Complex.sq_norm,← Complex.mul_conj]
  congr 1
  rw [Complex.star_def]
  ring

theorem all_slots (S : System) (t x : ℝ) :
    d.contraction S t x =
    (((‖d.v x‖^2 : ℝ) : ℂ) * phase t x) • d.testedAtom S t := by
  simp only [contraction,testedAtom,Finset.smul_sum,d.one_term]

def fullTest (S : System) (t : ℝ) : System := ∫ x, d.contraction S t x

theorem on_physical (S : System) (t : ℝ) :
    d.fullTest S t = ∫ x in Ioi 0, d.contraction S t x := by
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [d.all_slots,d.dim (le_of_not_gt hx)]
  simp

theorem factor (S : System) (t : ℝ) :
    d.fullTest S t = d.correlation t • d.testedAtom S t := by
  rw [d.on_physical,correlation,half,← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [d.all_slots,d.spectrum (le_of_lt hx)]

theorem full_bound (S : System) (t : ℝ) :
    ‖d.fullTest S t‖ ≤ ‖d.correlation t‖ * (2 * ‖S‖) := by
  rw [d.factor,norm_smul]
  exact mul_le_mul_of_nonneg_left (d.atom_test S t) (norm_nonneg _)

theorem every_test (S : System) : IntegrableOn (d.fullTest S) (Ioi 0) := by
  have hc : Continuous (d.fullTest S) := by
    rw [show d.fullTest S = fun t => d.correlation t • d.testedAtom S t from
      funext (d.factor S)]
    exact (half_cont _).smul (d.test_cont _)
  exact (d.correlation_mem.norm.mul_const (2 * ‖S‖)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (d.full_bound S))
end Gap

#print axioms twinColumn
#print axioms Gap.form
#print axioms Gap.form_cont
#print axioms Gap.silent
#print axioms Gap.contraction
#print axioms Gap.one_term
#print axioms Gap.all_slots
#print axioms Gap.fullTest
#print axioms Gap.on_physical
#print axioms Gap.factor
#print axioms Gap.full_bound
#print axioms Gap.every_test
end SixBirdsBH.Replica.Gravitational.FullLead
