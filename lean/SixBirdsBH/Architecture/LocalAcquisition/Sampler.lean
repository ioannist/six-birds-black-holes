import SixBirdsBH.Architecture.LocalAcquisition.Binary
import SixBirdsBH.Instruments.SquareRoot

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Architecture.LocalAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Architecture SixBirdsBH.Access SixBirdsBH.Instruments
set_option maxHeartbeats 1200000
variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

/-- The weights are fixed independently of every input density/source. This
constructs a complete POVM, without any native coin/square-root cost claim. -/
def taggedLocalPOVM (π : FiniteLaw (LocalProbe W k)) :
    FinitePOVM (Basis W) (LocalProbe W k × Bool) where
  effect tag := π.mass tag.1 • (localBinaryPOVM tag.1).effect tag.2
  positive tag := ((localBinaryPOVM tag.1).positive tag.2).smul (π.nonneg tag.1)
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.smul_sum,(localBinaryPOVM _).complete]
    rw [← Finset.sum_smul,π.total,one_smul]

def taggedLocalInstrument (π : FiniteLaw (LocalProbe W k)) :=
  squareRootInstrument (taggedLocalPOVM π)

theorem tagged_probability (π : FiniteLaw (LocalProbe W k))
    (p : LocalProbe W k) (flag : Bool) (ρ : Density (Basis W)) :
    (taggedLocalInstrument π).probability (p,flag) ρ=
      π.mass p*outcomeProbability (localBinaryPOVM p) flag ρ := by
  rw [taggedLocalInstrument,square_root_probability]
  change (Matrix.trace ((π.mass p • (localBinaryPOVM p).effect flag)*ρ.matrix)).re=_
  rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re]
  rfl

theorem tagged_true (π : FiniteLaw (LocalProbe W k)) (p : LocalProbe W k)
    (ρ : Density (Basis W)) :
    (taggedLocalInstrument π).probability (p,true) ρ=π.mass p*localProbeProbability p ρ := by
  rw [tagged_probability,local_binary_true]

theorem tagged_false (π : FiniteLaw (LocalProbe W k)) (p : LocalProbe W k)
    (ρ : Density (Basis W)) :
    (taggedLocalInstrument π).probability (p,false) ρ=π.mass p*(1-localProbeProbability p ρ) := by
  rw [tagged_probability,local_binary_false]

def taggedLaw (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W)) :=
  (taggedLocalInstrument π).outcomeLaw ρ

theorem tagged_setting_marginal (π : FiniteLaw (LocalProbe W k))
    (ρ : Density (Basis W)) : (taggedLaw π ρ).push Prod.fst=π := by
  apply FiniteLaw.ext
  intro p
  change (∑ tag : LocalProbe W k × Bool,
    if tag.1=p then (taggedLocalInstrument π).probability tag ρ else 0)=π.mass p
  rw [Fintype.sum_prod_type]
  have hrow (q : LocalProbe W k) :
      (∑ flag : Bool,if q=p then (taggedLocalInstrument π).probability (q,flag) ρ else 0)=
        if q=p then π.mass p else 0 := by
    by_cases hq : q=p
    · subst q
      simp [Fintype.sum_bool,tagged_false,tagged_true] <;> ring
    · simp [hq]
  simp_rw [hrow]
  simp

end SixBirdsBH.Architecture.LocalAcquisition
#print axioms SixBirdsBH.Architecture.LocalAcquisition.tagged_probability
#print axioms SixBirdsBH.Architecture.LocalAcquisition.tagged_true
#print axioms SixBirdsBH.Architecture.LocalAcquisition.tagged_false
#print axioms SixBirdsBH.Architecture.LocalAcquisition.tagged_setting_marginal
