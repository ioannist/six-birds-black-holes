import SixBirdsBH.Instruments.Programs

/-! Source-independent external selection of one ENTIRE actual chronology.
Outcome and hidden-Kraus types may depend on the selected context. All complete
chronological outcomes are kept; no product of incompatible contexts, target,
readout success or access assumption occurs. Native setting-randomizer costs
and original schedule embeddings remain distinct consuming constructions. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.TaggedInstrument

open SixBirdsQGGR SixBirdsBH.Instruments
attribute [local instance] Classical.propDecidable

variable {C I O : Type*} [Fintype C] [DecidableEq C]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {Ω K : C → Type*} [∀ c, Fintype (Ω c)] [∀ c, DecidableEq (Ω c)]
  [∀ c, Fintype (K c)]

variable (pi : FiniteLaw C) (M : ∀ c, Instrument I O (Ω c) (K c))

private theorem sqrt_gram (a : ℝ) (ha : 0 ≤ a) (A : CMatrix O I) :
    (Real.sqrt a • A)ᴴ*(Real.sqrt a • A) = a • (Aᴴ*A) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change (Real.sqrt a*Real.sqrt a) • (Aᴴ*A) = a • (Aᴴ*A)
  rw [Real.mul_self_sqrt ha]

private theorem sqrt_branch (a : ℝ) (ha : 0 ≤ a) (A : CMatrix O I) (P : CMatrix I I) :
    (Real.sqrt a • A)*P*(Real.sqrt a • A)ᴴ = a • (A*P*Aᴴ) := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change (Real.sqrt a*Real.sqrt a) • (A*P*Aᴴ) = a • (A*P*Aᴴ)
  rw [Real.mul_self_sqrt ha]

/-- Only a matching context has a nonzero Kraus block. The equality transports
the actual dependent hidden index, rather than identifying different spaces. -/
def taggedOp (r : Sigma Ω) (k : Sigma K) : CMatrix O I :=
  if h : k.1 = r.1 then Real.sqrt (pi.mass r.1) • (M r.1).op r.2 (h ▸ k.2) else 0

theorem taggedOp_same (c : C) (r : Ω c) (k : K c) :
    taggedOp pi M ⟨c,r⟩ ⟨c,k⟩ = Real.sqrt (pi.mass c) • (M c).op r k := by
  simp [taggedOp]

theorem taggedOp_other (c d : C) (r : Ω c) (k : K d) (hd : d ≠ c) :
    taggedOp pi M ⟨c,r⟩ ⟨d,k⟩ = 0 := by
  simp [taggedOp, hd]

theorem tagged_gram_sum (c : C) (r : Ω c) :
    (∑ k : Sigma K, (taggedOp pi M ⟨c,r⟩ k)ᴴ*taggedOp pi M ⟨c,r⟩ k) =
      pi.mass c • (∑ k : K c, ((M c).op r k)ᴴ*(M c).op r k) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single c]
  · simp only [taggedOp_same, sqrt_gram (pi.mass c) (pi.nonneg c), Finset.smul_sum]
  · intro d _ hd
    apply Finset.sum_eq_zero
    intro k _
    simp [taggedOp_other pi M c d r k hd]
  · simp

theorem tagged_complete :
    (∑ r : Sigma Ω, ∑ k : Sigma K, (taggedOp pi M r k)ᴴ*taggedOp pi M r k) = 1 := by
  rw [Fintype.sum_sigma]
  simp_rw [tagged_gram_sum]
  simp_rw [← Finset.smul_sum, (M _).complete]
  rw [← Finset.sum_smul, pi.total, one_smul]

def tagInstrument : Instrument I O (Sigma Ω) (Sigma K) where
  op := taggedOp pi M
  complete := tagged_complete pi M

/-- Full branch equality on arbitrary complex input blocks. Positivity and
normalization are not needed, so reference coherences are included. -/
theorem tagged_branch (c : C) (r : Ω c) (P : CMatrix I I) :
    (tagInstrument pi M).branch ⟨c,r⟩ P = pi.mass c • (M c).branch r P := by
  change (∑ k : Sigma K, taggedOp pi M ⟨c,r⟩ k*P*(taggedOp pi M ⟨c,r⟩ k)ᴴ) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single c]
  · simp only [taggedOp_same, sqrt_branch (pi.mass c) (pi.nonneg c)]
    simp only [Instrument.branch, krausMap, Finset.smul_sum]
  · intro d _ hd
    apply Finset.sum_eq_zero
    intro k _
    simp [taggedOp_other pi M c d r k hd]
  · simp

theorem tagged_probability (c : C) (r : Ω c) (rho : Density I) :
    (tagInstrument pi M).probability ⟨c,r⟩ rho = pi.mass c*(M c).probability r rho := by
  rw [Instrument.probability, tagged_branch, Matrix.trace_smul, Complex.smul_re]
  rfl

theorem tagged_outcome_mass (c : C) (r : Ω c) (rho : Density I) :
    ((tagInstrument pi M).outcomeLaw rho).mass ⟨c,r⟩ =
      pi.mass c*((M c).outcomeLaw rho).mass r := tagged_probability pi M c r rho

/-- The external context law is independent of the input source. -/
theorem setting_marginal (rho : Density I) :
    ((tagInstrument pi M).outcomeLaw rho).push Sigma.fst = pi := by
  apply FiniteLaw.ext
  intro c
  change (∑ r : Sigma Ω, if r.1=c then (tagInstrument pi M).probability r rho else 0) = pi.mass c
  rw [Fintype.sum_sigma]
  have hr (d : C) :
      (∑ r : Ω d, if d=c then (tagInstrument pi M).probability ⟨d,r⟩ rho else 0) =
        if d=c then pi.mass c else 0 := by
    by_cases hd : d=c
    · subst d
      simp only [ite_true, tagged_probability, ← Finset.mul_sum,
        (M c).probability_sum rho, mul_one]
    · simp [hd]
  simp_rw [hr]
  simp

theorem tagged_recorded_entry (rho : Density I) (r s : Sigma Ω) (o p : O) :
    ((tagInstrument pi M).recorded.apply rho).matrix (r,o) (s,p) =
      if r=s then pi.mass r.1 • ((M r.1).branch r.2 rho.matrix o p) else 0 := by
  rcases r with ⟨c,r⟩
  rw [Instrument.recorded_entry, tagged_branch]
  rfl

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Entire reference-extended branch equality, including off-diagonal blocks
of arbitrary unnormalized complex input. -/
theorem tagged_reference_branch (c : C) (r : Ω c) (P : CMatrix (R × I) (R × I)) :
    ((tagInstrument pi M).withReference R).branch ⟨c,r⟩ P =
      pi.mass c • ((M c).withReference R).branch r P := by
  have hop : ((tagInstrument pi M).withReference R).op ⟨c,r⟩ =
      (tagInstrument pi (fun d => (M d).withReference R)).op ⟨c,r⟩ := by
    funext k
    rcases k with ⟨d,k⟩
    by_cases hd : d=c
    · subst d
      simp [Instrument.withReference, tagInstrument, taggedOp, Matrix.kronecker_smul]
    · simp [Instrument.withReference, tagInstrument, taggedOp, hd]
  change krausMap (((tagInstrument pi M).withReference R).op ⟨c,r⟩) P = _
  rw [hop]
  exact tagged_branch pi (fun d => (M d).withReference R) c r P

/-- Full tagged-history/reference/output cq block, with all histories and
untouched quantum reference entries retained. No output discard is asserted. -/
theorem tagged_reference_recorded_entry (rho : Density (R × I))
    (a b : Sigma Ω) (r s : R) (o p : O) :
    (((tagInstrument pi M).withReference R).recorded.apply rho).matrix
      (a,(r,o)) (b,(s,p)) =
      if a=b then pi.mass a.1 •
        (((M a.1).withReference R).branch a.2 rho.matrix (r,o) (s,p)) else 0 := by
  rcases a with ⟨c,a⟩
  rw [Instrument.recorded_entry, tagged_reference_branch]
  rfl

/-- The actual posterior slice at a positively selected context recovers
every full chronological outcome's original probability. -/
theorem supported_posterior_mass (rho : Density I) (c : C) (hc : 0 < pi.mass c) (r : Ω c) :
    (((tagInstrument pi M).outcomeLaw rho).posterior Sigma.fst c).mass ⟨c,r⟩ =
      ((M c).outcomeLaw rho).mass r := by
  simp only [FiniteLaw.posterior, setting_marginal, dif_neg (ne_of_gt hc),ite_true]
  change (tagInstrument pi M).probability ⟨c,r⟩ rho/pi.mass c = _
  rw [tagged_probability]
  exact mul_div_cancel_left₀ _ (ne_of_gt hc)

/-- Equality of the whole conditioned record law, with its context tag kept.
This is derived from the actual instrument, not a supplied family law. -/
theorem supported_context_law (rho : Density I) (c : C) (hc : 0 < pi.mass c) :
    ((tagInstrument pi M).outcomeLaw rho).posterior Sigma.fst c =
      ((M c).outcomeLaw rho).push (Sigma.mk c) := by
  apply FiniteLaw.ext
  rintro ⟨d,r⟩
  by_cases hd : d=c
  · subst d
    rw [supported_posterior_mass pi M rho c hc]
    simp [FiniteLaw.push]
  · have htag (s : Ω c) : (Sigma.mk c s : Sigma Ω) ≠ ⟨d,r⟩ := by
      intro h
      exact hd (congrArg Sigma.fst h).symm
    have hz : (((tagInstrument pi M).outcomeLaw rho).posterior Sigma.fst c).mass ⟨d,r⟩ = 0 := by
      simp only [FiniteLaw.posterior,setting_marginal,dif_neg (ne_of_gt hc),
        if_neg hd,zero_div]
    rw [hz]
    simp [FiniteLaw.push,htag]

#print axioms taggedOp
#print axioms taggedOp_same
#print axioms taggedOp_other
#print axioms tagged_gram_sum
#print axioms tagged_complete
#print axioms tagInstrument
#print axioms tagged_branch
#print axioms tagged_probability
#print axioms tagged_outcome_mass
#print axioms setting_marginal
#print axioms tagged_recorded_entry
#print axioms tagged_reference_branch
#print axioms tagged_reference_recorded_entry
#print axioms supported_posterior_mass
#print axioms supported_context_law

end SixBirdsBH.Closure.TaggedInstrument
