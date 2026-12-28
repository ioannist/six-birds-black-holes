import SixBirdsBH.Closure.TaggedInstrument

/-! The finite supported operational carrier is constructed from the SAME
quantum source and the actual tagged whole-chronology instrument. The source
index is latent; the runtime record is only context plus complete history.
All source/tag marginals and full quantum block returns are derived below.
The actual original chronological compiler is the consuming specialization,
not a supplied source-recognition or desired-access field. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Closure.RecordSource

open SixBirdsQGGR SixBirdsBH.Instruments
open SixBirdsBH.Closure.TaggedInstrument
attribute [local instance] Classical.propDecidable

variable {H C I O : Type*} [Fintype H] [DecidableEq H]
  [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]
  {Ω K : C → Type*} [∀ c,Fintype (Ω c)] [∀ c,DecidableEq (Ω c)]
  [∀ c,Fintype (K c)]

def law (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density I) :
    FiniteLaw (H × Sigma Ω) where
  mass x := mu.mass x.1*((tagInstrument pi M).outcomeLaw (source x.1)).mass x.2
  nonneg x := mul_nonneg (mu.nonneg _) (((tagInstrument pi M).outcomeLaw _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,FiniteLaw.total,mul_one]
    exact mu.total

theorem law_mass (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density I)
    (h : H) (c : C) (r : Ω c) :
    (law mu pi M source).mass (h,⟨c,r⟩)=
      mu.mass h*pi.mass c*(M c).probability r (source h) := by
  change mu.mass h*(tagInstrument pi M).probability ⟨c,r⟩ (source h)=_
  rw [tagged_probability]
  ring

/-- Forgetting the actual experimental record leaves the original prior.
No source index has been manufactured as an observed record. -/
theorem source_marginal (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density I) :
    (law mu pi M source).push Prod.fst=mu := by
  apply FiniteLaw.ext
  intro h
  change (∑x : H×Sigma Ω,if x.1=h then
    mu.mass x.1*((tagInstrument pi M).outcomeLaw (source x.1)).mass x.2 else 0)=mu.mass h
  rw [Fintype.sum_prod_type]
  have hr (g : H) :
      (∑r : Sigma Ω,if g=h then mu.mass g*((tagInstrument pi M).outcomeLaw (source g)).mass r else 0)=
        if g=h then mu.mass h else 0 := by
    by_cases hg : g=h
    · subst g
      simp only [ite_true,← Finset.mul_sum,FiniteLaw.total,mul_one]
    · simp only [if_neg hg,Finset.sum_const_zero]
  simp_rw [hr]
  simp

theorem source_context_mass (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density I) (h : H) (c : C) :
    ((law mu pi M source).push (fun x => (x.1,x.2.1))).mass (h,c)=mu.mass h*pi.mass c := by
  change (∑x : H×Sigma Ω,if (x.1,x.2.1)=(h,c) then
    mu.mass x.1*((tagInstrument pi M).outcomeLaw (source x.1)).mass x.2 else 0)=_
  rw [Fintype.sum_prod_type]
  have hr (g : H) :
      (∑r : Sigma Ω,if (g,r.1)=(h,c) then
        mu.mass g*((tagInstrument pi M).outcomeLaw (source g)).mass r else 0)=
        if g=h then mu.mass h*pi.mass c else 0 := by
    by_cases hg : g=h
    · subst g
      have hm := congrArg (fun p : FiniteLaw C => p.mass c) (setting_marginal pi M (source h))
      change (∑r : Sigma Ω,if r.1=c then
        ((tagInstrument pi M).outcomeLaw (source h)).mass r else 0)=pi.mass c at hm
      simp only [Prod.mk.injEq,true_and,ite_true]
      calc
        _=mu.mass h*(∑r : Sigma Ω,if r.1=c then
            ((tagInstrument pi M).outcomeLaw (source h)).mass r else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          split_ifs <;> simp
        _=_ := by rw [hm]
    · simp [Prod.mk.injEq,hg]
  simp_rw [hr]
  simp

theorem supported_mass (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density I)
    (h : H) (c : C) (r : Ω c) (hh : 0 < mu.mass h) (hc : 0 < pi.mass c)
    (hr : 0 < (M c).probability r (source h)) :
    0 < (law mu pi M source).mass (h,⟨c,r⟩) := by
  rw [law_mass]
  exact mul_pos (mul_pos hh hc) hr

/-- Nonvacuity follows from the constructed law's normalization, without an
assumed successful context or target answer. -/
theorem supported_carrier_nonempty (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density I) :
    Nonempty {x : H×Sigma Ω // 0<(law mu pi M source).mass x} := by
  have he : ∃x : H×Sigma Ω,0<(law mu pi M source).mass x := by
    by_contra! hn
    have hz (x : H×Sigma Ω) : (law mu pi M source).mass x=0 :=
      le_antisymm (hn x) ((law mu pi M source).nonneg x)
    have ht := (law mu pi M source).total
    simp_rw [hz] at ht
    norm_num at ht
  obtain ⟨x,hx⟩ := he
  exact ⟨⟨x,hx⟩⟩

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The actual source-indexed whole-reference cq block. The prior weight is
the same one used by the operational carrier; no scalar law is substituted
for the original quantum branch. -/
theorem source_reference_block (mu : FiniteLaw H) (pi : FiniteLaw C)
    (M : ∀ c,Instrument I O (Ω c) (K c)) (source : H → Density (R×I))
    (h : H) (a b : Sigma Ω) (r s : R) (o p : O) :
    mu.mass h • (((tagInstrument pi M).withReference R).recorded.apply (source h)).matrix
      (a,(r,o)) (b,(s,p)) =
      if a=b then (mu.mass h*pi.mass a.1) •
        (((M a.1).withReference R).branch a.2 (source h).matrix (r,o) (s,p)) else 0 := by
  rw [tagged_reference_recorded_entry]
  split_ifs <;> simp [smul_smul,mul_assoc]

#print axioms law
#print axioms law_mass
#print axioms source_marginal
#print axioms source_context_mass
#print axioms supported_mass
#print axioms supported_carrier_nonempty
#print axioms source_reference_block

end SixBirdsBH.Closure.RecordSource
