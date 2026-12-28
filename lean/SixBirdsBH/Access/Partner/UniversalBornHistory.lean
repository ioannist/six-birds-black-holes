import SixBirdsBH.Access.Partner.FiniteIntervalSampler
import SixBirdsBH.Access.Partner.EarlierTagSource

/-! Canonical universal actual tagged Born history.
Author /root/named_native_review; elaboration checked by Root.
ONE fixed H before an arbitrary, possibly INFINITE context type. Each record
samples its ACTUAL conditional JOINT Born law with ONE real seed; no product
of contexts, finite denominator, or simultaneous quantum-output claim.
All pointwise records have positive actual tagged probability. This returns
TAGGED laws, not original uninserted laws for unsuccessful contexts. -/
noncomputable section
open scoped BigOperators ENNReal Matrix Kronecker ComplexOrder
open Set MeasureTheory
namespace SixBirdsBH.P3UniversalBornHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Exploration.PartnerHistory
open SixBirdsBH.P3EarlierTagSource SixBirdsBH.P3FiniteIntervalSampler

/-- Fixed before ALL context families and original diary inputs. -/
abbrev History := Tag × Seed

def qA (h : History) : Bool := h.1.1
def qB (h : History) : Qubit := h.1.2

theorem history_nonempty : Nonempty History :=
  ⟨((false,0),⟨0,by constructor <;> norm_num⟩)⟩

theorem qA_surjective : Function.Surjective qA := by
  intro b
  exact ⟨((b,0),⟨0,by constructor <;> norm_num⟩),rfl⟩

theorem qB_surjective : Function.Surjective qB := by
  intro t
  exact ⟨((false,t),⟨0,by constructor <;> norm_num⟩),rfl⟩

def embed (q : Tag) (u : Seed) : History := (q,u)
private theorem measurable_embed (q : Tag) : Measurable (embed q) :=
  measurable_const.prodMk measurable_id

/-- One probability measure, independent of every context family. -/
def historyMeasure : Measure History :=
  ∑ q : Tag,(ENNReal.ofReal (weight q)) • seedMeasure.map (embed q)

theorem historyMeasure_univ : historyMeasure Set.univ=1 := by
  have hm (q : Tag) : seedMeasure.map (embed q) Set.univ=1 := by
    rw [Measure.map_apply (measurable_embed q) MeasurableSet.univ]
    simpa using seedMeasure_univ
  rw [historyMeasure,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,hm,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => (weight_pos q).le),weight_total]
  norm_num

instance historyMeasure_probability : IsProbabilityMeasure historyMeasure where
  measure_univ := historyMeasure_univ

variable {C : Type*} {O R K : C → Type*}
  [∀ c,Fintype (O c)] [∀ c,DecidableEq (O c)]
  [∀ c,Fintype (R c)] [∀ c,DecidableEq (R c)] [∀ c,Fintype (K c)]

/-- Density is the actual normalized original pair-PVM branch, not a supplied law. -/
def kernel (M : ∀ c,Instrument Quad (O c) (R c) (K c)) (c : C) (q : Tag) :
    FiniteLaw (R c) := (M c).outcomeLaw (density q)

def indexedLaw (M : ∀ c,Instrument Quad (O c) (R c) (K c)) (c : C) (q : Tag) :
    FiniteLaw (Fin (Fintype.card (R c))) where
  mass i := (kernel M c q).mass ((Fintype.equivFin (R c)).symm i)
  nonneg i := (kernel M c q).nonneg _
  total := ((Fintype.equivFin (R c)).symm.sum_comp (kernel M c q).mass).trans
    (kernel M c q).total

/-- Samples the entire dependent finite raw record, including within-record
correlations. The seed and history type do not depend on c or d. -/
def record (M : ∀ c,Instrument Quad (O c) (R c) (K c)) (c : C) (h : History) : R c :=
  (Fintype.equivFin (R c)).symm (sample (indexedLaw M c h.1) h.2)

private theorem record_fiber (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (q : Tag) (r : R c) :
    {u : Seed | record M c (q,u)=r}=
      {u : Seed | sample (indexedLaw M c q) u=Fintype.equivFin (R c) r} := by
  ext u
  constructor
  · intro h
    have he := congrArg (Fintype.equivFin (R c)) h
    simpa only [record,Equiv.apply_symm_apply] using he
  · intro h
    change (Fintype.equivFin (R c)).symm (sample (indexedLaw M c q) u)=r
    rw [h,Equiv.symm_apply_apply]

/-- Exact interval fiber, with all zero Born probabilities skipped pointwise. -/
theorem record_fiber_interval (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (q : Tag) (r : R c) :
    {u : Seed | record M c (q,u)=r}=
      (Subtype.val : Seed → ℝ) ⁻¹' Set.Ico
        (lower (indexedLaw M c q) (Fintype.equivFin (R c) r))
        (upper (indexedLaw M c q) (Fintype.equivFin (R c) r)) := by
  rw [record_fiber,fiber_eq_interval]

/-- Positivity is universal in c,d,h, not outside a context-dependent null set. -/
theorem actual_record_positive (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (d : Bool) (h : History) :
    0<(tagInstrument.comp (M c)).probability (h.1,record M c h) (preparedPhysical d) := by
  rw [SixBirdsBH.P3EarlierTagSource.probability_return]
  apply mul_pos (weight_pos h.1)
  simpa only [indexedLaw,kernel,Instrument.outcomeLaw,record] using
    sample_positive (indexedLaw M c h.1) h.2

/-- Every positive actual conditional record has a point in this SAME H. -/
theorem support_surjective (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (d : Bool) (q : Tag) (r : R c)
    (hp : 0<(tagInstrument.comp (M c)).probability (q,r) (preparedPhysical d)) :
    ∃ u : Seed,record M c (q,u)=r := by
  rw [SixBirdsBH.P3EarlierTagSource.probability_return] at hp
  have hk : 0<(M c).probability r (density q) := by
    have hw := weight_pos q
    nlinarith
  have hi : 0<(indexedLaw M c q).mass (Fintype.equivFin (R c) r) := by
    simpa [indexedLaw,kernel,Instrument.outcomeLaw] using hk
  obtain ⟨u,hu⟩ := sample_surjective_on_support (indexedLaw M c q)
    (Fintype.equivFin (R c) r) hi
  refine ⟨u,?_⟩
  change (Fintype.equivFin (R c)).symm (sample (indexedLaw M c q) u)=r
  rw [hu,Equiv.symm_apply_apply]

theorem record_fiber_measure (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (q : Tag) (r : R c) :
    seedMeasure {u : Seed | record M c (q,u)=r}=
      ENNReal.ofReal ((M c).probability r (density q)) := by
  rw [record_fiber,fiber_measure]
  simp [indexedLaw,kernel,Instrument.outcomeLaw]

theorem weighted_fiber_probability (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (d : Bool) (q : Tag) (r : R c) :
    ENNReal.ofReal (weight q)*seedMeasure {u : Seed | record M c (q,u)=r}=
      ENNReal.ofReal ((tagInstrument.comp (M c)).probability (q,r) (preparedPhysical d)) := by
  rw [record_fiber_measure,SixBirdsBH.P3EarlierTagSource.probability_return,
    ENNReal.ofReal_mul (weight_pos q).le]

/-- A measurable cylinder is exactly a tag and its WHOLE actual raw record. -/
def cylinder (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (q : Tag) (r : R c) : Set History :=
  {h | h.1=q ∧ record M c (q,h.2)=r}

theorem cylinder_eq_actual (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (q : Tag) (r : R c) :
    cylinder M c q r={h : History | h.1=q ∧ record M c h=r} := by
  ext h
  change (h.1=q ∧ record M c (q,h.2)=r) ↔ (h.1=q ∧ record M c h=r)
  constructor
  · rintro ⟨hq,hr⟩
    have he : (q,h.2)=h := Prod.ext hq.symm rfl
    exact ⟨hq,by rw [← he]; exact hr⟩
  · rintro ⟨hq,hr⟩
    have he : (q,h.2)=h := Prod.ext hq.symm rfl
    exact ⟨hq,by rw [he]; exact hr⟩

private theorem cylinder_measurable (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (q : Tag) (r : R c) : MeasurableSet (cylinder M c q r) := by
  have hf : MeasurableSet {u : Seed | record M c (q,u)=r} := by
    rw [record_fiber_interval]
    exact measurableSet_Ico.preimage measurable_subtype_coe
  change MeasurableSet ((Prod.fst ⁻¹' {q}) ∩
    (Prod.snd ⁻¹' {u : Seed | record M c (q,u)=r}))
  exact ((measurableSet_singleton q).preimage measurable_fst).inter
    (hf.preimage measurable_snd)

/-- Exact probability under the ONE normalized H measure, for every context. -/
theorem actual_cylinder_probability (M : ∀ c,Instrument Quad (O c) (R c) (K c))
    (c : C) (d : Bool) (q : Tag) (r : R c) :
    historyMeasure (cylinder M c q r)=
      ENNReal.ofReal ((tagInstrument.comp (M c)).probability (q,r) (preparedPhysical d)) := by
  rw [historyMeasure,Measure.finset_sum_apply]
  have ht (q' : Tag) :
      (ENNReal.ofReal (weight q') • seedMeasure.map (embed q')) (cylinder M c q r)=
        if q'=q then ENNReal.ofReal (weight q)*
          seedMeasure {u : Seed | record M c (q,u)=r} else 0 := by
    rw [Measure.smul_apply,Measure.map_apply (measurable_embed q') (cylinder_measurable M c q r)]
    by_cases hq : q'=q
    · subst q'
      simp [cylinder,embed]
    · have he : embed q' ⁻¹' cylinder M c q r=∅ := by
        ext u
        simp [cylinder,embed,hq]
      simp [hq,he]
  simp_rw [ht]
  simpa using weighted_fiber_probability M c d q r

/-- Literal set factorization on fixed H iff ACTUAL paired zero-error on
BOTH original inputs. Every full raw-record readout is allowed. -/
theorem factorization_iff_actual_zeroerror
    (M : ∀ c,Instrument Quad (O c) (R c) (K c)) (c : C) (f : R c → Tag) :
    (∀ h : History,f (record M c h)=h.1) ↔
      ∀ (d : Bool) (q : Tag) (r : R c),q≠f r →
        (tagInstrument.comp (M c)).probability (q,r) (preparedPhysical d)=0 := by
  constructor
  · intro hf d q r hwrong
    have hn : ¬0<(tagInstrument.comp (M c)).probability (q,r) (preparedPhysical d) := by
      intro hp
      obtain ⟨u,hu⟩ := support_surjective M c d q r hp
      have he := hf (q,u)
      rw [hu] at he
      exact hwrong he.symm
    exact le_antisymm (le_of_not_gt hn)
      ((tagInstrument.comp (M c)).probability_nonnegative (q,r) (preparedPhysical d))
  · intro hp h
    by_contra hn
    have hz := hp false h.1 (record M c h) (Ne.symm hn)
    have hpos := actual_record_positive M c false h
    rw [hz] at hpos
    exact (lt_irrefl 0) hpos

theorem pair_factorization_iff_actual_zeroerror
    (M : ∀ c,Instrument Quad (O c) (R c) (K c)) (c : C)
    (alpha : R c → Bool) (beta : R c → Qubit) :
    (∀ h : History,alpha (record M c h)=qA h ∧ beta (record M c h)=qB h) ↔
      ∀ (d : Bool) (q : Tag) (r : R c),q≠(alpha r,beta r) →
        (tagInstrument.comp (M c)).probability (q,r) (preparedPhysical d)=0 := by
  constructor
  · intro h
    apply (factorization_iff_actual_zeroerror M c (fun r => (alpha r,beta r))).mp
    intro h'
    exact Prod.ext (h h').1 (h h').2
  · intro h
    have hp := (factorization_iff_actual_zeroerror M c (fun r => (alpha r,beta r))).mpr h
    intro h'
    exact ⟨congrArg Prod.fst (hp h'),congrArg Prod.snd (hp h')⟩

end SixBirdsBH.P3UniversalBornHistory
