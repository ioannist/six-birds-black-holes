import SixBirdsBH.Decoding.PauliMeasurements

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

/-- Full chronological records for fixed-in-advance one-wire X/Z words. -/
def MeasurementHistory : List MeasurementAxis → Type
  | [] => Unit
  | _::w => Qubit × MeasurementHistory w

instance measurementHistoryFintype (w : List MeasurementAxis) : Fintype (MeasurementHistory w) := by
  induction w with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons a w ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Qubit × MeasurementHistory w))

instance measurementHistoryDecidable (w : List MeasurementAxis) : DecidableEq (MeasurementHistory w) := by
  induction w with
  | nil => exact inferInstanceAs (DecidableEq Unit)
  | cons a w ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Qubit × MeasurementHistory w))

def measurementWordOp : (w : List MeasurementAxis) → MeasurementHistory w → CMatrix Qubit Qubit
  | [],_ => 1
  | a::w,h => measurementWordOp w h.2*a.povm.effect h.1

theorem measurementWord_complete (w : List MeasurementAxis) :
    ∑ h,(measurementWordOp w h)ᴴ*measurementWordOp w h=1 := by
  induction w with
  | nil => simp [MeasurementHistory,measurementWordOp]
  | cons a w ih =>
    change (∑ h : Qubit × MeasurementHistory w,
      (measurementWordOp w h.2*a.povm.effect h.1)ᴴ*(measurementWordOp w h.2*a.povm.effect h.1))=1
    rw [Fintype.sum_prod_type]
    calc
      _=∑ b,(a.povm.effect b)ᴴ*(∑ h,(measurementWordOp w h)ᴴ*measurementWordOp w h)*a.povm.effect b := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _=1 := by
        rw [ih]
        simp only [Matrix.mul_one]
        exact projective_kraus_complete a.povm a.projective

def measurementProgram (w : List MeasurementAxis) : Instrument Qubit Qubit (MeasurementHistory w) Unit where
  op h _ := measurementWordOp w h
  complete := by simpa only [Fintype.sum_unique] using measurementWord_complete w

def measurementAppend : (u v : List MeasurementAxis) →
    (MeasurementHistory u × MeasurementHistory v) ≃ MeasurementHistory (u++v)
  | [],_ =>
    { toFun := Prod.snd
      invFun h := ((),h)
      left_inv p := by cases p.1; rfl
      right_inv _ := rfl }
  | _::u,v => (Equiv.prodAssoc Qubit (MeasurementHistory u) (MeasurementHistory v)).trans
      (Equiv.prodCongr (Equiv.refl Qubit) (measurementAppend u v))

theorem measurementWord_append (u v : List MeasurementAxis)
    (p : MeasurementHistory u) (q : MeasurementHistory v) :
    measurementWordOp (u++v) (measurementAppend u v (p,q))=
      measurementWordOp v q*measurementWordOp u p := by
  induction u with
  | nil => simp [measurementWordOp,measurementAppend]
  | cons a u ih =>
    change measurementWordOp (u++v) (measurementAppend u v (p.2,q))*a.povm.effect p.1=_
    rw [ih]
    exact Matrix.mul_assoc _ _ _

theorem measurementProgram_append_branch (u v : List MeasurementAxis)
    (p : MeasurementHistory u) (q : MeasurementHistory v) (P : CMatrix Qubit Qubit) :
    (measurementProgram (u++v)).branch (measurementAppend u v (p,q)) P=
      (measurementProgram v).branch q ((measurementProgram u).branch p P) := by
  simp only [Instrument.branch,krausMap,measurementProgram,Fintype.sum_unique,
    measurementWord_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem measurementProgram_append_recorded (u v : List MeasurementAxis) (ρ : Density Qubit) :
    (measurementProgram (u++v)).recorded.apply ρ=
      (((measurementProgram u).sequential (measurementProgram v) ρ).reindex
        (Equiv.prodCongr (measurementAppend u v) (Equiv.refl Qubit))) := by
  rw [← Instrument.comp_recorded]
  apply density_ext
  ext ⟨h,o⟩ ⟨g,p⟩
  obtain ⟨⟨hu,hv⟩,rfl⟩ := (measurementAppend u v).surjective h
  obtain ⟨⟨gu,gv⟩,rfl⟩ := (measurementAppend u v).surjective g
  simp only [Density.reindex,Matrix.submatrix_apply,Equiv.prodCongr_symm,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply,Equiv.refl_symm,Equiv.refl_apply]
  change ((measurementProgram (u++v)).recorded.apply ρ).matrix
      (measurementAppend u v (hu,hv),o) (measurementAppend u v (gu,gv),p)=
    (((measurementProgram u).comp (measurementProgram v)).recorded.apply ρ).matrix ((hu,hv),o) ((gu,gv),p)
  rw [Instrument.recorded_entry,Instrument.recorded_entry]
  simp only [(measurementAppend u v).injective.eq_iff]
  split_ifs
  · rw [measurementProgram_append_branch,Instrument.comp_branch]
  · rfl

/-- Measurement rounds are the only charged quantum primitives here. There
are zero fresh ancillas; all classical maps of the retained history are free. -/
def measurementReadout (w : List MeasurementAxis) (decode : MeasurementHistory w → Qubit)
    (ρ : Density Qubit) : FiniteLaw Qubit := ((measurementProgram w).outcomeLaw ρ).push decode

theorem measurement_empty_readout (decode : MeasurementHistory [] → Qubit) (ρ : Density Qubit) :
    measurementReadout [] decode ρ=FiniteLaw.point (decode ()) := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : Unit,if decode h=b then (measurementProgram []).probability h ρ else 0)=_
  rw [Fintype.sum_unique]
  simp [measurementReadout,FiniteLaw.push,FiniteLaw.point,Instrument.outcomeLaw,
    Instrument.probability,Instrument.branch,krausMap,measurementProgram,measurementWordOp,ρ.trace_one,eq_comm]

theorem measurement_single_probability (a : MeasurementAxis) (b : Qubit)
    (u : Unit) (ρ : Density Qubit) :
    (measurementProgram [a]).probability (b,u) ρ=a.instrument.probability b ρ := by
  simp [Instrument.probability,Instrument.branch,krausMap,measurementProgram,
    measurementWordOp,MeasurementAxis.instrument,luders]

theorem measurement_x_readout (d : Qubit) :
    measurementReadout [.x] Prod.fst (hadamardDiary d)=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : Qubit × Unit,if h.1=b then (measurementProgram [.x]).probability h (hadamardDiary d) else 0)=_
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,FiniteLaw.point]
  exact (measurement_single_probability .x b () (hadamardDiary d)).trans
    ((luders_probability xPOVM xPOVM_projective b (hadamardDiary d)).trans
      (xPOVM_hadamard_probability d b))

def MeasurementSuccess (states : Qubit → Density Qubit) (w : List MeasurementAxis)
    (decode : MeasurementHistory w → Qubit) : Prop := ∀ d,measurementReadout w decode (states d)=FiniteLaw.point d

theorem measurement_empty_impossible (states : Qubit → Density Qubit)
    (decode : MeasurementHistory [] → Qubit) : ¬MeasurementSuccess states [] decode := by
  intro hs
  have h0 := hs 0
  have h1 := hs 1
  rw [measurement_empty_readout] at h0 h1
  have he := congrArg (fun p : FiniteLaw Qubit => p.mass 0) (h0.symm.trans h1)
  norm_num [FiniteLaw.point] at he

def MeasurementAtRounds (states : Qubit → Density Qubit) (b : ℕ) : Prop :=
  ∃ w : List MeasurementAxis,∃ decode : MeasurementHistory w → Qubit,
    w.length≤b ∧ MeasurementSuccess states w decode

theorem hadamard_measurement_minimum (b : ℕ) : MeasurementAtRounds hadamardDiary b ↔ 1≤b := by
  constructor
  · rintro ⟨w,decode,hw,hs⟩
    by_contra hn
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact measurement_empty_impossible _ _ hs
  · intro h
    exact ⟨[.x],Prod.fst,by simpa using h,measurement_x_readout⟩

end SixBirdsBH.Decoding
