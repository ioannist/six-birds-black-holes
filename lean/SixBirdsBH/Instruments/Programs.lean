import SixBirdsBH.Instruments.Composition

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

universe u v
variable {A : Type u} {Ω : A → Type v} [∀ a,Fintype (Ω a)] [∀ a,DecidableEq (Ω a)]
variable {I : Type*} [Fintype I] [DecidableEq I]

def ProgramHistory (Ω : A → Type v) : List A → Type v
  | [] => PUnit.{v+1}
  | a::w => Ω a × ProgramHistory Ω w

instance programHistoryFintype (w : List A) : Fintype (ProgramHistory Ω w) := by
  induction w with
  | nil => exact inferInstanceAs (Fintype PUnit.{v+1})
  | cons a w ih => letI := ih; exact inferInstanceAs (Fintype (Ω a × ProgramHistory Ω w))
instance programHistoryDecidable (w : List A) : DecidableEq (ProgramHistory Ω w) := by
  induction w with
  | nil => exact inferInstanceAs (DecidableEq PUnit.{v+1})
  | cons a w ih => letI := ih; exact inferInstanceAs (DecidableEq (Ω a × ProgramHistory Ω w))

def programWord (M : ∀ a,Instrument I I (Ω a) Unit) :
    (w : List A) → ProgramHistory Ω w → CMatrix I I
  | [],_ => 1
  | a::w,h => programWord M w h.2*(M a).op h.1 ()

theorem programWord_complete (M : ∀ a,Instrument I I (Ω a) Unit) (w : List A) :
    ∑ h,(programWord M w h)ᴴ*programWord M w h=1 := by
  induction w with
  | nil => simp [ProgramHistory,programWord]
  | cons a w ih =>
    change (∑ h : Ω a × ProgramHistory Ω w,
      (programWord M w h.2*(M a).op h.1 ())ᴴ*(programWord M w h.2*(M a).op h.1 ()))=1
    rw [Fintype.sum_prod_type]
    calc
      _=∑ b,((M a).op b ())ᴴ*(∑ h,(programWord M w h)ᴴ*programWord M w h)*(M a).op b () := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _=1 := by
        rw [ih]
        simp only [Matrix.mul_one]
        simpa only [Fintype.sum_unique] using (M a).complete

def program (M : ∀ a,Instrument I I (Ω a) Unit) (w : List A) :
    Instrument I I (ProgramHistory Ω w) Unit where
  op h _ := programWord M w h
  complete := by simpa only [Fintype.sum_unique] using programWord_complete M w

def historyAppend : (u v : List A) →
    (ProgramHistory Ω u × ProgramHistory Ω v) ≃ ProgramHistory Ω (u++v)
  | [],_ =>
    { toFun := Prod.snd, invFun := fun h => (PUnit.unit,h)
      left_inv := fun p => by cases p.1; rfl
      right_inv := fun _ => rfl }
  | _::u,v => (Equiv.prodAssoc _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (historyAppend u v))

theorem programWord_append (M : ∀ a,Instrument I I (Ω a) Unit) (u v : List A)
    (p : ProgramHistory Ω u) (q : ProgramHistory Ω v) :
    programWord M (u++v) (historyAppend u v (p,q))=programWord M v q*programWord M u p := by
  induction u with
  | nil => simp [programWord,historyAppend]
  | cons a u ih =>
    change programWord M (u++v) (historyAppend u v (p.2,q))*(M a).op p.1 ()=_
    rw [ih]
    exact Matrix.mul_assoc _ _ _

theorem program_append_branch (M : ∀ a,Instrument I I (Ω a) Unit) (u v : List A)
    (p : ProgramHistory Ω u) (q : ProgramHistory Ω v) (P : CMatrix I I) :
    (program M (u++v)).branch (historyAppend u v (p,q)) P=
      (program M v).branch q ((program M u).branch p P) := by
  simp only [Instrument.branch,krausMap,program,Fintype.sum_unique,
    programWord_append,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem program_append_recorded (M : ∀ a,Instrument I I (Ω a) Unit) (u v : List A) (ρ : Density I) :
    (program M (u++v)).recorded.apply ρ=
      (((program M u).sequential (program M v) ρ).reindex
        (Equiv.prodCongr (historyAppend (Ω:=Ω) u v) (Equiv.refl I))) := by
  rw [← Instrument.comp_recorded]
  apply density_ext
  ext ⟨h,o⟩ ⟨g,p⟩
  obtain ⟨⟨hu,hv⟩,rfl⟩ := (historyAppend (Ω:=Ω) u v).surjective h
  obtain ⟨⟨gu,gv⟩,rfl⟩ := (historyAppend (Ω:=Ω) u v).surjective g
  simp only [Density.reindex,Matrix.submatrix_apply,Equiv.prodCongr_symm,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply,Equiv.refl_symm,Equiv.refl_apply]
  rw [Instrument.recorded_entry,Instrument.recorded_entry]
  simp only [(historyAppend (Ω:=Ω) u v).injective.eq_iff]
  split_ifs
  · rw [program_append_branch,Instrument.comp_branch]
  · rfl

def programReadout {B : Type*} [Fintype B] [DecidableEq B]
    (M : ∀ a,Instrument I I (Ω a) Unit) (w : List A)
    (decode : ProgramHistory Ω w → B) (ρ : Density I) : FiniteLaw B :=
  ((program M w).outcomeLaw ρ).push decode

theorem program_empty_readout {B : Type*} [Fintype B] [DecidableEq B]
    (M : ∀ a,Instrument I I (Ω a) Unit) (decode : ProgramHistory Ω [] → B) (ρ : Density I) :
    programReadout M [] decode ρ=FiniteLaw.point (decode PUnit.unit) := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : PUnit.{v+1},if decode h=b then (program M []).probability h ρ else 0)=_
  rw [Fintype.sum_unique]
  simp [programReadout,FiniteLaw.push,FiniteLaw.point,Instrument.outcomeLaw,
    Instrument.probability,Instrument.branch,krausMap,program,programWord,ρ.trace_one,eq_comm]

end SixBirdsBH.Instruments
