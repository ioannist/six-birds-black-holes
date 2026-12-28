import SixBirdsBH.Closure.TemporalSource
import SixBirdsBH.Limits.NativeWordSource

/-! ACTUAL non-Clifford NativeSchedule semantics for the same temporal syntax.
The first tick executes the retained initial native word; later ticks execute
the actual typed shrinking-hole suffix blocks. Source legality and the prefix
matrix return are derived from those words. No prefix/source equality is an
input field. Native and infaller arms and ancillary preparation/discard are the
same accepted physical constructors as TemporalSource. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.NativeEvolution

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Closure.TemporalProgram SixBirdsBH.Closure.TemporalSource
attribute [local instance] Classical.propDecidable

private theorem finRange_filter_step (n k : ℕ) (hk : k<n) :
    (List.finRange n).filter (fun c => c.val<k+1) =
      (List.finRange n).filter (fun c => c.val<k) ++ [⟨k,hk⟩] := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [List.finRange_succ, List.filter_map, Function.comp_def]
    | succ k =>
      have hi := ih k (by omega)
      simpa [List.finRange_succ, List.filter_map, List.map_append, List.map_map,
        Function.comp_def, Nat.succ_eq_add_one] using
        congrArg (fun l : List (Fin n) => (0:Fin (n+1)) :: l.map Fin.succ) hi

variable {P : Type} {n : ℕ} [Fintype P] [DecidableEq P]
  {order : P ≃ Fin (n+1)}

/-- Literal native word executed before the next emission. -/
def tickWord (S : NativeSchedule order) (t : Fin (n+1)) : List (NativeLetter P) :=
  if ht : t.val=0 then S.initial
  else S.fullSuffixBlock ⟨t.val-1, by have := t.isLt; omega⟩

def tickMatrix (S : NativeSchedule order) (t : Fin (n+1)) : CMatrix (Basis P) (Basis P) :=
  nativeListMatrix (tickWord S t)

theorem tick_isometry (S : NativeSchedule order) (t : Fin (n+1)) : IsEncoding (tickMatrix S t) :=
  native_list_isometry _

/-- Actual suffix legality, including an unrestricted initial word only while
the entire physical register is still in the hole at clock zero. -/
theorem tick_word_legal (S : NativeSchedule order) (t : Fin (n+1))
    (g : NativeLetter P) (hg : g ∈ tickWord S t) (w : P) (hw : g.toPlaced.touches w) :
    t.val ≤ (order w).val := by
  by_cases ht : t.val=0
  · simp [ht]
  · have hc := S.suffix_block_legal
      ⟨t.val-1, by have := t.isLt; omega⟩ g (by simpa [tickWord,ht] using hg) w hw
    change t.val-1+1 ≤ (order w).val at hc
    omega

theorem suffixPrefixWord_step (S : NativeSchedule order) (t : ℕ) (ht : 0<t) (hn : t≤n) :
    S.suffixPrefixWord (t+1) = S.suffixPrefixWord t ++
      S.fullSuffixBlock ⟨t-1, by omega⟩ := by
  have hi := finRange_filter_step n (t-1) (by omega)
  have ht1 : t-1+1=t := by omega
  have hf : (List.finRange n).filter (fun c => c.val+1<t+1) =
      (List.finRange n).filter (fun c => c.val+1<t) ++ [⟨t-1,by omega⟩] := by
    simpa only [Nat.add_lt_add_iff_right, ht1, Nat.lt_sub_iff_add_lt] using hi
  unfold NativeSchedule.suffixPrefixWord
  rw [hf, List.flatMap_append]
  simp

/-- The accepted prefix uses EXACTLY this chronological initial/suffix word. -/
theorem prefixWord_step (S : NativeSchedule order) (t : Fin (n+1)) :
    S.prefixWord (t.val+1) = S.prefixWord t.val ++ tickWord S t := by
  by_cases ht : t.val=0
  · simp [NativeSchedule.prefixWord, NativeSchedule.suffixPrefixWord, tickWord, ht]
  · have hn : t.val≤n := by have := t.isLt; omega
    have hs := suffixPrefixWord_step S t.val (Nat.pos_of_ne_zero ht) hn
    simp only [NativeSchedule.prefixWord, if_neg (by omega : t.val+1≠0), if_neg ht]
    rw [hs]
    simp [tickWord, ht, List.append_assoc]

theorem prefixMatrix_step (S : NativeSchedule order) (t : Fin (n+1)) :
    tickMatrix S t*S.prefixMatrix t.val = S.prefixMatrix (t.val+1) := by
  unfold tickMatrix NativeSchedule.prefixMatrix
  rw [prefixWord_step, native_list_append]

variable {a : ℕ} {F : Fin (n+1+1) → Type} [∀ t, Fintype (F t)]
  (Ω K : Sigma F → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    Instrument (Basis (Selected (support i))) (Basis (Selected (support i))) (Ω i) (K i))

/-- Actual non-Clifford source ticks with unchanged native and infaller arms.
The source word appears only in semantics, never in syntactic admission. -/
def instruction (S : NativeSchedule order) : (i : Action order a F) →
    Instrument (Physical P a) (Physical P a) (Outcome Ω i) (Hidden K i)
  | .inl t =>
    { op := fun _ _ => (physicalExtension a
        (Instrument.ofChannel (isometryFamily (tickMatrix S t) (tick_isometry S t)))).op () ()
      complete := by
        simpa [Outcome,Hidden] using
          (physicalExtension a (Instrument.ofChannel
            (isometryFamily (tickMatrix S t) (tick_isometry S t)))).complete }
  | .inr (.inl ⟨t,i⟩) => nativeInstrument order a t.val i
  | .inr (.inr i) => physicalExtension a (localPhysicalInstrument (support i) (primitive i))

def program (S : NativeSchedule order) (w : List (Action order a F)) :=
  chronology (instruction Ω K support primitive S) w

theorem program_reference_recorded_entry {R : Type} [Fintype R] [DecidableEq R]
    (S : NativeSchedule order) (w : List (Action order a F))
    (rho : Density (R × Physical P a)) (h g : VisibleHistory Ω w)
    (r s : R) (x y : Physical P a) :
    (((program Ω K support primitive S w).withReference R).recorded.apply rho).matrix
      (h,(r,x)) (g,(s,y)) =
      if h=g then branchFold (fun i => (instruction Ω K support primitive S i).withReference R)
        w h rho.matrix (r,x) (s,y) else 0 :=
  chronology_reference_recorded_entry _ _ _ _ _ _ _ _ _

def realized (S : NativeSchedule order) (w : List (Action order a F)) :=
  ((Instrument.ofChannel (prepare (P:=P) a)).comp
    (program Ω K support primitive S w)).comp (Instrument.ofChannel (discard (P:=P) a))

theorem realized_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : NativeSchedule order) (w : List (Action order a F))
    (h : VisibleHistory Ω w) (X : CMatrix (R × Basis P) _) :
    ((realized Ω K support primitive S w).withReference R).branch (((),h),()) X =
      ((Instrument.ofChannel (discard (P:=P) a)).withReference R).branch ()
        (branchFold (fun i => (instruction Ω K support primitive S i).withReference R) w h
          (((Instrument.ofChannel (prepare (P:=P) a)).withReference R).branch () X)) := by
  rw [realized, reference_comp_branch, reference_comp_branch, program,
    chronology_reference_branch]

theorem tick_operator (S : NativeSchedule order) (t : Fin (n+1)) (h : PUnit) :
    (instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).op h () =
      augmentedMatrix a (tickMatrix S t) := by
  have hp := physicalExtension_operator a
    (Instrument.ofChannel (isometryFamily (tickMatrix S t) (tick_isometry S t))) () ()
  have hi := congrArg (relocate (sumBasisEquiv P (Fin a)).symm) hp
  simpa only [relocate_symm, augmentedMatrix] using hi

theorem tick_branch (S : NativeSchedule order) (t : Fin (n+1)) (h : PUnit)
    (X : CMatrix (Physical P a) _) :
    (instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).branch h X =
      augmentedMatrix a (tickMatrix S t)*X*(augmentedMatrix a (tickMatrix S t))ᴴ := by
  change (∑ k : Unit,
    (instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).op h k * X *
      ((instruction Ω K support primitive S (tick (a:=a) (F:=F) t)).op h k)ᴴ) = _
  simp only [Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl, tick_operator]

/-- Actual bare chronology to the SAME accepted NativeSchedule prefix matrix,
on arbitrary complex inputs, not a proof-assuming source equality field. -/
theorem bare_branch (S : NativeSchedule order) (t : ℕ) (ht : t≤n+1)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (Physical P a) _) :
    (program Ω K support primitive S (bareWord order a F t ht)).branch h X =
      augmentedMatrix a (S.prefixMatrix t)*X*(augmentedMatrix a (S.prefixMatrix t))ᴴ := by
  induction t generalizing X with
  | zero => simp [program, chronology_branch, branchFold, bareWord, S.zero_prefix,
      augmentedMatrix_one]
  | succ t ih =>
    let ht' : t<n+1 := by omega
    change (chronology (instruction Ω K support primitive S)
      (bareWord order a F t (by omega) ++ [tick ⟨t,ht'⟩])).branch h X = _
    obtain ⟨⟨p,q⟩,rfl⟩ := (historyAppend (Ω:=Outcome Ω)
      (bareWord order a F t (by omega)) [tick ⟨t,ht'⟩]).surjective h
    rw [chronology_append_branch]
    change (chronology (instruction Ω K support primitive S) [tick ⟨t,ht'⟩]).branch q
      ((program Ω K support primitive S (bareWord order a F t (by omega))).branch p X) = _
    rw [ih, chronology_branch]
    change (instruction Ω K support primitive S (tick ⟨t,ht'⟩)).branch q.1 _ = _
    rw [tick_branch]
    have hc : augmentedMatrix a (S.prefixMatrix (t+1)) =
        augmentedMatrix a (tickMatrix S ⟨t,ht'⟩)*augmentedMatrix a (S.prefixMatrix t) := by
      rw [← prefixMatrix_step S ⟨t,ht'⟩, augmentedMatrix_mul]
    rw [hc, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem bare_realized_branch (S : NativeSchedule order) (t : ℕ) (ht : t≤n+1)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (Basis P) _) :
    (realized Ω K support primitive S (bareWord order a F t ht)).branch (((),h),()) X =
      S.prefixMatrix t*X*(S.prefixMatrix t)ᴴ := by
  rw [realized, Instrument.comp_branch, Instrument.comp_branch]
  change krausMap (discard (P:=P) a).op
    ((program Ω K support primitive S (bareWord order a F t ht)).branch h
      (krausMap (prepare (P:=P) a).op X)) = _
  rw [bare_branch]
  exact ancillary_sandwich _ _ _

/-- All untouched Ref/E_F entries are retained in the actual source return. -/
theorem bare_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (S : NativeSchedule order) (t : ℕ) (ht : t≤n+1)
    (h : VisibleHistory Ω (bareWord order a F t ht)) (X : CMatrix (R × Basis P) _) :
    ((realized Ω K support primitive S (bareWord order a F t ht)).withReference R).branch
      (((),h),()) X =
      ((1 : CMatrix R R) ⊗ₖ S.prefixMatrix t)*X*
        (((1 : CMatrix R R) ⊗ₖ S.prefixMatrix t))ᴴ := by
  ext ⟨r,p⟩ ⟨s,q⟩
  rw [reference_branch_block, bare_realized_branch]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite, ite_mul, mul_ite]

#print axioms tickWord
#print axioms tickMatrix
#print axioms tick_isometry
#print axioms tick_word_legal
#print axioms suffixPrefixWord_step
#print axioms prefixWord_step
#print axioms prefixMatrix_step
#print axioms instruction
#print axioms program
#print axioms program_reference_recorded_entry
#print axioms realized
#print axioms realized_reference_branch
#print axioms tick_operator
#print axioms tick_branch
#print axioms bare_branch
#print axioms bare_realized_branch
#print axioms bare_reference_branch

end SixBirdsBH.Closure.NativeEvolution
