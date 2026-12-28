import SixBirdsBH.Examples.CliffordRecognition
import SixBirdsBH.Access.PhaseSource
import SixBirdsBH.Architecture.PredictiveQuotient

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
variable {W : Type*} [Fintype W] [DecidableEq W]

def cxAction (c t : W) (b : Basis W) : Basis W :=
  Function.update b t (if b c=0 then b t else if b t=0 then 1 else 0)

theorem cx_action_coordinates (c t : W) (hne : c≠t) (a b : Basis W) :
    (a c=b c ∧ a t=(if b c=0 then b t else if b t=0 then 1 else 0)) ∧
      (fun w : {w : W // w≠c ∧ w≠t} => a w.val)=
      (fun w : {w : W // w≠c ∧ w≠t} => b w.val) ↔ a=cxAction c t b := by
  constructor
  · rintro ⟨⟨hc,ht⟩,hr⟩
    funext q
    by_cases hqt : q=t
    · subst q; simpa [cxAction] using ht
    · by_cases hqc : q=c
      · subst q; simpa [cxAction,hne] using hc
      · have he := congrFun hr ⟨q,hqc,hqt⟩
        simpa [cxAction,hqt] using he
  · rintro rfl
    constructor
    · constructor <;> simp [cxAction,hne]
    · funext q
      simp [cxAction,q.property.2]

theorem cx_basis_column (c t : W) (hne : c≠t) (a b : Basis W) :
    (CliffordGate.cx c t hne).matrix a b=if a=cxAction c t b then 1 else 0 := by
  rw [cxGate_matrix_apply]
  simp only [cxMatrix]
  by_cases he : a=cxAction c t b
  · obtain ⟨⟨hc,ht⟩,hr⟩ := (cx_action_coordinates c t hne a b).mpr he
    rw [if_pos ⟨hc,ht⟩,if_pos hr,if_pos he]
    norm_num
  · have hn := fun hc => he ((cx_action_coordinates c t hne a b).mp hc)
    split_ifs <;> simp_all

theorem cx_basis_return (c t : W) (hne : c≠t) (b : Basis W) :
    (basisState b).encode (CliffordGate.cx c t hne).matrix
      (CliffordGate.isClifford _).1=basisState (cxAction c t b) := by
  apply density_ext
  ext a z
  rw [SixBirdsBH.Examples.basis_encoded_matrix]
  simp [cx_basis_column,basisState,Density.pure,Matrix.vecMulVec]

variable {K S : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S]

def sourceBit (h : K) : Basis (K ⊕ S) := Sum.elim (fun k => if k=h then 1 else 0) (fun _ => 0)
def preparedBit (sector : K → S) (h : K) : Basis (K ⊕ S) :=
  Sum.elim (fun k => if k=h then 1 else 0) (fun s => if s=sector h then 1 else 0)
def copyGate (sector : K → S) (k : K) : CliffordGate (K ⊕ S) :=
  .cx (.inl k) (.inr (sector k)) (by simp)

theorem copy_other_source (sector : K → S) (h k : K) (hkh : k≠h) :
    cxAction (.inl k) (.inr (sector k)) (sourceBit (S:=S) h)=sourceBit h := by
  funext q
  simp [cxAction,sourceBit,hkh]

theorem copy_other_prepared (sector : K → S) (h k : K) (hkh : k≠h) :
    cxAction (.inl k) (.inr (sector k)) (preparedBit sector h)=preparedBit sector h := by
  funext q
  simp [cxAction,preparedBit,hkh]

theorem copy_selected_source (sector : K → S) (h : K) :
    cxAction (.inl h) (.inr (sector h)) (sourceBit (S:=S) h)=preparedBit sector h := by
  funext q
  cases q with
  | inl k => simp [cxAction,sourceBit,preparedBit]
  | inr s =>
    by_cases hs : s=sector h
    · subst s; simp [cxAction,sourceBit,preparedBit]
    · simp [cxAction,sourceBit,preparedBit,hs]

theorem word_cons_density (ρ : Density (Basis W)) (g : CliffordGate W)
    (gs : List (CliffordGate W)) :
    ρ.encode (cliffordCircuitMatrix (g::gs)) (cliffordCircuit_isClifford _).1=
      (ρ.encode g.matrix g.isClifford.1).encode (cliffordCircuitMatrix gs)
        (cliffordCircuit_isClifford _).1 := by
  exact (density_encode_comp ρ g.matrix (cliffordCircuitMatrix gs)
    g.isClifford.1 (cliffordCircuit_isClifford _).1 (cliffordCircuit_isClifford (g::gs)).1).symm

theorem copy_list_fixed_source (sector : K → S) (h : K) (ks : List K)
    (hh : h∉ks) :
    (basisState (sourceBit (S:=S) h)).encode (cliffordCircuitMatrix (ks.map (copyGate sector)))
      (cliffordCircuit_isClifford _).1=basisState (sourceBit h) := by
  induction ks with
  | nil => exact density_encode_identity _ _
  | cons k ks ih =>
    have hk : k≠h := by intro he; exact hh (by simp [he])
    have ht : h∉ks := by intro hm; exact hh (by simp [hm])
    rw [List.map_cons,word_cons_density]
    simp only [copyGate]
    rw [cx_basis_return,copy_other_source sector h k hk]
    exact ih ht

theorem copy_list_fixed_prepared (sector : K → S) (h : K) (ks : List K)
    (hh : h∉ks) :
    (basisState (preparedBit sector h)).encode (cliffordCircuitMatrix (ks.map (copyGate sector)))
      (cliffordCircuit_isClifford _).1=basisState (preparedBit sector h) := by
  induction ks with
  | nil => exact density_encode_identity _ _
  | cons k ks ih =>
    have hk : k≠h := by intro he; exact hh (by simp [he])
    have ht : h∉ks := by intro hm; exact hh (by simp [hm])
    rw [List.map_cons,word_cons_density]
    simp only [copyGate]
    rw [cx_basis_return,copy_other_prepared sector h k hk]
    exact ih ht

theorem copy_list_selected (sector : K → S) (h : K) (ks : List K)
    (hn : ks.Nodup) (hh : h∈ks) :
    (basisState (sourceBit (S:=S) h)).encode (cliffordCircuitMatrix (ks.map (copyGate sector)))
      (cliffordCircuit_isClifford _).1=basisState (preparedBit sector h) := by
  induction ks with
  | nil => simp at hh
  | cons k ks ih =>
    rw [List.map_cons,word_cons_density]
    simp only [copyGate]
    rw [cx_basis_return]
    by_cases hk : k=h
    · subst k
      rw [copy_selected_source]
      exact copy_list_fixed_prepared sector h ks (List.nodup_cons.mp hn).1
    · rw [copy_other_source sector h k hk]
      exact ih (List.nodup_cons.mp hn).2 (by simpa [Ne.symm hk] using hh)

def copyWord (sector : K → S) : List (CliffordGate (K ⊕ S)) :=
  (Finset.univ.toList : List K).map (copyGate sector)

/-- One fixed word, independent of the unknown h; no source-indexed circuit. -/
theorem copy_word_source_return (sector : K → S) (h : K) :
    (basisState (sourceBit (S:=S) h)).encode (cliffordCircuitMatrix (copyWord sector))
      (cliffordCircuit_isClifford _).1=basisState (preparedBit sector h) := by
  exact copy_list_selected sector h Finset.univ.toList (Finset.nodup_toList _)
    (by simp)

end SixBirdsBH.Horizon
