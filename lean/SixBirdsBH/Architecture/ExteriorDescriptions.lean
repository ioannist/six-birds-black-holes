import SixBirdsBH.Architecture.FiniteDescriptions
import SixBirdsBH.Architecture.SpectralDescription

noncomputable section
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {C K W H : Type*} [Fintype W] [DecidableEq W] {k N : ℕ}

/-- Clock, faithful spectral key, and bounded-precision laws of the declared
local tests. These are law coordinates, not a simultaneous sampled record. -/
abbrev ExteriorView (C K W : Type*) [Fintype W] [DecidableEq W] (k N : ℕ) :=
  C × K × (LocalProbe W k → Fin (N+1))

abbrev ExteriorSlot (W : Type*) [Fintype W] [DecidableEq W] (k : ℕ) :=
  Unit ⊕ (Unit ⊕ LocalProbe W k)

abbrev ExteriorField (C K : Type*) (N : ℕ) := C ⊕ (K ⊕ Fin (N+1))

/-- A description's only runtime input. No interior, preparation label, or
unknown diary is an additional argument to this interpreter. -/
def exteriorTape (v : ExteriorView C K W k N) : ExteriorSlot W k → ExteriorField C K N
  | .inl _ => .inl v.1
  | .inr (.inl _) => .inr (.inl v.2.1)
  | .inr (.inr p) => .inr (.inr (v.2.2 p))

theorem exterior_tape_injective : Function.Injective
    (exteriorTape (C:=C) (K:=K) (W:=W) (k:=k) (N:=N)) := by
  intro v w he
  have hc := congrFun he (.inl ())
  have hs := congrFun he (.inr (.inl ()))
  have hl (p : LocalProbe W k) := congrFun he (.inr (.inr p))
  simp only [exteriorTape,Sum.inl.injEq,Sum.inr.injEq] at hc hs hl
  exact Prod.ext hc (Prod.ext hs (funext hl))

abbrev ExteriorCode (C K W B : Type*) [Fintype W] [DecidableEq W] (k N : ℕ) :=
  DescriptionCode (ExteriorSlot W k) (ExteriorField C K N) B

variable [Fintype C] [Fintype K] [DecidableEq C] [DecidableEq K]

def exteriorReadout {B : Type*} (c : ExteriorCode C K W B k N)
    (v : ExteriorView C K W k N) : B := DescriptionCode.run c (exteriorTape v)

/-- Forward visibility and its coordinate-program converse, for a grammar
declared independently of the source and of any desired recovery answer. -/
theorem exterior_code_outputs_iff (v w : ExteriorView C K W k N) :
    (∀ c : ExteriorCode C K W Bool k N,exteriorReadout c v=exteriorReadout c w) ↔ v=w := by
  change (∀ c : DescriptionCode _ _ Bool,
    DescriptionCode.run c (exteriorTape v)=DescriptionCode.run c (exteriorTape w)) ↔ _
  rw [DescriptionCode.all_code_outputs_iff]
  exact ⟨fun he => exterior_tape_injective he,fun he => congrArg exteriorTape he⟩

def sourceExteriorView (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (k N : ℕ) (h : H) : ExteriorView C K W k N :=
  (clock h,e.key h,localProfile k N (source h))

theorem source_exterior_view_iff (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (h j : H) :
    sourceExteriorView source clock e k N h=sourceExteriorView source clock e k N j ↔
      clock h=clock j ∧ (source h).matrix.charpoly=(source j).matrix.charpoly ∧
        localProfile k N (source h)=localProfile k N (source j) := by
  constructor
  · intro he
    exact ⟨congrArg Prod.fst he,
      (spectral_key_iff_charpoly source e h j).mp (congrArg (fun v => v.2.1) he),
      congrArg (fun v => v.2.2) he⟩
  · rintro ⟨hc,hs,hl⟩
    exact Prod.ext hc (Prod.ext (e.reflect h j hs) hl)

theorem source_exterior_laws_iff (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (h j : H) :
    (∀ c : ExteriorCode C K W Bool k N,
      exteriorReadout c (sourceExteriorView source clock e k N h)=
        exteriorReadout c (sourceExteriorView source clock e k N j)) ↔
      clock h=clock j ∧ (source h).matrix.charpoly=(source j).matrix.charpoly ∧
        localProfile k N (source h)=localProfile k N (source j) := by
  rw [exterior_code_outputs_iff,source_exterior_view_iff]

/-- Current density and clock suffice. Faithfulness of the spectral encoding
is needed here: a decodable key alone could carry a hidden source label. -/
theorem same_current_same_exterior (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (h j : H) (hc : clock h=clock j) (he : source h=source j) :
    sourceExteriorView source clock e k N h=sourceExteriorView source clock e k N j := by
  apply (source_exterior_view_iff source clock e h j).mpr
  exact ⟨hc,by rw [he],by rw [he]⟩

def exteriorSetoid (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (k N : ℕ) : Setoid H where
  r h j := ∀ c : ExteriorCode C K W Bool k N,
    exteriorReadout c (sourceExteriorView source clock e k N h)=
      exteriorReadout c (sourceExteriorView source clock e k N j)
  iseqv := by
    constructor
    · intro h c; rfl
    · intro h j he c; exact (he c).symm
    · intro h j l he hf c; exact (he c).trans (hf c)

/-- The quotient by every program in the independent grammar is exactly the
reached current profile. It does not assert predictive closure or a quantum
instrument for simultaneously acquiring these law coordinates. -/
def exteriorQuotientEquiv (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (k N : ℕ) :
    Quotient (exteriorSetoid source clock e k N) ≃ Set.range (sourceExteriorView source clock e k N) where
  toFun := Quotient.lift (fun h => ⟨sourceExteriorView source clock e k N h,Set.mem_range_self h⟩)
    (fun _ _ he => Subtype.ext ((exterior_code_outputs_iff _ _).mp he))
  invFun y := Quotient.mk _ (Classical.choose y.property)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      exact (exterior_code_outputs_iff _ _).mpr
        (Classical.choose_spec (Set.mem_range_self (f:=sourceExteriorView source clock e k N) h))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

end SixBirdsBH.Architecture
