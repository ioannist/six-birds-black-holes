import SixBirdsBH.Architecture.NativeExterior

noncomputable section
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {C K W H B : Type*} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
  [Fintype W] [DecidableEq W] {k N : ℕ}

/-- Every function of the finite current profile has an actual program in the
independently declared branch/return grammar. This is classical compilation
from law coordinates, not an instrument acquiring those coordinates. -/
theorem every_exterior_map_has_code (fallback : B) (f : ExteriorView C K W k N → B) :
    ∃ c : ExteriorCode C K W B k N,∀ v,exteriorReadout c v=f v := by
  classical
  let g : (ExteriorSlot W k → ExteriorField C K N) → B := fun x =>
    if hx : ∃ v : ExteriorView C K W k N,exteriorTape v=x then f (Classical.choose hx) else fallback
  obtain ⟨c,hc⟩ := DescriptionCode.every_finite_map_has_code fallback g
  refine ⟨c,fun v => ?_⟩
  change DescriptionCode.run c (exteriorTape v)=f v
  rw [hc]
  have hv : ∃ w : ExteriorView C K W k N,exteriorTape w=exteriorTape v := ⟨v,rfl⟩
  change (if hx : ∃ w : ExteriorView C K W k N,exteriorTape w=exteriorTape v then
    f (Classical.choose hx) else fallback)=f v
  rw [dif_pos hv]
  exact congrArg f (exterior_tape_injective (Classical.choose_spec hv))

/-- Saturation of finite current descriptions: a single program realizes a
source readout exactly when that readout is constant on current-view fibers.
The program receives no hidden source index and is uniform over the family. -/
theorem exterior_lens_program_iff (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (fallback : B) (q : H → B) :
    (∃ c : ExteriorCode C K W B k N,∀ h,
      exteriorReadout c (sourceExteriorView source clock e k N h)=q h) ↔
    ∀ h j,sourceExteriorView source clock e k N h=sourceExteriorView source clock e k N j → q h=q j := by
  classical
  constructor
  · rintro ⟨c,hc⟩ h j he
    rw [← hc h,← hc j,he]
  · intro hf
    let g : ExteriorView C K W k N → B := fun v =>
      if hv : ∃ h,sourceExteriorView source clock e k N h=v then q (Classical.choose hv) else fallback
    obtain ⟨c,hc⟩ := every_exterior_map_has_code fallback g
    refine ⟨c,fun h => ?_⟩
    rw [hc]
    have hv : ∃ j,sourceExteriorView source clock e k N j=sourceExteriorView source clock e k N h := ⟨h,rfl⟩
    change (if hx : ∃ j,sourceExteriorView source clock e k N j=sourceExteriorView source clock e k N h then
      q (Classical.choose hx) else fallback)=q h
    rw [dif_pos hv]
    exact hf _ h (Classical.choose_spec hv)

/-- For a faithful spectral key the exact fiber criterion contains only
clock, full spectrum and declared local bins. No desired island law occurs. -/
theorem exterior_lens_program_iff_physical (source : H → Density (Basis W)) (clock : H → C)
    (e : SpectralEncoding K source) (fallback : B) (q : H → B) :
    (∃ c : ExteriorCode C K W B k N,∀ h,
      exteriorReadout c (sourceExteriorView source clock e k N h)=q h) ↔
    ∀ h j,clock h=clock j → (source h).matrix.charpoly=(source j).matrix.charpoly →
      localProfile k N (source h)=localProfile k N (source j) → q h=q j := by
  rw [exterior_lens_program_iff source clock e fallback q]
  constructor
  · intro hf h j hc hs hl
    exact hf h j ((source_exterior_view_iff source clock e h j).mpr ⟨hc,hs,hl⟩)
  · intro hf h j he
    obtain ⟨hc,hs,hl⟩ := (source_exterior_view_iff source clock e h j).mp he
    exact hf h j hc hs hl

/-- A nonempty original family instantiates saturation with every desired
finite classical readout. The retained diary distinction is earned by the
actual positive-resolution local probe, not a source-label input. -/
theorem native_exterior_all_readouts (N : ℕ) (hN : 0<N) (fallback : B) (f : Bool → B) :
    ∃ c : ExteriorCode Unit Unit OneDiaryWires B 1 N,∀ b,
      exteriorReadout c (nativeExteriorView N b)=f b := by
  apply (exterior_lens_program_iff emittedDiaryRadiation (fun _ => ()) nativeSpectralEncoding fallback f).mpr
  intro b d he
  exact congrArg f ((native_exterior_view_eq_iff N hN b d).mp he)

/-- At zero resolution the same source readout has no such implementation. -/
theorem native_zero_precision_no_diary_code :
    ¬∃ c : ExteriorCode Unit Unit OneDiaryWires Bool 1 0,∀ b,
      exteriorReadout c (nativeExteriorView 0 b)=b := by
  rintro ⟨c,hc⟩
  have he := congrArg (exteriorReadout c) native_zero_precision_control.1
  rw [hc false,hc true] at he
  cases he

end SixBirdsBH.Architecture
