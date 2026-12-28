import SixBirdsBH.Decoding.Status.Source

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding.Status.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

/-- Only the one-radiation-wire coordinate chart changes here. -/
def nativeRadiation (d : Bool) : Density (Basis Unit) :=
  (radiation d).reindex unitBasisEquiv.symm

theorem native_product_nonzero :
    (nativeRadiation false).matrix*(nativeRadiation true).matrix≠0 := by
  intro h
  apply SixBirdsBH.Decoding.Status.Nonorthogonal.product_nonzero
  rw [← original_diary_radiation false,← original_diary_radiation true]
  apply relocate_injective unitBasisEquiv.symm
  rw [relocate_mul]
  change (nativeRadiation false).matrix*(nativeRadiation true).matrix=_
  rw [h]
  simp [relocate]

theorem native_descriptive_factor : DescriptiveRecovery nativeRadiation id := by
  intro a b h
  apply actual_descriptive_factor
  apply density_ext
  apply relocate_injective unitBasisEquiv.symm
  exact congrArg Density.matrix h

/-- No native code at ANY finite depth or fresh-ancilla cap. All free
classical maps and all output selections are already included in MultiCode. -/
theorem native_no_code (cap depth : ℕ) :
    ¬ ∃ c : MultiCode Unit Bool cap depth,
      ∀ d,codeReadout c (nativeRadiation d)=FiniteLaw.point d := by
  rintro ⟨c,hc⟩
  apply native_product_nonzero
  apply SixBirdsBH.Decoding.Status.Readout.native_exact_separation c
  · rw [hc false]
    norm_num [FiniteLaw.point]
  · rw [hc true]
    norm_num [FiniteLaw.point]

theorem no_unbounded_native_code :
    ¬ ∃ (cap depth : ℕ) (c : MultiCode Unit Bool cap depth),
      ∀ d,codeReadout c (nativeRadiation d)=FiniteLaw.point d := by
  rintro ⟨cap,depth,c,hc⟩
  exact native_no_code cap depth ⟨c,hc⟩

#print axioms native_product_nonzero
#print axioms native_descriptive_factor
#print axioms native_no_code
#print axioms no_unbounded_native_code
end SixBirdsBH.Decoding.Status.Source
