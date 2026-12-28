import SixBirdsBH.Singularity.RetirementBarrier

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Pre
open Real
variable {r t u X : ℝ → ℝ} {s l R L : ℝ}

theorem last_crossing (hsl : s ≤ l) (hr : ContinuousOn r (Icc s l))
    (h₀ : r s ≤ R) (h₁ : R ≤ r l) :
    ∃ d ∈ Icc s l, r d = R ∧ ∀ x ∈ Icc d l, R ≤ r x := by
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hsl hr (show R ∈ Icc (r s) (r l) from ⟨h₀,h₁⟩)
  have hc : IsCompact (Icc s l ∩ r ⁻¹' {R}) :=
    isCompact_Icc.of_isClosed_subset (hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨d,hd,hm⟩ := hc.exists_isMaxOn (show (Icc s l ∩ r ⁻¹' {R}).Nonempty from
    ⟨y,hy,he⟩) (continuousOn_id (α:=ℝ))
  have hd' : r d = R := hd.2
  refine ⟨d,hd.1,hd',?_⟩
  intro x hx
  by_contra! h
  have hs := hd.1.1.trans hx.1
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hx.2 (hr.mono (Icc_subset_Icc_left hs))
    (show R ∈ Icc (r x) (r l) from ⟨h.le,h₁⟩)
  have hz₀ : z ≤ d := hm (show z ∈ Icc s l ∩ r ⁻¹' {R} from
    ⟨⟨hs.trans hz.1,hz.2⟩,hz'⟩)
  exact h.ne ((hx.1.antisymm (hz.1.trans hz₀)) ▸ hd')

/-- A radius bound for every number of excursions.
The last crossing uses the same optical primitive. -/
theorem excursion (hsl : s ≤ l) (hr : ContinuousOn r (Icc s l))
    (ht : MonotoneOn t (Icc s l)) (h₀ : r s ≤ R) (hx : Frozen.Rising X R)
    (hu : ∀ d ∈ Icc s l, (∀ x ∈ Icc d l, R ≤ r x) →
      t d-X (r d) ≤ t l-X (r l)) :
    r l ≤ R+(t l-t s) := by
  rcases le_total (r l) R with h₁|h₁
  · have hh := ht (left_mem_Icc.mpr hsl) (right_mem_Icc.mpr hsl) hsl
    linarith
  obtain ⟨d,hd,he,h⟩ := last_crossing hsl hr h₀ h₁
  have hc := hu d hd h
  rw [he] at hc
  linarith only [hc,hx R le_rfl _ h₁,ht (left_mem_Icc.mpr hsl) hd hd.1]
end Pre

#print axioms Pre.last_crossing
#print axioms Pre.excursion
end SixBirdsBH.Singularity.Retirement
