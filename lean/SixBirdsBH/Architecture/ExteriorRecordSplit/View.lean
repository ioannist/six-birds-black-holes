import SixBirdsBH.Architecture.ExteriorRecordSplit.Source

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture.ExteriorRecordSplit
open SixBirdsQGGR SixBirdsBH.Access SixBirdsBH.Evaporation
open SixBirdsBH.Recovery SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
set_option maxHeartbeats 2400000

/-- The only diary-dependent entries are off-diagonal on BOTH Bell wires. -/
theorem entry_equal_of_A (x y : Basis W) (h : x radiationA=y radiationA) :
    (terminalSource false).matrix x y=(terminalSource true).matrix x y := by
  simp only [source_entry,terminal_chart_apply,triple_entry]
  simp [h]

theorem entry_equal_of_B (x y : Basis W) (h : x radiationB=y radiationB) :
    (terminalSource false).matrix x y=(terminalSource true).matrix x y := by
  simp only [source_entry,terminal_chart_apply,triple_entry]
  by_cases hx : x radiationA=x radiationB
  · by_cases hy : y radiationA=y radiationB
    · have ha : x radiationA=y radiationA := hx.trans (h.trans hy.symm)
      simp [hx,hy,ha,h]
    · simp [hx,hy]
  · simp [hx]

theorem radiationA_ne_B : radiationA≠radiationB := by
  intro h
  have he:=congrArg Subtype.val h
  cases he

theorem one_body_misses_pair (A : Finset W) (hA : A.card≤1) :
    radiationA∉A ∨ radiationB∉A := by
  by_cases ha : radiationA∈A
  · right
    intro hb
    exact radiationA_ne_B ((Finset.card_le_one.mp hA) _ ha _ hb)
  · exact Or.inl ha

/-- ALL one-wire marginals are equal. The partial trace sums only source
entries agreeing on every unselected coordinate, killing the actual phase. -/
theorem terminal_singleton_marginals (A : Finset W) (hA : A.card≤1) :
    fewBodyDensity A (terminalSource false)=fewBodyDensity A (terminalSource true) := by
  rw [few_body_density_return,few_body_density_return]
  apply density_ext
  ext a b
  change (∑ u : Basis (Unselected A),(terminalSource false).matrix
    ((outputChart A).symm (a,u)) ((outputChart A).symm (b,u)))=
    ∑ u : Basis (Unselected A),(terminalSource true).matrix
      ((outputChart A).symm (a,u)) ((outputChart A).symm (b,u))
  apply Finset.sum_congr rfl
  intro u _
  rcases one_body_misses_pair A hA with ha | hb
  · apply entry_equal_of_A
    simp [outputChart,ha]
  · apply entry_equal_of_B
    simp [outputChart,hb]

theorem terminal_local_profile_equal (N : ℕ) :
    localProfile 1 N (terminalSource false)=localProfile 1 N (terminalSource true) := by
  funext p
  unfold localProfile localProbeProbability
  rw [terminal_singleton_marginals p.1.val p.1.property]

/-- Actual reached spectrum, with no hidden diary label in the key. -/
def lowerView (N : ℕ) (d : Bool) :
    ExteriorView (EvaporationClock 3) (ReachedSpectrum terminalSource) W 1 N :=
  sourceExteriorView terminalSource (fun _ => (3 : EvaporationClock 3))
    (reachedSpectralEncoding terminalSource) 1 N d

/-- Faithfulness makes the result independent of the spectral-key encoding. -/
theorem whole_view_equal_any_key {K : Type*} [Fintype K] [DecidableEq K]
    (e : SpectralEncoding K terminalSource) (N : ℕ) :
    sourceExteriorView terminalSource (fun _ => (3 : EvaporationClock 3)) e 1 N false=
      sourceExteriorView terminalSource (fun _ => (3 : EvaporationClock 3)) e 1 N true := by
  apply (source_exterior_view_iff (k:=1) (N:=N) terminalSource
    (fun _ => (3 : EvaporationClock 3)) e false true).mpr
  exact ⟨rfl,source_spectrum_equal,terminal_local_profile_equal N⟩

theorem whole_lower_view_equal (N : ℕ) : lowerView N false=lowerView N true :=
  whole_view_equal_any_key (reachedSpectralEncoding terminalSource) N

#print axioms entry_equal_of_A
#print axioms entry_equal_of_B
#print axioms radiationA_ne_B
#print axioms one_body_misses_pair
#print axioms terminal_singleton_marginals
#print axioms terminal_local_profile_equal
#print axioms whole_view_equal_any_key
#print axioms whole_lower_view_equal
end SixBirdsBH.Architecture.ExteriorRecordSplit
