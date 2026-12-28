import SixBirdsBH.Limits.Hiddenness.NativeWindowReturn

/-!
SOURCE CONSTRUCTION ONLY; no compiler receipt is asserted here.

Finite high-moment return for the original nearest-up entropy lens on the
ordinary actual nativeHistoryLaw. The moment is a literal native-law sum,
centered at an explicit real number. The center need not equal the native
mean: this permits the independently computed Haar mean in the frozen
NativeCatalogueConcentrationRoute without replacing the source by Haar.
Literal native means are also supplied as available concrete centers.

The final window bound takes independent CENTER/GAP and native centered
MOMENT estimates. It takes no per-cell probability or desired good-event
premise. The imported TPE/Haar estimates and their native applicability in
the frozen derivation note are not newly kernel-formalized by this file.
-/

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.NativeHighMomentTail
attribute [local instance] Classical.propDecidable

open SixBirdsBH.Evaporation
open NativeWordSource NativeRows NativeBinReturn NativeWindowReturn
open SixBirdsBH.Limits.EarlyClassical (eventMass)
open SixBirdsBH.Limits.UniformPurity (finite_event_mass_mono)

private theorem absolute_centered_markov {A : Type*} [Fintype A]
    (law : FiniteLaw A) (p : A → ℝ) (μ a : ℝ) (ha : 0<a) (s : ℕ) :
    eventMass law (fun x => a ≤ |p x-μ|) ≤
      (∑ x, law.mass x * |p x-μ|^(2*s))/a^(2*s) := by
  have hm := PurityProfileBound.finite_union_markov (T:=Unit) law
    (fun x _ => |p x-μ|^(2*s))
    (fun _ => ∑ x, law.mass x * |p x-μ|^(2*s))
    (fun x _ => pow_nonneg (abs_nonneg _) _)
    (fun _ => le_rfl) (a^(2*s)) (pow_pos ha _)
  change eventMass law (fun x => ∃ _ : Unit, a^(2*s) ≤ |p x-μ|^(2*s)) ≤
    (∑ _ : Unit, ∑ x, law.mass x * |p x-μ|^(2*s))/a^(2*s) at hm
  have hm' : eventMass law (fun x => a^(2*s) ≤ |p x-μ|^(2*s)) ≤
      (∑ x, law.mass x * |p x-μ|^(2*s))/a^(2*s) := by
    simpa only [exists_const,Fintype.sum_unique] using hm
  exact (finite_event_mass_mono law _ _
    (fun x hx => pow_le_pow_left₀ ha.le hx _)).trans hm'

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

def classicalMean (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (c : EvaporationClock (n+1))
    (l : ClassicalCatalog D F) : ℝ :=
  ∑ h : NativeHistory order L depth,
    (nativeHistoryLaw order L depth).mass h * classicalPurity order h c l

def quantumMean (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (c : EvaporationClock (n+1))
    (f : F → Bool) : ℝ :=
  ∑ h : NativeHistory order L depth,
    (nativeHistoryLaw order L depth).mass h * quantumPurity order h c f

/-- Raw absolute even moment of ACTUAL conditioned classical marginal purity. -/
def classicalCenteredMoment (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (c : EvaporationClock (n+1))
    (l : ClassicalCatalog D F) (μ : ℝ) (s : ℕ) : ℝ :=
  ∑ h : NativeHistory order L depth,
    (nativeHistoryLaw order L depth).mass h * |classicalPurity order h c l-μ|^(2*s)

/-- Raw absolute even moment of the conditioned quantum input, retaining the
diary reference in the physical purification used by the exact bin bridge. -/
def quantumCenteredMoment (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (c : EvaporationClock (n+1))
    (f : F → Bool) (μ : ℝ) (s : ℕ) : ℝ :=
  ∑ h : NativeHistory order L depth,
    (nativeHistoryLaw order L depth).mass h * |quantumPurity order h c f-μ|^(2*s)

theorem classical_mismatch_centered_gap (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1))
    (l : ClassicalCatalog D F) (μ a : ℝ)
    (hgap : μ+a ≤ purityThreshold j (tropicalCeiling (n+1) 0 c.val))
    (hne : classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c) :
    a ≤ |classicalPurity order h c l-μ| := by
  have hp := classical_mismatch_purity j hj order h c l hne
  have hlin : a < classicalPurity order h c l-μ := by linarith
  exact hlin.le.trans (le_abs_self _)

theorem quantum_mismatch_centered_gap (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1))
    (f : F → Bool) (μ a : ℝ)
    (hgap : μ+a ≤ purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) c.val))
    (hne : quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c) :
    a ≤ |quantumPurity order h c f-μ| := by
  have hp := quantum_mismatch_purity j hj order h c f hne
  have hlin : a < quantumPurity order h c f-μ := by linarith
  exact hlin.le.trans (le_abs_self _)

theorem classical_centered_markov (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (c : EvaporationClock (n+1))
    (l : ClassicalCatalog D F) (μ a : ℝ) (ha : 0<a) (s : ℕ) (hs : 1≤s) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => a ≤ |classicalPurity order h c l-μ|) ≤
        classicalCenteredMoment order L depth c l μ s/a^(2*s) :=
  absolute_centered_markov (nativeHistoryLaw order L depth)
    (fun h => classicalPurity order h c l) μ a ha s

theorem quantum_centered_markov (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (c : EvaporationClock (n+1))
    (f : F → Bool) (μ a : ℝ) (ha : 0<a) (s : ℕ) (hs : 1≤s) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => a ≤ |quantumPurity order h c f-μ|) ≤
        quantumCenteredMoment order L depth c f μ s/a^(2*s) :=
  absolute_centered_markov (nativeHistoryLaw order L depth)
    (fun h => quantumPurity order h c f) μ a ha s

/-- Native centered moments control the original discontinuous grid event;
the proof uses the exact bin threshold before applying finite Markov. -/
theorem classical_mismatch_moment_bound (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n+1)) (l : ClassicalCatalog D F)
    (μ a : ℝ) (ha : 0<a) (s : ℕ) (hs : 1≤s)
    (hgap : μ+a ≤ purityThreshold j (tropicalCeiling (n+1) 0 c.val)) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      classicalIndex j hj order h c l ≠ tropicalBin (n+1) 0 j c) ≤
        classicalCenteredMoment order L depth c l μ s/a^(2*s) := by
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _
    (fun h hn => classical_mismatch_centered_gap j hj order h c l μ a hgap hn)).trans
      (classical_centered_markov order L depth c l μ a ha s hs)

theorem quantum_mismatch_moment_bound (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (c : EvaporationClock (n+1)) (f : F → Bool)
    (μ a : ℝ) (ha : 0<a) (s : ℕ) (hs : 1≤s)
    (hgap : μ+a ≤ purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) c.val)) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      quantumIndex j hj order h c f ≠ tropicalBin (n+1) (Fintype.card D) j c) ≤
        quantumCenteredMoment order L depth c f μ s/a^(2*s) := by
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _
    (fun h hn => quantum_mismatch_centered_gap j hj order h c f μ a hgap hn)).trans
      (quantum_centered_markov order L depth c f μ a ha s hs)

/-- Finite strict-window return from explicit independent center/gap and
actual native centered-moment inputs. All clocks and both full catalogues
share the same nativeHistoryLaw. The imported source estimates themselves
are NOT proved by this composition. -/
theorem positive_outside_of_centered_moments (j : ℕ) (hj : 0<j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (L : ℕ) (depth : Fin n → ℕ)
    (w s : ℕ) (hs : 1≤s) (e : ℝ) (he : 0≤e)
    (μC aC : EvaporationClock (n+1) → ClassicalCatalog D F → ℝ)
    (μQ aQ : EvaporationClock (n+1) → (F → Bool) → ℝ)
    (hC : ∀ c l, FarCut (n+1) 0 w c →
      0<aC c l ∧
      μC c l+aC c l ≤ purityThreshold j (tropicalCeiling (n+1) 0 c.val) ∧
      classicalCenteredMoment order L depth c l (μC c l) s ≤ e*(aC c l)^(2*s))
    (hQ : ∀ c f, FarCut (n+1) (Fintype.card D) w c →
      0<aQ c f ∧
      μQ c f+aQ c f ≤ purityThreshold j (tropicalCeiling (n+1) (Fintype.card D) c.val) ∧
      quantumCenteredMoment order L depth c f (μQ c f) s ≤ e*(aQ c f)^(2*s)) :
    eventMass (nativeHistoryLaw order L depth) (PositiveOutside j hj order w) ≤
      (((n+2)*(2^(Fintype.card D+Fintype.card F)+2^Fintype.card F) : ℕ) : ℝ)*e := by
  apply positive_outside_uniform_cell_bound j hj order L depth w e he
  · intro c l hf
    rcases hC c l hf with ⟨ha,hgap,hm⟩
    apply (classical_mismatch_moment_bound j hj order L depth c l
      (μC c l) (aC c l) ha s hs hgap).trans
    exact (div_le_iff₀ (pow_pos ha _)).mpr hm
  · intro c f hf
    rcases hQ c f hf with ⟨ha,hgap,hm⟩
    apply (quantum_mismatch_moment_bound j hj order L depth c f
      (μQ c f) (aQ c f) ha s hs hgap).trans
    exact (div_le_iff₀ (pow_pos ha _)).mpr hm

#print axioms classicalMean
#print axioms quantumMean
#print axioms classicalCenteredMoment
#print axioms quantumCenteredMoment
#print axioms classical_mismatch_centered_gap
#print axioms quantum_mismatch_centered_gap
#print axioms classical_centered_markov
#print axioms quantum_centered_markov
#print axioms classical_mismatch_moment_bound
#print axioms quantum_mismatch_moment_bound
#print axioms positive_outside_of_centered_moments

end SixBirdsBH.Limits.Hiddenness.NativeHighMomentTail
