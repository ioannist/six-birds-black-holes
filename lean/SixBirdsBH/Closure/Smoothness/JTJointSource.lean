import SixBirdsBH.Closure.Smoothness.JTInstrument
import SixBirdsBH.Closure.Smoothness.NormalProgrammeJointInput

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open SixBirdsBH.Instruments

open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open NormalProgramme NormalProgramme.Console
attribute [local instance] Classical.propDecidable

namespace Gauge
variable {cap : ℕ} {lim : Limits}
    {L : Fin (1+5+1) → Type} [∀ t, Fintype (L t)]
    (g : ∀ t, L t → inside 1)
    (c : Contexts.Context (schedule 1) cap (menu L) lim)

attribute [local instance] readSet readEq spentSet spentEq

open FinitePlan Sectors

def feed (R : Type) : Pair × (Qubit × R) ≃ Data (Fin 1) R where
  toFun x := (x.2, fun j => j.elim x.1.1 (fun _ => x.1.2))
  invFun x := ((x.2 none, x.2 (some 0)),x.1)
  left_inv _ := rfl
  right_inv x := by
    refine Prod.ext rfl (funext fun j => ?_)
    cases j with
    | none => rfl
    | some i => have : i = 0 := Subsingleton.elim _ _; subst i; rfl

variable (ρ : Density (Pair × (Qubit × R))) (σ : Density FilteredPortSource.Ports)
def marginals : Option Unit → Density Qubit
  | none => ρ.marginalRight.marginalRight
  | some _ => (ρ.marginalRight.reindex (Equiv.prodComm _ _)).marginalRight

def input := (stoppedSource (ρ.reindex (feed R)) σ).reindex (chart 1 R)

theorem entry (x y : Pair × (Qubit × R)) (u v : FilteredPortSource.Ports) :
    (input ρ σ).matrix (chart 1 R (inputChart 1 R (feed R x,u)))
      (chart 1 R (inputChart 1 R (feed R y,v))) = ρ.matrix x y * σ.matrix u v := rfl

abbrev Readout := CQ (Record g c) ((Qubit × R) × Basis Wires)

/-- The full implementation comparison ends at the ONE-pass
programme, with its own waste. Only then is the displacement
charged in the selected instrument. No λ term is assigned to the
separate full-state comparison to the one-pass programme. -/
theorem arbitrary {P : Rules} {s : ℕ → ℕ} {N : ℝ}
    (hs : Fits P s n (margin N))
    (γ : Density (Parities (Wires ⊕ Fin c.1.val)))
    (Y : Readout (R:=R) g c) (U : Readout (R:=R) g c → ℝ)
    (z : Trial H P s n (prob Y) U)
    (e : Occ Unit → G) (he : Orthonormal ℂ e)
    (p q : Rail → K) (w : ℕ → ℝ) (m E : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : HasSum (fun i : ℕ => i * w i) m)
    (hw₈ : HasSum (fun i : ℕ => ((i:ℝ)+1)^8 * w i) E)
    (hE : E ≤ N)
    (hm : (∑ i, ‖p i‖^2) + (∑ i, ‖q i‖^2) = 2*m+8)
    (Z : Rail → H)
    (hz : ∀ i, ‖Z i‖^2 = moment e i.2.1 i.2.2 (marginals ρ i.1).matrix * ‖p i‖^2)
    (v : Variation H U
      (prob (lab g c (start (onSource _ c.1.val) (input ρ σ).matrix γ)))
      ‖squeeze N • ∑ i, Z i‖) :
    halfDistance Y (target g c (input ρ σ).matrix) ≤ margin N / 2 + price ∧
    margin N / 2 + price < 1 / 64000 := by
  have hwarm := warm p q w N m E hw hw₁ hw₈ hE hm
  have hv := paid v (noise_table he (marginals ρ) Z p N hwarm hz)
  rw [restore,read_start] at hv
  refine ⟨dual _ _ _ (fun T ht =>
    chain (trial (settings N).1 hs z) hv T ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ht)),?_⟩
  have hh := (settings N).2.1
  unfold price at *
  linarith
end Gauge

#print axioms Gauge.feed
#print axioms Gauge.marginals
#print axioms Gauge.input
#print axioms Gauge.entry
#print axioms Gauge.arbitrary
end SixBirdsBH.Closure.Smoothness.JTCollector
