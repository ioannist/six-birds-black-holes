import SixBirdsBH.Closure.Smoothness.RetimedFixedMass
import SixBirdsBH.Closure.Smoothness.RetimedTwinReplay
import SixBirdsBH.Closure.Smoothness.RetimedInteriorWitness

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

variable {E H 𝒜 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
variable {O : Type} [Fintype O] [DecidableEq O]
open SixBirdsBH.Singularity.Retirement Shield Readout MeasureTheory
variable {p : Frozen} {b a : ℝ} {w : Clock}

def Reading (d : Cut R C Z) (slots : Fin 8 → MatchedStressSlot C)
    (cap value : ℝ) (m n : Fin 8 → Bool) : Prop :=
  (∑ i,slotUnconditionedStress (slots i) (m i) d.base.matrix) = (value:ℂ) ∧
  (∑ i,slotUnconditionedStress (slots i) (m i) d.base.matrix).re ≤ cap ∧
  (∑ i,slotUnconditionedStress (slots i) (m i) d.base.matrix) =
    ∑ i,slotUnconditionedStress (slots i) (n i) d.base.matrix

def Joint (z : Date p b a w) (v : Visit H 𝒜) (s l r : ℝ) (e : Travel E)
    (d : Cut R C (Trains I J)) (σ : Density (R × C × Trains I J))
    (j : Trains I J ↪ O) (ε : ℝ) : Prop :=
  z.balance ∧ v.reads s l r ∧ Replay σ ∧ Preserved d ∧ e.controls ∧ d.complete j ∧
    d.price j ≤ ε

/-- Apply the original master to the two timed charts of one member.
The stress test is on the unconditioned marginal of the very measured state. -/
theorem together (tube : Tube p b) (hw : w.Fits) (hm : 0 < total p b a)
    (z : Date p b a w) (v : Visit H 𝒜) {s l r : ℝ} (hv : v.picked s l r)
    (e : Travel E) (d : Cut R C (Trains I J)) (σ : Density (R × C × Trains I J))
    (j : Trains I J ↪ O) (slots : Fin 8 → MatchedStressSlot C) {cap value ε : ℝ}
    (obs : Source.Live.Observed R slots cap value) (hp : d.distance ≤ ε)
    (m n : Fin 8 → Bool) :
    Joint z v s l r e d σ j ε ∧ Reading d slots cap value m n := by
  rcases hv with ⟨_,_,_,_,_,hf,hω,hπ,hk⟩
  obtain ⟨hbalance,⟨heq,hprice⟩,⟨_,hterm⟩,hr⟩ :=
    UnifiedFourD.retimed_multistage_shield_slot_master_return b p.density tube.integrable
      z.U w.σ w.star (total p b a) z.lo z.hi z.pos w.power (final_level hw) hm
      z.hlo z.ordered w.q z.discrepancy w.lam (bondi p b a w) z.L
      z.radius z.close z.price z.deriv z.loses (inbound C I J) σ.matrix
      [observe C (Trains I J)] d.state.matrix slots cap obs.1 d.base.matrix d.base.trace_one m n
      e.B e.lo e.hi e.positive e.nonneg e.bound e.partner e.stages (image j) (image_unit j)
      d.ideal (fun _ => 1) ε hp (fun f g => v.B f g) (fun u t => v.skew t u)
      v.cancels v.W v.ccr v.zero v.ω (v.portion l) (v.companion s l) (v.remote s r) hf hω hk
  obtain ⟨hre,hkeep⟩ := chronology d σ slots m n
  obtain ⟨hc,hi⟩ := d.transport j e
  exact ⟨⟨hbalance,hr,hre,hkeep,hc,hi,hterm⟩,obs.2 m d.base,hprice,heq⟩

#print axioms Reading
#print axioms Joint
#print axioms together
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
