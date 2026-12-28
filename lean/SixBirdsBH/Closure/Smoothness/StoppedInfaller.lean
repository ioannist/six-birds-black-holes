import SixBirdsBH.Closure.Smoothness.StoppedReceiver

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource.Mail
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Closure.Approximate.ReceiverClock PhysicalRealizationGeometry
open CompletedFlaggedBell GroupedBellRecords ReadoutReplacements
open scoped Matrix
open Set
set_option maxHeartbeats 1300000
variable {M h w s t : ℝ}

open AppendedHandler
open MeasureTheory
def window (M h u v : ℝ) :=
  |u-centreA M| ≤ spread M ∧ |v-centreB M h| ≤ spread M

/-- All labels in the pulse clear the actual stations. This
includes the tails after the centre carrying the decision. -/
theorem tube (hm : 0 < M) {u v : ℝ} (hv : window M h u v) :
    1422*M/100000 + M/4000 ≤ u ∧ h + 222*M/100000 + M/4000 ≤ v ∧
    ReturnClock M h u v (M/100) := by
  simp only [window,centreA,centreB,spread,abs_le] at hv
  obtain ⟨⟨a,b⟩,c,d⟩ := hv
  refine ⟨by linarith, by linarith,arrive hm ?_ ?_ ?_ ?_ (by positivity) le_rfl⟩ <;> linarith

theorem serial_guard (hm : 0 < M) :
    3*((8:ℝ)+6+12)*(M/2^32) + M/10000 < M/4000 ∧
    3*(12:ℝ)*(M/2^32) + M/10000 < M/4000 ∧
    (1+2)*2 + 2*2 + 1 = Fintype.card (Fin 11) ∧
    0 < spread M ∧
    (11:ℝ)/(2*spread M) * (2*spread M) = 11 ∧
    (360:ℝ)*(M/40000) < M/100 := by
  unfold spread
  refine ⟨by linarith,by linarith,by decide,by positivity,?_,by linarith⟩
  field_simp

/-- On this one observer, receive, buffer the earlier station,
process and append. Arbitrary reference-bearing blocks are kept. -/
theorem timed {I : Type} (hm : 0 < M) (h : ℝ) (X : Fine → CMatrix I I) :
    ∃ a b : ℝ,
      0 < a ∧ a < M/5 ∧ efOutgoingNull M h a = centreA M ∧ Ray M h (centreA M) a ∧
      0 < b ∧ b < 13*M/2400 ∧ geov M h b = centreB M h ∧
      (let D := staticR M-geor M h b
       0 < D ∧ staticR M-D = geor M h b ∧
       ∀ z ∈ Icc 0 D, 0 < staticR M-z ∧ HasDerivAt (fun _ : ℝ => centreB M h) 0 z ∧
         HasDerivAt (fun y => staticR M-y) (-1) z ∧
         efMetric11 M (staticR M-z) (0,-1) (0,-1) = 0) ∧
      (let t := max a b + M/100
       a < t ∧ b < t ∧
       (∫ y in (0:ℝ)..t, √(-efMetric11 M (geor M h y)
         (efGeodesicDeriv M y) (efGeodesicDeriv M y))) = t ∧ t < 21/100*M ∧
       (∀ c, restore (savedA M h a t c) (savedB M h b t c) = c) ∧
       arrived M h a b t X = appendIdeal X) := by
  have hw : window M h (centreA M) (centreB M h) := by
    simp only [window,sub_self,abs_zero,spread]
    constructor <;> positivity
  obtain ⟨a,b,ha,h₁,h₂,h₃,hb,h₄,h₅,h₆,h₇,h₈⟩ := (tube hm hw).2.2
  exact ⟨a,b,ha,h₁,h₂,h₃,hb,h₄,h₅,h₆,by linarith [le_max_left a b],
    by linarith [le_max_right a b],h₇,h₈, blocks_return hm a b _ h₂ h₅ X⟩

open SixBirdsBH.Instruments
open CompleteSuffix NormalRecordPrices ReadoutReplacements
  CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts NormalProgramme
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open CoherentSelectorWord OrderedBareHistory NormalFlux
set_option exponentiation.threshold 1200

theorem central
    (s : ∀ n : ℕ, Trial (Port R) n) (σ y ρ : Density (Port R))
    (hs : Coeff (fun n => (s n).after control) (fun _ => σ.matrix))
    (hy : Coeff (fun n => (s n).after flags) (fun _ => y.matrix))
    (u v : CMatrix (Port R) (Port R) → ℝ)
    (a : Wall (answer y) u (1/2^849))
    (b : Wall u v (1/2^1080))
    (g : HeldDiary.Variation H v (answer ρ) access)
    (e : Resource U V ρ)
    (x : Qubit) (M h : ℝ) (hm : 0 < M) :
    let X := blocks (test R) σ
    let τ := outer (ports σ)
    (∀ u v, window M h u v → ReturnClock M h u v (M/100)) ∧
    (2:ℝ)/3 < purity τ.marginalRight ∧ (2:ℝ)/3 < purity τ ∧
    purity (late τ x) < 15/32 ∧
    ∃ a b : ℝ, efOutgoingNull M h a = centreA M ∧ geov M h b = centreB M h ∧
      (let t := max a b + M/100
       a < t ∧ b < t ∧
       (∫ y in (0:ℝ)..t, √(-efMetric11 M (geor M h y)
          (efGeodesicDeriv M y) (efGeodesicDeriv M y))) = t ∧ t < 21/100*M ∧
       (∀ c, restore (savedA M h a t c) (savedB M h b t c) = c) ∧
       (∀ validate : Bool, 1199/1620 - 4/250 <
          mass (AppendedHandler.yes validate) (arrived M h a b t X))) := by
  intro X τ
  obtain ⟨_,_,ht,_,h₁,h₂,_,h₄⟩ := StoppedSource.measured s σ y ρ hs hy u v a b g e x M h hm 8 2 2
  obtain ⟨α,β,_,_,hp,_,_,_,hq,_,hα,hβ,hd,hu,hr,he⟩ := timed hm h X
  refine ⟨fun _ _ h' => (tube hm h').2.2,h₁,h₂,h₄,α,β,hp,hq,hα,hβ,hd,hu,hr,?_⟩
  intro k
  rw [he,ideal_result]
  exact ht

#print axioms window
#print axioms tube
#print axioms serial_guard
#print axioms timed
#print axioms central
end SixBirdsBH.Closure.Smoothness.StoppedSource.Mail
