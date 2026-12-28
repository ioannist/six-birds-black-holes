import SixBirdsBH.Limits.OrderingJointCDF
import SixBirdsBH.Limits.OrderingTightness
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! An actual normalized lattice law for the parity-centered ORIGINAL pair.
Atoms are explicit mixed differences of the proved centered CDF. Positivity
comes from original atom limits; total mass is earned from original finite
box tails. Neither normalization nor convergence is an input hypothesis. -/
noncomputable section
open scoped BigOperators Matrix Topology
open Filter
namespace SixBirdsBH.Limits.OrderingLimitLaw
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.OrderingJointCDF SixBirdsBH.Limits.OrderingTightness
open SixBirdsBH.Limits.OrderingProductLimit

/-- Explicit mixed integer differences; no atom or probability field is supplied. -/
def limitingAtom (delta : ℕ) (z : ℤ×ℤ) : ℝ :=
  centeredCDF delta z.1 z.2-centeredCDF delta (z.1-1) z.2-
    centeredCDF delta z.1 (z.2-1)+centeredCDF delta (z.1-1) (z.2-1)

section Original
variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : EarlyWires Z≃Fin (n+1)}

/-- The two ORIGINAL times, with one shared center and one sampled schedule. -/
def centeredPair (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool)
    (x : PhysicalNormalizerChannel (EarlyWires Z)×SuffixChannels order) : ℤ×ℤ :=
  (centered center (operationalCollapseTime (sampledSchedule x.1 x.2)),
    centered center (classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f))

def originalAtom (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool) (z : ℤ×ℤ) : ℝ :=
  eventMass (scheduleLaw (order:=order)) (fun x=>centeredPair center d f x=z)

private def originalCDF (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool) (s t : ℤ) : ℝ :=
  eventMass (scheduleLaw (order:=order)) (fun x=>
    (centeredPair center d f x).1≤s ∧(centeredPair center d f x).2≤t)

private theorem atom_as_difference (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool) (s t : ℤ) :
    originalAtom (order:=order) center d f (s,t)=
      originalCDF (order:=order) center d f s t-originalCDF (order:=order) center d f (s-1) t-
      originalCDF (order:=order) center d f s (t-1)+originalCDF (order:=order) center d f (s-1) (t-1) := by
  unfold originalAtom originalCDF eventMass
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  simp only [Prod.ext_iff]
  split_ifs <;> first | omega | ring

private theorem atom_nonnegative (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool) (z : ℤ×ℤ) :
    0≤originalAtom (order:=order) center d f z := by
  unfold originalAtom eventMass
  exact Finset.sum_nonneg (fun x _=>by split_ifs; exact scheduleLaw.nonneg x; exact le_rfl)

private theorem finite_atoms_event (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool) (S : Finset (ℤ×ℤ)) :
    (∑z∈S,originalAtom (order:=order) center d f z)=
      eventMass (scheduleLaw (order:=order)) (fun x=>centeredPair center d f x∈S) := by
  unfold originalAtom eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx:centeredPair center d f x∈S
  · rw [Finset.sum_eq_single_of_mem (centeredPair center d f x) hx]
    · simp [hx]
    · intro z _ hz; simp [Ne.symm hz]
  · simp only [hx,if_false]
    apply Finset.sum_eq_zero
    intro z hz
    have hn : centeredPair center d f x≠z := by intro h; exact hx (h.symm ▸ hz)
    simp [hn]

private theorem finite_atoms_le_one (center : ℕ) (d : Unit→Bool) (f : Fin 0→Bool) (S : Finset (ℤ×ℤ)) :
    (∑z∈S,originalAtom (order:=order) center d f z)≤1 := by
  rw [finite_atoms_event]
  exact eventMass_le_one (scheduleLaw (order:=order)) _

end Original

private theorem clock_return (delta : ℕ) (s : ℤ) :
    ∀ᶠ M : ℕ in atTop, ((centeredClock delta M s).val : ℤ)=((M+1 : ℕ) : ℤ)+s := by
  filter_upwards [eventually_ge_atTop (s.natAbs+delta+1)] with M hM
  have h1 : s≤(s.natAbs : ℤ) := Int.le_natAbs
  have h2 : -(s.natAbs : ℤ)≤s := by
    have h := (Int.le_natAbs : -s≤((-s).natAbs : ℤ))
    rw [Int.natAbs_neg] at h
    omega
  have hn : 0≤((M+1 : ℕ) : ℤ)+s := by omega
  have hc := Int.toNat_of_nonneg hn
  unfold centeredClock centeredCut centeredN
  have hm : (((M+1 : ℕ) : ℤ)+s).toNat≤2*M+delta+2 := by omega
  change ((min (((M+1 : ℕ) : ℤ)+s).toNat (2*M+delta+2) : ℕ) : ℤ)=((M+1 : ℕ) : ℤ)+s
  rw [min_eq_left hm]
  exact hc

private theorem bool_mass {T : Type} [Fintype T] (mu : FiniteLaw T) (f : T→Bool) :
    (mu.push f).mass true=eventMass mu (fun x=>f x=true) := by
  unfold FiniteLaw.push eventMass
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  by_cases hx : f x=true <;> simp [hx]

section Varying
variable (delta : ℕ) (hdelta : delta≤1)
    (Zi : ℕ→Type) [∀M,Fintype (Zi M)] [∀M,DecidableEq (Zi M)]
    (orders : ∀M,EarlyWires (Zi M)≃Fin (centeredN delta M))
    (d : Unit→Bool) (f : Fin 0→Bool)
include hdelta

private theorem original_integer_cdf_limit (s t : ℤ) :
    Tendsto (fun M=>originalCDF (order:=orders M) (M+1) d f s t) atTop
      (𝓝 (centeredCDF delta s t)) := by
  have h := original_centered_joint_cdf_limit delta hdelta s t Zi orders d f
  apply h.congr'
  filter_upwards [clock_return delta s,clock_return delta t] with M hs ht
  unfold originalJointCDF
  rw [bool_mass]
  simp only [decide_eq_true_eq]
  unfold originalCDF eventMass
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  dsimp [centeredPair,centered]
  split_ifs <;> first | omega | rfl

/-- Every ORIGINAL centered lattice atom converges to the explicit mixed
CDF difference. No probability normalization or atomic limit is assumed. -/
theorem original_centered_atom_limit (z : ℤ×ℤ) :
    Tendsto (fun M=>originalAtom (order:=orders M) (M+1) d f z) atTop
      (𝓝 (limitingAtom delta z)) := by
  rcases z with ⟨s,t⟩
  have h := (((original_integer_cdf_limit delta hdelta Zi orders d f s t).sub
    (original_integer_cdf_limit delta hdelta Zi orders d f (s-1) t)).sub
    (original_integer_cdf_limit delta hdelta Zi orders d f s (t-1))).add
    (original_integer_cdf_limit delta hdelta Zi orders d f (s-1) (t-1))
  exact h.congr' (Eventually.of_forall (fun M=>(atom_as_difference (order:=orders M) (M+1) d f s t).symm))

/-- All finite original lattice events, with the same pair source, converge. -/
theorem original_centered_finite_event_limit (S : Finset (ℤ×ℤ)) :
    Tendsto (fun M=>eventMass (scheduleLaw (order:=orders M))
      (fun x=>centeredPair (M+1) d f x∈S)) atTop (𝓝 (∑z∈S,limitingAtom delta z)) := by
  have h := tendsto_finset_sum S (fun z _=>original_centered_atom_limit delta hdelta Zi orders d f z)
  exact h.congr' (Eventually.of_forall (fun M=>finite_atoms_event (order:=orders M) (M+1) d f S))

end Varying

/-- A constructed actual original source family, used only to earn intrinsic
positivity and normalization of the explicit formula. -/
private def testOrder (delta M : ℕ) : EarlyWires (Fin (2*M+delta+1))≃Fin (centeredN delta M) :=
  (Fintype.equivFin _).trans (finCongr (by
    simp only [EarlyWires,ClassicalWires,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    unfold centeredN
    omega))

private def zeroDiary : Unit→Bool := fun _=>false
private def emptyFormation : Fin 0→Bool := fun i=>Fin.elim0 i

/-- Nonnegativity follows from actual probabilities, including zero atoms. -/
theorem limitingAtom_nonnegative (delta : ℕ) (hdelta : delta≤1) (z : ℤ×ℤ) :
    0≤limitingAtom delta z := by
  have h := original_centered_atom_limit delta hdelta
    (fun M=>Fin (2*M+delta+1)) (testOrder delta) zeroDiary emptyFormation z
  exact ge_of_tendsto' h (fun M=>atom_nonnegative (order:=testOrder delta M) (M+1) zeroDiary emptyFormation z)

private theorem finite_limit_atoms_le_one (delta : ℕ) (hdelta : delta≤1) (S : Finset (ℤ×ℤ)) :
    (∑z∈S,limitingAtom delta z)≤1 := by
  have h := tendsto_finset_sum S (fun z _=>original_centered_atom_limit delta hdelta
    (fun M=>Fin (2*M+delta+1)) (testOrder delta) zeroDiary emptyFormation z)
  exact le_of_tendsto' h (fun M=>finite_atoms_le_one (order:=testOrder delta M)
    (M+1) zeroDiary emptyFormation S)

theorem limitingAtom_summable (delta : ℕ) (hdelta : delta≤1) : Summable (limitingAtom delta) :=
  summable_of_sum_le (limitingAtom_nonnegative delta hdelta) (finite_limit_atoms_le_one delta hdelta)

private def box (s : ℕ) : Finset (ℤ×ℤ) :=
  (Finset.Icc (-(s : ℤ)) (s : ℤ))×ˢ(Finset.Icc (-(s : ℤ)) (s : ℤ))

private theorem box_complement (s : ℕ) (z : ℤ×ℤ) :
    z∉box s ↔ (s : ℤ) < |z.1| ∨ (s : ℤ) < |z.2| := by
  simp only [box,Finset.mem_product,Finset.mem_Icc]
  rw [not_and_or]
  constructor
  · intro h
    rcases h with h|h
    · left; rw [lt_abs]; omega
    · right; rw [lt_abs]; omega
  · intro h
    rcases h with h|h
    · left; rw [lt_abs] at h; omega
    · right; rw [lt_abs] at h; omega

private theorem box_mass_lower (delta : ℕ) (hdelta : delta≤1) (s : ℕ) (hs : 1≤s) :
    1-tailEnvelope s≤∑z∈box s,limitingAtom delta z := by
  have hl := original_centered_finite_event_limit delta hdelta
    (fun M=>Fin (2*M+delta+1)) (testOrder delta) zeroDiary emptyFormation (box s)
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop s] with M hM
  have ht := original_joint_centered_tail (physicalOrder:=testOrder delta M)
    zeroDiary emptyFormation (M+1) delta s (by omega) hdelta hs (by omega)
  have hc : eventMass (scheduleLaw (order:=testOrder delta M))
      (fun x=>centeredPair (M+1) zeroDiary emptyFormation x∈box s)+
      eventMass (scheduleLaw (order:=testOrder delta M))
        (fun x=>centeredPair (M+1) zeroDiary emptyFormation x∉box s)=1 := by
    unfold eventMass
    rw [←Finset.sum_add_distrib,←(scheduleLaw (order:=testOrder delta M)).total]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h:centeredPair (M+1) zeroDiary emptyFormation x∈box s <;> simp [h]
  have he : eventMass (scheduleLaw (order:=testOrder delta M))
      (fun x=>centeredPair (M+1) zeroDiary emptyFormation x∉box s)≤tailEnvelope s := by
    simpa only [box_complement,centeredPair] using ht
  linarith

/-- Total mass ONE is earned from original finite tails and finite boxes.
No normalization condition is an argument to the law constructor. -/
theorem limitingAtom_total (delta : ℕ) (hdelta : delta≤1) :
    (∑'z : ℤ×ℤ,limitingAtom delta z)=1 := by
  have hs := limitingAtom_summable delta hdelta
  have hn := limitingAtom_nonnegative delta hdelta
  apply le_antisymm
  · exact Real.tsum_le_of_sum_le hn (finite_limit_atoms_le_one delta hdelta)
  · have hlim : Tendsto (fun s : ℕ=>1-tailEnvelope s) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub tailEnvelope_tendsto
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with s hs'
    exact (box_mass_lower delta hdelta s hs').trans (hs.sum_le_tsum (box s) (fun _ _=>hn _))

/-- The explicit probability mass function on the two ORIGINAL centered
integer times. The finite analytic formula determines every atom. -/
def limitingLaw (delta : ℕ) (hdelta : delta≤1) : PMF (ℤ×ℤ) :=
  ⟨fun z=>ENNReal.ofReal (limitingAtom delta z),by
    have h := ENNReal.summable.hasSum (f:=fun z : ℤ×ℤ=>ENNReal.ofReal (limitingAtom delta z))
    have he : (∑'z : ℤ×ℤ,ENNReal.ofReal (limitingAtom delta z))=1 := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (limitingAtom_nonnegative delta hdelta)
        (limitingAtom_summable delta hdelta),limitingAtom_total delta hdelta]
      simp
    simpa only [he] using h⟩

theorem limitingLaw_apply (delta : ℕ) (hdelta : delta≤1) (z : ℤ×ℤ) :
    limitingLaw delta hdelta z=ENNReal.ofReal
      (centeredCDF delta z.1 z.2-centeredCDF delta (z.1-1) z.2-
        centeredCDF delta z.1 (z.2-1)+centeredCDF delta (z.1-1) (z.2-1)) := rfl

#print axioms original_centered_atom_limit
#print axioms original_centered_finite_event_limit
#print axioms limitingAtom_nonnegative
#print axioms limitingAtom_summable
#print axioms limitingAtom_total
#print axioms limitingLaw
#print axioms limitingLaw_apply

end SixBirdsBH.Limits.OrderingLimitLaw
