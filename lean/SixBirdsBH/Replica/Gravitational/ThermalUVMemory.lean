import SixBirdsBH.Replica.Gravitational.ThermalUVChart
import SixBirdsBH.Replica.Gravitational.ThermalUVBounds
import SixBirdsBH.Replica.Gravitational.MarkedJoint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable (s : Setup)
abbrev liveArm (s : Setup) := cut s.h s.g s.Φ s.hΩ
abbrev original (s : Setup) := native s.h s.g s.Φ s.hΩ
abbrev angle (s : Setup) := bohrRawQAngleMap s.l
abbrev view (s : Setup) (k : ℕ) := boundedView s.radius k

def insert (k : ℕ) : Writer (Readings k) := fun j =>
  ⟨fun p => (p.2.2.1,fun i => if i.val+j+1=k then (p.1,p.2.1) else p.2.2.2 i),
    (by
      refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
      by_cases he : i.val+j+1=k
      · simp only [if_pos he];fun_prop
      · simp only [if_neg he];fun_prop)⟩

def start (k : ℕ) : C(ℝ,Readings k) :=
  ⟨fun e => (e,fun _ => (0,0)),continuous_id.prodMk continuous_const⟩

theorem exported (k : ℕ) (x : Cell s.l) :
    view s k (blank s.radius_pos k (energyAt s.l s.Φ x)) =
      start k (energyAt s.l s.Φ x) := by
  have he := s.physical_range x
  have hz : |(0:ℝ)| ≤ s.radius := by rw [abs_zero];exact s.radius_pos
  simp only [view,boundedView,blank,start,ContinuousMap.coe_mk,
    slot_eq s.radius_pos hz,slot_eq s.radius_pos ((abs_of_nonneg he.1).trans_le he.2)]

theorem unclip (ht : t ∈ Icc 0 s.T) (x y : Cell s.l) (j : ℕ) (z : Memory s.radius k) :
    view s k (put s.radius_pos k j (s.T-t,energyAt s.l s.Φ x - energyAt s.l s.Φ y,z)) =
    insert k j (s.T-t,energyAt s.l s.Φ x - energyAt s.l s.Φ y,view s k z) := by
  have ha := s.physical_range x
  have hb := s.physical_range y
  have he : |energyAt s.l s.Φ x - energyAt s.l s.Φ y| ≤ s.radius :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩
  have hd : |s.T-t| ≤ s.radius := (abs_of_nonneg (sub_nonneg.mpr ht.2)).trans_le
    ((sub_le_self _ ht.1).trans (le_max_left _ _))
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : i.val+j+1=k <;> simp only [view,boundedView,put,insert,ContinuousMap.coe_mk,
    h,ite_true,ite_false,slot_eq s.radius_pos he,slot_eq s.radius_pos hd]

theorem angle_covers (x : Cell s.l) : ∃ u ∈ domain s.l, angle s u = x := by
  have h := s.h
  have hp := (bohr_raw_radius_lt_wall h).1
  let r := x.val / bohrRawRadius s.l
  have hr : -1 ≤ r := (le_div_iff₀ hp).mpr (by simpa using x.2.1)
  have he : r ≤ 1 := (div_le_one hp).mpr x.2.2
  refine ⟨Real.arccos r / s.l,⟨div_nonneg (Real.arccos_nonneg _) h.le,
    div_le_div_of_nonneg_right (Real.arccos_le_pi _) h.le⟩,Subtype.ext ?_⟩
  rw [angle,bohrRawQAngleMap]
  dsimp
  rw [mul_div_cancel₀ _ h.ne', Real.cos_arccos hr he]
  exact mul_div_cancel₀ _ hp.ne'

#print axioms insert
#print axioms start
#print axioms exported
#print axioms unclip
#print axioms angle_covers
end SixBirdsBH.Replica.Gravitational.ThermalUV
