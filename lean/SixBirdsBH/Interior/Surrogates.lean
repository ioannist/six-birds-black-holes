import SixBirdsBH.Interior.SurrogateSource
import SixBirdsBH.Interior.Tolerance.RadiusWitness
import SixBirdsBH.Interior.Tolerance.Diameter
import SixBirdsBH.Interior.Tolerance.Threshold

/-! Six actual finite center packages. The source readouts are linked to actual
quantum traces by CENTERS_SOURCE before any center is selected. Every catalog
is independently specified, nonempty and finite. Radii below are evaluations of
the upstream finite min/max constructors, never claimed from diameter/2. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace SixBirdsBH.Interior.Surrogates
open SixBirdsBH.Interior.Tolerance

def boolEnumeration : FiniteEnumeration Bool :=
  ⟨[false,true],by decide,by intro b; cases b <;> simp⟩
def fourEnumeration : FiniteEnumeration (Fin 4) :=
  ⟨[0,1,2,3],by decide,by intro x; fin_cases x <;> simp⟩

def loss : NonnegativeLoss Rat Rat where
  loss a b := |a-b|
  nonnegative a b := abs_nonneg _

def metric : RationalMetric Rat where
  dist a b := |a-b|
  nonnegative a b := abs_nonneg _
  self a := by simp
  symmetric a b := abs_sub_comm _ _
  triangle a b c := abs_sub_le _ _ _
  separates a b h := sub_eq_zero.mp (abs_eq_zero.mp h)

def pairPackage : FiniteCenterPackage Bool Unit Rat where
  source := boolEnumeration
  q := fun _ => ()
  h := pairReadout
  centers := fun _ => [1/25,16/25]
  centersNodup := by intro c; norm_num

def midpointPackage : FiniteCenterPackage Bool Unit Rat where
  source := boolEnumeration
  q := fun _ => ()
  h := pairReadout
  centers := fun _ => [1/25,17/50,16/25]
  centersNodup := by intro c; norm_num

def lowPackage : FiniteCenterPackage Bool Bool Rat where
  source := boolEnumeration
  q := id
  h := lowReadout
  centers := fun c => [if c.val then 0 else 1]
  centersNodup := by intro c; simp

def rawFixedPackage : FiniteCenterPackage (Fin 4) Bool Rat where
  source := fourEnumeration
  q := rawKey
  h := readout
  centers := fun c => [if c.val then 0 else 1]
  centersNodup := by intro c; simp

def channelFixedPackage : FiniteCenterPackage (Fin 4) (Fin 3) Rat where
  source := fourEnumeration
  q := channelKey
  h := readout
  centers := fun c => [if c.val=1 then 0 else 1]
  centersNodup := by intro c; simp

def productCenters (c : Fin 3) : List Rat :=
  if c=0 then [1] else if c=1 then [0,1/5] else [1/25,16/25]

def productPackage : FiniteCenterPackage (Fin 4) (Fin 3) Rat where
  source := fourEnumeration
  q := channelKey
  h := readout
  centers := fun c => productCenters c.val
  centersNodup := by
    intro c
    unfold productCenters
    split_ifs <;> norm_num

theorem pair_feasible (c : Reached pairPackage.q) : CatalogNonempty pairPackage c :=
  ⟨1/25,by simp [Allowed,pairPackage]⟩
theorem midpoint_feasible (c : Reached midpointPackage.q) : CatalogNonempty midpointPackage c :=
  ⟨1/25,by simp [Allowed,midpointPackage]⟩
theorem low_feasible (c : Reached lowPackage.q) : CatalogNonempty lowPackage c :=
  ⟨if c.val then 0 else 1,by simp [Allowed,lowPackage]⟩
theorem raw_fixed_feasible (c : Reached rawFixedPackage.q) : CatalogNonempty rawFixedPackage c :=
  ⟨if c.val then 0 else 1,by simp [Allowed,rawFixedPackage]⟩
theorem channel_fixed_feasible (c : Reached channelFixedPackage.q) : CatalogNonempty channelFixedPackage c :=
  ⟨if c.val=1 then 0 else 1,by simp [Allowed,channelFixedPackage]⟩
theorem product_feasible (c : Reached productPackage.q) : CatalogNonempty productPackage c := by
  refine ⟨if c.val=0 then 1 else if c.val=1 then 0 else 1/25,?_⟩
  unfold Allowed productPackage productCenters
  split_ifs <;> simp_all

/-- All six are TRUE computed upstream GlobalRadius values, with the actual
finite searches reducing over their source/fiber/center lists. -/
theorem pair_radius : GlobalRadius pairPackage loss pair_feasible=3/5 := by
  decide +kernel
theorem midpoint_radius : GlobalRadius midpointPackage loss midpoint_feasible=3/10 := by
  decide +kernel
theorem low_radius : GlobalRadius lowPackage loss low_feasible=0 := by
  decide +kernel
theorem raw_fixed_radius : GlobalRadius rawFixedPackage loss raw_fixed_feasible=24/25 := by
  decide +kernel
theorem channel_fixed_radius : GlobalRadius channelFixedPackage loss channel_fixed_feasible=24/25 := by
  decide +kernel
theorem product_radius : GlobalRadius productPackage loss product_feasible=3/5 := by
  decide +kernel

theorem pair_diameter : GlobalDiameter pairPackage metric.toRationalDissimilarity=3/5 := by
  decide +kernel
theorem midpoint_diameter : GlobalDiameter midpointPackage metric.toRationalDissimilarity=3/5 := by
  decide +kernel
theorem low_diameter : GlobalDiameter lowPackage metric.toRationalDissimilarity=0 := by
  decide +kernel
theorem raw_fixed_diameter : GlobalDiameter rawFixedPackage metric.toRationalDissimilarity=24/25 := by
  decide +kernel
theorem channel_fixed_diameter : GlobalDiameter channelFixedPackage metric.toRationalDissimilarity=3/5 := by
  decide +kernel
theorem product_diameter : GlobalDiameter productPackage metric.toRationalDissimilarity=3/5 := by
  decide +kernel

/-- Explicitly refute the unearned half-diameter rule for the own-output
catalog, and identify exactly what changes when a midpoint is admitted. -/
theorem own_output_radius_is_diameter_not_half :
    GlobalRadius pairPackage loss pair_feasible=GlobalDiameter pairPackage metric.toRationalDissimilarity ∧
    GlobalRadius pairPackage loss pair_feasible≠GlobalDiameter pairPackage metric.toRationalDissimilarity/2 := by
  rw [pair_radius,pair_diameter]
  norm_num

theorem midpoint_repairs_radius :
    GlobalRadius midpointPackage loss midpoint_feasible<GlobalRadius pairPackage loss pair_feasible := by
  rw [midpoint_radius,pair_radius]
  norm_num

/-- Failure of the own-fiber-output gate is a mathematical obstruction to the
UPPER diameter bound, not a contradiction of the lower triangle bound. -/
theorem channel_fixed_missing_own_output_gate : ¬AdmissibleOutputRepresentative channelFixedPackage := by
  intro h
  let c : Reached channelFixedPackage.q := reachedMap channelFixedPackage.q (2 : Fin 4)
  rcases h c with ⟨x,hx,hallowed⟩
  have hk : channelKey x=2 := congrArg Subtype.val hx
  have hv : readout x=1 := by simpa [Allowed,channelFixedPackage,c,reachedMap,channelKey] using hallowed
  fin_cases x <;> simp_all [channelKey,readout,Fin.ext_iff] <;> norm_num at *

theorem channel_fixed_radius_exceeds_diameter :
    GlobalDiameter channelFixedPackage metric.toRationalDissimilarity<
      GlobalRadius channelFixedPackage loss channel_fixed_feasible := by
  rw [channel_fixed_radius,channel_fixed_diameter]
  norm_num

/-- The six exact reconstruction-existence boundaries at EVERY nonnegative
rational tolerance are returned by the generic theorem on these packages. -/
theorem pair_reconstruction_iff (eta : RadiusThreshold) :
    Nonempty (ApproximateFactor pairPackage (fun a b => loss.loss a b≤eta.value)) ↔
      (3/5 : Rat)≤eta.value := by
  rw [← radius_threshold_iff_descent pairPackage loss pair_feasible eta,pair_radius]

noncomputable def pairOptimum : OptimalFactor pairPackage loss :=
  constructOptimalFactor pairPackage loss pair_feasible
noncomputable def pairCritical :
    CriticalFiberWitness pairPackage loss (GlobalRadius pairPackage loss pair_feasible) :=
  constructCriticalFiber pairPackage loss pair_feasible inferInstance

theorem pair_complete_threshold_product (eta : RadiusThreshold) (f : AdmissibleFactor pairPackage) :
    ThresholdFactorSet pairPackage loss eta f ↔
      ∀ c,CenterError pairPackage loss c (f.value c)≤eta.value :=
  TDR_T2_threshold_product pairPackage loss eta f

theorem pair_complete_optimizer_product (f : AdmissibleFactor pairPackage) :
    FactorError pairPackage loss f.value=(3/5 : Rat) ↔
      ∀ c,CenterError pairPackage loss c (f.value c)≤(3/5 : Rat) := by
  rw [← pair_radius]
  exact TDR_T2_all_global_optimizers pairPackage loss pair_feasible f

theorem midpoint_reconstruction_iff (eta : RadiusThreshold) :
    Nonempty (ApproximateFactor midpointPackage (fun a b => loss.loss a b≤eta.value)) ↔
      (3/10 : Rat)≤eta.value := by
  rw [← radius_threshold_iff_descent midpointPackage loss midpoint_feasible eta,midpoint_radius]

noncomputable def midpointOptimum : OptimalFactor midpointPackage loss :=
  constructOptimalFactor midpointPackage loss midpoint_feasible
noncomputable def midpointCritical :
    CriticalFiberWitness midpointPackage loss (GlobalRadius midpointPackage loss midpoint_feasible) :=
  constructCriticalFiber midpointPackage loss midpoint_feasible inferInstance

theorem midpoint_complete_threshold_product (eta : RadiusThreshold) (f : AdmissibleFactor midpointPackage) :
    ThresholdFactorSet midpointPackage loss eta f ↔
      ∀ c,CenterError midpointPackage loss c (f.value c)≤eta.value :=
  TDR_T2_threshold_product midpointPackage loss eta f

theorem midpoint_complete_optimizer_product (f : AdmissibleFactor midpointPackage) :
    FactorError midpointPackage loss f.value=(3/10 : Rat) ↔
      ∀ c,CenterError midpointPackage loss c (f.value c)≤(3/10 : Rat) := by
  rw [← midpoint_radius]
  exact TDR_T2_all_global_optimizers midpointPackage loss midpoint_feasible f

theorem low_reconstruction_iff (eta : RadiusThreshold) :
    Nonempty (ApproximateFactor lowPackage (fun a b => loss.loss a b≤eta.value)) ↔
      (0 : Rat)≤eta.value := by
  rw [← radius_threshold_iff_descent lowPackage loss low_feasible eta,low_radius]

noncomputable def lowOptimum : OptimalFactor lowPackage loss :=
  constructOptimalFactor lowPackage loss low_feasible
noncomputable def lowCritical :
    CriticalFiberWitness lowPackage loss (GlobalRadius lowPackage loss low_feasible) :=
  constructCriticalFiber lowPackage loss low_feasible inferInstance

theorem low_complete_threshold_product (eta : RadiusThreshold) (f : AdmissibleFactor lowPackage) :
    ThresholdFactorSet lowPackage loss eta f ↔
      ∀ c,CenterError lowPackage loss c (f.value c)≤eta.value :=
  TDR_T2_threshold_product lowPackage loss eta f

theorem low_complete_optimizer_product (f : AdmissibleFactor lowPackage) :
    FactorError lowPackage loss f.value=(0 : Rat) ↔
      ∀ c,CenterError lowPackage loss c (f.value c)≤(0 : Rat) := by
  rw [← low_radius]
  exact TDR_T2_all_global_optimizers lowPackage loss low_feasible f

theorem raw_fixed_reconstruction_iff (eta : RadiusThreshold) :
    Nonempty (ApproximateFactor rawFixedPackage (fun a b => loss.loss a b≤eta.value)) ↔
      (24/25 : Rat)≤eta.value := by
  rw [← radius_threshold_iff_descent rawFixedPackage loss raw_fixed_feasible eta,raw_fixed_radius]

noncomputable def raw_fixedOptimum : OptimalFactor rawFixedPackage loss :=
  constructOptimalFactor rawFixedPackage loss raw_fixed_feasible
noncomputable def raw_fixedCritical :
    CriticalFiberWitness rawFixedPackage loss (GlobalRadius rawFixedPackage loss raw_fixed_feasible) :=
  constructCriticalFiber rawFixedPackage loss raw_fixed_feasible inferInstance

theorem raw_fixed_complete_threshold_product (eta : RadiusThreshold) (f : AdmissibleFactor rawFixedPackage) :
    ThresholdFactorSet rawFixedPackage loss eta f ↔
      ∀ c,CenterError rawFixedPackage loss c (f.value c)≤eta.value :=
  TDR_T2_threshold_product rawFixedPackage loss eta f

theorem raw_fixed_complete_optimizer_product (f : AdmissibleFactor rawFixedPackage) :
    FactorError rawFixedPackage loss f.value=(24/25 : Rat) ↔
      ∀ c,CenterError rawFixedPackage loss c (f.value c)≤(24/25 : Rat) := by
  rw [← raw_fixed_radius]
  exact TDR_T2_all_global_optimizers rawFixedPackage loss raw_fixed_feasible f

theorem channel_fixed_reconstruction_iff (eta : RadiusThreshold) :
    Nonempty (ApproximateFactor channelFixedPackage (fun a b => loss.loss a b≤eta.value)) ↔
      (24/25 : Rat)≤eta.value := by
  rw [← radius_threshold_iff_descent channelFixedPackage loss channel_fixed_feasible eta,channel_fixed_radius]

noncomputable def channel_fixedOptimum : OptimalFactor channelFixedPackage loss :=
  constructOptimalFactor channelFixedPackage loss channel_fixed_feasible
noncomputable def channel_fixedCritical :
    CriticalFiberWitness channelFixedPackage loss (GlobalRadius channelFixedPackage loss channel_fixed_feasible) :=
  constructCriticalFiber channelFixedPackage loss channel_fixed_feasible inferInstance

theorem channel_fixed_complete_threshold_product (eta : RadiusThreshold) (f : AdmissibleFactor channelFixedPackage) :
    ThresholdFactorSet channelFixedPackage loss eta f ↔
      ∀ c,CenterError channelFixedPackage loss c (f.value c)≤eta.value :=
  TDR_T2_threshold_product channelFixedPackage loss eta f

theorem channel_fixed_complete_optimizer_product (f : AdmissibleFactor channelFixedPackage) :
    FactorError channelFixedPackage loss f.value=(24/25 : Rat) ↔
      ∀ c,CenterError channelFixedPackage loss c (f.value c)≤(24/25 : Rat) := by
  rw [← channel_fixed_radius]
  exact TDR_T2_all_global_optimizers channelFixedPackage loss channel_fixed_feasible f

theorem product_reconstruction_iff (eta : RadiusThreshold) :
    Nonempty (ApproximateFactor productPackage (fun a b => loss.loss a b≤eta.value)) ↔
      (3/5 : Rat)≤eta.value := by
  rw [← radius_threshold_iff_descent productPackage loss product_feasible eta,product_radius]

noncomputable def productOptimum : OptimalFactor productPackage loss :=
  constructOptimalFactor productPackage loss product_feasible
noncomputable def productCritical :
    CriticalFiberWitness productPackage loss (GlobalRadius productPackage loss product_feasible) :=
  constructCriticalFiber productPackage loss product_feasible inferInstance

theorem product_complete_threshold_product (eta : RadiusThreshold) (f : AdmissibleFactor productPackage) :
    ThresholdFactorSet productPackage loss eta f ↔
      ∀ c,CenterError productPackage loss c (f.value c)≤eta.value :=
  TDR_T2_threshold_product productPackage loss eta f

theorem product_complete_optimizer_product (f : AdmissibleFactor productPackage) :
    FactorError productPackage loss f.value=(3/5 : Rat) ↔
      ∀ c,CenterError productPackage loss c (f.value c)≤(3/5 : Rat) := by
  rw [← product_radius]
  exact TDR_T2_all_global_optimizers productPackage loss product_feasible f

end SixBirdsBH.Interior.Surrogates
