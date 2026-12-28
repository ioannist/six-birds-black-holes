import SixBirdsBH.Interior.Surrogates

/-! Concrete optimum-product and critical-fiber witnesses. The noncritical
fiber may use a locally worse center and still be a GLOBAL optimum. -/
noncomputable section
namespace SixBirdsBH.Interior.Surrogates
open SixBirdsBH.Interior.Tolerance

def c0 : Reached productPackage.q := reachedMap productPackage.q (0 : Fin 4)
def c1 : Reached productPackage.q := reachedMap productPackage.q (1 : Fin 4)
def c2 : Reached productPackage.q := reachedMap productPackage.q (2 : Fin 4)

def productFactor (loose high : Bool) : AdmissibleFactor productPackage where
  value := fun c => if c.val=0 then 1 else if c.val=1 then (if loose then 1/5 else 0)
    else (if high then 16/25 else 1/25)
  allowed := by
    intro c
    unfold Allowed productPackage productCenters
    split_ifs <;> cases loose <;> cases high <;> simp_all

theorem product_factor_actual_error (loose high : Bool) :
    FactorError productPackage loss (productFactor loose high).value=3/5 := by
  cases loose <;> cases high <;> decide +kernel

theorem product_reached_value_ext (f g : Reached productPackage.q → Rat)
    (h0 : f c0=g c0) (h1 : f c1=g c1) (h2 : f c2=g c2) : f=g := by
  funext c
  rcases c with ⟨val,reachable⟩
  fin_cases val
  · exact h0
  · exact h1
  · exact h2

/-- Exactly the independent two-by-two choices of the actual center catalogs
exhaust the entire admissible reconstruction carrier, with no extra map gate. -/
theorem product_all_admissible_values (f : AdmissibleFactor productPackage) :
    ∃ loose high,f.value=(productFactor loose high).value := by
  have h0 : f.value c0=1 := by
    simpa [Allowed,productPackage,productCenters,c0,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using f.allowed c0
  have h1 : f.value c1=0 ∨ f.value c1=1/5 := by
    simpa [Allowed,productPackage,productCenters,c1,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using f.allowed c1
  have h2 : f.value c2=1/25 ∨ f.value c2=16/25 := by
    simpa [Allowed,productPackage,productCenters,c2,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using f.allowed c2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine ⟨false,false,product_reached_value_ext _ _ ?_ ?_ ?_⟩
    · simpa [productFactor,c0,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h0
    · simpa [productFactor,c1,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h1
    · simpa [productFactor,c2,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h2
  · refine ⟨false,true,product_reached_value_ext _ _ ?_ ?_ ?_⟩
    · simpa [productFactor,c0,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h0
    · simpa [productFactor,c1,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h1
    · simpa [productFactor,c2,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h2
  · refine ⟨true,false,product_reached_value_ext _ _ ?_ ?_ ?_⟩
    · simpa [productFactor,c0,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h0
    · simpa [productFactor,c1,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h1
    · simpa [productFactor,c2,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h2
  · refine ⟨true,true,product_reached_value_ext _ _ ?_ ?_ ?_⟩
    · simpa [productFactor,c0,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h0
    · simpa [productFactor,c1,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h1
    · simpa [productFactor,c2,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using h2

/-- Every one of these four admissible factors is a global optimizer. -/
theorem product_all_factors_optimal (f : AdmissibleFactor productPackage) :
    FactorError productPackage loss f.value=3/5 := by
  rcases product_all_admissible_values f with ⟨a,b,he⟩
  rw [he]
  exact product_factor_actual_error a b

theorem loose_factor_local_error :
    CenterError productPackage loss c1 ((productFactor true false).value c1)=1/5 := by decide +kernel
theorem loose_fiber_radius_zero :
    FiberRadius productPackage loss c1 (product_feasible c1)=0 := by decide +kernel

theorem global_optimum_need_not_be_local_argmin :
    FactorError productPackage loss (productFactor true false).value=GlobalRadius productPackage loss product_feasible ∧
    FiberRadius productPackage loss c1 (product_feasible c1)<
      CenterError productPackage loss c1 ((productFactor true false).value c1) := by
  rw [product_factor_actual_error,product_radius,loose_factor_local_error,loose_fiber_radius_zero]
  norm_num

theorem product_critical_fiber_radius :
    FiberRadius productPackage loss c2 (product_feasible c2)=3/5 := by decide +kernel

/-- Opposite source of the actual collided u/v pair certifies the lower bound
for EACH allowed center of the critical fiber. -/
theorem product_critical_panel (center : Rat) (hc : Allowed productPackage c2 center) :
    ∃ x : Fin 4,channelKey x=2 ∧ |center-readout x|=3/5 := by
  have h : center=1/25 ∨ center=16/25 := by
    simpa [Allowed,productPackage,productCenters,c2,reachedMap,SixBirdsIII.qImage,channelKey,Matrix.cons_val] using hc
  rcases h with rfl | rfl
  · exact ⟨3,by decide,by decide +kernel⟩
  · exact ⟨2,by decide,by decide +kernel⟩

theorem pair_critical_panel (center : Rat)
    (hc : center∈([1/25,16/25] : List Rat)) : ∃ b,|center-pairReadout b|=3/5 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨true,by norm_num [pairReadout]⟩
  · exact ⟨false,by norm_num [pairReadout]⟩

theorem midpoint_critical_panel (center : Rat)
    (hc : center∈([1/25,17/50,16/25] : List Rat)) : ∃ b,3/10≤|center-pairReadout b| := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨true,by norm_num [pairReadout]⟩
  · exact ⟨true,by norm_num [pairReadout]⟩
  · exact ⟨false,by norm_num [pairReadout]⟩

theorem raw_fixed_critical_panel (center : Rat)
    (hc : Allowed rawFixedPackage (reachedMap rawFixedPackage.q (0 : Fin 4)) center) :
    ∃ x : Fin 4,rawKey x=false ∧ |center-readout x|=24/25 := by
  have he : center=1 := by simpa [Allowed,rawFixedPackage,rawKey,reachedMap] using hc
  subst center
  exact ⟨2,by decide,by decide +kernel⟩

theorem channel_fixed_critical_panel (center : Rat)
    (hc : Allowed channelFixedPackage (reachedMap channelFixedPackage.q (2 : Fin 4)) center) :
    ∃ x : Fin 4,channelKey x=2 ∧ |center-readout x|=24/25 := by
  have he : center=1 := by simpa [Allowed,channelFixedPackage,channelKey,reachedMap] using hc
  subst center
  exact ⟨2,by decide,by decide +kernel⟩

theorem low_critical_panel (center : Rat)
    (hc : Allowed lowPackage (reachedMap lowPackage.q false) center) :
    ∃ b : Bool,b=false ∧ |center-lowReadout b|=0 := by
  have he : center=1 := by simpa [Allowed,lowPackage,reachedMap] using hc
  subst center
  exact ⟨false,rfl,by norm_num [lowReadout]⟩

theorem pair_outputs_allowed : AllOutputsAllowed pairPackage := by
  intro b
  cases b <;> unfold Allowed <;> decide +kernel
theorem midpoint_outputs_allowed : AllOutputsAllowed midpointPackage := by
  intro b
  cases b <;> unfold Allowed <;> decide +kernel
theorem low_outputs_allowed : AllOutputsAllowed lowPackage := by
  intro b
  cases b <;> unfold Allowed <;> decide +kernel
theorem product_outputs_allowed : AllOutputsAllowed productPackage := by
  intro x
  fin_cases x <;> unfold Allowed <;> decide +kernel

theorem raw_fixed_own_output_gate : AdmissibleOutputRepresentative rawFixedPackage := by
  intro c
  rcases c with ⟨value,reached⟩
  cases value
  · refine ⟨0,Subtype.ext (by rfl),?_⟩
    change (1 : Rat) ∈ [1]
    simp
  · refine ⟨1,Subtype.ext (by rfl),?_⟩
    change (0 : Rat) ∈ [0]
    simp

/-- The TDR3 triangle/own-output sandwich is actually instantiated, with the
own-output gate derived from each original finite catalog. -/
theorem pair_sharp_sandwich :
    GlobalDiameter pairPackage metric.toRationalDissimilarity≤
      GlobalRadius pairPackage loss pair_feasible+GlobalRadius pairPackage loss pair_feasible ∧
    GlobalRadius pairPackage loss pair_feasible≤GlobalDiameter pairPackage metric.toRationalDissimilarity := by
  simpa [loss,metric,dissimilarityLoss] using
    TDR_T3_sharp_diameter_sandwich pairPackage metric.toRationalPseudometric pair_feasible
      (allOutputsAllowed_gives_representative pairPackage pair_outputs_allowed)

end SixBirdsBH.Interior.Surrogates
