import SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
import SixBirdsBH.Replica.Gravitational.BohrEdgeMass
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! Reflection into the coefficient-one left-edge chart on the literal
finite ordered spectrum. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBeyReflection
open Filter MeasureTheory Set
open BohrSpectralQuantiles
open scoped ENNReal Topology Asymptotics
open Asymptotics BohrBeyEquilibrium BohrBeyRigidity BohrThermalEmissionContinuumReturn

def reflectedPoints {D : ℕ} (a s : ℝ) (x : Fin D → ℝ) (i : Fin D) : ℝ :=
  s * (a-x i.rev)

def rawPoints {D : ℕ} (a s : ℝ) (y : Fin D → ℝ) (i : Fin D) : ℝ :=
  a-y i.rev/s

theorem reflected_raw_inverse {D : ℕ} (a : ℝ) {s : ℝ} (hs : s ≠ 0)
    (x : Fin D → ℝ) : rawPoints a s (reflectedPoints a s x) = x := by
  funext i
  simp [rawPoints,reflectedPoints,hs,Fin.rev_rev]

theorem raw_reflected_inverse {D : ℕ} (a : ℝ) {s : ℝ} (hs : s ≠ 0)
    (y : Fin D → ℝ) : reflectedPoints a s (rawPoints a s y) = y := by
  funext i
  simp only [rawPoints,reflectedPoints,Fin.rev_rev,sub_sub_cancel]
  exact mul_div_cancel₀ _ hs

theorem reflect_strictMono {D : ℕ} (a : ℝ) {s : ℝ} (hs : 0 < s) {x : Fin D → ℝ}
    (hx : StrictMono x) : StrictMono (reflectedPoints a s x) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_left (hx (Fin.rev_lt_rev.mpr h)) _) hs

theorem raw_strictMono {D : ℕ} (a : ℝ) {s : ℝ} (hs : 0 < s) {y : Fin D → ℝ}
    (hy : StrictMono y) : StrictMono (rawPoints a s y) :=
  fun _ _ h => sub_lt_sub_left ((div_lt_div_iff_of_pos_right hs).mpr (hy (Fin.rev_lt_rev.mpr h))) _

private def reflectionEquiv (D : ℕ) (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) where
  toEquiv := ⟨reflectedPoints a s, rawPoints a s, reflected_raw_inverse a hs, raw_reflected_inverse a hs⟩
  measurable_toFun := measurable_pi_lambda _ fun _ =>
    measurable_const.mul (measurable_const.sub (measurable_pi_apply _))
  measurable_invFun := measurable_pi_lambda _ fun _ =>
    measurable_const.sub ((measurable_pi_apply _).div_const _)

theorem weight_reflect {D : ℕ} (a : ℝ) {s : ℝ} (hs : 0 < s) (V : ℝ → ℝ)
    (x : Fin D → ℝ) :
    bohrRawDensityWeight (fun y => V (a-y/s)) (reflectedPoints a s x) =
      s^((Finset.univ : Finset (Fin D)).offDiag.card) * bohrRawDensityWeight V x := by
  let P := (Finset.univ : Finset (Fin D)).offDiag
  let e : (Fin D × Fin D) ≃ (Fin D × Fin D) :=
    Equiv.prodCongr Fin.revPerm Fin.revPerm
  have he (p : Fin D × Fin D) : p ∈ P ↔ e p ∈ P := by
    simp [P,e,Finset.mem_offDiag,Fin.rev_inj]
  have hsum : (∑ i : Fin D, V (a-reflectedPoints a s x i/s)) = ∑ i : Fin D, V (x i) := by
    have H (i : Fin D) : a - reflectedPoints a s x i/s = x i.rev := by
      simp [reflectedPoints,hs.ne']
    simp_rw [H]
    exact Equiv.sum_comp Fin.revPerm (fun i => V (x i))
  have hprod :
      bohrRawVandermonde (reflectedPoints a s x) = s^P.card * bohrRawVandermonde x := by
    unfold bohrRawVandermonde
    change (∏ p ∈ P, |reflectedPoints a s x p.2-reflectedPoints a s x p.1|) =
      s^P.card * ∏ p ∈ P, |x p.2-x p.1|
    have hp (p : Fin D × Fin D) : |reflectedPoints a s x p.2-reflectedPoints a s x p.1| =
        s * |x (e p).2-x (e p).1| := by
      change abs (s*(a-x p.2.rev)-s*(a-x p.1.rev)) = s * abs (x p.2.rev-x p.1.rev)
      rw [show s*(a-x p.2.rev)-s*(a-x p.1.rev) = -(s*(x p.2.rev-x p.1.rev)) by ring,
        abs_neg,abs_mul,abs_of_pos hs]
    simp_rw [hp,Finset.prod_mul_distrib,Finset.prod_const]
    apply congrArg (s^P.card*·)
    exact Finset.prod_bijective e e.bijective he (fun _ _ => rfl)
  unfold bohrRawDensityWeight
  rw [hsum,hprod]
  ring


/-- The same affine map rescales ambient Lebesgue measure by its
inverse Jacobian, including the reversal of the ordered particle indices. -/
theorem reflect_volume (D : ℕ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Measure.map (reflectedPoints (D:=D) a s) volume =
      ENNReal.ofReal (s⁻¹^D) • volume := by
  let scale : (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ) := (-s) • LinearMap.id
  let rev (x : Fin D → ℝ) (i : Fin D) := x i.rev
  let add (x : Fin D → ℝ) := (fun _ => s*a) + x
  have hr : MeasurePreserving rev volume volume := by
    convert volume_measurePreserving_piCongrLeft (fun _ : Fin D => ℝ) Fin.revPerm using 1
    funext x i
    have H := MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β:=fun _ : Fin D => ℝ) x i.rev
    rw [show Fin.revPerm i.rev = i from Fin.rev_rev i] at H
    exact H.symm

  have hadd : MeasurePreserving add volume volume := measurePreserving_add_left _ _
  have he : reflectedPoints (D:=D) a s = add ∘ scale ∘ rev := by
    funext x i
    change s*(a-x i.rev) = s*a+(-s)*x i.rev
    ring
  have hdet : LinearMap.det scale = (-s)^D := by
    simp [scale,LinearMap.det_smul,Module.finrank_fintype_fun_eq_card]
  have hscale : Measure.map scale volume = ENNReal.ofReal (s⁻¹^D) • volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi
      (by rw [hdet]; exact pow_ne_zero _ (neg_ne_zero.mpr hs.ne'))]
    rw [hdet,← inv_pow,abs_pow,inv_neg,abs_neg,abs_of_pos (inv_pos.mpr hs)]
  rw [he,← Measure.map_map hadd.measurable (scale.continuous_of_finiteDimensional.measurable.comp hr.measurable),
    ← Measure.map_map scale.continuous_of_finiteDimensional.measurable hr.measurable,
    hr.map_eq,hscale,Measure.map_smul,hadd.map_eq]


private theorem strictMono_measurable (D : ℕ) :
    MeasurableSet {x : Fin D → ℝ | StrictMono x} := by
  have he : {x : Fin D → ℝ | StrictMono x} =
      ⋂ i : Fin D, ⋂ j : Fin D, ⋂ _h : i < j, {x | x i < x j} := by
    ext x
    simp [StrictMono]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem weight_cont {D : ℕ} {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (bohrRawDensityWeight (D:=D) V) := by
  unfold bohrRawDensityWeight bohrRawVandermonde
  fun_prop

/-- Both the Vandermonde power and the ordered Jacobian appear as a
common factor before dividing by the partition function. -/
theorem reflect_weight {D : ℕ} (a : ℝ) {s : ℝ} (hs : 0 < s) {V : ℝ → ℝ}
    (hV : Continuous V) :
    let Vhat (y : ℝ) := V (a-y/s)
    let factor := ENNReal.ofReal (s⁻¹ ^ D * (s ^ ((Finset.univ : Finset (Fin D)).offDiag.card))⁻¹)
    Measure.map (reflectedPoints a s) (bohrGlobalRawWeight D V) =
      factor • bohrGlobalRawWeight D Vhat := by
  intro Vhat factor
  let F := reflectedPoints (D:=D) a s
  let S := {x : Fin D → ℝ | StrictMono x}
  let j := ENNReal.ofReal (s⁻¹ ^ D)
  let d := s ^ ((Finset.univ : Finset (Fin D)).offDiag.card)
  let w (y : Fin D → ℝ) := ENNReal.ofReal (d⁻¹ * bohrRawDensityWeight Vhat y)
  have hS : MeasurableSet S := strictMono_measurable D
  have hm : Measurable F := (reflectionEquiv D a hs.ne').measurable
  have hw : Measurable w := by
    apply Measurable.ennreal_ofReal
    apply measurable_const.mul
    exact (weight_cont (hV.comp (continuous_const.sub (continuous_id.div_const _)))).measurable
  have preS : F ⁻¹' S = S := by
    ext x
    change StrictMono (F x) ↔ StrictMono x
    constructor
    · intro hx
      have h := raw_strictMono a hs hx
      exact reflected_raw_inverse a hs.ne' x ▸ h
    · exact reflect_strictMono a hs
  have hwF (x : Fin D → ℝ) : ENNReal.ofReal (bohrRawDensityWeight V x) = w (F x) := by
    dsimp [w,F]
    rw [weight_reflect a hs V,← mul_assoc,inv_mul_cancel₀ (pow_pos hs _).ne',one_mul]
  have hJ : Measure.map F volume = j • volume := reflect_volume D a hs
  ext A hA
  change Measure.map F ((volume.restrict S).withDensity
      (fun x => ENNReal.ofReal (bohrRawDensityWeight V x))) A =
    (factor • ((volume.restrict S).withDensity
      (fun y => ENNReal.ofReal (bohrRawDensityWeight Vhat y)))) A
  rw [Measure.map_apply hm hA, withDensity_apply _ (hm hA), Measure.restrict_restrict (hm hA)]
  simp_rw [hwF]
  rw [← preS,← Set.preimage_inter,← setLIntegral_map (hA.inter hS) hw hm,hJ,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,Measure.smul_apply,
    withDensity_apply _ hA,Measure.restrict_restrict hA]
  simp only [w]
  have ha : Measurable (fun y : Fin D → ℝ => ENNReal.ofReal (bohrRawDensityWeight Vhat y)) :=
    (weight_cont (hV.comp (continuous_const.sub (continuous_id.div_const _)))).measurable.ennreal_ofReal
  have hd : 0 ≤ d⁻¹ := inv_nonneg.mpr (pow_nonneg hs.le _)
  have he (y : Fin D → ℝ) : ENNReal.ofReal (d⁻¹ * bohrRawDensityWeight Vhat y) =
      ENNReal.ofReal (d⁻¹) * ENNReal.ofReal (bohrRawDensityWeight Vhat y) :=
    ENNReal.ofReal_mul hd
  simp_rw [he]
  rw [lintegral_const_mul _ ha,← mul_assoc]
  have hj : 0 ≤ s⁻¹ ^ D := pow_nonneg (inv_nonneg.mpr hs.le) _
  change ENNReal.ofReal (s⁻¹^D) * ENNReal.ofReal (d⁻¹) * _ = _
  rw [← ENNReal.ofReal_mul hj,preS]
  rfl


/-- Reflection, reversal and rescaling of the original ordered probability
law produce exactly the ordered law for the pulled-back potential. -/
theorem reflect_law {D : ℕ} (a : ℝ) {s : ℝ} (hs : 0 < s) {V : ℝ → ℝ}
    (hV : Continuous V) :
    Measure.map (reflectedPoints (D:=D) a s) (bohrGlobalRawLaw D V) =
      bohrGlobalRawLaw D (fun y => V (a-y/s)) := by
  let Vhat (y : ℝ) := V (a-y/s)
  let r := ENNReal.ofReal (s⁻¹ ^ D * (s ^ ((Finset.univ : Finset (Fin D)).offDiag.card))⁻¹)
  have hr : r ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos (inv_pos.mpr hs) _) (inv_pos.mpr (pow_pos hs _)))).ne'
  have hr' : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw : Measure.map (reflectedPoints a s) (bohrGlobalRawWeight D V) =
      r • bohrGlobalRawWeight D Vhat := reflect_weight a hs hV
  have hm : Measurable (reflectedPoints (D:=D) a s) := (reflectionEquiv D a hs.ne').measurable
  have hz : bohrGlobalRawWeight D V univ = r * bohrGlobalRawWeight D Vhat univ := by
    calc _ = (Measure.map (reflectedPoints a s) (bohrGlobalRawWeight D V)) univ := by
           rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ]
         _ = _ := by rw [hw,Measure.smul_apply,smul_eq_mul]
  change Measure.map (reflectedPoints a s) (bohrGlobalRawLaw D V) = bohrGlobalRawLaw D Vhat
  rw [bohrGlobalRawLaw,bohrGlobalRawLaw,Measure.map_smul,hw,hz,smul_smul,
    ENNReal.mul_inv (Or.inl hr) (Or.inl hr')]
  rw [mul_comm r⁻¹, mul_assoc, mul_comm r⁻¹ r,ENNReal.mul_inv_cancel hr hr',mul_one]


/-- The second smallest reflected level is the first of the two fixed
top raw diary slots. The equality keeps the analysis scale explicit. -/
theorem second_slot {D : ℕ} (hD : 2 ≤ D) (lam k : ℝ) (x : Fin D → ℝ) :
    let i : Fin D := ⟨1,by omega⟩
    bohrRawSecondEdge lam k hD x = k*(D:ℝ)^(2/3:ℝ) *
      reflectedPoints (bohrRawRadius lam) (bohrRawQEdgeScale lam) x i := by
  intro i
  have he : i.rev = bohrTopDiary hD 0 := by
    apply Fin.ext
    rw [Fin.val_rev]
    change D-1-1 = D-2+0
    omega
  unfold bohrRawSecondEdge hardBohrAnalysisScale reflectedPoints
  rw [he]
  ring

/-- The actual global second edge readout has the second-coordinate law
of the reflected ordered ensemble with the corresponding affine potential. -/
theorem selected_second_law {D : ℕ} (hD : 2 ≤ D) {lam c : ℝ} (hl : 0 < lam)
    (hc : 0 < c) (k : ℝ) :
    let a := bohrRawRadius lam
    let s := bohrRawQEdgeScale lam
    let V := BohrThermalEmissionContinuumReturn.bohrC4GlobalPotential (canonicalHeatQ lam) c
    let i : Fin D := ⟨1,by omega⟩
    Measure.map (bohrRawSecondEdge lam k hD) (bohrGlobalRawLaw D V) =
      Measure.map (fun y => k*(D:ℝ)^(2/3:ℝ)*y i)
        (bohrGlobalRawLaw D fun y => V (a-y/s)) := by
  intro a s V i
  have hs : 0 < s := (bohr_raw_q_reflected_edge hl).1
  have hV : Continuous V := (BohrThermalEmissionContinuumReturn.bohr_c4_global_potential_properties hl hc).1.continuous
  rw [← reflect_law a hs hV]
  have hf : Measurable (reflectedPoints (D:=D) a s) := (reflectionEquiv D a hs.ne').measurable
  rw [Measure.map_map (measurable_const.mul (measurable_pi_apply i)) hf]
  congr 1
  exact funext (second_slot hD lam k)

/-- The BEY hypotheses in the coefficient-one left-edge chart, for the very
same continuation used by the unreflected variational and rigidity proofs. -/
theorem reflected_regular {lam c M : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (hM : ∀ x, 3*x^2-M ≤ bohrC4GlobalPotential (canonicalHeatQ lam) c x)
    (hfin : extendedEnergy (bohrC4GlobalPotential (canonicalHeatQ lam) c) M (qLaw hl) ≠ ⊤)
    (hmin : ∀ ν : ProbabilityMeasure ℝ, ν ≠ qLaw hl →
      extendedEnergy (bohrC4GlobalPotential (canonicalHeatQ lam) c) M (qLaw hl) <
      extendedEnergy (bohrC4GlobalPotential (canonicalHeatQ lam) c) M ν) :
    let a := bohrRawRadius lam
    let s := bohrRawQEdgeScale lam
    let V := bohrC4GlobalPotential (canonicalHeatQ lam) c
    RegularPotential (fun y => V (a-y/s)) (bohrReflectedQDensity lam)
      (reflectProb a s (qLaw hl)) 0 (2*a*s) ∧
    ∃ R : ℝ → ℝ, (fun t => R t-1) =O[𝓝 (0:ℝ)] (fun t => t) ∧
      ∀ t ∈ Icc 0 (2*a*s), bohrReflectedQDensity lam t = Real.sqrt t*R t := by
  intro a s V
  let u (y : ℝ) := a-y/s
  let Vhat (y : ℝ) := V (u y)
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  obtain ⟨hs,R,hR,hshape⟩ := bohr_raw_q_reflected_edge hl
  have hs' : 0 < s := hs
  have hV : ContDiff ℝ 4 V := (bohr_c4_global_potential_properties hl hc).1
  have hu : ContDiff ℝ 4 u := by unfold u; fun_prop
  have hhat : ContDiff ℝ 4 Vhat := hV.comp hu
  refine ⟨⟨by positivity,hhat,?_,?_,?_,bohr_raw_q_reflected_measure hl,?_,?_,?_,?_⟩,
    R,hR,hshape⟩
  · obtain ⟨W,hW,hcurv⟩ := (BohrBeyPotential.bey_conditions hl hc).1
    have hV₂ : ContDiff ℝ 2 V := hV.of_le (by norm_num)
    have hsub : ContDiff ℝ 2 (fun z : ℝ => V (a-z)) :=
      hV₂.comp (contDiff_const.sub contDiff_id)
    have hfun : Vhat = fun y => V (a-s⁻¹*y) := by
      funext y
      simp [Vhat,u,div_eq_mul_inv,mul_comm]
    refine ⟨s⁻¹^2*W, mul_nonneg (sq_nonneg _) hW,fun y => ?_⟩
    change -2 * (s⁻¹^2*W) ≤ iteratedDeriv 2 Vhat y
    rw [hfun,iteratedDeriv_comp_const_mul hsub,iteratedDeriv_comp_const_sub]
    simp only [even_two.neg_pow,one_pow,one_smul]
    convert mul_le_mul_of_nonneg_left (hcurv (a-s⁻¹*y)) (sq_nonneg s⁻¹) using 1 <;> ring
  · let L := 3/(2*s^2)
    let C := 3*a^2+M
    have hL : 0 < L := by dsimp [L]; positivity
    refine ⟨1,one_pos,max 1 ((3+|C|)/L),fun y hy => ?_⟩
    have hy₁ : 1 < |y| := lt_of_le_of_lt (le_max_left _ _) hy
    have hy₂ : 3+|C| < L*|y| := by
      rw [mul_comm]
      exact (div_lt_iff₀ hL).mp (lt_of_le_of_lt (le_max_right _ _) hy)
    have hlow : L*y^2-C ≤ Vhat y := by
      apply le_trans _ (hM (u y))
      have hscale : L*y^2 = (3/2)*(y/s)^2 := by
        unfold L
        field_simp [hs'.ne']
      rw [hscale]
      dsimp [C,u]
      nlinarith [sq_nonneg (y/s-2*a)]
    have hstrict : 3*|y| < L*|y|^2-C := by
      have H := mul_lt_mul_of_pos_right hy₂ (by linarith : 0 < |y|)
      have hC : C ≤ |C| * |y| := (le_abs_self C).trans
        (le_mul_of_one_le_right (abs_nonneg C) hy₁.le)
      nlinarith
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+|y|)
    rw [sq_abs] at hstrict
    change (2+1)*Real.log (1+|y|) < Vhat y
    linarith
  · exact ((density_cont hl).comp hu.continuous).div_const s
  · intro y hy
    have hy' : 0 < y ∧ y < 2*a*s := hy
    have hux : |u y| < a := abs_lt.mpr ⟨by
      dsimp [u]; linarith [(div_lt_iff₀ hs').2 hy'.2,show 2*a*s = (2*a)*s by ring],by
      dsimp [u]; linarith [div_pos hy'.1 hs']⟩
    exact div_pos ((bohr_raw_q_density_support hl).1.mpr hux) hs'
  · intro y hy
    have hux : a ≤ |u y| := by
      refine le_of_not_gt (fun h => ?_)
      obtain ⟨hu₁,hu₂⟩ := abs_lt.mp h
      change -a < a-y/s at hu₁
      change a-y/s < a at hu₂
      refine hy ⟨?_,?_⟩
      · simpa only [zero_mul] using (le_div_iff₀ hs').1 (show 0 ≤ y/s by linarith)
      · exact (div_le_iff₀ hs').1 (by linarith)
    change bohrRawQDensity lam (u y)/s = 0
    rw [(bohr_raw_q_density_support hl).2 hux,zero_div]
  · refine ⟨1,1,one_pos,one_pos,R,R,hR,hR,?_⟩
    intro t ht
    simp only [sub_zero] at ht
    simp only [zero_add,one_mul]
    refine ⟨hshape t ht,?_⟩
    have he : u (2*a*s-t) = -(u t) := by
      dsimp [u]
      field_simp [hs'.ne']
      ring
    change bohrRawQDensity lam (u (2*a*s-t))/s = _
    rw [he,bohr_raw_q_density_even]
    exact hshape t ht
  · refine ⟨M+Real.log s,?_,?_,?_⟩
    · intro x y he
      have hxy : u x-u y = -(x-y)/s := by dsimp [u]; ring
      have H := pairEnergy_nonneg hM (u x,u y)
      change 0 ≤ Vhat x/2+Vhat y/2-Real.log |u x-u y|+(M+1) at H
      rw [hxy,abs_div,abs_neg,abs_of_pos hs',Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr he)) hs'.ne'] at H
      exact by linarith
    · rw [extendedEnergy_reflect a hs' hV.continuous]
      exact hfin
    · intro ν hν
      have hν' : unreflectProb a s ν ≠ qLaw hl := by
        intro he
        apply hν
        rw [← he,reflect_unreflect_prob a hs'.ne']
      have H := hmin _ hν'
      rw [← extendedEnergy_reflect a hs' hV.continuous M (qLaw hl),
        ← extendedEnergy_reflect a hs' hV.continuous M (unreflectProb a s ν),
        reflect_unreflect_prob a hs'.ne'] at H
      exact H

/-- The selected positive continuation pays the equilibrium and regularity
requirements in both charts, while retaining the original variational
conditions for the hard-wall transfer. -/
theorem selected_joint_regular {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let s := bohrRawQEdgeScale lam
    ∃ c : ℝ, 0 < c ∧
      let V := bohrC4GlobalPotential (canonicalHeatQ lam) c
      (∀ x ∈ Icc (-a) a, 2*BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (a/2)) ∧
      (∀ x, a < |x| → 2*BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (a/2)) ∧
      RegularPotential V (bohrRawQDensity lam) (qLaw hl) (-a) a ∧
      RegularPotential (fun y => V (a-y/s)) (bohrReflectedQDensity lam)
        (reflectProb a s (qLaw hl)) 0 (2*a*s) ∧
      ∃ R : ℝ → ℝ, (fun t => R t-1) =O[𝓝 (0:ℝ)] (fun t => t) ∧
        ∀ t ∈ Icc 0 (2*a*s), bohrReflectedQDensity lam t = Real.sqrt t*R t := by
  intro a s
  obtain ⟨c,hc,hinside,houtside,M,hM,hfin,hmin⟩ := selected_unique_equilibrium hl
  exact ⟨c,hc,hinside,houtside,raw_regular hl hc hM hfin hmin,reflected_regular hl hc hM hfin hmin⟩

/-- The selected left-edge ranks use the cumulative law of the very same
reflected equilibrium measure, with the published one-based convention. -/
theorem reflected_measure_rank {lam : ℝ} (hl : 0 < lam) {D : ℕ} (i : Fin D) :
    let a := bohrRawRadius lam
    let s := bohrRawQEdgeScale lam
    let γ := BohrEdgeMass.reflectedLocation hl (i.val+1) D (Nat.succ_pos _)
    γ ∈ Icc 0 (2*a*s) ∧ (reflectProb a s (qLaw hl) : Measure ℝ).real (Iic γ) = (i.val+1:ℝ)/D := by
  intro a s γ
  have hγ : γ ∈ Icc 0 (2*a*s) ∧
      (∫ y in 0..γ, bohrReflectedQDensity lam y) = (i.val+1:ℝ)/D := by
    change (BohrEdgeMass.reflectedLocation hl (i.val+1) D _) ∈ _ ∧ _
    dsimp only [γ,BohrEdgeMass.reflectedLocation]
    rw [dif_pos (Nat.succ_le_of_lt i.isLt)]
    simpa only [Nat.succ_sub_one,Fin.eta] using
      Classical.choose_spec (BohrBeyOrdered.reflected_classical_rank hl i)
  obtain ⟨c,_,_,_,_,hreg,_,_,_⟩ := selected_joint_regular hl
  let ρ := bohrReflectedQDensity lam
  have hpos (x : ℝ) : 0 ≤ ρ x := by
    by_cases hx : x ∈ Ioo (0:ℝ) (2*a*s)
    · exact (hreg.interior _ hx).le
    by_cases hy : x ∈ Icc (0:ℝ) (2*a*s)
    · have hcont := hreg.density_continuous
      have H : x ∈ closure (Ioo (0:ℝ) (2*a*s)) := by rwa [closure_Ioo hreg.endpoints.ne]
      have hset : Ioo (0:ℝ) (2*a*s) ⊆ {y | 0 ≤ ρ y} := fun y hy => (hreg.interior y hy).le
      exact closure_minimal hset (isClosed_le continuous_const hcont) H
    · exact (hreg.outside x hy).ge
  have hi : Integrable ρ volume := hreg.density_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' isCompact_Icc isClosed_Icc hreg.outside)
  refine ⟨hγ.1,?_⟩
  rw [Measure.real,hreg.density,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hpos),
    ENNReal.toReal_ofReal (integral_nonneg hpos), ← hγ.2,intervalIntegral.integral_of_le hγ.1.1]
  change (∫ y in Iic γ, ρ y) = ∫ y in Ioc 0 γ, ρ y
  have hset : Iic γ = Ioc 0 γ ∪ Iic 0 := by
    ext y
    simp only [mem_Iic,mem_union,mem_Ioc]
    constructor
    · intro hy
      exact (le_or_gt y 0).elim Or.inr fun h => Or.inl ⟨h,hy⟩
    · rintro (⟨_,hy⟩|hy)
      · exact hy
      · exact hy.trans hγ.1.1
  have hdisj : Disjoint (Ioc 0 γ) (Iic (0:ℝ)) :=
    disjoint_left.mpr fun _ hy hy' => (not_le_of_gt hy.1) hy'
  rw [hset,setIntegral_union hdisj measurableSet_Iic hi.integrableOn hi.integrableOn]
  have hnull : (∫ y in Iic (0:ℝ), ρ y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    rcases lt_or_eq_of_le (show y ≤ 0 from hy) with hlt|rfl
    · exact hreg.outside y fun h => (not_le_of_gt hlt) h.1
    · obtain ⟨R,_,hR⟩ := (bohr_raw_q_reflected_edge hl).2
      simpa only [Real.sqrt_zero,zero_mul] using hR 0 ⟨le_rfl,hreg.endpoints.le⟩
  rw [hnull,add_zero]

#print axioms reflected_measure_rank

#print axioms selected_joint_regular
#print axioms reflected_regular
#print axioms selected_second_law
#print axioms reflect_law
#print axioms reflect_weight
#print axioms reflect_volume
#print axioms weight_reflect
end SixBirdsBH.Replica.Gravitational.BohrBeyReflection
