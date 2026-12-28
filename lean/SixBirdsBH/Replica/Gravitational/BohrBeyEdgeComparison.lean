import SixBirdsBH.Replica.Gravitational.BohrBeyReflection
import SixBirdsBH.Replica.Gravitational.BohrEdgeCentering

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBeyEdgeComparison
open Asymptotics Filter MeasureTheory Set BohrBeyRigidity BohrThermalEmissionContinuumReturn
open scoped Asymptotics Topology

/-- The BEY left-edge normalization (2.8) on the support `[0,B]`. -/
def LeftNormalized (ρ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, (fun t => R t-1) =O[𝓝 (0:ℝ)] (fun t => t) ∧
    ∀ t ∈ Icc 0 B, ρ t = Real.sqrt t*R t

/-- The classical locations from (2.6), labelled with zero-based Fin indices. -/
def ClassicalRanks (μ : ProbabilityMeasure ℝ) (B : ℝ) (γ : ∀ D, Fin D → ℝ) : Prop :=
  ∀ D i, γ D i ∈ Icc 0 B ∧ (μ : Measure ℝ).real (Iic (γ D i)) = (i.val+1:ℝ)/D

/-- Bourgade–Erdős–Yau, arXiv:1306.5728v3, Theorem 2.1, (2.9).
The increasing injection lists the selected ranks. The comparison uses the
classical location of each potential on its own side, as allowed in the
remark following the theorem. -/
def BeyTheorem21 : Prop :=
  ∀ (β : ℝ), 1 ≤ β →
  ∀ (V ρ : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (B : ℝ),
    RegularPotential V ρ μ 0 B → LeftNormalized ρ B →
  ∀ (W σ : ℝ → ℝ) (ν : ProbabilityMeasure ℝ) (C : ℝ),
    RegularPotential W σ ν 0 C → LeftNormalized σ C →
  ∀ (γ δ : ∀ D, Fin D → ℝ), ClassicalRanks μ B γ → ClassicalRanks ν C δ →
  ∀ κ : ℝ, κ < 2/5 → ∃ χ : ℝ, 0 < χ ∧
    ∀ (m : ℕ), 0 < m → ∀ O : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 O → HasCompactSupport O →
    ∃ M : ℝ, 0 < M ∧ ∀ (D : ℕ) (e : Fin m ↪ Fin D), StrictMono e →
      (∀ j, ((e j).val+1:ℝ) ≤ (D:ℝ)^κ) →
      |(∫ x, O (fun j => (D:ℝ)^(2/3:ℝ)*((e j).val+1:ℝ)^(1/3:ℝ)*
          (x (e j)-γ D (e j))) ∂orderedGibbsLaw β V D) -
        (∫ x, O (fun j => (D:ℝ)^(2/3:ℝ)*((e j).val+1:ℝ)^(1/3:ℝ)*
          (x (e j)-δ D (e j))) ∂orderedGibbsLaw β W D)| ≤ M*(D:ℝ)^(-χ)

private def secondIndex {D : ℕ} (hD : 2 ≤ D) : Fin D := ⟨1,by omega⟩

/-- Law of the centered second coordinate on the chosen dimension sequence. -/
def secondCenteredLaw {D : ℕ} (hD : 2 ≤ D) (k γ : ℝ)
    (P : ProbabilityMeasure (Fin D → ℝ)) : ProbabilityMeasure ℝ :=
  P.map (f := fun x => k*(D:ℝ)^(2/3:ℝ)*(x (secondIndex hD)-γ))
    (Measurable.aemeasurable (by fun_prop))

/-- Apply the published comparison to rank two at any fixed real scale.
A known weak limit for the reference centered laws is then a weak limit
for the original centered laws. -/
theorem second_centered_comparison (bey : BeyTheorem21)
    {V ρ W σ : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ} {B C : ℝ}
    (hV : RegularPotential V ρ μ 0 B) (hρ : LeftNormalized ρ B)
    (hW : RegularPotential W σ ν 0 C) (hσ : LeftNormalized σ C)
    {γ δ : ∀ D, Fin D → ℝ} (hγ : ClassicalRanks μ B γ) (hδ : ClassicalRanks ν C δ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (P Q : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (hP : ∀ n, (P n : Measure _) = orderedGibbsLaw 2 V (D n))
    (hQ : ∀ n, (Q n : Measure _) = orderedGibbsLaw 2 W (D n))
    (k : ℝ) (hk : k ≠ 0) {L : ProbabilityMeasure ℝ}
    (hQlim : Tendsto (fun n => secondCenteredLaw (hD n) k (δ (D n) (secondIndex (hD n))) (Q n))
      atTop (𝓝 L)) :
    Tendsto (fun n => secondCenteredLaw (hD n) k (γ (D n) (secondIndex (hD n))) (P n)) atTop (𝓝 L) := by
  apply BohrEdgeCentering.tendsto_of_smooth_comparison hQlim
  intro f hf hfc
  let r : ℝ := 2^(1/3:ℝ)
  have hr : r ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne'
  let O (v : Fin 1 → ℝ) := f ((k/r)*v 0)
  have hO : ContDiff ℝ 1 O := hf.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0))
  have hOc : HasCompactSupport O := by
    have H := hfc.comp_smul (div_ne_zero hk hr)
    exact H.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  obtain ⟨χ,hχ,law⟩ := bey 2 (by norm_num) V ρ μ B hV hρ W σ ν C hW hσ γ δ hγ hδ
    (1/5) (by norm_num)
  obtain ⟨M,_,hM⟩ := law 1 one_pos O hO hOc
  have hd : Tendsto (fun n => (D n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have hvanish : Tendsto (fun n => M*(D n:ℝ)^(-χ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop hχ).comp hd).const_mul M
  apply squeeze_zero_norm' _ hvanish
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp hd).eventually_ge_atTop (2:ℝ)]
    with n hn
  let i := secondIndex (hD n)
  let e : Fin 1 ↪ Fin (D n) := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have he : StrictMono e := by intro a b hab; exact (False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) hab))
  have hrank (j : Fin 1) : ((e j).val+1:ℝ) ≤ (D n:ℝ)^(1/5:ℝ) := by
    simpa [e,i,secondIndex,show (1:ℝ)+1 = 2 by norm_num] using hn
  have H := hM (D n) e he hrank
  have hscale (x z : ℝ) : k/r*((D n:ℝ)^(2/3:ℝ)*r*(x-z)) = k*(D n:ℝ)^(2/3:ℝ)*(x-z) := by
    field_simp [hr]
  have hint (T : ProbabilityMeasure (Fin (D n) → ℝ)) (z : ℝ) :
      (∫ x, f x ∂(secondCenteredLaw (hD n) k z T : Measure ℝ)) =
        (∫ x : Fin (D n) → ℝ, f (k*(D n:ℝ)^(2/3:ℝ)*(x i-z))
          ∂(T : Measure (Fin (D n) → ℝ))) := by
    change (∫ x, f x ∂(Measure.map (fun x : Fin (D n) → ℝ => k*(D n:ℝ)^(2/3:ℝ)*(x i-z))
      (T : Measure (Fin (D n) → ℝ)))) = _
    have hm : Measurable (fun x : Fin (D n) → ℝ => k*(D n:ℝ)^(2/3:ℝ)*(x i-z)) := by fun_prop
    exact integral_map hm.aemeasurable hf.continuous.aestronglyMeasurable
  rw [Real.norm_eq_abs,hint,hint,hP,hQ]
  simpa only [O,e,Function.Embedding.coeFn_mk,show (i.val+1:ℝ) = 2 by norm_num [i,secondIndex], ← show r = (2:ℝ)^(1/3:ℝ) by rfl,hscale] using H

/-- The selected global probability law uses the actual finite partition. -/
def selectedGlobalLaw {lam c : ℝ} (hl : 0 < lam) (hc : 0 < c) {D : ℕ} (hD : 0 < D) :
    ProbabilityMeasure (Fin D → ℝ) :=
  ⟨bohrGlobalRawLaw D (bohrC4GlobalPotential (canonicalHeatQ lam) c),
    bohr_global_raw_probability _ _ (selected_global_raw_partition hD hl hc).1
      (selected_global_raw_partition hD hl hc).2⟩

/-- The selected continuation meets BEY's hypotheses on both charts.
A reference edge limit in the stated Gaussian normalization returns the
actual uncentered observable in the clipping package on that same continuation. -/
theorem selected_edge_from_reference (bey : BeyTheorem21) {lam : ℝ} (hl : 0 < lam)
    {W σ : ℝ → ℝ} {ν : ProbabilityMeasure ℝ} {C : ℝ}
    (hW : RegularPotential W σ ν 0 C) (hσ : LeftNormalized σ C)
    {δ : ∀ D, Fin D → ℝ} (hδ : ClassicalRanks ν C δ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (Q : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (hQ : ∀ n, (Q n : Measure _) = orderedGibbsLaw 2 W (D n))
    (Airy : ProbabilityMeasure ℝ)
    (hQlim : Tendsto (fun n => secondCenteredLaw (hD n) (Real.pi^(2/3:ℝ))
      (δ (D n) (secondIndex (hD n))) (Q n)) atTop
      (𝓝 (BohrEdgeCentering.translate Airy (-(Real.pi^(2/3:ℝ)*3^(2/3:ℝ)))))) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    ∃ (c : ℝ) (hc : 0 < c),
      let V := bohrC4GlobalPotential q c
      RegularPotential V (bohrRawQDensity lam) (BohrBeyEquilibrium.qLaw hl) (-a) a ∧
      (∀ x ∈ Icc (-a) a, 2*BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (a/2)) ∧
      (∀ x, a < |x| → 2*BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (a/2)) ∧
      Tendsto (fun n => (selectedGlobalLaw hl hc (show 0 < D n from (Nat.zero_lt_two.trans_le (hD n)))).map
        (f := bohrRawSecondEdge lam (Real.pi^(2/3:ℝ)) (hD n))
        (Measurable.aemeasurable (show Measurable (bohrRawSecondEdge lam _ (hD n)) from
          measurable_const.mul (measurable_const.sub (measurable_pi_apply _))))) atTop (𝓝 Airy) := by
  intro a q
  obtain ⟨c,hc,hinside,houtside,hraw,hreg,hedge⟩ := BohrBeyReflection.selected_joint_regular hl
  refine ⟨c,hc,hraw,hinside,houtside,?_⟩
  let V := bohrC4GlobalPotential q c
  let s := bohrRawQEdgeScale lam
  let k := Real.pi^(2/3:ℝ)
  let γ (d : ℕ) (i : Fin d) := BohrEdgeMass.reflectedLocation hl (i.val+1) d (Nat.succ_pos _)
  let G (n : ℕ) := selectedGlobalLaw hl hc (Nat.zero_lt_two.trans_le (hD n))
  have hs : 0 < s := (bohr_raw_q_reflected_edge hl).1
  have hm (n : ℕ) : Measurable (BohrBeyReflection.reflectedPoints (D:=D n) a s) := by
    unfold BohrBeyReflection.reflectedPoints
    exact measurable_pi_lambda _ fun i =>
      measurable_const.mul (measurable_const.sub (measurable_pi_apply i.rev))
  let P (n : ℕ) := (G n).map (hm n).aemeasurable
  have hp (n : ℕ) : (P n : Measure _) = orderedGibbsLaw 2 (fun y => V (a-y/s)) (D n) := by
    change Measure.map (BohrBeyReflection.reflectedPoints a s) (bohrGlobalRawLaw (D n) V) = _
    rw [BohrBeyReflection.reflect_law a hs hraw.smooth.continuous]
    exact (BohrBeyOrdered.eq22_law (Nat.zero_lt_two.trans_le (hD n)) _).symm
  have hγ : ClassicalRanks (BohrBeyEquilibrium.reflectProb a s (BohrBeyEquilibrium.qLaw hl)) (2*a*s) γ :=
    fun _ i => BohrBeyReflection.reflected_measure_rank hl i
  have hkl : k ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have H := second_centered_comparison bey hreg hedge hW hσ hγ hδ D hD hDlim P Q hp hQ k hkl hQlim
  refine BohrEdgeCentering.second_edge_return hl hD hDlim G Airy (H.congr' ?_)
  apply Eventually.of_forall
  intro n
  apply Subtype.ext
  let i := secondIndex (hD n)
  let j := BohrEdgeMass.reflectedLocation hl 2 (D n) two_pos
  let g (y : Fin (D n) → ℝ) := k*(D n:ℝ)^(2/3:ℝ)*(y i-j)
  let f := bohrRawSecondEdge lam k (hD n)
  have hg : Measurable g := by unfold g; fun_prop
  change Measure.map g (Measure.map (BohrBeyReflection.reflectedPoints a s) (G n : Measure _)) =
    Measure.map (fun x => f x-BohrEdgeCentering.secondRankShift lam hl (D n)) (G n : Measure _)
  rw [Measure.map_map hg (hm n)]
  congr 1
  funext x
  have hx := BohrBeyReflection.second_slot (hD n) lam k x
  change f x = k*(D n:ℝ)^(2/3:ℝ)*BohrBeyReflection.reflectedPoints a s x i at hx
  change g (BohrBeyReflection.reflectedPoints a s x) = f x-_
  rw [hx]
  dsimp [g,BohrEdgeCentering.secondRankShift,k,j]
  ring

#print axioms selected_edge_from_reference

/-- Use both published BEY theorems with one positive continuation and
return the weak limit on the original hard-wall law. -/
theorem wall_edge_from_reference (bey : BeyTheorem21) (rigidity : BeyTheorem24)
    {lam : ℝ} (hl : 0 < lam) {W σ : ℝ → ℝ} {ν : ProbabilityMeasure ℝ} {C : ℝ}
    (hW : RegularPotential W σ ν 0 C) (hσ : LeftNormalized σ C)
    {δ : ∀ D, Fin D → ℝ} (hδ : ClassicalRanks ν C δ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (Q : ∀ n, ProbabilityMeasure (Fin (D n) → ℝ))
    (hQ : ∀ n, (Q n : Measure _) = orderedGibbsLaw 2 W (D n))
    (Airy : ProbabilityMeasure ℝ)
    (hQlim : Tendsto (fun n => secondCenteredLaw (hD n) (Real.pi^(2/3:ℝ))
      (δ (D n) (secondIndex (hD n))) (Q n)) atTop
      (𝓝 (BohrEdgeCentering.translate Airy (-(Real.pi^(2/3:ℝ)*3^(2/3:ℝ)))))) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let P (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
        (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).1⟩
    Tendsto (fun n => (P n).map (f := bohrRawSecondEdge lam (Real.pi^(2/3:ℝ)) (hD n))
      (Measurable.aemeasurable (show Measurable (bohrRawSecondEdge lam _ (hD n)) from
        measurable_const.mul (measurable_const.sub (measurable_pi_apply _))))) atTop (𝓝 Airy) := by
  intro q b P
  obtain ⟨c,hc,hreg,_,_,hlim⟩ :=
    selected_edge_from_reference bey hl hW hσ hδ D hD hDlim Q hQ Airy hQlim
  let a := bohrRawRadius lam
  let V := bohrC4GlobalPotential q c
  let γ (d : ℕ) (i : Fin d) := BohrSpectralQuantiles.classicalLocation hl i
  have hγ : ∀ d i, γ d i ∈ Icc (-a) a ∧
      (BohrBeyEquilibrium.qLaw hl : Measure ℝ).real (Iic (γ d i)) = (i.val+1:ℝ)/d :=
    fun _ i => ⟨abs_le.mp (BohrSpectralQuantiles.raw_locations hl i).1,
      BohrBeyEquilibrium.qLaw_classical_rank hl i⟩
  obtain ⟨cRig,hcRig,N₀,hN₀⟩ :=
    rigidity 2 (by norm_num) V _ _ _ _ hreg γ hγ (1/3) (by norm_num)
  have hp (n : ℕ) := selected_global_raw_partition (Nat.zero_lt_two.trans_le (hD n)) hl hc
  refine bohr_raw_second_edge_of_global hl _ D hD hDlim V
    (fun n => γ (D n)) (fun _ i => (BohrSpectralQuantiles.raw_locations hl i).1)
    cRig hcRig Airy (fun n => (hp n).1) (fun n => (hp n).2)
    (bohr_c4_global_potential_properties hl hc).2.2.1 ?_ hlim
  filter_upwards [hDlim.eventually_ge_atTop N₀] with n hn i
  have H := hN₀ (D n) hn i
  change (orderedGibbsLaw 2 V (D n)).real _ ≤ _ at H
  have hLaw : orderedGibbsLaw 2 V (D n) = bohrGlobalRawLaw (D n) V :=
    BohrBeyOrdered.eq22_law (Nat.zero_lt_two.trans_le (hD n)) _
  rw [hLaw,BohrBeyOrdered.eq211_radius] at H
  exact H

#print axioms wall_edge_from_reference

#print axioms second_centered_comparison
end SixBirdsBH.Replica.Gravitational.BohrBeyEdgeComparison
