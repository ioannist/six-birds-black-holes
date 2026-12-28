import SixBirdsBH.Replica.Gravitational.BohrGaussianEquilibrium
import SixBirdsBH.Replica.Gravitational.BohrBeyEdgeComparison

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison
open Filter MeasureTheory Set BohrThermalEmissionContinuumReturn
open BohrGaussianEquilibrium
open scoped ENNReal Topology

/-- The β-Hermite eigenvalue density of Ramírez–Rider–Virág (1.1),
with the coordinates listed in increasing order. The upper rank `j`
is consequently the `Fin.rev` of `j-1`. -/
def hermiteWeight (β : ℝ) (D : ℕ) : Measure (Fin D → ℝ) :=
  (volume.restrict {x : Fin D → ℝ | StrictMono x}).withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-(β/4)*∑ i, (x i)^2) *
      ∏ p ∈ (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2),
        |x p.2-x p.1|^β))

def hermiteLaw (β : ℝ) (D : ℕ) : Measure (Fin D → ℝ) :=
  ((hermiteWeight β D) univ)⁻¹ • hermiteWeight β D

private theorem hermite_eq_weight {D : ℕ} (hD : 0 < D) :
    hermiteWeight 2 D = bohrGlobalRawWeight D (fun x => x^2/(2*(D:ℝ))) := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold hermiteWeight bohrGlobalRawWeight
  apply withDensity_congr_ae
  have hch : MeasurableSet {x : Fin D → ℝ | StrictMono x} := by
    have H : {x : Fin D → ℝ | StrictMono x} = ⋂ i : Fin D, ⋂ j : Fin D, ⋂ _h : i < j, {x | x i < x j} := by
      ext x
      simp [StrictMono]
    rw [H]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  filter_upwards [ae_restrict_mem hch] with x hx
  rw [bohrRawDensityWeight,bohr_raw_vandermonde_ordered x hx]
  have he : -(2/4:ℝ)*(∑ i, (x i)^2) = -(D:ℝ)*(∑ i, (x i)^2/(2*(D:ℝ))) := by
    rw [← Finset.sum_div]
    field_simp [hd]
    ring
  rw [he]
  congr 2
  apply Finset.prod_congr rfl
  intro p hp
  have hpos : 0 < x p.2 - x p.1 := sub_pos.mpr (hx ((Finset.mem_filter.mp hp).2))
  rw [abs_of_pos hpos,Real.rpow_two]

/-- The normalized ascending β=2 Hermite probability law has exactly the
quadratic potential required in the BEY density. -/
theorem hermite_eq_global {D : ℕ} (hD : 0 < D) :
    hermiteLaw 2 D = bohrGlobalRawLaw D (fun x => x^2/(2*(D:ℝ))) := by
  unfold hermiteLaw bohrGlobalRawLaw
  rw [hermite_eq_weight hD]

/-- The unscaled Hermite sample in (1.1), in the coefficient-one left-edge
coordinates after reflecting the same ordered spectrum. -/
def hermiteToReference {D : ℕ} (x : Fin D → ℝ) : Fin D → ℝ :=
  BohrBeyReflection.reflectedPoints (2*Real.sqrt (D:ℝ))
    (leftScale/(2*Real.sqrt (D:ℝ))) x

/-- The actual RRV β=2 law makes exactly the reference law used in the BEY
comparison when moved into coefficient-one coordinates. -/
theorem hermite_to_reference {D : ℕ} (hD : 0 < D) :
    Measure.map hermiteToReference (hermiteLaw 2 D) = (gaussianReferenceLaw D hD : Measure _) := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hs : 0 < leftScale := mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _)
  have hsd := Real.sqrt_pos.mpr hd
  have hscale : 0 < leftScale/(2*Real.sqrt (D:ℝ)) := by positivity
  unfold hermiteToReference
  rw [hermite_eq_global hD,BohrBeyReflection.reflect_law _ hscale (by fun_prop),gaussian_reference_eq22 D hD]
  have he : (fun y : ℝ => (2*Real.sqrt (D:ℝ)-y/(leftScale/(2*Real.sqrt (D:ℝ))))^2/(2*(D:ℝ))) =
      gaussianReferencePotential := by
    funext y
    unfold gaussianReferencePotential
    rw [div_div_eq_mul_div,show 2*Real.sqrt (D:ℝ)-y*(2*Real.sqrt (D:ℝ))/leftScale =
        (2*Real.sqrt (D:ℝ))*(1-y/leftScale) by ring]
    rw [mul_pow,mul_pow,Real.sq_sqrt hd.le]
    field_simp [hd.ne']
  rw [he]
  exact (BohrBeyOrdered.eq22_law hD _).symm

/-- A standard Brownian process on the positive half-line, in a continuous
version. The increments on each ordered finite grid are independent. -/
structure StandardBrownian {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ → Ω → ℝ) : Prop where
  continuous_paths : ∀ ω, ContinuousOn (fun t => B t ω) (Ici 0)
  measurable_eval : ∀ t, Measurable (B t)
  starts_zero : ∀ᵐ ω ∂μ, B 0 ω = 0
  increments : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Measure.map (fun ω => B t ω-B s ω) μ = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (t-s))
  independent : ∀ {m : ℕ} (t : Fin (m+1) → ℝ), Monotone t → (∀ i, 0 ≤ t i) →
    ProbabilityTheory.iIndepFun (fun (i : Fin m) ω => B (t i.succ) ω-B (t i.castSucc) ω) μ

/-- RRV (1.5)–(1.6) and Definition 2.1 using the continuous derivative of an
Airy eigenfunction on the half-line. The condition `f 0 = 0` is Dirichlet. -/
def AiryEigenfunction (β : ℝ) (b : ℝ → ℝ) (eigenvalue : ℝ) (f g : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ContinuousOn g (Ici 0) ∧ f 0 = 0 ∧
  (∀ x ∈ Ici (0:ℝ), HasDerivWithinAt f (g x) (Ici 0) x) ∧
  IntegrableOn (fun x => (g x)^2+(1+x)*(f x)^2) (Ioi 0) ∧
  (∫ x in Ioi (0:ℝ), (f x)^2) = 1 ∧
  ∀ x ∈ Ici (0:ℝ), g x-g 0 = (2/Real.sqrt β)*f x*b x +
    ∫ y in (0:ℝ)..x, (y-eigenvalue)*f y-(2/Real.sqrt β)*b y*g y

def AiryEigenvalue (β : ℝ) (b : ℝ → ℝ) (eigenvalue : ℝ) : Prop :=
  ∃ f g, AiryEigenfunction β b eigenvalue f g

/-- Ordered eigenvalues of that same pathwise operator, starting at rank zero. -/
def AirySpectrum (β : ℝ) (b : ℝ → ℝ) (L : ℕ → ℝ) : Prop :=
  StrictMono L ∧ ∀ x, AiryEigenvalue β b x ↔ ∃ k, L k = x

/-- Exact edge statistic (1.7), including the order convention of (1.1). -/
def hermiteEdges {D m : ℕ} (hmD : m ≤ D) (x : Fin D → ℝ) (j : Fin m) : ℝ :=
  (D:ℝ)^(1/6:ℝ)*(2*Real.sqrt (D:ℝ)-x (j.castLE hmD).rev)

private theorem hermiteEdges_measurable {D m : ℕ} (hmD : m ≤ D) :
    Measurable (hermiteEdges hmD) := by
  unfold hermiteEdges
  exact measurable_pi_lambda _ fun j =>
    measurable_const.mul (measurable_const.sub (measurable_pi_apply (j.castLE hmD).rev))

/-- Ramírez–Rider–Virág, Theorem 1.1 and (1.7). Increasing coordinates of
(1.1) are reversed in `hermiteEdges`. The dimension sequence `n+m` is the
ordinary limit with the finitely many sizes too small for rank `m` omitted.
`P` supplies the probability-measure wrapper of the normalized law (1.1). -/
def RrvTheorem11 : Prop :=
  ∀ (β : ℝ), 0 < β →
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ),
    StandardBrownian (μ : Measure Ω) B →
  ∀ (P : ∀ D, 0 < D → ProbabilityMeasure (Fin D → ℝ)),
    (∀ D hD, (P D hD : Measure _) = hermiteLaw β D) →
  ∃ (L : ℕ → Ω → ℝ) (hL : ∀ j, Measurable (L j)),
    (∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum β (fun t => B t ω) (fun j => L j ω)) ∧
    ∀ (m : ℕ) (hm : 0 < m),
      Tendsto (fun n : ℕ => (P (n+m) (by omega)).map (hermiteEdges_measurable (show m ≤ n+m by omega)).aemeasurable)
        atTop (𝓝 (μ.map ((measurable_pi_lambda _ fun j : Fin m => hL j.val).aemeasurable)))


/-- The probability wrapper at every positive size, obtained from the
exact finite reference-law transport. -/
def hermiteProb (D : ℕ) (hD : 0 < D) : ProbabilityMeasure (Fin D → ℝ) := by
  refine ⟨hermiteLaw 2 D,⟨?_⟩⟩
  have hf : Measurable (hermiteToReference (D:=D)) := by
    unfold hermiteToReference BohrBeyReflection.reflectedPoints
    exact measurable_pi_lambda _ fun i =>
      measurable_const.mul (measurable_const.sub (measurable_pi_apply i.rev))
  calc _ = (Measure.map hermiteToReference (hermiteLaw 2 D)) univ := by
         rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ]
       _ = 1 := by rw [hermite_to_reference hD,measure_univ]

private def secondSlot {D : ℕ} (hD : 2 ≤ D) : Fin D := ⟨1,by omega⟩

private def referenceSecond {D : ℕ} (hD : 2 ≤ D) (x : Fin D → ℝ) :=
  Real.pi^(2/3:ℝ)*(D:ℝ)^(2/3:ℝ)*x (secondSlot hD)

private theorem refSecond_measurable {D : ℕ} (hD : 2 ≤ D) : Measurable (referenceSecond hD) :=
  measurable_const.mul (measurable_pi_apply (secondSlot hD))

private theorem reference_second_identity {D : ℕ} (hD : 2 ≤ D) :
    let hDpos : 0 < D := Nat.zero_lt_two.trans_le hD
    (gaussianReferenceLaw D hDpos).map (refSecond_measurable hD).aemeasurable =
      ((hermiteProb D hDpos).map (hermiteEdges_measurable hD).aemeasurable).map
        (measurable_pi_apply (1:Fin 2)).aemeasurable := by
  intro hDpos
  have hf : Measurable (hermiteToReference (D:=D)) := by
    unfold hermiteToReference BohrBeyReflection.reflectedPoints
    exact measurable_pi_lambda _ fun i =>
      measurable_const.mul (measurable_const.sub (measurable_pi_apply i.rev))
  apply Subtype.ext
  change Measure.map (referenceSecond hD) (gaussianReferenceLaw D hDpos : Measure _) =
    Measure.map (fun x : Fin 2 → ℝ => x 1) (Measure.map (hermiteEdges hD) (hermiteLaw 2 D))
  rw [← hermite_to_reference hDpos,Measure.map_map (refSecond_measurable hD) hf,
    Measure.map_map (measurable_pi_apply _) (hermiteEdges_measurable hD)]
  congr 1
  funext x
  have he : ((1:Fin 2).castLE hD) = secondSlot hD := rfl
  simp only [Function.comp_apply, referenceSecond, hermiteEdges, hermiteToReference,
    BohrBeyReflection.reflectedPoints]
  rw [he]
  have hsqrt : Real.sqrt (D:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hDpos)).ne'
  have hh (t : ℝ) : leftScale/(2*Real.sqrt (D:ℝ))*(2*Real.sqrt (D:ℝ)-t) =
      leftScale*(1-t/(2*Real.sqrt (D:ℝ))) := by
    field_simp [hsqrt]
  rw [hh,rrv_edge_coordinate hDpos]

/-- RRV Theorem 1.1 at the second eigenvalue, on the coefficient-one
reference law and at the exact scale used in the hard-clip package. -/
theorem rrv_reference_second_limit (rrv : RrvTheorem11)
    {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ)
    (hB : StandardBrownian (μ : Measure Ω) B)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    ∃ (L : ℕ → Ω → ℝ) (hL : ∀ j, Measurable (L j)),
      (∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum 2 (fun t => B t ω) (fun j => L j ω)) ∧
      Tendsto (fun n => (gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n))).map
        (refSecond_measurable (hD n)).aemeasurable) atTop (𝓝 (μ.map (hL 1).aemeasurable)) := by
  classical
  obtain ⟨L,hL,hSpec,hlim⟩ := rrv 2 (by norm_num) μ B hB hermiteProb (fun _ _ => rfl)
  refine ⟨L,hL,hSpec,?_⟩
  let P (n : ℕ) : ProbabilityMeasure (Fin 2 → ℝ) :=
    (hermiteProb (n+2) (by omega)).map (hermiteEdges_measurable (show 2 ≤ n+2 by omega)).aemeasurable
  let ν : ProbabilityMeasure (Fin 2 → ℝ) :=
    μ.map (f := fun ω (j : Fin 2) => L j.val ω) ((measurable_pi_lambda _ fun j : Fin 2 => hL j.val).aemeasurable)
  have hf : Continuous (fun x : Fin 2 → ℝ => x 1) := continuous_apply 1
  have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P ν (hlim 2 two_pos) hf
  have hDsub : Tendsto (fun n => D n-2) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hDlim.eventually_ge_atTop (k+2)] with n hn
    omega
  have hν : ν.map hf.measurable.aemeasurable = μ.map (hL 1).aemeasurable := by
    apply Subtype.ext
    change Measure.map (fun x : Fin 2 → ℝ => x 1) (Measure.map (fun ω (j : Fin 2) => L j.val ω) (μ : Measure Ω)) = _
    rw [Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda _ fun j : Fin 2 => hL j.val)]
    rfl
  rw [hν] at H
  apply (H.comp hDsub).congr'
  apply Eventually.of_forall
  intro n
  have hd : D n-2+2 = D n := (Nat.sub_add_cancel (hD n))
  have he (d : ℕ) (hh : 2 ≤ d) :
      (P (d-2)).map hf.measurable.aemeasurable =
        ((hermiteProb d (Nat.zero_lt_two.trans_le hh)).map (hermiteEdges_measurable hh).aemeasurable).map
          (measurable_pi_apply (1:Fin 2)).aemeasurable := by
    generalize hk : d-2 = k
    have he : k+2 = d := hk ▸ Nat.sub_add_cancel hh
    clear hk
    subst d
    rfl
  exact (he (D n) (hD n)).trans (reference_second_identity (hD n)).symm

/-- RRV (1.7) is endpoint-centered. Subtract the actual Gaussian classical
location to get the law required by the BEY rank comparison. -/
theorem rrv_reference_centered_limit {Airy : ProbabilityMeasure ℝ}
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (hlim : Tendsto (fun n => (gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n))).map
      (refSecond_measurable (hD n)).aemeasurable) atTop (𝓝 Airy)) :
    Tendsto (fun n => BohrBeyEdgeComparison.secondCenteredLaw (hD n) (Real.pi^(2/3:ℝ))
      (gaussianReferenceRank (D n) (secondSlot (hD n)))
      (gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n)))) atTop
      (𝓝 (BohrEdgeCentering.translate Airy (-(Real.pi^(2/3:ℝ)*3^(2/3:ℝ))))) := by
  let shift (n : ℕ) := Real.pi^(2/3:ℝ)*((D n:ℝ)^(2/3:ℝ)*gaussianReferenceRank (D n) (secondSlot (hD n)))
  have hs : Tendsto (fun n => -shift n) atTop (𝓝 (-(Real.pi^(2/3:ℝ)*3^(2/3:ℝ)))) :=
    ((gaussian_reference_second_shift D hD hDlim).const_mul (Real.pi^(2/3:ℝ))).neg
  refine (BohrEdgeCentering.translation_limit hlim hs).congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  let Q := gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n))
  change Measure.map (fun x : ℝ => x+ -shift n) (Measure.map (referenceSecond (hD n)) (Q : Measure (Fin (D n) → ℝ))) =
    Measure.map (fun x : Fin (D n) → ℝ => Real.pi^(2/3:ℝ)*(D n:ℝ)^(2/3:ℝ)*
      (x (secondSlot (hD n))-gaussianReferenceRank (D n) (secondSlot (hD n)))) (Q : Measure (Fin (D n) → ℝ))
  rw [Measure.map_map (show Measurable (fun x : ℝ => x+ -shift n) by fun_prop)
    (refSecond_measurable (hD n))]
  congr 1
  funext x
  dsimp [Function.comp_def,referenceSecond,shift]
  ring

/-- The BEY and RRV laws give the actual raw hard-wall edge limit, on the
same Brownian spectrum that will be used in the Airy Rayleigh argument. -/
theorem rrv_original_wall_limit (bey : BohrBeyEdgeComparison.BeyTheorem21)
    (rigidity : BohrBeyRigidity.BeyTheorem24) (rrv : RrvTheorem11)
    {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ)
    (hB : StandardBrownian (μ : Measure Ω) B) {lam : ℝ} (hl : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let P (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
        (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).1⟩
    ∃ (L : ℕ → Ω → ℝ) (hL : ∀ j, Measurable (L j)),
      (∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum 2 (fun t => B t ω) (fun j => L j ω)) ∧
      Tendsto (fun n => (P n).map (f := bohrRawSecondEdge lam (Real.pi^(2/3:ℝ)) (hD n))
        (Measurable.aemeasurable (show Measurable (bohrRawSecondEdge lam _ (hD n)) from
          measurable_const.mul (measurable_const.sub (measurable_pi_apply _)))))
          atTop (𝓝 (μ.map (hL 1).aemeasurable)) := by
  intro q b P
  obtain ⟨L,hL,hSpec,hlim⟩ := rrv_reference_second_limit rrv μ B hB D hD hDlim
  let Airy := μ.map (hL 1).aemeasurable
  have hcenter := rrv_reference_centered_limit D hD hDlim (Airy:=Airy) hlim
  refine ⟨L,hL,hSpec,?_⟩
  exact BohrBeyEdgeComparison.wall_edge_from_reference bey rigidity hl gaussian_reference_regular
    reflected_edge_shape gaussian_reference_rank D hD hDlim
    (fun n => gaussianReferenceLaw (D n) (Nat.zero_lt_two.trans_le (hD n)))
    (fun n => gaussian_reference_eq22 (D n) (Nat.zero_lt_two.trans_le (hD n))) Airy hcenter

#print axioms rrv_reference_centered_limit
#print axioms rrv_original_wall_limit

#print axioms rrv_reference_second_limit

#print axioms hermite_eq_global
#print axioms hermite_to_reference
end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
