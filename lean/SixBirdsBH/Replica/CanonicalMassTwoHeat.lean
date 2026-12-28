import SixBirdsBH.Replica.CanonicalHeatEuler
import SixBirdsBH.Replica.SynchronizedReplicaHeatMoments
import SixBirdsBH.Replica.SynchronizedReplicaLowMoments

/-! The mass-two lower bound from a square tilt on the actual
synchronized trace. The tilt retains the same free and interacting
fields and the original edge calibration. -/
noncomputable section
open Finset Filter Set
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

/-- Coefficients of the exponent after extracting the common scalar
shift of the two physical bank energies. -/
def canonicalHeatWeight (lam d β Φ g : ℝ) (i : Fin 3) : ℝ :=
  if i=2 then -β*g*canonicalHeatInteractionScale lam d
  else β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)

def canonicalHeatGenerator (lam d β Φ g : ℝ) : SynchronizedAlgebra 3 :=
  ∑ i, canonicalHeatWeight lam d β Φ g i • FreeAlgebra.ι ℝ i

def canonicalBareHeat (lam d β Φ g : ℝ) : ℝ :=
  Real.exp (-β/(Φ*lam^2)) *
    traceHeatSeries (canonicalHeatTrace lam d) (canonicalHeatGenerator lam d β Φ g)

def canonicalEdgeHeat (lam d β Φ g : ℝ) : ℝ :=
  canonicalBareHeat lam d β Φ g / (canonicalHeatEdgeFactor lam)^2

private theorem synchronized_scalar_star {c : ℕ} (a : SynchronizedAlgebra c)
    (ha : IsSelfAdjoint a) (r : ℝ) : IsSelfAdjoint (r • a) := by
  change star (r • a) = r • a
  rw [Algebra.smul_def,StarMul.star_mul,FreeAlgebra.star_algebraMap,ha.star_eq,
    ← Algebra.commutes]

private theorem synchronized_trace_replicate {c : ℕ} (Q : Fin c → Fin c → ℝ)
    (a : Fin c) (k : ℕ) (hk : Odd k) :
    synchronizedTrace Q ((FreeAlgebra.ι ℝ a)^k) = 0 := by
  have hw := synchronized_trace_word_odd Q (List.replicate k a) a (by simpa using hk)
  simpa [synchronizedPolynomialWord,List.map_replicate,List.prod_replicate] using hw

private theorem canonical_trace_bank_with_interaction (lam d : ℝ) (i : Fin 3) (hi : i ≠ 2) (k : ℕ) :
    canonicalHeatTrace lam d ((FreeAlgebra.ι ℝ 2 : SynchronizedAlgebra 3)^k * FreeAlgebra.ι ℝ i) = 0 := by
  have hw := synchronized_trace_word_odd (canonicalHeatCrossing lam d)
    (List.replicate k 2 ++ [i]) i (by simp [List.count_append,List.count_replicate,Ne.symm hi])
  simpa [canonicalHeatTrace,synchronizedPolynomialWord,List.map_replicate,List.prod_replicate] using hw

private theorem canonical_mass_two_tilt (lam β Φ g : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hg : g ≠ 0) :
    (2/5 : ℝ) * Real.exp (β * |g| *canonicalHeatInteractionScale lam 2) ≤
      traceHeatSeries (canonicalHeatTrace lam 2) (canonicalHeatGenerator lam 2 β Φ g) := by
  let τ := canonicalHeatTrace lam 2
  let Y : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 2
  let ε : ℝ := if 0 ≤ g then 1 else -1
  let α : ℝ := β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
  let M : ℝ := β * |g| *canonicalHeatInteractionScale lam 2
  let X := canonicalHeatGenerator lam 2 β Φ g
  let S : SynchronizedAlgebra 3 := 1-ε • Y
  let W := X-M • 1
  have hτ := canonical_heat_trace_positive_cyclic lam 2 hlam (by norm_num)
  have he : ε^2 = 1 := by unfold ε; split <;> norm_num
  have he₄ : ε^4 = 1 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,he,one_pow]
  have eg : ε * |g| = g := by
    unfold ε
    split_ifs with h
    · simp [abs_of_nonneg h]
    · have h' : g < 0 := lt_of_not_ge h
      simp [abs_of_neg h']
  have hM : 0 ≤ M := by
    have hscale := canonical_mass_two_scale_lower lam hlam
    have hpos : 0 < (lam^4)⁻¹ := by positivity
    have hnonneg : 0 ≤ canonicalHeatInteractionScale lam 2 := hpos.le.trans hscale
    unfold M
    positivity
  have hX : X = α • (FreeAlgebra.ι ℝ 0 + FreeAlgebra.ι ℝ 1) - (ε*M) • Y := by
    unfold X canonicalHeatGenerator canonicalHeatWeight
    rw [Fin.sum_univ_three,if_neg (by decide : (0 : Fin 3) ≠ 2),
      if_neg (by decide : (1 : Fin 3) ≠ 2),if_pos rfl]
    have ht : -β*g*canonicalHeatInteractionScale lam 2 = -(ε*M) := by
      unfold M
      calc
        _ = -β*(ε * |g| )*canonicalHeatInteractionScale lam 2 := by rw [eg]
        _ = _ := by ring
    rw [ht,neg_smul,smul_add,sub_eq_add_neg]
    rfl
  have hY : IsSelfAdjoint Y := FreeAlgebra.star_ι 2
  have hS : IsSelfAdjoint S := by
    change star (1-ε • Y) = _
    rw [star_sub,star_one,(synchronized_scalar_star Y hY ε).star_eq]
  have hW (r : ℝ) : IsSelfAdjoint (r • W) := by
    apply synchronized_scalar_star
    have hXH : IsSelfAdjoint X := by
      rw [hX]
      exact (synchronized_scalar_star _ ((show IsSelfAdjoint (FreeAlgebra.ι ℝ (0 : Fin 3)) from
        FreeAlgebra.star_ι 0).add (FreeAlgebra.star_ι 1)) α).sub
        (synchronized_scalar_star Y hY (ε*M))
    exact hXH.sub (synchronized_scalar_star 1 (by simp [IsSelfAdjoint]) M)
  have hy₁ : τ Y = 0 := by
    simpa [pow_one] using synchronized_trace_replicate (canonicalHeatCrossing lam 2) 2 1 (by decide)
  have hy₂ : τ (Y^2) = 1 := synchronized_trace_second _ _
  have hy₃ : τ (Y^3) = 0 := synchronized_trace_replicate (canonicalHeatCrossing lam 2) 2 3 (by decide)
  have hy₄ : τ (Y^4) ≤ 3 := by
    change synchronizedTrace (canonicalHeatCrossing lam 2) (Y^4) ≤ _
    rw [synchronized_trace_fourth _ _]
    have h := (canonical_heat_crossing_range lam 2 hlam (by norm_num) 2 2).2
    linarith
  have hS₂exp : S^2 = 1 - (2*ε) • Y + Y^2 := by
    unfold S
    have h (z : SynchronizedAlgebra 3) : (1-z)^2 = 1 - (2 : ℝ) • z + z^2 := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num,Nat.cast_smul_eq_nsmul]
      noncomm_ring
    rw [h,smul_smul,smul_pow,he,one_smul]
  have hS₂ : τ (S^2) = 2 := by
    rw [hS₂exp,map_add,map_sub,map_smul,smul_eq_mul,hτ.1,hy₁,hy₂]
    ring
  have hS₄ : τ (S^4) ≤ 10 := by
    have h (z : SynchronizedAlgebra 3) :
        (1-z)^4 = 1-(4 : ℕ) • z+(6 : ℕ) • z^2-(4 : ℕ) • z^3+z^4 := by noncomm_ring
    unfold S
    rw [h,map_add,map_sub,map_add,map_sub]
    have hu : τ 1 = 1 := hτ.1
    simp only [map_nsmul,smul_pow,map_smul,smul_eq_mul,hu,hy₁,hy₂,hy₃,he,he₄]
    norm_num [nsmul_eq_mul]
    linarith
  have hbank (i : Fin 3) (hi : i ≠ 2) : τ (S^2 * FreeAlgebra.ι ℝ i) = 0 := by
    have h₀ := canonical_trace_bank_with_interaction lam 2 i hi 0
    have h₁ := canonical_trace_bank_with_interaction lam 2 i hi 1
    have h₂ := canonical_trace_bank_with_interaction lam 2 i hi 2
    rw [hS₂exp,add_mul,sub_mul,smul_mul_assoc,map_add,map_sub,map_smul,smul_eq_mul]
    simp only [pow_zero,pow_one] at h₀ h₁
    change τ (1 * FreeAlgebra.ι ℝ i) - (2*ε)*τ (Y*FreeAlgebra.ι ℝ i) +
      τ (Y^2*FreeAlgebra.ι ℝ i) = _
    rw [h₀,h₁,h₂]
    ring
  have hYload : τ (S^2 * Y) = -2*ε := by
    rw [hS₂exp,add_mul,sub_mul,smul_mul_assoc,one_mul,map_add,map_sub,map_smul,smul_eq_mul,
      ← pow_two,← pow_succ,hy₁,hy₂,hy₃]
    ring
  have hmean : 0 ≤ τ (S^2 * W) := by
    unfold W
    rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,hX,mul_sub,mul_smul_comm,
      mul_smul_comm,mul_add,map_sub,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,hbank 0 (by decide),
      hbank 1 (by decide),hYload,hS₂]
    have hr : ε*M*(-2*ε) = -2*M := by
      calc
        _ = (-2*M)*ε^2 := by ring
        _ = _ := by rw [he,mul_one]
    rw [hr]
    ring_nf
    exact le_rfl
  have hpol (m : ℕ) : (2/5 : ℝ) ≤
      τ ((1+((2^(m+1) : ℕ) : ℝ)⁻¹ • (X-M • 1))^(2^(m+1))) :=
    trace_euler_square_tilt τ hτ.2.1 hτ.2.2 W S hW hS hS₂ hS₄ hmean
      (synchronized_scalar_star _ (hS.pow _) _) m
  have hs : Summable (fun k : ℕ => τ (X^k)/(k.factorial : ℝ)) :=
    synchronized_trace_heat_summable _ (canonical_heat_crossing_range lam 2 hlam (by norm_num)) _
  have hlim := trace_heat_euler_limit τ X M hM hs
  have hm : Tendsto (fun m : ℕ => (2 : ℕ)^(m+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hh : (2/5 : ℝ) ≤ Real.exp (-M) * traceHeatSeries τ X :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.comp hm) hpol
  change (2/5 : ℝ)*Real.exp M ≤ traceHeatSeries τ X
  rw [Real.exp_neg,inv_mul_eq_div] at hh
  exact (le_div_iff₀ (Real.exp_pos _)).1 hh

/-- The mass-two lower bound before the edge conversion. -/
theorem canonical_mass_two_bare_lower (lam β Φ g : ℝ)
    (hlam : 0 < lam) (hβ : 0 < β) (hΦ : 0 < Φ) (hg : g ≠ 0)
    (hsmall : lam^2 ≤ |g| * Φ/8) :
    (3/32 : ℝ)*Real.exp (β * |g| /(4*lam^4)) ≤ canonicalBareHeat lam 2 β Φ g := by
  have hM := canonical_mass_two_tilt lam β Φ g hlam hβ hg
  have hscale := canonical_mass_two_scale_lower lam hlam
  have he : β * |g| /(4*lam^4) ≤ β * |g| *canonicalHeatInteractionScale lam 2 - β/(Φ*lam^2) := by
    have hc : β/(Φ*lam^2) ≤ β * |g| /(8*lam^4) := by
      apply (div_le_div_iff₀ (by positivity : 0 < Φ*lam^2)
        (by positivity : 0 < 8*lam^4)).2
      have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 8*β*lam^2 by positivity)
      ring_nf at h ⊢
      linarith
    have hh := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ β * |g| )
    calc
      _ ≤ β * |g| *(lam^4)⁻¹ - β/(Φ*lam^2) := by
        apply (le_sub_iff_add_le).2
        calc
          _ ≤ β * |g| /(4*lam^4)+β * |g| /(8*lam^4) := add_le_add_right hc _
          _ = (3/8)*(β * |g| *(lam^4)⁻¹) := by ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ _ := sub_le_sub_right hh _
  calc
    _ ≤ (2/5 : ℝ)*Real.exp (β * |g| /(4*lam^4)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
    _ ≤ (2/5 : ℝ)*Real.exp (β * |g| *canonicalHeatInteractionScale lam 2 - β/(Φ*lam^2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = Real.exp (-β/(Φ*lam^2))*((2/5 : ℝ)*Real.exp
        (β * |g| *canonicalHeatInteractionScale lam 2)) := by
      rw [sub_eq_add_neg,Real.exp_add]
      simp only [neg_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le

/-- The manuscript's mass-two bound after its original edge normalization. -/
theorem canonical_mass_two_edge_lower (lam β Φ g : ℝ)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hβ : 0 < β) (hΦ : 0 < Φ) (hg : g ≠ 0)
    (hsmall : lam^2 ≤ |g| * Φ/8) :
    (3/32 : ℝ)*Real.exp (β * |g| /(4*lam^4)) ≤ canonicalEdgeHeat lam 2 β Φ g := by
  have hD := canonical_heat_edge_factor_range lam hlam hlam₁
  have hb := canonical_mass_two_bare_lower lam β Φ g hlam hβ hΦ hg hsmall
  unfold canonicalEdgeHeat
  refine hb.trans (le_div_self ?_ (by have hp := hD.1; positivity) (pow_le_one₀ hD.1.le hD.2))
  exact le_trans (by positivity) hb

/-- Removing the regulator on the mass-two branch sends its calibrated
own partition function to infinity. -/
theorem canonical_mass_two_edge_diverges (β Φ g : ℝ) (hβ : 0 < β) (hΦ : 0 < Φ) (hg : g ≠ 0) :
    Tendsto (fun lam => canonicalEdgeHeat lam 2 β Φ g) (𝓝[>] (0 : ℝ)) atTop := by
  have hg' := abs_pos.mpr hg
  let r := min 1 (Real.sqrt (|g| * Φ/8))
  have hr : 0 < r := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  have hlim : Tendsto (fun lam : ℝ => β * |g| / (4*lam^4)) (𝓝[>] (0 : ℝ)) atTop := by
    have h := (tendsto_pow_atTop (α := ℝ) (n := 4) (by decide)).comp tendsto_inv_nhdsGT_zero
    have h' := h.const_mul_atTop (show 0 < β * |g| / 4 by positivity)
    convert h' using 1
    funext lam
    change β * |g| / (4*lam^4) = (β * |g| / 4)*(lam⁻¹)^4
    rw [inv_pow]
    ring
  have hlow := (Real.tendsto_exp_atTop.comp hlim).const_mul_atTop (show 0 < (3/32 : ℝ) by norm_num)
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsGT hr] with lam hlam
  have h₁ : lam ≤ 1 := hlam.2.le.trans (min_le_left _ _)
  have hsmall : lam^2 ≤ |g| * Φ/8 := by
    calc
      _ ≤ (Real.sqrt (|g| * Φ/8))^2 :=
        pow_le_pow_left₀ hlam.1.le (hlam.2.le.trans (min_le_right _ _)) _
      _ = _ := Real.sq_sqrt (by positivity)
  exact canonical_mass_two_edge_lower lam β Φ g hlam.1 h₁ hβ hΦ hg hsmall

#print axioms canonical_mass_two_bare_lower
#print axioms canonical_mass_two_edge_lower
#print axioms canonical_mass_two_edge_diverges

end SixBirdsBH.Replica
