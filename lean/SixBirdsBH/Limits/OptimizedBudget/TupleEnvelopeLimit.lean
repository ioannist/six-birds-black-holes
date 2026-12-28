import SixBirdsBH.Limits.OptimizedBudget.GramTupleRefinedCard
import SixBirdsBH.Limits.OptimizedBudget.TupleMoments
import SixBirdsBH.Limits.OptimizedBudget.MeanGrowth

/-! Scalar finite-to-limit return for the actual fixed-length tuple envelope.
Actual Gram cardinality normalizers are derived from the refined all-Gram
density theorem, never supplied as limits. Target/projection logarithmic
rates are intermediate inputs of the independent type construction. No
probability, variance, envelope limit or physical profile is assumed here. -/
noncomputable section
open scoped BigOperators Topology Matrix
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.TupleEnvelopeLimit
attribute [local instance] Classical.propDecidable
open TupleCorrectionKernels TuplePairJoint TupleWalsh

def gramCard (W : Type*) [Fintype W] [DecidableEq W] (ell : ℕ)
    (G : Fin ell  →  Fin ell  →  ZMod 2) : ℝ := Fintype.card (GramTuple W ell G)

def fullFactor (ell : ℕ) (A D : ℝ) : ℝ := A^2/((2 : ℝ)^(ell^2)*D)

/-- Literal factorization target for the finite actual-type return. The
kernel/rank indices are the existing actual finite indices, without a rank
multiplicity or independent-image replacement. -/
def factoredEnvelope (ell : ℕ) (q R M A : ℝ)
    (D : Submodule (ZMod 2) (Coeff ell)  →  ℝ)
    (P : ∀s,Matrix (Fin s) (Fin ell) (ZMod 2)  →  ℝ) : ℝ :=
  A/(R^ell*M)+
    (∑K∈TupleMoments.middleKernels ell,A^2*R^(quotientRank K)/
      (R^ell*D K*P (Module.finrank (ZMod 2) K) (kernelProjection K)))+
    (fullFactor ell A (D ⊥)-1)+
    fullFactor ell A (D ⊥)*
      ∑H∈(Finset.univ : Finset (CoefficientMatrix ell)).erase 0,
        Real.sqrt (q^H.rank)/
          Real.sqrt (P H.rank (rankFactor H).left*P H.rank (rankFactor H).right)

private theorem triangle_double (ell : ℕ) :
    gramTriangle (ell+ell)=gramTriangle ell+gramTriangle ell+ell^2 := by
  simp only [gramTriangle,Finset.sum_range_add]
  change (∑i∈Finset.range ell,i)+(∑i∈Finset.range ell,(ell+i))=_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range]
  simp only [nsmul_eq_mul,Nat.cast_id]
  ring

/-- Actual Gram tuple card divided by q^ell has its earned fixed density. -/
theorem gram_card_scaled_limit (ell : ℕ) (W : ℕ  →  Type*)
    [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (G : ℕ  →  Fin ell  →  Fin ell  →  ZMod 2) (hG : ∀j,AlternatingGram (G j))
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) :
    Tendsto (fun j=>gramCard (W j) ell (G j)/((4 : ℝ)^Fintype.card (W j))^ell)
      atTop (𝓝 (1/(2 : ℝ)^(gramTriangle ell))) := by
  have h := (gram_tuple_density_limit ell W G hG hN).div_const ((2 : ℝ)^(gramTriangle ell))
  apply h.congr
  intro j
  unfold gramCard
  field_simp
  <;> ring

private theorem ratio_identity (ell r : ℕ) (hr : r ≤ ell) (q A C : ℝ) (hq : q≠0) :
    A^2/(C*q^(ell-r))=(A/q^ell)^2/(C/q^(ell+r)) := by
  have hp : (q^ell)^2=q^(ell+r)*q^(ell-r) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  by_cases hc : C=0
  · simp [hc]
  rw [div_pow,hp]
  field_simp [hq,hc]
  <;> ring

/-- The exact augmented-Gram ratio has its sharp constant. No closed orbit
product formula, limiting cardinality or consistency premise on the two
alternating Gram matrices is needed. -/
theorem gram_ratio_limit (ell r : ℕ) (hr : r ≤ ell) (W : ℕ  →  Type*)
    [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (G : ℕ  →  Fin ell  →  Fin ell  →  ZMod 2)
    (J : ℕ  →  Fin (ell+r)  →  Fin (ell+r)  →  ZMod 2)
    (hG : ∀j,AlternatingGram (G j)) (hJ : ∀j,AlternatingGram (J j))
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) :
    Tendsto (fun j=>(gramCard (W j) ell (G j))^2/
      (gramCard (W j) (ell+r) (J j)*((4 : ℝ)^Fintype.card (W j))^(ell-r)))
      atTop (𝓝 ((2 : ℝ)^(gramTriangle (ell+r))/((2 : ℝ)^(gramTriangle ell))^2)) := by
  have hA := gram_card_scaled_limit ell W G hG hN
  have hC := gram_card_scaled_limit (ell+r) W J hJ hN
  have h := (hA.pow 2).div hC (by positivity)
  have hc : (1/(2 : ℝ)^(gramTriangle ell))^2/(1/(2 : ℝ)^(gramTriangle (ell+r)))=
      (2 : ℝ)^(gramTriangle (ell+r))/((2 : ℝ)^(gramTriangle ell))^2 := by
    field_simp
    <;> ring
  rw [hc] at h
  apply h.congr
  intro j
  exact (ratio_identity ell r hr _ _ _ (by positivity)).symm

/-- The leading full-rank factor tends to ONE, rather than a coarse fixed
constant. Both cards are the actual prescribed-Gram tuple cards. -/
theorem full_factor_limit (ell : ℕ) (W : ℕ  →  Type*)
    [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (G : ℕ  →  Fin ell  →  Fin ell  →  ZMod 2)
    (J : ℕ  →  Fin (ell+ell)  →  Fin (ell+ell)  →  ZMod 2)
    (hG : ∀j,AlternatingGram (G j)) (hJ : ∀j,AlternatingGram (J j))
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop) :
    Tendsto (fun j=>fullFactor ell (gramCard (W j) ell (G j))
      (gramCard (W j) (ell+ell) (J j))) atTop (𝓝 1) := by
  have h := (gram_ratio_limit ell ell le_rfl W G J hG hJ hN).div_const ((2 : ℝ)^(ell^2))
  have hc : ((2 : ℝ)^(gramTriangle (ell+ell))/((2 : ℝ)^(gramTriangle ell))^2)/
      (2 : ℝ)^(ell^2)=1 := by
    rw [triangle_double,pow_add,pow_add]
    field_simp
    <;> ring
  rw [hc] at h
  simpa only [Nat.sub_self,pow_zero,mul_one,one_mul,fullFactor,div_div,mul_comm] using h

private theorem eventual_positive_decay (N : ℕ  →  ℕ) (u : ℕ  →  ℝ) (L : ℝ)
    (hN : Tendsto N atTop atTop) (hu : ∀ᶠj in atTop,0 < u j)
    (hr : Tendsto (fun j=>Real.log (u j)/(N j : ℝ)) atTop (𝓝 L)) (hL : L < 0) :
    Tendsto u atTop (𝓝 0) := by
  let v : ℕ  →  ℝ := fun j=>if 0 < u j then u j else 1
  have hv : ∀j,0 < v j := by
    intro j
    by_cases hj : 0 < u j <;> simp [v,hj]
  have he : v =ᶠ[atTop] u := by
    filter_upwards [hu] with j hj
    simp [v,hj]
  have hr' : Tendsto (fun j=>Real.log (v j)/(N j : ℝ)) atTop (𝓝 L) :=
    hr.congr' (he.mono (fun j hj=>by dsimp only; rw [hj]))
  exact (mean_zero_of_negative_log_rate N v L hN hv hr' hL).congr' he

private theorem exponential_ratio_zero (N z : ℕ  →  ℕ) (U : ℕ  →  ℝ) (a b zeta L : ℝ)
    (hN : Tendsto N atTop atTop) (ha : 0 < a) (hb : 0 < b)
    (hU : ∀ᶠj in atTop,0 < U j)
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 zeta))
    (hlogU : Tendsto (fun j=>Real.log (U j)/(N j : ℝ)) atTop (𝓝 L))
    (hgap : Real.log a-zeta*Real.log b-L < 0) :
    Tendsto (fun j=>a^(N j)/(b^(z j)*U j)) atTop (𝓝 0) := by
  have hp : ∀ᶠj in atTop,0 < a^(N j)/(b^(z j)*U j) := by
    filter_upwards [hU] with j hj
    exact div_pos (pow_pos ha _) (mul_pos (pow_pos hb _) hj)
  have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>Real.log a) atTop (𝓝 (Real.log a))).sub
    (hz.mul_const (Real.log b))).sub hlogU
  have hr' : Tendsto (fun j=>Real.log (a^(N j)/(b^(z j)*U j))/(N j : ℝ)) atTop
      (𝓝 (Real.log a-zeta*Real.log b-L)) := by
    apply hr.congr'
    filter_upwards [hN.eventually_ge_atTop 1,hU] with j hj hUj
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    rw [Real.log_div (ne_of_gt (pow_pos ha _)) (ne_of_gt (mul_pos (pow_pos hb _) hUj)),
      Real.log_mul (ne_of_gt (pow_pos hb _)) (ne_of_gt hUj),Real.log_pow,Real.log_pow]
    field_simp [hn]
    <;> ring
  exact eventual_positive_decay N _ _ hN hp hr' hgap

/-- Every rank-deficiency exponential ratio decays under its own actual
projection log rate and strict scalar gap. -/
theorem projection_ratio_zero (N z : ℕ  →  ℕ) (U : ℕ  →  ℝ) (d : ℕ) (kappa LP : ℝ)
    (hN : Tendsto N atTop atTop) (hU : ∀ᶠj in atTop,0 < U j)
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hlogU : Tendsto (fun j=>Real.log (U j)/(N j : ℝ)) atTop (𝓝 LP))
    (hgap : (d : ℝ)*(1+kappa)*Real.log 2 < LP) :
    Tendsto (fun j=>((4 : ℝ)^(N j))^d/(((2 : ℝ)^(z j))^d*U j)) atTop (𝓝 0) := by
  have hlog4 : Real.log 4=2*Real.log 2 := by
    rw [show (4 : ℝ)=(2 : ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have hg : Real.log ((4 : ℝ)^d)-(1-kappa)*Real.log ((2 : ℝ)^d)-LP < 0 := by
    rw [Real.log_pow,Real.log_pow,hlog4]
    nlinarith
  have h := exponential_ratio_zero N z U ((4 : ℝ)^d) ((2 : ℝ)^d) (1-kappa) LP
    hN (by positivity) (by positivity) hU hz hlogU hg
  apply h.congr
  intro j
  congr 1
  · rw [←pow_mul,←pow_mul,Nat.mul_comm]
  · congr 1
    rw [←pow_mul,←pow_mul,Nat.mul_comm]

/-- Rank-s weighted Walsh error, paid by two actual projection log rates.
The square-root form is exactly the TupleWalsh finite envelope form. -/
theorem walsh_ratio_zero (N : ℕ  →  ℕ) (U V : ℕ  →  ℝ) (s : ℕ) (kappa LP : ℝ)
    (hN : Tendsto N atTop atTop) (hk0 : 0 ≤ kappa)
    (hU : ∀ᶠj in atTop,0 < U j) (hV : ∀ᶠj in atTop,0 < V j)
    (hlogU : Tendsto (fun j=>Real.log (U j)/(N j : ℝ)) atTop (𝓝 LP))
    (hlogV : Tendsto (fun j=>Real.log (V j)/(N j : ℝ)) atTop (𝓝 LP))
    (hgap : (s : ℝ)*(1+kappa)*Real.log 2 < LP) :
    Tendsto (fun j=>Real.sqrt (((4 : ℝ)^(N j))^s)/Real.sqrt (U j*V j)) atTop (𝓝 0) := by
  have hpos : ∀ᶠj in atTop,0 < U j*V j := by
    filter_upwards [hU,hV] with j hu hv
    exact mul_pos hu hv
  have hlog : Tendsto (fun j=>Real.log (U j*V j)/(N j : ℝ)) atTop (𝓝 (LP+LP)) := by
    apply (hlogU.add hlogV).congr'
    filter_upwards [hU,hV] with j hu hv
    rw [Real.log_mul (ne_of_gt hu) (ne_of_gt hv)]
    ring
  have hg : Real.log ((4 : ℝ)^s)-(0 : ℝ)*Real.log 1-(LP+LP) < 0 := by
    have hlog4 : Real.log 4=2*Real.log 2 := by
      rw [show (4 : ℝ)=(2 : ℝ)^2 by norm_num,Real.log_pow]
      norm_num
    rw [Real.log_pow,hlog4,Real.log_one]
    have hn : 0 ≤ (s : ℝ)*kappa*Real.log 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hk0) (Real.log_pos (by norm_num)).le
    nlinarith
  have h := exponential_ratio_zero N (fun _=>0) (fun j=>U j*V j) ((4 : ℝ)^s) 1 0 (LP+LP)
    hN (by positivity) (by norm_num) hpos
    (by simp only [Nat.cast_zero,zero_div]; exact tendsto_const_nhds) hlog hg
  have h' : Tendsto (fun j=>((4 : ℝ)^(N j))^s/(U j*V j)) atTop (𝓝 0) := by
    apply h.congr
    intro j
    simp only [one_pow,one_mul]
    congr 1
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h'
  simp only [Real.sqrt_zero] at hsqrt
  apply hsqrt.congr
  intro j
  exact Real.sqrt_div (by positivity : 0 ≤ ((4 : ℝ)^(N j))^s) (U j*V j)

private theorem intermediate_identity (ell r s : ℕ) (hrs : r+s=ell)
    (q R A C P : ℝ) (hq : q≠0) (hR : R≠0) :
    A^2*R^r/(R^ell*C*P)=(A^2/(C*q^s))*(q^s/(R^s*P)) := by
  by_cases hc : C=0
  · simp [hc]
  by_cases hp : P=0
  · simp [hp]
  have he : R^ell=R^r*R^s := by rw [←pow_add,hrs]
  rw [he]
  field_simp [hq,hR,hc,hp]
  <;> ring

private theorem nonzero_matrix_rank_pos {ell : ℕ} (H : CoefficientMatrix ell) (hH : H≠0) :
    0 < H.rank := by
  by_contra hn
  have hz : H.rank=0 := Nat.eq_zero_of_not_pos hn
  apply hH
  rw [(rankFactor H).factorization]
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  have ha := a.isLt
  omega

/-- Scalar no-hit envelope tends to zero using ACTUAL base/augmented Gram
cards. The only logarithmic rates are target and full-row-rank projection
counts, to be earned by the separate type construction. Fixed finite kernel
and coefficient-matrix sums require no multiplicity counting assumption. -/
theorem actual_gram_envelope_limit (ell : ℕ) (hell : 0 < ell) (W : ℕ  →  Type*)
    [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]
    (G : ℕ  →  Fin ell  →  Fin ell  →  ZMod 2)
    (J : ∀r : ℕ,ℕ  →  Fin (ell+r)  →  Fin (ell+r)  →  ZMod 2)
    (hG : ∀j,AlternatingGram (G j)) (hJ : ∀r j,AlternatingGram (J r j))
    (z : ℕ  →  ℕ) (M : ℕ  →  ℝ)
    (P : ∀s,Matrix (Fin s) (Fin ell) (ZMod 2)  →  ℕ  →  ℝ)
    (rate : ℕ  →  ℝ) (kappa : ℝ)
    (hN : Tendsto (fun j=>Fintype.card (W j)) atTop atTop)
    (hz : Tendsto (fun j=>(z j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 (1-kappa)))
    (hk0 : 0 ≤ kappa) (_hk1 : kappa < 1)
    (hMpos : ∀ᶠj in atTop,0 < M j)
    (hM : Tendsto (fun j=>Real.log (M j)/(Fintype.card (W j) : ℝ)) atTop (𝓝 (rate ell)))
    (hPpos : ∀s (L : Matrix (Fin s) (Fin ell) (ZMod 2)),L.rank=s  →  0 < s  → 
      ∀ᶠj in atTop,0 < P s L j)
    (hP : ∀s (L : Matrix (Fin s) (Fin ell) (ZMod 2)),L.rank=s  →  0 < s  → 
      Tendsto (fun j=>Real.log (P s L j)/(Fintype.card (W j) : ℝ)) atTop (𝓝 (rate s)))
    (hgap : ∀s,0 < s  →  s ≤ ell  →  (s : ℝ)*(1+kappa)*Real.log 2 < rate s) :
    Tendsto (fun j=>factoredEnvelope ell ((4 : ℝ)^Fintype.card (W j)) ((2 : ℝ)^(z j))
      (M j) (gramCard (W j) ell (G j))
      (fun K=>gramCard (W j) (ell+quotientRank K) (J (quotientRank K) j))
      (fun s L=>P s L j)) atTop (𝓝 0) := by
  let N : ℕ  →  ℕ := fun j=>Fintype.card (W j)
  let q : ℕ  →  ℝ := fun j=>4^(N j)
  let R : ℕ  →  ℝ := fun j=>2^(z j)
  let A : ℕ  →  ℝ := fun j=>gramCard (W j) ell (G j)
  let D : ℕ  →  Submodule (ZMod 2) (Coeff ell)  →  ℝ :=
    fun j K=>gramCard (W j) (ell+quotientRank K) (J (quotientRank K) j)
  have hdiagRatio := projection_ratio_zero N z M ell kappa (rate ell) hN hMpos hz hM
    (hgap ell hell le_rfl)
  have hscaled := gram_card_scaled_limit ell W G hG hN
  have hdiag : Tendsto (fun j=>A j/((R j)^ell*M j)) atTop (𝓝 0) := by
    have h := hscaled.mul hdiagRatio
    simp only [mul_zero] at h
    apply h.congr
    intro j
    change (A j/(q j)^ell)*((q j)^ell/((R j)^ell*M j))=A j/((R j)^ell*M j)
    by_cases hm : M j=0
    · simp [hm]
    field_simp [hm,show q j≠0 by dsimp [q]; positivity,
      show R j≠0 by dsimp [R]; positivity]
    <;> ring
  have hterm (K : Submodule (ZMod 2) (Coeff ell)) (hK : K∈TupleMoments.middleKernels ell) :
      Tendsto (fun j=>(A j)^2*(R j)^quotientRank K/
        ((R j)^ell*D j K*P (Module.finrank (ZMod 2) K) (kernelProjection K) j)) atTop (𝓝 0) := by
    have hmiddle : 0 < quotientRank K ∧ quotientRank K < ell := (Finset.mem_filter.mp hK).2
    have hd := quotientRank_add_kernel_finrank K
    have hdim : 0 < Module.finrank (ZMod 2) K := by omega
    have hdimle : Module.finrank (ZMod 2) K ≤ ell := by omega
    have hsub : ell-quotientRank K=Module.finrank (ZMod 2) K := by omega
    have hnorm := gram_ratio_limit ell (quotientRank K) (by omega) W G (J (quotientRank K))
      hG (hJ (quotientRank K)) hN
    simp only [hsub] at hnorm
    have hproj := projection_ratio_zero N z
      (P (Module.finrank (ZMod 2) K) (kernelProjection K)) (Module.finrank (ZMod 2) K)
      kappa (rate (Module.finrank (ZMod 2) K)) hN
      (hPpos _ _ (kernelProjection_full_rank K) hdim) hz
      (hP _ _ (kernelProjection_full_rank K) hdim) (hgap _ hdim hdimle)
    have h := hnorm.mul hproj
    simp only [mul_zero] at h
    apply h.congr
    intro j
    exact (intermediate_identity ell (quotientRank K) (Module.finrank (ZMod 2) K) hd
      (q j) (R j) (A j) (D j K) (P (Module.finrank (ZMod 2) K) (kernelProjection K) j)
      (by dsimp [q]; positivity) (by dsimp [R]; positivity)).symm
  have hmiddle := tendsto_finset_sum (TupleMoments.middleKernels ell) hterm
  simp only [Finset.sum_const_zero] at hmiddle
  have hF0 := full_factor_limit ell W G (J ell) hG (hJ ell) hN
  have hD (j : ℕ) : D j ⊥=gramCard (W j) (ell+ell) (J ell j) := by
    exact congrArg (fun r : ℕ=>gramCard (W j) (ell+r) (J r j)) (TuplePairJoint.quotientRank_bot ell)
  have hF : Tendsto (fun j=>fullFactor ell (A j) (D j ⊥)) atTop (𝓝 1) := by
    apply hF0.congr
    intro j
    rw [hD]
  have hwalsh (H : CoefficientMatrix ell)
      (hH : H∈(Finset.univ : Finset (CoefficientMatrix ell)).erase 0) :
      Tendsto (fun j=>Real.sqrt ((q j)^H.rank)/
        Real.sqrt (P H.rank (rankFactor H).left j*P H.rank (rankFactor H).right j)) atTop (𝓝 0) := by
    have hne : H≠0 := (Finset.mem_erase.mp hH).1
    have hpos := nonzero_matrix_rank_pos H hne
    have hle : H.rank ≤ ell := Matrix.rank_le_height H
    exact walsh_ratio_zero N (P H.rank (rankFactor H).left) (P H.rank (rankFactor H).right)
      H.rank kappa (rate H.rank) hN hk0
      (hPpos _ _ (rankFactor H).left_full hpos) (hPpos _ _ (rankFactor H).right_full hpos)
      (hP _ _ (rankFactor H).left_full hpos) (hP _ _ (rankFactor H).right_full hpos)
      (hgap H.rank hpos hle)
  have hsum := tendsto_finset_sum ((Finset.univ : Finset (CoefficientMatrix ell)).erase 0) hwalsh
  simp only [Finset.sum_const_zero] at hsum
  have h := ((hdiag.add hmiddle).add
    (hF.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1)))).add (hF.mul hsum)
  simp only [sub_self,mul_zero,add_zero] at h
  simpa only [factoredEnvelope] using h

end SixBirdsBH.Limits.OptimizedBudget.TupleEnvelopeLimit
