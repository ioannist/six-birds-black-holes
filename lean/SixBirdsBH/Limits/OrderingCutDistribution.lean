import SixBirdsBH.Limits.OrderingLocalCounts

/-! Explicit scalar one-cut marginal and its forward recurrence. The formula
uses the actual earned isotropic count and Lagrangian normalizer. The numerical
symplectic factor is identified through the scalar recurrence, not assumed as
an orbit/cardinality premise. Physical transition applicability is a separate
consumer; uniqueness below only concerns finite scalar recurrences. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OrderingCutDistribution
open SixBirdsBH.Limits.OrderingLocalCounts SixBirdsBH.Limits.OrderingIsotropic
attribute [local instance] Classical.propDecidable

def qFactorial (q n : ℕ) : ℝ := ∏i∈Finset.range n,((q : ℝ)^(i+1)-1)

private theorem qFactorial_succ (q n : ℕ) :
    qFactorial q (n+1)=qFactorial q n*((q : ℝ)^(n+1)-1) := by
  exact Finset.prod_range_succ _ n

private theorem power_minus_one_pos (q n : ℕ) (hq : 1<q) (hn : 0<n) :
    0<(q : ℝ)^n-1 := by
  apply sub_pos.mpr
  exact one_lt_pow₀ (by exact_mod_cast hq) (by omega)

private theorem qFactorial_pos (q n : ℕ) (hq : 1<q) : 0<qFactorial q n := by
  apply Finset.prod_pos
  intro i _
  exact power_minus_one_pos q (i+1) hq (by omega)

private theorem qFactorial_ne_zero (q n : ℕ) (hq : 1<q) : qFactorial q n≠0 :=
  ne_of_gt (qFactorial_pos q n hq)

private theorem lagrangianCount_pos (N : ℕ) : 0<lagrangianCount N := by
  apply Finset.prod_pos
  intro i _
  positivity

private theorem factorial_split (q N d : ℕ) (hd : d≤N) :
    (∏i∈Finset.range d,((q : ℝ)^(N-i)-1))*qFactorial q (N-d)=qFactorial q N := by
  have href : (∏i∈Finset.range d,((q : ℝ)^(N-i)-1))=
      ∏i∈Finset.range d,((q : ℝ)^(N-d+i+1)-1) := by
    calc
      _=(∏i∈Finset.range d,((q : ℝ)^(N-d+(d-1-i)+1)-1)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        congr 2
        omega
      _=_ := Finset.prod_range_reflect (fun i=>(q : ℝ)^(N-d+i+1)-1) d
  rw [href,mul_comm]
  have h := Finset.prod_range_add (fun i=>(q : ℝ)^(i+1)-1) (N-d) d
  simpa only [Nat.sub_add_cancel hd,qFactorial,Nat.add_assoc] using h.symm

private theorem factorial_factorization (N : ℕ) :
    qFactorial 4 N=qFactorial 2 N*(lagrangianCount N : ℝ) := by
  rw [qFactorial,qFactorial,lagrangianCount,Nat.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hp : (4 : ℝ)^(i+1)=((2 : ℝ)^(i+1))^2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]
    congr 1
    omega
  push_cast
  rw [hp]
  ring

private theorem isotropicCount_mul_basis (N d : ℕ) :
    isotropicCount N d*basisCount d=isotropicFrameCount N d := by
  have h := isotropic_subspace_card_mul_basis (W:=Fin N) d
  rw [isotropic_subspace_card,isotropic_frame_card] at h
  simpa only [Fintype.card_fin] using h

private theorem isotropic_ratio_term (N d i : ℕ) (hd : d≤N) (hi : i<d) :
    (((4^N/2^i-2^i : ℕ) : ℝ)/((2^d-2^i : ℕ) : ℝ))=
      ((4 : ℝ)^(N-i)-1)/((2 : ℝ)^(d-i)-1) := by
  have hiN : i≤N := by omega
  have hid : i≤d := by omega
  have hdiv : (2 : ℕ)^i∣4^N := by
    refine ⟨2^(2*N-i),?_⟩
    rw [show (4 : ℕ)=2^2 by decide,←pow_mul,←pow_add]
    congr 1
    omega
  have hpow : (2 : ℕ)^i*2^i≤4^N := by
    rw [←pow_add,show (4 : ℕ)=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) (by omega)
  have hle : (2 : ℕ)^i≤4^N/2^i :=
    (Nat.le_div_iff_mul_le (by positivity : 0<(2 : ℕ)^i)).mpr hpow
  have h2 : (2 : ℕ)^i≤2^d := Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) hid
  rw [Nat.cast_sub hle,Nat.cast_div hdiv (by positivity : ((2^i : ℕ) : ℝ)≠0),Nat.cast_sub h2]
  push_cast
  have hp2 : (2 : ℝ)^d=(2 : ℝ)^i*2^(d-i) := by rw [←pow_add]; congr 1; omega
  have hp4 : (4 : ℝ)^N=((2 : ℝ)^i)^2*4^(N-i) := by
    rw [show (4 : ℝ)=2^2 by norm_num]
    simp only [← pow_mul]
    rw [←pow_add]
    congr 1
    omega
  rw [hp2,hp4]
  field_simp
  <;> ring

/-- Exact real quotient form of the EARNED finite isotropic-subspace count. -/
theorem isotropicCount_real (N d : ℕ) (hd : d≤N) :
    (isotropicCount N d : ℝ)=qFactorial 4 N/(qFactorial 4 (N-d)*qFactorial 2 d) := by
  have hc : (isotropicCount N d : ℝ)*(basisCount d : ℝ)=(isotropicFrameCount N d : ℝ) :=
    by exact_mod_cast isotropicCount_mul_basis N d
  have hb : (basisCount d : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (basisCount_pos d)
  have hr : (isotropicFrameCount N d : ℝ)/(basisCount d : ℝ)=
      ∏i∈Finset.range d,((4 : ℝ)^(N-i)-1)/((2 : ℝ)^(d-i)-1) := by
    rw [isotropicFrameCount,basisCount,Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact isotropic_ratio_term N d i hd (Finset.mem_range.mp hi)
  have hnum := factorial_split 4 N d hd
  have hden := factorial_split 2 d d le_rfl
  simp only [Nat.sub_self,show qFactorial 2 0 = 1 by rfl,mul_one] at hden
  norm_num only [Nat.cast_ofNat] at hden hnum
  have hi : (isotropicCount N d : ℝ)=(isotropicFrameCount N d : ℝ)/(basisCount d : ℝ) :=
    (eq_div_iff hb).mpr hc
  rw [hi,hr,Finset.prod_div_distrib,hden]
  apply (eq_div_iff (mul_ne_zero (qFactorial_ne_zero 4 _ (by decide))
    (qFactorial_ne_zero 2 _ (by decide)))).mpr
  field_simp [qFactorial_ne_zero 2 d (by decide)]
  nlinarith [hnum]

def symplecticFactor (e : ℕ) : ℝ := (2 : ℝ)^(e^2)*qFactorial 4 e

/-- r and d are the two local isotropic dimensions and e is the shared
entangled dimension. N is kept fixed across the three incoming fluxes. -/
def localMass (N r d e : ℕ) : ℝ :=
  (2 : ℝ)^(e^2)*qFactorial 4 (r+e)*qFactorial 4 (d+e)/
    (qFactorial 4 e*qFactorial 2 r*qFactorial 2 d*(lagrangianCount N : ℝ))

def feasible (N c d : ℕ) : Prop := c≤N ∧ d≤N-c ∧ N-c-d≤c

def cutMass (N c d : ℕ) : ℝ :=
  if feasible N c d then localMass N (c-(N-c-d)) d (N-c-d) else 0

/-- Natural subtraction is placed AFTER adding d: this is the valid
nonnegative interpretation of the integer expression 2c-N+d. -/
theorem local_dimension_eq (N c d : ℕ) (hf : feasible N c d) :
    c-(N-c-d)=2*c+d-N := by
  unfold feasible at hf
  omega

theorem cutMass_nonnegative (N c d : ℕ) : 0≤cutMass N c d := by
  unfold cutMass
  split_ifs
  · unfold localMass
    exact div_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (qFactorial_pos 4 _ (by decide)).le)
      (qFactorial_pos 4 _ (by decide)).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (qFactorial_pos 4 _ (by decide)).le
        (qFactorial_pos 2 _ (by decide)).le) (qFactorial_pos 2 _ (by decide)).le) (Nat.cast_nonneg _))
  · exact le_rfl

/-- The candidate is exactly the advertised isotropic-count product. The
symplectic numerical factor is explicit; its role is paid by the recurrence. -/
theorem cutMass_as_counts (N c d : ℕ) (hf : feasible N c d) :
    cutMass N c d=(isotropicCount c (c-(N-c-d)) : ℝ)*
      (isotropicCount (N-c) d : ℝ)*symplecticFactor (N-c-d)/(lagrangianCount N : ℝ) := by
  have hd : d≤N-c := hf.2.1
  have he : N-c-d≤c := hf.2.2
  rw [cutMass,if_pos hf,isotropicCount_real c _ (Nat.sub_le _ _),isotropicCount_real (N-c) d hd]
  have hc : c-(c-(N-c-d))=N-c-d := Nat.sub_sub_self he
  have hcs : c-(N-c-d)+(N-c-d)=c := Nat.sub_add_cancel he
  have hds : d+(N-c-d)=N-c := by omega
  rw [hc]
  unfold localMass symplecticFactor
  rw [hcs,hds]
  field_simp [qFactorial_ne_zero 4 _ (by decide),qFactorial_ne_zero 2 _ (by decide),
    ne_of_gt (show (0 : ℝ)<lagrangianCount N by exact_mod_cast lagrangianCount_pos N)]
  <;> ring

theorem cutMass_initial (N d : ℕ) : cutMass N 0 d=if d=N then 1 else 0 := by
  by_cases hd : d=N
  · subst d
    have hf : feasible N 0 N := by simp [feasible]
    rw [cutMass_as_counts N 0 N hf]
    have hz : isotropicCount 0 0 = 1 := by rfl
    simp only [Nat.sub_zero,Nat.sub_self,isotropicCount_lagrangian,hz,symplecticFactor,
      qFactorial,Finset.range_zero,Finset.prod_empty,pow_zero,Nat.cast_one,one_mul,mul_one,
      show lagrangianCount 0 = 1 by rfl,show (0 : ℕ)^2 = 0 by decide,ite_true]
    exact div_self (ne_of_gt (show (0 : ℝ) < lagrangianCount N by
      exact_mod_cast lagrangianCount_pos N))
  · have hf : ¬feasible N 0 d := by unfold feasible; omega
    simp only [cutMass,if_neg hf,if_neg hd]

private theorem four_power (n : ℕ) : (4 : ℝ)^n=((2 : ℝ)^n)^2 := by
  rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]
  congr 1
  omega

private theorem square_power_succ (e : ℕ) :
    (2 : ℝ)^((e+1)^2)=2^(e^2)*2*4^e := by
  rw [show (e+1)^2=e^2+(e+e+1) by ring,pow_add,pow_add,pow_add,pow_one,four_power]
  ring

private theorem root_positive (r e : ℕ) (hc : 0<r+e) :
    0<(4 : ℝ)^e*((2 : ℝ)^r)^2-1 := by
  rw [←four_power,←pow_add]
  exact power_minus_one_pos 4 (e+r) (by decide) (by omega)

private theorem flux0 (N r d e : ℕ) :
    localMass N r d (e+1)*p0 (d+e+1) d=
      localMass N (r+2) d e*
        ((4 : ℝ)^e*(2^(r+2)-1)*(2^(r+2)-2)/(4^e*(2^(r+2))^2-1)) := by
  have hR : qFactorial 4 (r+2+e)=qFactorial 4 (r+(e+1))*(4^(r+(e+1)+1)-1) := by
    convert qFactorial_succ 4 (r+(e+1)) using 1 <;> congr 1 <;> omega
  have hD : qFactorial 4 (d+(e+1))=qFactorial 4 (d+e)*(4^(d+e+1)-1) := by
    simpa only [Nat.add_assoc] using qFactorial_succ 4 (d+e)
  have hB : qFactorial 2 (r+2)=qFactorial 2 r*(2^(r+1)-1)*(2^(r+2)-1) := by
    rw [qFactorial_succ,qFactorial_succ]
    norm_num only [Nat.cast_ofNat, Nat.add_assoc]
  have hF2 (k : ℕ) := qFactorial_ne_zero 2 k (by decide)
  have hF4 (k : ℕ) := qFactorial_ne_zero 4 k (by decide)
  have hL : (lagrangianCount N : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (lagrangianCount_pos N)
  have hh : (4 : ℝ)^(d+e+1)-1≠0 := ne_of_gt (power_minus_one_pos 4 _ (by decide) (by omega))
  have he : (4 : ℝ)^(e+1)-1≠0 := ne_of_gt (power_minus_one_pos 4 _ (by decide) (by omega))
  have hroot : (4 : ℝ)^e*(2^(r+2))^2-1≠0 := ne_of_gt (root_positive (r+2) e (by omega))
  have hr1 : (2 : ℝ)^(r+1)-1 ≠ 0 := ne_of_gt (power_minus_one_pos 2 _ (by decide) (by omega))
  have hr2 : (2 : ℝ)^(r+2)-1 ≠ 0 := ne_of_gt (power_minus_one_pos 2 _ (by decide) (by omega))
  unfold localMass p0
  rw [hR,hD,hB,qFactorial_succ 4 e,square_power_succ]
  norm_num only [Nat.cast_ofNat]
  have h2r : (2 : ℝ)^r ≠ 0 := by positivity
  have h2d : (2 : ℝ)^d ≠ 0 := by positivity
  have h2e : (2 : ℝ)^e ≠ 0 := by positivity
  simp only [four_power,pow_add,pow_succ,pow_one,pow_zero] at hh he hroot hr1 hr2 ⊢
  generalize hRval : (2 : ℝ)^r = R at h2r hh he hroot hr1 hr2 ⊢
  generalize hDval : (2 : ℝ)^d = D at h2d hh he hroot hr1 hr2 ⊢
  generalize hEval : (2 : ℝ)^e = E at h2e hh he hroot hr1 hr2 ⊢
  have hDenR := mul_ne_zero (mul_ne_zero hr1 hr2) hroot
  ring_nf at hh he hroot hr1 hr2 hDenR
  have hhSwap : -1 + E^2*D^2*4 ≠ 0 := by
    convert hh using 1 <;> ring
  field_simp (disch := (first | assumption | exact hF2 _ | exact hF4 _ | positivity | (ring_nf; assumption))) [hF2,hF4,hL,hh,he,hroot,hr1,hr2,h2r,h2d,h2e,pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  <;> ring

private theorem flux1 (N r d e : ℕ) :
    localMass N r (d+1) e*p1 (d+e+1) (d+1)=
      localMass N (r+1) d e*
        (3*(4 : ℝ)^e*(2^(r+1)-1)/(4^e*(2^(r+1))^2-1)) := by
  have hR : qFactorial 4 (r+1+e)=qFactorial 4 (r+e)*(4^(r+e+1)-1) := by
    convert qFactorial_succ 4 (r+e) using 1 <;> congr 1 <;> omega
  have hD : qFactorial 4 (d+1+e)=qFactorial 4 (d+e)*(4^(d+e+1)-1) := by
    convert qFactorial_succ 4 (d+e) using 1 <;> congr 1 <;> omega
  have hF2 (k : ℕ) := qFactorial_ne_zero 2 k (by decide)
  have hF4 (k : ℕ) := qFactorial_ne_zero 4 k (by decide)
  have hL : (lagrangianCount N : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (lagrangianCount_pos N)
  have hh : (4 : ℝ)^(d+e+1)-1≠0 := ne_of_gt (power_minus_one_pos 4 _ (by decide) (by omega))
  have hd : (2 : ℝ)^(d+1)-1≠0 := ne_of_gt (power_minus_one_pos 2 _ (by decide) (by omega))
  have hroot : (4 : ℝ)^e*(2^(r+1))^2-1≠0 := ne_of_gt (root_positive (r+1) e (by omega))
  have hr1 : (2 : ℝ)^(r+1)-1 ≠ 0 := ne_of_gt (power_minus_one_pos 2 _ (by decide) (by omega))
  unfold localMass p1
  rw [hR,hD,qFactorial_succ 2 r,qFactorial_succ 2 d]
  norm_num only [Nat.cast_ofNat]
  have h2r : (2 : ℝ)^r ≠ 0 := by positivity
  have h2d : (2 : ℝ)^d ≠ 0 := by positivity
  have h2e : (2 : ℝ)^e ≠ 0 := by positivity
  simp only [four_power,pow_add,pow_succ,pow_one,pow_zero] at hh hd hroot hr1 ⊢
  generalize hRval : (2 : ℝ)^r = R at h2r hh hd hroot hr1 ⊢
  generalize hDval : (2 : ℝ)^d = D at h2d hh hd hroot hr1 ⊢
  generalize hEval : (2 : ℝ)^e = E at h2e hh hd hroot hr1 ⊢
  have hDenR := mul_ne_zero hr1 hroot
  ring_nf at hh hd hroot hr1 hDenR
  field_simp (disch := (first | assumption | exact hF2 _ | exact hF4 _ | positivity | (ring_nf; assumption))) [hF2,hF4,hL,hh,hd,hroot,hr1,h2r,h2d,h2e,pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  <;> ring

private theorem flux2 (N r d e : ℕ) :
    localMass N r (d+2) e*p2 (d+e+2) (d+2)=
      localMass N r d (e+1)*
        ((4 : ℝ)^(e+1)-1)/(4^(e+1)*(2^r)^2-1) := by
  have hR : qFactorial 4 (r+(e+1))=qFactorial 4 (r+e)*(4^(r+e+1)-1) := by
    simpa only [Nat.add_assoc] using qFactorial_succ 4 (r+e)
  have hD : qFactorial 4 (d+2+e)=qFactorial 4 (d+(e+1))*(4^(d+e+2)-1) := by
    convert qFactorial_succ 4 (d+(e+1)) using 1 <;> congr 1 <;> omega
  have hB : qFactorial 2 (d+2)=qFactorial 2 d*(2^(d+1)-1)*(2^(d+2)-1) := by
    rw [qFactorial_succ,qFactorial_succ]
    norm_num only [Nat.cast_ofNat, Nat.add_assoc]
  have hF2 (k : ℕ) := qFactorial_ne_zero 2 k (by decide)
  have hF4 (k : ℕ) := qFactorial_ne_zero 4 k (by decide)
  have hL : (lagrangianCount N : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt (lagrangianCount_pos N)
  have hh : (4 : ℝ)^(d+e+2)-1≠0 := ne_of_gt (power_minus_one_pos 4 _ (by decide) (by omega))
  have hd1 : (2 : ℝ)^(d+1)-1≠0 := ne_of_gt (power_minus_one_pos 2 _ (by decide) (by omega))
  have hd2 : (2 : ℝ)^(d+2)-1≠0 := ne_of_gt (power_minus_one_pos 2 _ (by decide) (by omega))
  have hroot : (4 : ℝ)^(e+1)*(2^r)^2-1≠0 := ne_of_gt (root_positive r (e+1) (by omega))
  have he1 : (4 : ℝ)^(e+1)-1 ≠ 0 := ne_of_gt (power_minus_one_pos 4 _ (by decide) (by omega))
  unfold localMass p2
  rw [hR,hD,hB,qFactorial_succ 4 e,square_power_succ]
  norm_num only [Nat.cast_ofNat]
  have h2r : (2 : ℝ)^r ≠ 0 := by positivity
  have h2d : (2 : ℝ)^d ≠ 0 := by positivity
  have h2e : (2 : ℝ)^e ≠ 0 := by positivity
  simp only [four_power,pow_add,pow_succ,pow_one,pow_zero] at hh hd1 hd2 hroot he1 ⊢
  generalize hRval : (2 : ℝ)^r = R at h2r hh hd1 hd2 hroot he1 ⊢
  generalize hDval : (2 : ℝ)^d = D at h2d hh hd1 hd2 hroot he1 ⊢
  generalize hEval : (2 : ℝ)^e = E at h2e hh hd1 hd2 hroot he1 ⊢
  have hDenD := mul_ne_zero hd2 hh
  have hDenE := mul_ne_zero he1 hroot
  ring_nf at hh hd1 hd2 hroot he1 hDenD hDenE
  field_simp (disch := (first | assumption | exact hF2 _ | exact hF4 _ | positivity | (ring_nf; assumption))) [hF2,hF4,hL,hh,hd1,hd2,hroot,he1,h2r,h2d,h2e,pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  <;> ring

private def incoming0 (N r d e : ℕ) : ℝ :=
  if 2≤r then localMass N (r-2) d (e+1)*p0 (d+e+1) d else 0
private def incoming1 (N r d e : ℕ) : ℝ :=
  if 1≤r then localMass N (r-1) (d+1) e*p1 (d+e+1) (d+1) else 0
private def incoming2 (N r d e : ℕ) : ℝ :=
  if 1≤e then localMass N r (d+2) (e-1)*p2 (d+e+1) (d+2) else 0

private theorem incoming0_formula (N r d e : ℕ) :
    incoming0 N r d e=localMass N r d e*
      ((4 : ℝ)^e*(2^r-1)*(2^r-2)/(4^e*(2^r)^2-1)) := by
  rcases r with _|r
  · simp [incoming0]
  rcases r with _|r
  · norm_num [incoming0]
  · simpa only [incoming0,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_sub_cancel,
      show 2≤r+1+1 by omega,if_true] using flux0 N r d e

private theorem incoming1_formula (N r d e : ℕ) :
    incoming1 N r d e=localMass N r d e*
      (3*(4 : ℝ)^e*(2^r-1)/(4^e*(2^r)^2-1)) := by
  rcases r with _|r
  · simp [incoming1]
  · simpa only [incoming1,Nat.succ_eq_add_one,Nat.add_sub_cancel,
      show 1≤r+1 by omega,if_true] using flux1 N r d e

private theorem incoming2_formula (N r d e : ℕ) :
    incoming2 N r d e=localMass N r d e*
      (((4 : ℝ)^e-1)/(4^e*(2^r)^2-1)) := by
  rcases e with _|e
  · simp [incoming2]
  · simpa only [incoming2,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.add_assoc,
      show 1≤e+1 by omega,if_true,mul_div_assoc] using flux2 N r d e

/-- Interior and boundary fluxes satisfy one ordinary scalar recurrence.
At r=0,1 or e=0 the missing incoming terms vanish by their own factors. -/
theorem localMass_recurrence (N r d e : ℕ) (hc : 0<r+e) :
    localMass N r d e=incoming0 N r d e+incoming1 N r d e+incoming2 N r d e := by
  rw [incoming0_formula,incoming1_formula,incoming2_formula]
  have hn := ne_of_gt (root_positive r e hc)
  field_simp [hn]
  <;> ring

private theorem cutMass_of_local (N r d e : ℕ) (hN : N=r+d+2*e) :
    cutMass N (r+e) d=localMass N r d e := by
  have hf : feasible N (r+e) d := by unfold feasible; omega
  rw [cutMass,if_pos hf]
  have he : N-(r+e)-d=e := by omega
  rw [he]
  have hr : r+e-e=r := by omega
  rw [hr]

/-- Complete scalar forward recurrence, including infeasible target states.
The physical interpretation of p0,p1,p2 is supplied by OrderingIsotropic's
separate actual one-wire transition theorem, not assumed here. -/
theorem cutMass_recurrence (N c d : ℕ) (hc : c<N) :
    cutMass N (c+1) d=cutMass N c d*p0 (N-c) d+
      cutMass N c (d+1)*p1 (N-c) (d+1)+
      cutMass N c (d+2)*p2 (N-c) (d+2) := by
  by_cases hf : feasible N (c+1) d
  · let e := N-(c+1)-d
    let r := c+1-e
    have hec : e≤c+1 := hf.2.2
    have hd : d≤N-(c+1) := hf.2.1
    have hr : r+e=c+1 := Nat.sub_add_cancel hec
    have hN : N=r+d+2*e := by dsimp only [r,e] at *; omega
    have hhidden : N-c=d+e+1 := by omega
    have h0 : cutMass N c d*p0 (N-c) d=incoming0 N r d e := by
      by_cases hrr : 2≤r
      · have hcut : c=(r-2)+(e+1) := by omega
        have htotal : N=(r-2)+d+2*(e+1) := by omega
        rw [hcut,cutMass_of_local _ _ _ _ htotal]
        simp only [incoming0,if_pos hrr]
        congr 2
        omega
      · have hn : ¬feasible N c d := by unfold feasible; omega
        simp only [cutMass,if_neg hn,incoming0,if_neg hrr,zero_mul]
    have h1 : cutMass N c (d+1)*p1 (N-c) (d+1)=incoming1 N r d e := by
      by_cases hrr : 1≤r
      · have hcut : c=(r-1)+e := by omega
        have htotal : N=(r-1)+(d+1)+2*e := by omega
        rw [hcut,cutMass_of_local _ _ _ _ htotal]
        simp only [incoming1,if_pos hrr]
        congr 2
        omega
      · have hn : ¬feasible N c (d+1) := by unfold feasible; omega
        simp only [cutMass,if_neg hn,incoming1,if_neg hrr,zero_mul]
    have h2 : cutMass N c (d+2)*p2 (N-c) (d+2)=incoming2 N r d e := by
      by_cases hee : 1≤e
      · have hcut : c=r+(e-1) := by omega
        have htotal : N=r+(d+2)+2*(e-1) := by omega
        rw [hcut,cutMass_of_local _ _ _ _ htotal]
        simp only [incoming2,if_pos hee]
        congr 2
        omega
      · have hn : ¬feasible N c (d+2) := by unfold feasible; omega
        simp only [cutMass,if_neg hn,incoming2,if_neg hee,zero_mul]
    rw [h0,h1,h2]
    have htarget : cutMass N (c+1) d=localMass N r d e := by
      rw [←hr]
      exact cutMass_of_local N r d e hN
    rw [htarget]
    exact localMass_recurrence N r d e (by omega)
  · by_cases hd : d≤N-(c+1)
    · have he : c+1<N-(c+1)-d := by unfold feasible at hf; omega
      have h0 : ¬feasible N c d := by unfold feasible; omega
      have h1 : ¬feasible N c (d+1) := by unfold feasible; omega
      have h2 : ¬feasible N c (d+2) := by unfold feasible; omega
      simp only [cutMass,if_neg hf,if_neg h0,if_neg h1,if_neg h2,zero_mul,zero_add]
    · by_cases he : d=N-c
      · have h1 : ¬feasible N c (d+1) := by unfold feasible; omega
        have h2 : ¬feasible N c (d+2) := by unfold feasible; omega
        have hp : p0 (N-c) d=0 := by rw [he]; simp only [p0,sub_self,zero_div]
        rw [hp,mul_zero]
        simp only [cutMass,if_neg hf,if_neg h1,if_neg h2,zero_mul,zero_add]
      · have h0 : ¬feasible N c d := by unfold feasible; omega
        have h1 : ¬feasible N c (d+1) := by unfold feasible; omega
        have h2 : ¬feasible N c (d+2) := by unfold feasible; omega
        simp only [cutMass,if_neg hf,if_neg h0,if_neg h1,if_neg h2,zero_mul,zero_add]

/-- Uniqueness on the finite cut interval. This is deliberately a scalar
recurrence theorem: it does not assert a physical Markov or count premise. -/
theorem cutMass_unique (N : ℕ) (P : ℕ→ℕ→ℝ)
    (h0 : ∀d,P 0 d=if d=N then 1 else 0)
    (hstep : ∀c,c<N→∀d,P (c+1) d=P c d*p0 (N-c) d+
      P c (d+1)*p1 (N-c) (d+1)+P c (d+2)*p2 (N-c) (d+2)) :
    ∀c,c≤N→∀d,P c d=cutMass N c d := by
  intro c
  induction c with
  | zero => intro _ d; rw [h0,cutMass_initial]
  | succ c ih =>
    intro hc d
    have hc' : c<N := by omega
    rw [hstep c hc',cutMass_recurrence N c d hc',ih (by omega) d,
      ih (by omega) (d+1),ih (by omega) (d+2)]

#print axioms isotropicCount_real
#print axioms local_dimension_eq
#print axioms cutMass_nonnegative
#print axioms cutMass_as_counts
#print axioms cutMass_initial
#print axioms localMass_recurrence
#print axioms cutMass_recurrence
#print axioms cutMass_unique

end SixBirdsBH.Limits.OrderingCutDistribution


