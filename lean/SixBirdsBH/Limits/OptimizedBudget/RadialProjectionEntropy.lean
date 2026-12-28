import SixBirdsBH.Limits.OptimizedBudget.CoherentProfileRoot
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy of the actual radial finite law and its projections. The law is
an explicit point/uniform mixture; zero masses are retained. Finite block
conditioning reduces the entropy-increment inequality to the already earned
sixteen-atom relative-entropy comparison. Decreasing increments then prove
the general projection inequality; no Shannon/Shearer axiom or independence
of row images is assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.RadialProjectionEntropy
attribute [local instance] Classical.propDecidable

abbrev Local4 := ZMod 2 × ZMod 2
abbrev Word (n : ℕ) := Fin n → Local4

def zeroMass (n : ℕ) (y : ℝ) : ℝ := 1-y+y/(4 : ℝ)^n

def closedEntropy (n : ℕ) (y : ℝ) : ℝ :=
  Real.negMulLog (zeroMass n y)+((4 : ℝ)^n-1)*Real.negMulLog (y/(4 : ℝ)^n)

def posteriorWeight (n : ℕ) (y : ℝ) : ℝ := (y/(4 : ℝ)^n)/zeroMass n y

private theorem word_card (n : ℕ) : Fintype.card (Word n)=4^n := by
  simp only [Word,Local4,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card]

/-- Explicit normalized finite radial law, parameterized by its uniform
mixture weight. It includes y=0 and the empty coordinate tuple. -/
def radialLaw (n : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) : FiniteLaw (Word n) where
  mass w := (1-y)*(if w=0 then 1 else 0)+y/(4 : ℝ)^n
  nonneg w := add_nonneg (mul_nonneg (sub_nonneg.mpr hy1) (by split <;> norm_num))
    (div_nonneg hy0 (by positivity))
  total := by
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,word_card]
    push_cast
    field_simp
    <;> ring

/-- The nonzero-atom radius is calibrated from the normalized mixture;
there is no assumed distribution or omitted zero atom. -/
theorem radial_law_mass_radius (n : ℕ) (hn : 1≤n) (y : ℝ)
    (hy0 : 0≤y) (hy1 : y≤1) (w : Word n) :
    (radialLaw n y hy0 hy1).mass w=
      if w=0 then 1-(1-1/(4 : ℝ)^n)*y
      else ((1-1/(4 : ℝ)^n)*y)/((4 : ℝ)^n-1) := by
  have hq : (1 : ℝ)<(4 : ℝ)^n := one_lt_pow₀ (by norm_num) (by omega)
  by_cases hw : w=0
  · simp only [radialLaw,hw,ite_true,mul_one]
    ring
  · simp only [radialLaw,hw,ite_false,mul_zero,zero_add]
    field_simp [ne_of_gt (sub_pos.mpr hq)]
    <;> ring

private def projectionFiberEquiv {ell s : ℕ} (L : Word ell →ₗ[ZMod 2] Word s)
    (v : Word s) (w0 : Word ell) (hw0 : L w0=v) :
    LinearMap.ker L ≃ {w : Word ell // L w=v} where
  toFun w := ⟨w0+w.val,by rw [map_add,hw0,w.property,add_zero]⟩
  invFun w := ⟨w.val-w0,by change L (w.val-w0)=0; rw [map_sub,w.property,hw0,sub_self]⟩
  left_inv w := by apply Subtype.ext; dsimp only; abel
  right_inv w := by apply Subtype.ext; dsimp only; abel

private theorem projection_fiber_card_mul {ell s : ℕ} (L : Word ell →ₗ[ZMod 2] Word s)
    (hL : Function.Surjective L) (v : Word s) :
    Fintype.card (Word s)*Fintype.card {w : Word ell // L w=v}=Fintype.card (Word ell) := by
  have hf (a : Word s) : Fintype.card {w : Word ell // L w=a}=Fintype.card (LinearMap.ker L) := by
    obtain ⟨w0,hw0⟩ := hL a
    exact (Fintype.card_congr (projectionFiberEquiv L a w0 hw0)).symm
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv L)
  rw [Fintype.card_sigma] at hc
  simp_rw [hf] at hc
  simpa only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hc

/-- ANY surjective linear output map has the same actual radial mixture
law on its output coordinates. Equal affine-fiber sizes are derived here;
projection-uniformity and marginal independence are not hypotheses. -/
theorem radial_projection_law {ell s : ℕ} (L : Word ell →ₗ[ZMod 2] Word s)
    (hL : Function.Surjective L) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (radialLaw ell y hy0 hy1).push L=radialLaw s y hy0 hy1 := by
  apply FiniteLaw.ext
  intro v
  have hc : ((Fintype.card {w : Word ell // L w=v} : ℕ) : ℝ)/(4 : ℝ)^ell=1/(4 : ℝ)^s := by
    have hm := projection_fiber_card_mul L hL v
    rw [word_card,word_card] at hm
    have hmR : (4 : ℝ)^s*(Fintype.card {w : Word ell // L w=v} : ℝ)=(4 : ℝ)^ell := by
      exact_mod_cast hm
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    simpa only [one_mul,mul_comm] using hmR
  have hn : (∑w : Word ell,if L w=v then (1 : ℝ) else 0)=
      (Fintype.card {w : Word ell // L w=v} : ℝ) := by
    rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have he (w : Word ell) :
      (if L w=v then (1-y)*(if w=0 then 1 else 0)+y/(4 : ℝ)^ell else 0)=
      (1-y)*(if w=0 then (if v=0 then 1 else 0) else 0)+
        (y/(4 : ℝ)^ell)*(if L w=v then 1 else 0) := by
    by_cases hw : w=0
    · subst w
      by_cases hv : v=0
      · simp [hv]
      · simp [hv,Ne.symm hv]
    · by_cases h : L w=v <;> simp [hw,h]
  change (∑w : Word ell,if L w=v then (1-y)*(if w=0 then 1 else 0)+y/(4 : ℝ)^ell else 0)=_
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hn]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hterm : (y/(4 : ℝ)^ell)*(Fintype.card {w : Word ell // L w=v} : ℝ)=y/(4 : ℝ)^s := by
    calc
      _=y*((Fintype.card {w : Word ell // L w=v} : ℝ)/(4 : ℝ)^ell) := by ring
      _=_ := by rw [hc]; ring
  rw [hterm]
  rfl

/-- A rank-s row map acts on BOTH local Pauli coordinates by the SAME map. -/
def rowProjection {ell s : ℕ} (L : (Fin ell → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2)) :
    Word ell →ₗ[ZMod 2] Word s where
  toFun w i := (L (fun j=>(w j).1) i,L (fun j=>(w j).2) i)
  map_add' u v := by
    funext i
    exact Prod.ext (congrFun (L.map_add (fun j=>(u j).1) (fun j=>(v j).1)) i)
      (congrFun (L.map_add (fun j=>(u j).2) (fun j=>(v j).2)) i)
  map_smul' a w := by
    funext i
    exact Prod.ext (congrFun (L.map_smul a (fun j=>(w j).1)) i)
      (congrFun (L.map_smul a (fun j=>(w j).2)) i)

theorem row_projection_surjective {ell s : ℕ}
    (L : (Fin ell → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2)) (hL : Function.Surjective L) :
    Function.Surjective (rowProjection L) := by
  intro v
  obtain ⟨a,ha⟩ := hL (fun i=>(v i).1)
  obtain ⟨b,hb⟩ := hL (fun i=>(v i).2)
  refine ⟨fun i=>(a i,b i),?_⟩
  funext i
  exact Prod.ext (congrFun ha i) (congrFun hb i)

private theorem sum_special {A : Type*} [Fintype A] [DecidableEq A]
    (a0 : A) (x y : ℝ) :
    (∑a : A,if a=a0 then x else y)=(Fintype.card A : ℝ)*y+x-y := by
  have he (a : A) : (if a=a0 then x else y)=y+(if a=a0 then x-y else 0) := by
    by_cases h : a=a0 <;> simp [h] <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  <;> ring

theorem radial_law_entropy (n : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (radialLaw n y hy0 hy1).entropy=closedEntropy n y := by
  have he (w : Word n) :
      Real.negMulLog ((radialLaw n y hy0 hy1).mass w)=
        if w=0 then Real.negMulLog (zeroMass n y) else Real.negMulLog (y/(4 : ℝ)^n) := by
    by_cases h : w=0 <;> simp [radialLaw,zeroMass,h]
  have heq : (radialLaw n y hy0 hy1).entropy=
      ∑w : Word n,Real.negMulLog ((radialLaw n y hy0 hy1).mass w) := by
    simp only [FiniteLaw.entropy,Real.negMulLog,neg_mul,Finset.sum_neg_distrib]
  rw [heq]
  simp_rw [he]
  rw [sum_special,word_card]
  push_cast
  unfold closedEntropy
  ring

/-- Actual radial entropy equals the ordinary q-ary entropy, with calibrated
nonzero mass. This scalar identity is valid even at zero mass and n=0. -/
theorem closed_entropy_qary (n : ℕ) (y : ℝ) :
    closedEntropy n y=Real.qaryEntropy (4^n) ((1-1/(4 : ℝ)^n)*y) := by
  have hq : (4 : ℝ)^n≠0 := by positivity
  have hr : (1-1/(4 : ℝ)^n)*y=((4 : ℝ)^n-1)*(y/(4 : ℝ)^n) := by
    field_simp
    <;> ring
  have hz : 1-(1-1/(4 : ℝ)^n)*y=zeroMass n y := by
    unfold zeroMass
    ring
  rw [Real.qaryEntropy,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,hz,hr,
    Real.negMulLog_mul]
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  unfold closedEntropy
  simp only [Real.negMulLog]
  ring

private theorem zero_mass_pos (n : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    0<zeroMass n y := by
  rcases hy0.eq_or_lt with rfl | hy
  · simp [zeroMass]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hy1) (div_pos hy (by positivity))

private theorem posterior_bounds (n : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    0≤posteriorWeight n y ∧ posteriorWeight n y≤1 := by
  have hc := zero_mass_pos n y hy0 hy1
  constructor
  · exact div_nonneg (div_nonneg hy0 (by positivity)) hc.le
  · apply (div_le_one hc).mpr
    unfold zeroMass
    linarith

/-- Exact finite block-conditioning identity. A nonzero prefix has uniform
continuation; the zero prefix has the explicitly updated radial weight.
The formula is derived from negMulLog multiplication, including zero atoms. -/
theorem radial_entropy_block_split (n k : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    closedEntropy (n+k) y=closedEntropy n y+
      zeroMass n y*closedEntropy k (posteriorWeight n y)+
      (1-zeroMass n y)*(k : ℝ)*Real.log 4 := by
  let q : ℝ := 4^n
  let r : ℝ := 4^k
  let b : ℝ := y/q
  let c : ℝ := zeroMass n y
  let z : ℝ := b/c
  have hq : q≠0 := by dsimp [q]; positivity
  have hr : r≠0 := by dsimp [r]; positivity
  have hc : c≠0 := ne_of_gt (zero_mass_pos n y hy0 hy1)
  have h0 : c*(1-z+z/r)=1-y+y/(q*r) := by
    have hcv : c=1-y+b := rfl
    dsimp only [z]
    field_simp [hq,hr,hc]
    <;> dsimp only [b] at hcv ⊢
    <;> field_simp [hq] at hcv ⊢
    <;> nlinarith [congrArg (fun v : ℝ=>v*r) hcv]
  have h1 : c*(z/r)=y/(q*r) := by
    dsimp [z,b]
    field_simp [hq,hr,hc]
    <;> ring
  have h2 : b*(1/r)=y/(q*r) := by
    dsimp [b]
    field_simp [hq,hr]
    <;> ring
  have hfirst : Real.negMulLog (1-y+y/(q*r))+(r-1)*Real.negMulLog (y/(q*r))=
      Real.negMulLog c+c*(Real.negMulLog (1-z+z/r)+(r-1)*Real.negMulLog (z/r)) := by
    rw [←h0,←h1,Real.negMulLog_mul,Real.negMulLog_mul]
    field_simp [hr]
    <;> ring
  have hinv : Real.negMulLog (1/r)=Real.log r/r := by
    simp only [Real.negMulLog,one_div,Real.log_inv]
    ring
  have hrest : (q-1)*r*Real.negMulLog (y/(q*r))=
      (q-1)*Real.negMulLog b+(1-c)*Real.log r := by
    rw [←h2,Real.negMulLog_mul,hinv]
    dsimp [b,c,zeroMass,q]
    field_simp [hq,hr]
    <;> ring
  have hlog : Real.log r=(k : ℝ)*Real.log 4 := by
    dsimp [r]
    exact Real.log_pow _ _
  simp only [closedEntropy,zeroMass,pow_add]
  change Real.negMulLog (1-y+y/(q*r))+(q*r-1)*Real.negMulLog (y/(q*r))=
    (Real.negMulLog c+(q-1)*Real.negMulLog b)+
      c*(Real.negMulLog (1-z+z/r)+(r-1)*Real.negMulLog (z/r))+(1-c)*(k : ℝ)*Real.log 4
  have hterm : (1-c)*(k : ℝ)*Real.log 4=(1-c)*Real.log r := by
    rw [hlog]
    ring
  rw [hterm]
  calc
    _ = (Real.negMulLog (1-y+y/(q*r))+(r-1)*Real.negMulLog (y/(q*r)))+
      (q-1)*r*Real.negMulLog (y/(q*r)) := by ring
    _ = _ := by rw [hfirst,hrest]; ring

private theorem closed_entropy_zero (y : ℝ) : closedEntropy 0 y=0 := by
  have he : 1-y+y=1 := by ring
  simp [closedEntropy,zeroMass,he]

/-- Discrete conditional Shearer step for this ACTUAL radial law. It uses
the already proved finite sixteen-atom KL comparison on the zero-prefix row. -/
theorem radial_entropy_increments_decrease (n : ℕ) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    closedEntropy (n+2) y-closedEntropy (n+1) y ≤
      closedEntropy (n+1) y-closedEntropy n y := by
  let z := posteriorWeight n y
  have hz := posterior_bounds n y hy0 hy1
  have hp : 0≤(15/16 : ℝ)*z := mul_nonneg (by norm_num) hz.1
  have hcap : (15/16 : ℝ)*z≤15/16 := by nlinarith [hz.2]
  have hlocal := qary_sixteen_le_twice_four ((15/16 : ℝ)*z) hp hcap
  have hH : closedEntropy 2 z≤2*closedEntropy 1 z := by
    rw [closed_entropy_qary,closed_entropy_qary]
    convert hlocal using 1 <;> norm_num <;> congr 1 <;> ring
  have h1 := radial_entropy_block_split n 1 y hy0 hy1
  have h2 := radial_entropy_block_split n 2 y hy0 hy1
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at h1 h2
  have hm := mul_le_mul_of_nonneg_left hH (zero_mass_pos n y hy0 hy1).le
  change zeroMass n y*closedEntropy 2 (posteriorWeight n y)≤
    zeroMass n y*(2*closedEntropy 1 (posteriorWeight n y)) at hm
  nlinarith

private theorem entropy_sum_increments (n : ℕ) (y : ℝ) :
    (∑i ∈ Finset.range n,(closedEntropy (i+1) y-closedEntropy i y))=closedEntropy n y := by
  induction n with
  | zero => simp [closed_entropy_zero]
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Explicit first-s-coordinate Shearer inequality, earned from the finite
conditional rows above and a double sum of decreasing entropy increments. -/
theorem radial_entropy_projection (s ell : ℕ) (hs : 1≤s) (hsl : s≤ell)
    (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (s : ℝ)/ell*closedEntropy ell y≤closedEntropy s y := by
  let d (i : ℕ) := closedEntropy (i+1) y-closedEntropy i y
  have hanti : Antitone d := antitone_nat_of_succ_le
    (fun i=>radial_entropy_increments_decrease i y hy0 hy1)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hsl
  have hc : (s : ℝ)*(∑j ∈ Finset.range k,d (s+j))≤
      (k : ℝ)*(∑i ∈ Finset.range s,d i) := by
    calc
      _ = ∑i ∈ Finset.range s,∑j ∈ Finset.range k,d (s+j) := by simp
      _ ≤ ∑i ∈ Finset.range s,∑j ∈ Finset.range k,d i := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j _
        exact hanti (by have hi' := Finset.mem_range.mp hi; omega)
      _ = _ := by simp [Finset.mul_sum]
  have hp : (∑i ∈ Finset.range s,d i)=closedEntropy s y := entropy_sum_increments s y
  have ht : closedEntropy ell y=closedEntropy s y+∑j ∈ Finset.range k,d (s+j) := by
    rw [hk,←entropy_sum_increments (s+k) y,Finset.sum_range_add]
    exact congrArg (fun a=>a+∑j ∈ Finset.range k,d (s+j)) hp
  rw [hp] at hc
  have hell : (0 : ℝ)<ell := by exact_mod_cast (show 0<ell by omega)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hell).mpr
  have hkR : (ell : ℝ)=s+k := by exact_mod_cast hk
  rw [ht,hkR]
  nlinarith [hc]

/-- General ideal radial projection entropy inequality, including x=0 and
the uniform endpoint. lambda is the ACTUAL rank-s pushforward nonzero mass. -/
theorem qary_projection_entropy (s ell : ℕ) (hs : 1≤s) (hsl : s≤ell)
    (x : ℝ) (hx : 0≤x) (hcap : x≤1-1/(4 : ℝ)^ell) :
    (s : ℝ)/ell*Real.qaryEntropy (4^ell) x ≤
      Real.qaryEntropy (4^s) (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^ell))*x) := by
  have hq : (1 : ℝ)<(4 : ℝ)^ell := one_lt_pow₀ (by norm_num) (by omega)
  have ha : 0<1-1/(4 : ℝ)^ell := by
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hq)
  let y := x/(1-1/(4 : ℝ)^ell)
  have hy0 : 0≤y := div_nonneg hx ha.le
  have hy1 : y≤1 := (div_le_one ha).mpr hcap
  have h := radial_entropy_projection s ell hs hsl y hy0 hy1
  rw [closed_entropy_qary,closed_entropy_qary] at h
  have hlarge : (1-1/(4 : ℝ)^ell)*y=x := by
    dsimp only [y]
    exact mul_div_cancel₀ x (ne_of_gt ha)
  have hsmall : (1-1/(4 : ℝ)^s)*y=((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^ell))*x := by
    dsimp [y]
    ring
  simpa only [hlarge,hsmall] using h

/-- The joint strict rate gap pays every projection gap, with no marginal
entropy or probability hypothesis. -/
theorem projection_rate_gap (s ell : ℕ) (hs : 1≤s) (hsl : s≤ell)
    (tau kappa x : ℝ) (ht : tau≤1) (hx : 0≤x) (hcap : x≤1-1/(4 : ℝ)^ell)
    (hJ : (ell : ℝ)*(1+kappa)*Real.log 2 <
      2*ell*tau*Real.log 2+(1-tau)*Real.qaryEntropy (4^ell) x) :
    (s : ℝ)*(1+kappa)*Real.log 2 < 2*s*tau*Real.log 2+
      (1-tau)*Real.qaryEntropy (4^s)
        (((1-1/(4 : ℝ)^s)/(1-1/(4 : ℝ)^ell))*x) := by
  have he := mul_le_mul_of_nonneg_left (qary_projection_entropy s ell hs hsl x hx hcap)
    (sub_nonneg.mpr ht)
  have hell : (0 : ℝ)<ell := by exact_mod_cast (show 0<ell by omega)
  have hsp : (0 : ℝ)<s/ell := div_pos (by exact_mod_cast (show 0<s by omega)) hell
  have hj := mul_lt_mul_of_pos_left hJ hsp
  have hj' : (s : ℝ)*(1+kappa)*Real.log 2 < 2*s*tau*Real.log 2+
      (1-tau)*((s : ℝ)/ell*Real.qaryEntropy (4^ell) x) := by
    convert hj using 1 <;> field_simp [ne_of_gt hell] <;> ring
  exact lt_of_lt_of_le hj' (add_le_add le_rfl he)

end SixBirdsBH.Limits.OptimizedBudget.RadialProjectionEntropy
