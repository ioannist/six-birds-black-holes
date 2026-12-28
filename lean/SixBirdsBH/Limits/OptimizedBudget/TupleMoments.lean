import SixBirdsBH.Limits.OptimizedBudget.TuplePairJoint
import SixBirdsBH.Limits.OptimizedBudget.CoherentPairCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Actual finite correction-count moments. The diagonal is exact, all
intermediate coefficient kernels retain their own projection energy, and
the zero kernel uses the complete cross-Gram count. Every pair of images
comes from ONE actual physical channel. No moment or probability estimate
is supplied in the public original-family statements. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.TupleMoments
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open TupleCorrectionKernels TuplePairJoint TupleSupport TupleWalsh
universe u
variable {W : Type u} [Fintype W] [DecidableEq W] {ell : ℕ}

private instance kernelSpaceFintype (ell : ℕ) : Fintype (Submodule (ZMod 2) (Coeff ell)) :=
  Fintype.ofInjective (fun K : Submodule (ZMod 2) (Coeff ell)=>K.carrier) SetLike.coe_injective

private instance kernelSpaceDecidableEq (ell : ℕ) : DecidableEq (Submodule (ZMod 2) (Coeff ell)) :=
  Classical.decEq _

def rawTarget {G : Fin ell → Fin ell → ZMod 2} (B : Finset (GramTuple W ell G)) :
    Finset (RowTuple W ell) := B.image Subtype.val

theorem mem_rawTarget {G : Fin ell → Fin ell → ZMod 2}
    (B : Finset (GramTuple W ell G)) (q : GramTuple W ell G) :
    q.val∈rawTarget B ↔ q∈B := by
  simp only [rawTarget,Finset.mem_image]
  constructor
  · rintro ⟨p,hp,h⟩
    exact (Subtype.ext h) ▸ hp
  · intro h
    exact ⟨q,h,rfl⟩

theorem rawTarget_card {G : Fin ell → Fin ell → ZMod 2} (B : Finset (GramTuple W ell G)) :
    (rawTarget B).card=B.card := Finset.card_image_of_injective B Subtype.val_injective

private theorem quotientRank_le (K : Submodule (ZMod 2) (Coeff ell)) : quotientRank K ≤ ell := by
  have h := quotientRank_add_kernel_finrank K
  omega

private theorem rank_middle (K : Submodule (ZMod 2) (Coeff ell))
    (ht : K≠⊤) (hb : K≠⊥) : 0 < quotientRank K ∧ quotientRank K < ell := by
  have hd := quotientRank_add_kernel_finrank K
  have hK : 0 < Module.finrank (ZMod 2) K := by
    exact Nat.pos_of_ne_zero (fun hz=>hb (Submodule.finrank_eq_zero.mp hz))
  have hr : quotientRank K≠0 := by
    intro hz
    apply ht
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Coeff,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      (show Module.finrank (ZMod 2) K=ell by omega)
  omega

def middleKernels (ell : ℕ) : Finset (Submodule (ZMod 2) (Coeff ell)) :=
  Finset.univ.filter (fun K=>0 < quotientRank K ∧ quotientRank K < ell)

private theorem sum_indicator {I : Type*} [Fintype I] (P : I → Prop) (a : ℝ) :
    (∑i : I,if P i then a else 0)=(Fintype.card {i : I // P i} : ℝ)*a := by
  simp [Fintype.card_subtype,Finset.sum_ite,nsmul_eq_mul]

private theorem correction_card {Z : Type*} [Fintype Z] (ell : ℕ) :
    Fintype.card (Corrections Z ell)=(2^Fintype.card Z)^ell := by
  simp only [Corrections,Fintype.card_fun,Fintype.card_fin,ZMod.card]

/-- Finite kernel grouping. Its physical consumers below earn every input
incidence from actual single and mixed Gram orbits. -/
private theorem second_by_kernels {T Z : Type*} [Fintype T] [Fintype Z] [DecidableEq Z]
    (law : FiniteLaw T) (E : T → Corrections Z ell → Prop) (p jbot : ℝ)
    (J : Submodule (ZMod 2) (Coeff ell) → ℝ)
    (hsingle : ∀eta,eventMass law (fun x=>E x eta)=p)
    (hjbot : 0 ≤ jbot) (hJ : ∀K,0 ≤ J K)
    (hbot : ∀eta theta,kernel eta theta=⊥ → eventMass law (fun x=>E x eta ∧ E x theta) ≤ jbot)
    (hmiddle : ∀eta theta,eventMass law (fun x=>E x eta ∧ E x theta) ≤ J (kernel eta theta)) :
    (∑x,law.mass x*(eventCount E x)^2) ≤ ((2^Fintype.card Z : ℕ) : ℝ)^ell*
        (p+(∑K∈middleKernels ell,((2^Fintype.card Z : ℕ) : ℝ)^quotientRank K*J K)+
          ((2^Fintype.card Z : ℕ) : ℝ)^ell*jbot) := by
  let R : ℝ := (2^Fintype.card Z : ℕ)
  have hR : 0 ≤ R := by positivity
  have hp : 0 ≤ p := by rw [←hsingle 0]; exact event_mass_nonneg _ _
  let U (eta theta : Corrections Z ell) : ℝ :=
    (if theta=eta then p else 0)+(if kernel eta theta=⊥ then jbot else 0)+
      ∑K∈middleKernels ell,if kernel eta theta=K then J K else 0
  have hpoint (eta theta : Corrections Z ell) :
      eventMass law (fun x=>E x eta ∧ E x theta) ≤ U eta theta := by
    have hdiag : 0 ≤ if theta=eta then p else 0 := by split_ifs <;> positivity
    have hfull : 0 ≤ if kernel eta theta=⊥ then jbot else 0 := by split_ifs <;> positivity
    have hmid : 0 ≤ ∑K∈middleKernels ell,if kernel eta theta=K then J K else 0 :=
      Finset.sum_nonneg (fun K _=>by split_ifs <;> first | exact hJ K | positivity)
    by_cases hd : theta=eta
    · have hh : eventMass law (fun x=>E x eta ∧ E x theta)=p := by
        simpa only [hd,and_self] using hsingle eta
      simp only [U,if_pos hd]
      linarith
    · by_cases hb : kernel eta theta=⊥
      · have hh := hbot eta theta hb
        simp only [U,if_neg hd,if_pos hb,zero_add]
        linarith
      · have ht : kernel eta theta≠⊤ := by
          intro ht
          exact hd ((kernel_eq_top_iff eta theta).mp ht)
        have hm : kernel eta theta∈middleKernels ell := by
          simp only [middleKernels,Finset.mem_filter,Finset.mem_univ,true_and]
          exact rank_middle _ ht hb
        have hh := hmiddle eta theta
        have hs : J (kernel eta theta) ≤ ∑K∈middleKernels ell,if kernel eta theta=K then J K else 0 := by
          simpa only [if_pos rfl] using
            Finset.single_le_sum (f:=fun K=>if kernel eta theta=K then J K else 0)
              (fun K (_ : K∈middleKernels ell)=>by
              dsimp only
              split_ifs <;> first | exact hJ K | positivity) hm
        simp only [U,if_neg hd,if_neg hb,zero_add]
        exact hh.trans hs
  have hrow (eta : Corrections Z ell) :
      (∑theta,U eta theta) ≤ p+(∑K∈middleKernels ell,R^quotientRank K*J K)+R^ell*jbot := by
    have hmid : (∑theta : Corrections Z ell,∑K∈middleKernels ell,
        if kernel eta theta=K then J K else 0) ≤ ∑K∈middleKernels ell,R^quotientRank K*J K := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro K _
      rw [sum_indicator]
      have hc : (Fintype.card (KernelClass eta K) : ℝ) ≤ R^quotientRank K := by
        dsimp only [R]
        exact_mod_cast kernel_class_card_le eta K
      exact mul_le_mul_of_nonneg_right hc (hJ K)
    have hfull : (∑theta : Corrections Z ell,if kernel eta theta=⊥ then jbot else 0) ≤ R^ell*jbot := by
      have h := Finset.sum_le_sum (s:=Finset.univ) (fun theta _=>
        show (if kernel eta theta=⊥ then jbot else 0) ≤ jbot by split_ifs <;> linarith)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
      have hcount : (Fintype.card (Corrections Z ell) : ℝ)=R^ell := by
        simpa only [R,Nat.cast_pow,←Nat.card_eq_fintype_card] using
          congrArg (fun k : ℕ=>(k : ℝ)) (correction_card (Z:=Z) ell)
      rwa [hcount] at h
    have hdiag : (∑theta : Corrections Z ell,if theta=eta then p else 0)=p := by simp
    simp only [U,Finset.sum_add_distrib,hdiag]
    linarith
  rw [CoherentPairCount.event_count_second_sum]
  calc
    _ ≤ ∑eta : Corrections Z ell,∑theta : Corrections Z ell,U eta theta :=
      Finset.sum_le_sum (fun eta _=>Finset.sum_le_sum (fun theta _=>hpoint eta theta))
    _ ≤ ∑_eta : Corrections Z ell,(p+(∑K∈middleKernels ell,R^quotientRank K*J K)+R^ell*jbot) :=
      Finset.sum_le_sum (fun eta _=>hrow eta)
    _=_ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hcount : (Fintype.card (Corrections Z ell) : ℝ)=R^ell := by
        simpa only [R,Nat.cast_pow,←Nat.card_eq_fintype_card] using
          congrArg (fun k : ℕ=>(k : ℝ)) (correction_card (Z:=Z) ell)
      rw [hcount]

private def restrictSites {m ell : ℕ} (sites : Fin (m+ell) ↪ W)
    (K : Submodule (ZMod 2) (Coeff ell)) : Fin (m+quotientRank K) ↪ W :=
  (Fin.castLEEmb (Nat.add_le_add_left (quotientRank_le K) m)).trans sites

private theorem typed_target_probability {G : Fin ell → Fin ell → ZMod 2}
    (p : GramTuple W ell G) (hmass : ∀q,(gramTupleLaw p).mass q=
      (Fintype.card (GramTuple W ell G) : ℝ)⁻¹) (B : Finset (GramTuple W ell G)) :
    eventMass uniformChannelLaw (fun C=>gramTupleAction C p∈B)=
      (B.card : ℝ)/Fintype.card (GramTuple W ell G) := by
  rw [←eventMass_push uniformChannelLaw (fun C=>gramTupleAction C p) (fun q=>q∈B)]
  change eventMass (gramTupleLaw p) (fun q=>q∈B)=_
  rw [eventMass_constant _ _ _ hmass,div_eq_mul_inv]
  have hc : Fintype.card {q : GramTuple W ell G // q∈B}=B.card := Fintype.card_coe B
  simpa only [←Nat.card_eq_fintype_card] using
    congrArg (fun j : ℕ=>(j : ℝ)*(Fintype.card (GramTuple W ell G) : ℝ)⁻¹) hc

def walshNumerator (B : Finset (RowTuple W ell)) : ℝ :=
  (B.card : ℝ)^2+∑H∈(Finset.univ : Finset (CoefficientMatrix ell)).erase 0,
    Real.sqrt (((4 : ℝ)^Fintype.card W)^H.rank)*
      Real.sqrt (fiberEnergy B (rankFactor H).left*fiberEnergy B (rankFactor H).right)

private theorem cross_nonnegative (B : Finset (RowTuple W ell)) (G : CoefficientMatrix ell) :
    0 ≤ crossCount B G := by
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>by split_ifs <;> norm_num))

private theorem energy_nonnegative (B : Finset (RowTuple W ell)) {s : ℕ}
    (L : Matrix (Fin s) (Fin ell) (ZMod 2)) : 0 ≤ fiberEnergy B L :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

def secondEnvelope (R M A : ℝ) (B : Finset (RowTuple W ell)) (G : CoefficientMatrix ell)
    (orbitCard : Submodule (ZMod 2) (Coeff ell) → ℝ) : ℝ :=
  R^ell*(M/A+(∑K∈middleKernels ell,R^quotientRank K*
    (fiberEnergy B (kernelProjection K)/orbitCard K))+
      R^ell*(crossCount B G/orbitCard ⊥))

def walshSecondEnvelope (R M A : ℝ) (B : Finset (RowTuple W ell))
    (orbitCard : Submodule (ZMod 2) (Coeff ell) → ℝ) : ℝ :=
  R^ell*(M/A+(∑K∈middleKernels ell,R^quotientRank K*
    (fiberEnergy B (kernelProjection K)/orbitCard K))+
      R^ell*((walshNumerator B/(2 : ℝ)^(ell^2))/orbitCard ⊥))

private theorem secondEnvelope_le_walsh (R M A : ℝ) (hR : 0 ≤ R)
    (B : Finset (RowTuple W ell)) (G : CoefficientMatrix ell)
    (orbitCard : Submodule (ZMod 2) (Coeff ell) → ℝ) (hcard : 0 ≤ orbitCard ⊥) :
    secondEnvelope R M A B G orbitCard ≤ walshSecondEnvelope R M A B orbitCard := by
  have hc : crossCount B G ≤ walshNumerator B/(2 : ℝ)^(ell^2) :=
    cross_gram_count_bound B G
  have hd := div_le_div_of_nonneg_right hc hcard
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (pow_nonneg hR _))) (pow_nonneg hR _)

section OriginalCorrections
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def classicalCount {m : ℕ} (e : D≃Fin m)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m)))
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) : ℝ :=
  eventCount (fun C (eta : Corrections Z m)=>
    gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)∈B) C

def coherentCount {m : ℕ} (e : D≃Fin m)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)))
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) : ℝ :=
  eventCount (fun C (eta : Corrections Z (2*m))=>
    gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)∈B) C

def classicalMean {m : ℕ}
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) : ℝ :=
  ((2^Fintype.card Z : ℕ) : ℝ)^m*B.card/
    Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m))

def coherentMean {m : ℕ}
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) : ℝ :=
  ((2^Fintype.card Z : ℕ) : ℝ)^(2*m)*B.card/
    Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))

theorem classical_count_mean {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) :
    (∑C,uniformChannelLaw.mass C*classicalCount e B C)=classicalMean B := by
  let small : Fin m ↪ ClassicalWires D F Z := (Fin.castAddEmb m).trans sites
  have h := eventCount_mean uniformChannelLaw
    (fun C (eta : Corrections Z m)=>gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)∈B)
    _ (fun eta=>typed_target_probability _
      (isotropic_tuple_law_mass m small (DiaryTuples.classicalTuple (F:=F) e eta)) B)
  unfold classicalCount
  rw [h]
  have hcount : (Fintype.card (Corrections Z m) : ℝ)=((2^Fintype.card Z : ℕ) : ℝ)^m := by
    simpa only [Nat.cast_pow,←Nat.card_eq_fintype_card] using
      congrArg (fun k : ℕ=>(k : ℝ)) (correction_card (Z:=Z) m)
  rw [hcount]
  unfold classicalMean
  ring

theorem coherent_count_mean {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+2*m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) :
    (∑C,uniformChannelLaw.mass C*coherentCount e B C)=coherentMean B := by
  let small : Fin m ↪ ClassicalWires D F Z := (Fin.castAddEmb (2*m)).trans sites
  have h := eventCount_mean uniformChannelLaw
    (fun C (eta : Corrections Z (2*m))=>gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)∈B)
    _ (fun eta=>typed_target_probability _
      (hyperbolic_tuple_law_mass m small (DiaryTuples.coherentTuple (F:=F) e eta)) B)
  unfold coherentCount
  rw [h]
  have hcount : (Fintype.card (Corrections Z (2*m)) : ℝ)=((2^Fintype.card Z : ℕ) : ℝ)^(2*m) := by
    simpa only [Nat.cast_pow,←Nat.card_eq_fintype_card] using
      congrArg (fun k : ℕ=>(k : ℝ)) (correction_card (Z:=Z) (2*m))
  rw [hcount]
  unfold coherentMean
  ring

def classicalOrbitCard {m : ℕ} (K : Submodule (ZMod 2) (Coeff m)) : ℝ :=
  Fintype.card (GramTuple (ClassicalWires D F Z)
    (m+quotientRank K) (isotropicGram (m+quotientRank K)))

def coherentOrbitCard {m : ℕ} (K : Submodule (ZMod 2) (Coeff (2*m))) : ℝ :=
  Fintype.card (GramTuple (ClassicalWires D F Z)
    (2*m+quotientRank K) (mixedGram m (quotientRank K)))

def classicalSecondEnvelope {m : ℕ}
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) : ℝ :=
  secondEnvelope ((2^Fintype.card Z : ℕ) : ℝ) B.card
    (Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m)))
    (rawTarget B) (isotropicGram m) (classicalOrbitCard (D:=D) (F:=F) (Z:=Z))

def coherentSecondEnvelope {m : ℕ}
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) : ℝ :=
  secondEnvelope ((2^Fintype.card Z : ℕ) : ℝ) B.card
    (Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)))
    (rawTarget B) (hyperbolicGram m) (coherentOrbitCard (D:=D) (F:=F) (Z:=Z))

def classicalWalshEnvelope {m : ℕ}
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) : ℝ :=
  walshSecondEnvelope ((2^Fintype.card Z : ℕ) : ℝ) B.card
    (Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m)))
    (rawTarget B) (classicalOrbitCard (D:=D) (F:=F) (Z:=Z))

def coherentWalshEnvelope {m : ℕ}
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) : ℝ :=
  walshSecondEnvelope ((2^Fintype.card Z : ℕ) : ℝ) B.card
    (Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)))
    (rawTarget B) (coherentOrbitCard (D:=D) (F:=F) (Z:=Z))

theorem classical_count_second_upper {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) :
    (∑C,uniformChannelLaw.mass C*(classicalCount e B C)^2) ≤ classicalSecondEnvelope B := by
  let small : Fin m ↪ ClassicalWires D F Z := (Fin.castAddEmb m).trans sites
  have h := second_by_kernels uniformChannelLaw
    (fun C (eta : Corrections Z m)=>gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)∈B)
    ((B.card : ℝ)/Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m)))
    (crossCount (rawTarget B) (isotropicGram m)/(classicalOrbitCard (D:=D) (F:=F) (Z:=Z) ⊥))
    (fun K=>fiberEnergy (rawTarget B) (kernelProjection K)/
      classicalOrbitCard (D:=D) (F:=F) (Z:=Z) K)
    (fun eta=>typed_target_probability _
      (isotropic_tuple_law_mass m small (DiaryTuples.classicalTuple (F:=F) e eta)) B)
    (div_nonneg (cross_nonnegative _ _) (Nat.cast_nonneg _))
    (fun K=>div_nonneg (energy_nonnegative _ _) (Nat.cast_nonneg _))
    (fun eta theta hker=>by
      have hp := classical_joint_cross_bound e eta theta ⊥ hker (restrictSites sites ⊥) (rawTarget B)
      simpa only [mem_rawTarget,classicalOrbitCard] using hp)
    (fun eta theta=>by
      have hp := classical_joint_fiber_bound e eta theta (kernel eta theta) rfl
        (restrictSites sites (kernel eta theta)) (rawTarget B)
      simpa only [mem_rawTarget,classicalOrbitCard] using hp)
  exact h

theorem coherent_count_second_upper {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+2*m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) :
    (∑C,uniformChannelLaw.mass C*(coherentCount e B C)^2) ≤ coherentSecondEnvelope B := by
  let small : Fin m ↪ ClassicalWires D F Z := (Fin.castAddEmb (2*m)).trans sites
  have h := second_by_kernels uniformChannelLaw
    (fun C (eta : Corrections Z (2*m))=>gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)∈B)
    ((B.card : ℝ)/Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)))
    (crossCount (rawTarget B) (hyperbolicGram m)/(coherentOrbitCard (D:=D) (F:=F) (Z:=Z) ⊥))
    (fun K=>fiberEnergy (rawTarget B) (kernelProjection K)/
      coherentOrbitCard (D:=D) (F:=F) (Z:=Z) K)
    (fun eta=>typed_target_probability _
      (hyperbolic_tuple_law_mass m small (DiaryTuples.coherentTuple (F:=F) e eta)) B)
    (div_nonneg (cross_nonnegative _ _) (Nat.cast_nonneg _))
    (fun K=>div_nonneg (energy_nonnegative _ _) (Nat.cast_nonneg _))
    (fun eta theta hker=>by
      have hp := coherent_joint_cross_bound e eta theta ⊥ hker (restrictSites sites ⊥) (rawTarget B)
      simpa only [mem_rawTarget,coherentOrbitCard] using hp)
    (fun eta theta=>by
      have hp := coherent_joint_fiber_bound e eta theta (kernel eta theta) rfl
        (restrictSites sites (kernel eta theta)) (rawTarget B)
      simpa only [mem_rawTarget,coherentOrbitCard] using hp)
  exact h

theorem classical_count_second_walsh {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) :
    (∑C,uniformChannelLaw.mass C*(classicalCount e B C)^2) ≤ classicalWalshEnvelope B :=
  (classical_count_second_upper e sites B).trans
    (secondEnvelope_le_walsh _ _ _ (by positivity) _ _ _ (Nat.cast_nonneg _))

theorem coherent_count_second_walsh {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+2*m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) :
    (∑C,uniformChannelLaw.mass C*(coherentCount e B C)^2) ≤ coherentWalshEnvelope B :=
  (coherent_count_second_upper e sites B).trans
    (secondEnvelope_le_walsh _ _ _ (by positivity) _ _ _ (Nat.cast_nonneg _))

theorem classical_mean_pos {m : ℕ} (e : D≃Fin m)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) (hB : B.Nonempty) :
    0 < classicalMean B := by
  letI : Nonempty (GramTuple (ClassicalWires D F Z) m (isotropicGram m)) :=
    ⟨DiaryTuples.classicalTuple (F:=F) e 0⟩
  have hA : (0 : ℝ) < Fintype.card (GramTuple (ClassicalWires D F Z) m (isotropicGram m)) :=
    by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  exact div_pos (mul_pos (by positivity) hM) hA

theorem coherent_mean_pos {m : ℕ} (e : D≃Fin m)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) (hB : B.Nonempty) :
    0 < coherentMean B := by
  letI : Nonempty (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)) :=
    ⟨DiaryTuples.coherentTuple (F:=F) e 0⟩
  have hA : (0 : ℝ) < Fintype.card (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m)) :=
    by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  exact div_pos (mul_pos (by positivity) hM) hA

theorem classical_no_hit_bound {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) (hB : B.Nonempty) :
    eventMass uniformChannelLaw (fun C=>classicalCount e B C=0) ≤ (classicalSecondEnvelope B-(classicalMean B)^2)/(classicalMean B)^2 := by
  have h := zero_event_variance_bound uniformChannelLaw (classicalCount e B) (classicalMean B)
    (classical_mean_pos e B hB) (classical_count_mean e sites B)
  exact h.trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (classical_count_second_upper e sites B) _) (sq_nonneg _))

theorem coherent_no_hit_bound {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+2*m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) (hB : B.Nonempty) :
    eventMass uniformChannelLaw (fun C=>coherentCount e B C=0) ≤ (coherentSecondEnvelope B-(coherentMean B)^2)/(coherentMean B)^2 := by
  have h := zero_event_variance_bound uniformChannelLaw (coherentCount e B) (coherentMean B)
    (coherent_mean_pos e B hB) (coherent_count_mean e sites B)
  exact h.trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (coherent_count_second_upper e sites B) _) (sq_nonneg _))

theorem classical_no_hit_walsh {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) (hB : B.Nonempty) :
    eventMass uniformChannelLaw (fun C=>classicalCount e B C=0) ≤ (classicalWalshEnvelope B-(classicalMean B)^2)/(classicalMean B)^2 := by
  have h := zero_event_variance_bound uniformChannelLaw (classicalCount e B) (classicalMean B)
    (classical_mean_pos e B hB) (classical_count_mean e sites B)
  exact h.trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (classical_count_second_walsh e sites B) _) (sq_nonneg _))

theorem coherent_no_hit_walsh {m : ℕ} (e : D≃Fin m)
    (sites : Fin (m+2*m) ↪ ClassicalWires D F Z)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) (hB : B.Nonempty) :
    eventMass uniformChannelLaw (fun C=>coherentCount e B C=0) ≤ (coherentWalshEnvelope B-(coherentMean B)^2)/(coherentMean B)^2 := by
  have h := zero_event_variance_bound uniformChannelLaw (coherentCount e B) (coherentMean B)
    (coherent_mean_pos e B hB) (coherent_count_mean e sites B)
  exact h.trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (coherent_count_second_walsh e sites B) _) (sq_nonneg _))

end OriginalCorrections
end SixBirdsBH.Limits.OptimizedBudget.TupleMoments

