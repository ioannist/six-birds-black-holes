import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion
import SixBirdsBH.Limits.OptimizedBudget.AntiPair
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.Finiteness

/-! Actual finite isotropic subspaces and one-emitted-wire rank transitions.
The carrier contains only a physical label submodule, its dimension, and
actual zero pairings; it contains no cardinality, orbit or probability field.
All transition probabilities use ONE actual uniform physical channel. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OrderingIsotropic
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.OptimizedBudget

/-- Shared actual carrier. In particular the isotropy equations are NOT a
replacement probability law or an asserted rank/count. -/
def IsoSubspace (W : Type*) [Fintype W] (d : ℕ) :=
  {K : Submodule (ZMod 2) (BinaryLabel W) // Module.finrank (ZMod 2) K=d ∧
    ∀u∈K,∀v∈K,labelPairing u v=0}

private instance allSubspacesFintype (W : Type*) [Fintype W] :
    Fintype (Submodule (ZMod 2) (BinaryLabel W)) :=
  Fintype.ofInjective (fun K : Submodule (ZMod 2) (BinaryLabel W)=>K.carrier) SetLike.coe_injective

instance (W : Type*) [Fintype W] (d : ℕ) : Fintype (IsoSubspace W d) := by
  unfold IsoSubspace
  infer_instance
instance (W : Type*) [Fintype W] (d : ℕ) : DecidableEq (IsoSubspace W d) := Classical.decEq _

variable {W : Type*} [Fintype W] [DecidableEq W] {d : ℕ}

/-- Rank j means that removing the emitted wire loses j local stabilizers. -/
def p0 (h d : ℕ) : ℝ := ((4 : ℝ)^h-(4 : ℝ)^d)/((4 : ℝ)^d*((4 : ℝ)^h-1))
def p1 (h d : ℕ) : ℝ := 3*(4 : ℝ)^h*((2 : ℝ)^d-1)/((4 : ℝ)^d*((4 : ℝ)^h-1))
def p2 (h d : ℕ) : ℝ := (4 : ℝ)^h*((2 : ℝ)^d-1)*((2 : ℝ)^d-2)/((4 : ℝ)^d*((4 : ℝ)^h-1))

def perp (K : IsoSubspace W d) : Submodule (ZMod 2) (BinaryLabel W) :=
  labelPairing.orthogonal K.val

theorem isotropic_le_perp (K : IsoSubspace W d) : K.val≤perp K := by
  intro u hu v hv
  exact K.property.2 v hv u hu

theorem isotropic_card (K : IsoSubspace W d) : Fintype.card K.val=2^d := by
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,K.property.1]

private theorem label_finrank : Module.finrank (ZMod 2) (BinaryLabel W)=2*Fintype.card W := by
  simp only [BinaryLabel,Module.finrank_prod,Module.finrank_fintype_fun_eq_card]
  omega

theorem perp_card (K : IsoSubspace W d) : Fintype.card (perp K)=2^(2*Fintype.card W-d) := by
  rw [Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
  congr 1
  exact (LinearMap.BilinForm.finrank_orthogonal pairing_nondegenerate pairing_refl K.val).trans
    (by rw [label_finrank,K.property.1])

theorem perp_card_mul (K : IsoSubspace W d) : 2^d*Fintype.card (perp K)=4^Fintype.card W := by
  have hd : d≤2*Fintype.card W := by
    simpa only [K.property.1,label_finrank] using Submodule.finrank_le K.val
  rw [perp_card,←pow_add]
  have he : d+(2*Fintype.card W-d)=2*Fintype.card W := by omega
  rw [he,show (4 : ℕ)=2^2 by decide,←pow_mul]

/-- The restricted form on K-perp has precisely K as radical. -/
theorem perp_radical_iff (K : IsoSubspace W d) (u : BinaryLabel W) :
    (∀v∈perp K,labelPairing u v=0) ↔ u∈K.val := by
  have he : labelPairing.orthogonal (perp K)=K.val :=
    LinearMap.BilinForm.orthogonal_orthogonal pairing_nondegenerate pairing_refl K.val
  constructor
  · intro h
    rw [←he]
    intro v hv
    exact (pairing_symm v u).trans (h v hv)
  · intro h v hv
    exact hv u h

private theorem binary_one_fiber_card_two {T : Type*} [Fintype T]
    [AddCommGroup T] [Module (ZMod 2) T] (f : T →ₗ[ZMod 2] ZMod 2)
    (v : T) (hv : f v=1) : 2*Fintype.card {u : T // f u=1}=Fintype.card T := by
  let e : {u : T // f u=0} ≃ {u : T // f u≠0} :=
    { toFun := fun u=>⟨u.val+v,by rw [map_add,u.property,hv,zero_add]; exact one_ne_zero⟩
      invFun := fun u=>⟨u.val-v,by
        rw [map_sub,hv,(binary_scalar_zero_or_one (f u.val)).resolve_left u.property,sub_self]⟩
      left_inv := fun u=>by apply Subtype.ext; dsimp; abel
      right_inv := fun u=>by apply Subtype.ext; dsimp; abel }
  have he : Fintype.card {u : T // f u=0}=Fintype.card {u : T // f u≠0} := Fintype.card_congr e
  have hone : Fintype.card {u : T // f u=1}=Fintype.card {u : T // f u≠0} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun u=>⟨fun h=>by rw [h]; exact one_ne_zero,
      fun h=>(binary_scalar_zero_or_one (f u)).resolve_left h⟩)
  have htotal : Fintype.card T =
      Fintype.card {u : T // f u = 0} + Fintype.card {u : T // f u = 1} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    change (∑ a : Fin 2, Fintype.card {u : T // f u = a}) = _
    rw [Fin.sum_univ_two]
  simp only [← Nat.card_eq_fintype_card] at he hone htotal ⊢
  omega

private theorem restricted_partner_card_two (K : IsoSubspace W d) (u : perp K)
    (hu : u.val∉K.val) :
    2*Fintype.card {v : perp K // labelPairing u.val v.val=1}=Fintype.card (perp K) := by
  have hm : ∃v : perp K,labelPairing u.val v.val=1 := by
    by_contra hn
    apply hu
    apply (perp_radical_iff K u.val).mp
    intro v hv
    exact (binary_scalar_zero_or_one (labelPairing u.val v)).resolve_right
      (fun h=>hn ⟨⟨v,hv⟩,h⟩)
  obtain ⟨v,hv⟩ := hm
  exact binary_one_fiber_card_two ((labelPairing u.val).comp (perp K).subtype) v hv

private def insidePerpEquiv (K : IsoSubspace W d) :
    {u : perp K // u.val∈K.val} ≃ K.val where
  toFun u := ⟨u.val.val,u.property⟩
  invFun u := ⟨⟨u.val,isotropic_le_perp K u.property⟩,u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def perpAntiSigma (K : IsoSubspace W d) :
    {p : AntiPair W // p.val.1∈perp K ∧ p.val.2∈perp K} ≃
      Σu : {u : perp K // u.val∉K.val},{v : perp K // labelPairing u.val.val v.val=1} where
  toFun p :=
    ⟨⟨⟨p.val.val.1,p.property.1⟩,by
      intro h
      have hz := p.property.2 p.val.val.1 h
      change labelPairing p.val.val.1 p.val.val.2 = 0 at hz
      rw [p.val.property] at hz
      exact one_ne_zero hz⟩,⟨⟨p.val.val.2,p.property.2⟩,p.val.property⟩⟩
  invFun p := ⟨⟨(p.1.val.val,p.2.val.val),p.2.property⟩,p.1.val.property,p.2.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual ordered anti-pair count inside the degenerate restricted space.
Vectors in the radical K have no partner, and every other first vector has
exactly half of K-perp as partners. The division-free form handles emptiness. -/
theorem perp_anti_card_two (K : IsoSubspace W d) :
    2*Fintype.card {p : AntiPair W // p.val.1∈perp K ∧ p.val.2∈perp K}=
      (Fintype.card (perp K)-2^d)*Fintype.card (perp K) := by
  rw [Fintype.card_congr (perpAntiSigma K),Fintype.card_sigma,Finset.mul_sum]
  have h (u : {u : perp K // u.val ∉ K.val}) :
      2 * Fintype.card {v : perp K // labelPairing u.val.val v.val = 1} =
        Fintype.card (perp K) := restricted_partner_card_two K u.val u.property
  simp_rw [h]
  have hi : Fintype.card {u : perp K // u.val∈K.val}=2^d :=
    (Fintype.card_congr (insidePerpEquiv K)).trans (isotropic_card K)
  have hc := Fintype.card_subtype_compl (fun u : perp K=>u.val∈K.val)
  rw [hi] at hc
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,Nat.cast_id]

/-- The actual two pairing coordinates against a physical symplectic plane. -/
def pairRestriction (K : IsoSubspace W d) (p : AntiPair W) :
    K.val →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun u := ![labelPairing p.val.1 u.val,labelPairing p.val.2 u.val]
  map_add' u v := by funext i; fin_cases i <;> simp [map_add]
  map_smul' a u := by funext i; fin_cases i <;> simp [map_smul,smul_eq_mul]

def planeRank (K : IsoSubspace W d) (p : AntiPair W) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (pairRestriction K p))

def planeProbe (p : AntiPair W) (a : Fin 3) : BinaryLabel W :=
  ![p.val.1,p.val.2,p.val.1+p.val.2] a

def probeCount (K : IsoSubspace W d) (p : AntiPair W) : ℝ :=
  ∑a : Fin 3,if planeProbe p a∈perp K then 1 else 0

private def coefficientDual : (Fin 2 → ZMod 2) →ₗ[ZMod 2]
    Module.Dual (ZMod 2) (Fin 2 → ZMod 2) where
  toFun a := dotProductBilin (ZMod 2) (ZMod 2) a
  map_add' a b := by ext v; simp [dotProduct,add_mul,Finset.sum_add_distrib]
  map_smul' a b := by ext v; simp [dotProduct,Finset.mul_sum,mul_assoc]

private theorem coefficientDual_surjective : Function.Surjective coefficientDual := by
  intro f
  refine ⟨fun i=>f (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro v
  have h := congrArg f (pi_eq_sum_univ' v)
  simpa [coefficientDual,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using h.symm

private def probeCoefficient (K : IsoSubspace W d) (p : AntiPair W) :
    (Fin 2 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) K.val :=
  (pairRestriction K p).dualMap.comp coefficientDual

private theorem probeCoefficient_rank (K : IsoSubspace W d) (p : AntiPair W) :
    Module.finrank (ZMod 2) (LinearMap.range (probeCoefficient K p))=planeRank K p := by
  rw [probeCoefficient,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr coefficientDual_surjective),
    LinearMap.finrank_range_dualMap_eq_finrank_range]
  rfl

private theorem probeCoefficient_zero (K : IsoSubspace W d) (p : AntiPair W) (a b : ZMod 2) :
    probeCoefficient K p ![a,b]=0 ↔ a • p.val.1+b • p.val.2∈perp K := by
  constructor
  · intro h u hu
    have hh := congrArg (fun f : Module.Dual (ZMod 2) K.val=>f ⟨u,hu⟩) h
    have hval : a*labelPairing p.val.1 u+b*labelPairing p.val.2 u=0 := by
      simpa [probeCoefficient,coefficientDual,pairRestriction,dotProduct,Fin.sum_univ_two] using hh
    change labelPairing u (a • p.val.1 + b • p.val.2) = 0
    rw [pairing_symm]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact hval
  · intro h
    ext u
    have hh := h u.val u.property
    change labelPairing u.val (a • p.val.1 + b • p.val.2) = 0 at hh
    rw [pairing_symm] at hh
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
    simpa [probeCoefficient,coefficientDual,pairRestriction,dotProduct,Fin.sum_univ_two] using hh

theorem planeRank_le_two (K : IsoSubspace W d) (p : AntiPair W) : planeRank K p≤2 := by
  have h := Submodule.finrank_le (LinearMap.range (pairRestriction K p))
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

private theorem kernel_card_probe (K : IsoSubspace W d) (p : AntiPair W) :
    (Fintype.card (LinearMap.ker (probeCoefficient K p)) : ℝ)=1+probeCount K p := by
  let e : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun a=>(a 0,a 1)
      invFun := fun a=>![a.1,a.2]
      left_inv := fun a=>by funext i; fin_cases i <;> rfl
      right_inv := fun _=>rfl }
  have sumTwo (f : ZMod 2 → ℝ) : (∑a,f a)=f 0+f 1 := by
    change (∑a : Fin 2,f a)=_
    rw [Fin.sum_univ_two]
  have hc : (Fintype.card (LinearMap.ker (probeCoefficient K p)) : ℝ)=
      ∑a : Fin 2 → ZMod 2,if probeCoefficient K p a=0 then 1 else 0 := by
    rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,LinearMap.mem_ker]
  rw [hc,←e.symm.sum_comp (fun a=>if probeCoefficient K p a=0 then (1 : ℝ) else 0),Fintype.sum_prod_type]
  rw [sumTwo]
  simp_rw [sumTwo]
  simp only [e,Equiv.coe_fn_symm_mk,probeCoefficient_zero,zero_smul,one_smul,zero_add,add_zero,
    Submodule.zero_mem,if_true]
  simp only [probeCount,planeProbe,Fin.sum_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  ring_nf
  rfl

/-- Three nonzero annihilator probes distinguish ranks 0,1,2 exactly. -/
theorem probe_count_rank (K : IsoSubspace W d) (p : AntiPair W) :
    probeCount K p=(if planeRank K p=0 then 3 else 0)+(if planeRank K p=1 then 1 else 0) := by
  have hn := (probeCoefficient K p).finrank_range_add_finrank_ker
  rw [probeCoefficient_rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hn
  have hc := Module.card_eq_pow_finrank (K:=ZMod 2) (V:=LinearMap.ker (probeCoefficient K p))
  rw [ZMod.card] at hc
  have hk : Module.finrank (ZMod 2) (LinearMap.ker (probeCoefficient K p))=2-planeRank K p := by omega
  rw [hk] at hc
  have he := kernel_card_probe K p
  rw [hc] at he
  have hl := planeRank_le_two K p
  interval_cases h : planeRank K p <;> norm_num [h] at he ⊢ <;> linarith

theorem planeRank_zero_iff (K : IsoSubspace W d) (p : AntiPair W) :
    planeRank K p=0 ↔ p.val.1∈perp K ∧ p.val.2∈perp K := by
  constructor
  · intro h
    have hz : pairRestriction K p=0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    constructor
    · intro u hu
      have he := congrArg (fun f : K.val →ₗ[ZMod 2] (Fin 2 → ZMod 2)=>f ⟨u,hu⟩ 0) hz
      simpa [pairRestriction,pairing_symm] using he
    · intro u hu
      have he := congrArg (fun f : K.val →ₗ[ZMod 2] (Fin 2 → ZMod 2)=>f ⟨u,hu⟩ 1) hz
      simpa [pairRestriction,pairing_symm] using he
  · rintro ⟨ha,hb⟩
    have hz : pairRestriction K p=0 := by
      ext u i
      fin_cases i
      · simpa [pairRestriction,pairing_symm] using ha u.val u.property
      · simpa [pairRestriction,pairing_symm] using hb u.val u.property
    simp [planeRank,hz]


/-- Inverse image of BOTH rows of a plane under the SAME physical channel. -/
def inverseAnti (C : PhysicalNormalizerChannel W) (p : AntiPair W) : AntiPair W :=
  ⟨((labelImage C).symm p.val.1,(labelImage C).symm p.val.2),by
    have h : labelPairing (labelImage C ((labelImage C).symm p.val.1))
        (labelImage C ((labelImage C).symm p.val.2))=
        labelPairing ((labelImage C).symm p.val.1) ((labelImage C).symm p.val.2) :=
      wordBinary_pairing (channelWord C) _ _
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans p.property⟩

private theorem inverseAnti_eq_iff (C : PhysicalNormalizerChannel W) (p q : AntiPair W) :
    inverseAnti C p=q ↔ antiAction C q=p := by
  constructor
  · intro h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    apply Prod.ext
    · change labelImage C q.val.1=p.val.1
      rw [←congrArg Prod.fst he]
      exact (labelImage C).apply_symm_apply p.val.1
    · change labelImage C q.val.2=p.val.2
      rw [←congrArg Prod.snd he]
      exact (labelImage C).apply_symm_apply p.val.2
  · intro h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    apply Prod.ext
    · exact (labelImage C).injective (by
        change labelImage C ((labelImage C).symm p.val.1)=labelImage C q.val.1
        simpa only [LinearEquiv.apply_symm_apply] using (congrArg Prod.fst he).symm)
    · exact (labelImage C).injective (by
        change labelImage C ((labelImage C).symm p.val.2)=labelImage C q.val.2
        simpa only [LinearEquiv.apply_symm_apply] using (congrArg Prod.snd he).symm)

def inverseAntiLaw (p : AntiPair W) : FiniteLaw (AntiPair W) :=
  uniformChannelLaw.push (fun C=>inverseAnti C p)

/-- Uniformity is earned from the actual anticommuting orbit; this does not
sample the two inverse rows independently. -/
theorem inverseAntiLaw_mass (c : W) (p q : AntiPair W) :
    (inverseAntiLaw p).mass q=(Fintype.card (AntiPair W) : ℝ)⁻¹ := by
  have he : (inverseAntiLaw p).mass q=(antiLaw q).mass p := by
    change (∑C : PhysicalNormalizerChannel W,if inverseAnti C p=q then _ else 0)=
      ∑C : PhysicalNormalizerChannel W,if antiAction C q=p then _ else 0
    simp_rw [inverseAnti_eq_iff]
  exact he.trans (antiLaw_mass c q p)

private theorem inverseAntiLaw_eq (c : W) (p : AntiPair W) : inverseAntiLaw p=antiLaw p := by
  apply FiniteLaw.ext
  intro q
  rw [inverseAntiLaw_mass c,antiLaw_mass c]

def canonicalPlane (c : W) : AntiPair W :=
  ⟨(zLabel c,xLabel c),by simp [pairing_x_right,zLabel]⟩

/-- Coordinates of the ACTUAL emitted wire after the channel, restricted to K. -/
def emissionProjection (K : IsoSubspace W d) (c : W) (C : PhysicalNormalizerChannel W) :
    K.val →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun u := ![(labelImage C u.val).1 c,(labelImage C u.val).2 c]
  map_add' u v := by funext i; fin_cases i <;> simp [map_add]
  map_smul' a u := by funext i; fin_cases i <;> simp [map_smul,smul_eq_mul]

def emissionRank (K : IsoSubspace W d) (c : W) (C : PhysicalNormalizerChannel W) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (emissionProjection K c C))

private theorem inverse_pairing (C : PhysicalNormalizerChannel W) (a u : BinaryLabel W) :
    labelPairing ((labelImage C).symm a) u=labelPairing a (labelImage C u) := by
  have h := wordBinary_pairing (channelWord C) ((labelImage C).symm a) u
  change labelPairing (labelImage C ((labelImage C).symm a)) (labelImage C u) = _ at h
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

theorem emission_rank_eq_plane (K : IsoSubspace W d) (c : W) (C : PhysicalNormalizerChannel W) :
    emissionRank K c C=planeRank K (inverseAnti C (canonicalPlane c)) := by
  have he : emissionProjection K c C=pairRestriction K (inverseAnti C (canonicalPlane c)) := by
    ext u i
    fin_cases i
    · change (labelImage C u.val).1 c = labelPairing ((labelImage C).symm (zLabel c)) u.val
      rw [inverse_pairing, pairing_symm, pairing_z_right]
    · change (labelImage C u.val).2 c = labelPairing ((labelImage C).symm (xLabel c)) u.val
      rw [inverse_pairing, pairing_symm, pairing_x_right]
  exact congrArg (fun f : K.val →ₗ[ZMod 2] (Fin 2 → ZMod 2)=>
    Module.finrank (ZMod 2) (LinearMap.range f)) he

private def average {T : Type*} [Fintype T] (μ : FiniteLaw T) (f : T→ℝ) : ℝ :=
  ∑x,μ.mass x*f x

private theorem average_push {T U : Type*} [Fintype T] [Fintype U] [DecidableEq U]
    (μ : FiniteLaw T) (f : T→U) (g : U→ℝ) :
    average (μ.push f) g=average μ (fun x=>g (f x)) := by
  unfold average FiniteLaw.push
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

private theorem average_indicator {T : Type*} [Fintype T] (μ : FiniteLaw T) (P : T→Prop) :
    average μ (fun x=>if P x then 1 else 0)=eventMass μ P := by
  unfold average eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h:P x <;> simp [h]

private theorem single_submodule_mass (p : NonzeroLabel W) (B : Submodule (ZMod 2) (BinaryLabel W)) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>labelImage C p.val∈B)=
      ((Fintype.card B : ℝ)-1)/((4 : ℝ)^Fintype.card W-1) := by
  have he := (eventMass_push uniformChannelLaw (fun C=>singleAction C p)
    (fun q : NonzeroLabel W=>q.val∈B)).symm
  change eventMass uniformChannelLaw (fun C => (singleAction C p).val ∈ B) = _
  rw [he]
  change eventMass (singleLaw p) (fun q => q.val ∈ B) = _
  rw [eventMass_constant _ _ _ (singleLaw_mass p)]
  let e : {q : NonzeroLabel W // q.val∈B} ≃ {u : B // u.val≠0} :=
    { toFun := fun q=>⟨⟨q.val.val,q.property⟩,q.val.property⟩
      invFun := fun u=>⟨⟨u.val.val,u.property⟩,u.val.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  have hc : Fintype.card {q : NonzeroLabel W // q.val∈B}=Fintype.card B-1 := by
    rw [Fintype.card_congr e]
    have hzero : Fintype.card {u : B // u.val = 0} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨0, rfl⟩, ?_⟩
      intro u
      apply Subtype.ext
      apply Subtype.ext
      exact u.property
    have ht := Fintype.card_subtype_compl (fun u : B => u.val = 0)
    rw [hzero] at ht
    exact ht
  have hB : 1≤Fintype.card B := Fintype.card_pos_iff.mpr ⟨0⟩
  have hW : 1≤4^Fintype.card W := Nat.one_le_pow _ _ (by decide)
  rw [hc,nonzero_label_card,Nat.cast_sub hB,Nat.cast_sub hW,Nat.cast_pow]
  norm_num
  rfl

private theorem planeProbe_nonzero (p : AntiPair W) (a : Fin 3) : planeProbe p a≠0 := by
  fin_cases a
  · exact anti_left_nonzero p
  · exact anti_right_nonzero p
  · intro h
    change p.val.1 + p.val.2 = 0 at h
    apply anti_distinct p
    have hh := congrArg (fun v : BinaryLabel W=>v+p.val.2) h
    have hz : p.val.2 + p.val.2 = 0 := by
      apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _
    simpa only [add_assoc,hz,add_zero,zero_add] using hh

private theorem planeProbe_action (C : PhysicalNormalizerChannel W) (p : AntiPair W) (a : Fin 3) :
    planeProbe (antiAction C p) a=labelImage C (planeProbe p a) := by
  fin_cases a <;> simp [planeProbe,antiAction,map_add]

private theorem average_probes (K : IsoSubspace W d) (c : W) (p : AntiPair W) :
    average (inverseAntiLaw p) (probeCount K)=
      3*((Fintype.card (perp K) : ℝ)-1)/((4 : ℝ)^Fintype.card W-1) := by
  rw [inverseAntiLaw_eq c,antiLaw,average_push]
  unfold average probeCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (a : Fin 3) :
      (∑C : PhysicalNormalizerChannel W,uniformChannelLaw.mass C*
        (if planeProbe (antiAction C p) a∈perp K then 1 else 0))=
        ((Fintype.card (perp K) : ℝ)-1)/((4 : ℝ)^Fintype.card W-1) := by
    simp_rw [planeProbe_action]
    change average uniformChannelLaw
      (fun C=>if labelImage C (planeProbe p a)∈perp K then 1 else 0)=_
    rw [average_indicator]
    exact single_submodule_mass ⟨planeProbe p a,planeProbe_nonzero p a⟩ (perp K)
  simp_rw [hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem perp_le_card (K : IsoSubspace W d) : 2^d≤Fintype.card (perp K) := by
  rw [←isotropic_card K]
  exact Fintype.card_le_of_injective
    (fun u : K.val => (⟨u.val,isotropic_le_perp K u.property⟩ : perp K))
    (by
      intro u v h
      apply Subtype.ext
      exact congrArg (fun x : perp K => x.val) h)

private theorem anti_card_two :
    2*Fintype.card (AntiPair W)=(4^Fintype.card W-1)*4^Fintype.card W := by
  let e : AntiPair W ≃ Σu : NonzeroLabel W,{v : BinaryLabel W // labelPairing u.val v=1} :=
    { toFun := fun p=>⟨⟨p.val.1,anti_left_nonzero p⟩,⟨p.val.2,p.property⟩⟩
      invFun := fun p=>⟨(p.1.val,p.2.val),p.2.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma,Finset.mul_sum]
  have h (u : NonzeroLabel W) :
      2*Fintype.card {v : BinaryLabel W // labelPairing u.val v=1}=4^Fintype.card W := by
    obtain ⟨v,hv⟩ := nonzero_label_mate u.val u.property
    exact (binary_one_fiber_card_two (labelPairing u.val) v hv).trans binary_label_card
  simp_rw [h]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nonzero_label_card,Nat.cast_id]

def rankMass (K : IsoSubspace W d) (c : W) (j : ℕ) : ℝ :=
  eventMass (uniformChannelLaw (W:=W)) (fun C=>emissionRank K c C=j)

private theorem rank_mass_plane (K : IsoSubspace W d) (c : W) (j : ℕ) :
    rankMass K c j=eventMass (inverseAntiLaw (canonicalPlane c)) (fun p=>planeRank K p=j) := by
  rw [inverseAntiLaw,eventMass_push]
  unfold rankMass
  simp_rw [emission_rank_eq_plane]

private theorem rank_mass_zero (K : IsoSubspace W d) (c : W) :
    rankMass K c 0=
      (((Fintype.card (perp K) : ℝ)-(2 : ℝ)^d)*(Fintype.card (perp K) : ℝ))/
        (((4 : ℝ)^Fintype.card W-1)*(4 : ℝ)^Fintype.card W) := by
  rw [rank_mass_plane,eventMass_constant _ _ _ (inverseAntiLaw_mass c (canonicalPlane c))]
  simp_rw [planeRank_zero_iff]
  have hA := anti_card_two (W:=W)
  have hB := perp_anti_card_two K
  have hp : 1≤4^Fintype.card W := Nat.one_le_pow _ _ (by decide)
  have hAr : 2*(Fintype.card (AntiPair W) : ℝ)=
      ((4 : ℝ)^Fintype.card W-1)*(4 : ℝ)^Fintype.card W := by
    simpa only [Nat.cast_mul,Nat.cast_sub hp,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (congrArg (fun n : ℕ=>(n : ℝ)) hA)
  have hBr : 2*(Fintype.card {p : AntiPair W // p.val.1∈perp K ∧ p.val.2∈perp K} : ℝ)=
      ((Fintype.card (perp K) : ℝ)-(2 : ℝ)^d)*(Fintype.card (perp K) : ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_sub (perp_le_card K),Nat.cast_pow,Nat.cast_ofNat] using
      (congrArg (fun n : ℕ=>(n : ℝ)) hB)
  rw [←hAr,←hBr]
  have hne : (Fintype.card (AntiPair W) : ℝ)≠0 := by
    letI : Nonempty (AntiPair W) := ⟨canonicalPlane c⟩
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hne]
  <;> ring

private theorem rank_mass_probe (K : IsoSubspace W d) (c : W) :
    3*rankMass K c 0+rankMass K c 1=
      3*((Fintype.card (perp K) : ℝ)-1)/((4 : ℝ)^Fintype.card W-1) := by
  have h := average_probes K c (canonicalPlane c)
  unfold average at h
  simp_rw [probe_count_rank, mul_add] at h
  rw [Finset.sum_add_distrib] at h
  have hi (j : ℕ) (a : ℝ) :
      (∑p : AntiPair W,(inverseAntiLaw (canonicalPlane c)).mass p*
        (if planeRank K p=j then a else 0))=a*rankMass K c j := by
    rw [rank_mass_plane]
    unfold eventMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp:planeRank K p=j <;> simp [hp,mul_comm]
  rw [hi 0 3,hi 1 1,one_mul] at h
  exact h

private theorem rank_mass_total (K : IsoSubspace W d) (c : W) :
    rankMass K c 0+rankMass K c 1+rankMass K c 2=1 := by
  unfold rankMass eventMass
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←(uniformChannelLaw (W:=W)).total]
  apply Finset.sum_congr rfl
  intro C _
  have h := planeRank_le_two K (inverseAnti C (canonicalPlane c))
  rw [←emission_rank_eq_plane] at h
  interval_cases he : emissionRank K c C <;> simp [he]

/-- The exact finite transition kernel for the actual emitted projection.
The physical wire supplies N≥1. This applies to the inverse image of a plane
under ONE uniform channel, with no independence or Markov premise. -/
theorem emission_rank_distribution (K : IsoSubspace W d) (c : W) :
    rankMass K c 0=p0 (Fintype.card W) d ∧
    rankMass K c 1=p1 (Fintype.card W) d ∧
    rankMass K c 2=p2 (Fintype.card W) d := by
  let R : ℝ := (2 : ℝ)^d
  let q : ℝ := (4 : ℝ)^Fintype.card W
  let s : ℝ := Fintype.card (perp K)
  have hR : 0<R := by dsimp [R]; positivity
  have hW : 0<Fintype.card W := Fintype.card_pos_iff.mpr ⟨c⟩
  have hq : 1<q := by dsimp [q]; exact one_lt_pow₀ (by norm_num) hW.ne'
  have hRs : R*s=q := by
    dsimp only [R, s, q]
    exact_mod_cast perp_card_mul K
  have hR2 : R^2=(4 : ℝ)^d := by
    dsimp [R]
    rw [←pow_mul,Nat.mul_comm d 2,pow_mul]
    norm_num
  have hqne : q≠0 := ne_of_gt (lt_trans zero_lt_one hq)
  have hqmne : q-1≠0 := sub_ne_zero.mpr (ne_of_gt hq)
  have hprodne : R*s≠0 := by rw [hRs]; exact hqne
  have hsne : s ≠ 0 := (mul_ne_zero_iff.mp hprodne).2
  have hprodsubne : R*s-1≠0 := by rw [hRs]; exact hqmne
  have h0 := rank_mass_zero K c
  change rankMass K c 0=(s-R)*s/((q-1)*q) at h0
  have he0 : rankMass K c 0=p0 (Fintype.card W) d := by
    rw [h0]
    unfold p0
    rw [←hR2]
    change (s-R)*s/((q-1)*q)=(q-R^2)/(R^2*(q-1))
    rw [←hRs]
    field_simp [ne_of_gt hR,hsne,hprodne,hprodsubne]
    <;> ring
  have hprobe := rank_mass_probe K c
  have htotal := rank_mass_total K c
  have he1 : rankMass K c 1=p1 (Fintype.card W) d := by
    rw [he0] at hprobe
    have he : rankMass K c 1=3*(s-1)/(q-1)-3*p0 (Fintype.card W) d := by linarith
    rw [he]
    unfold p0 p1
    rw [←hR2]
    change 3*(s-1)/(q-1)-3*((q-R^2)/(R^2*(q-1)))=3*q*(R-1)/(R^2*(q-1))
    rw [←hRs]
    field_simp [ne_of_gt hR,hsne,hprodne,hprodsubne]
    <;> ring
  refine ⟨he0,he1,?_⟩
  rw [he0,he1] at htotal
  have he : rankMass K c 2=1-p0 (Fintype.card W) d-p1 (Fintype.card W) d := by linarith
  rw [he]
  unfold p0 p1 p2
  rw [←hR2]
  change 1-(q-R^2)/(R^2*(q-1))-3*q*(R-1)/(R^2*(q-1))=
    q*(R-1)*(R-2)/(R^2*(q-1))
  field_simp [ne_of_gt hR,hqmne]
  <;> ring

#print axioms isotropic_le_perp
#print axioms isotropic_card
#print axioms perp_card
#print axioms perp_card_mul
#print axioms perp_radical_iff
#print axioms perp_anti_card_two
#print axioms planeRank_le_two
#print axioms probe_count_rank
#print axioms planeRank_zero_iff
#print axioms inverseAntiLaw_mass
#print axioms emission_rank_eq_plane
#print axioms emission_rank_distribution

end SixBirdsBH.Limits.OrderingIsotropic
