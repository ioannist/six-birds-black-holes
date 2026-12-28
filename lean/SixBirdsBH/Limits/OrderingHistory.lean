import SixBirdsBH.Limits.OrderingIsotropic
import SixBirdsBH.Limits.OrderingSupport
import SixBirdsBH.Recovery.SubsetBudgets

/-! History-conditioned emitted-rank transitions under ONE final channel.
Hole-local physical words fix every earlier hole rank. Averaging their actual
left translations earns the history factorization; conditional uniformity and
independence are not premises. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.OrderingHistory
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingSupport
open SixBirdsBH.Limits.OrderingRank SixBirdsBH.Limits.OrderingIsotropic

variable {W : Type*} [Fintype W] [DecidableEq W]

def restrictLabel (A : Finset W) : BinaryLabel W →ₗ[ZMod 2] BinaryLabel ↥A where
  toFun v := (fun w=>v.1 w.val,fun w=>v.2 w.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendLabel (A : Finset W) : BinaryLabel ↥A →ₗ[ZMod 2] BinaryLabel W where
  toFun v := (fun w=>if hw:w∈A then v.1 ⟨w,hw⟩ else 0,
    fun w=>if hw:w∈A then v.2 ⟨w,hw⟩ else 0)
  map_add' u v := by apply Prod.ext <;> funext w <;> by_cases hw:w∈A <;> simp [hw]
  map_smul' a v := by apply Prod.ext <;> funext w <;> by_cases hw:w∈A <;> simp [hw]

private theorem restrict_extend (A : Finset W) (v : BinaryLabel ↥A) :
    restrictLabel A (extendLabel A v)=v := by
  apply Prod.ext <;> funext w <;> simp [restrictLabel,extendLabel,w.property]

private theorem extend_supported (A : Finset W) (v : BinaryLabel ↥A) :
    extendLabel A v∈supportedOn A := by
  intro w hw
  simp [extendLabel,Finset.mem_compl.mp hw]

private theorem extend_restrict (A : Finset W) (v : BinaryLabel W)
    (hv : v∈supportedOn A) : extendLabel A (restrictLabel A v)=v := by
  apply Prod.ext <;> funext w <;> by_cases hw:w∈A
  · simp [extendLabel,restrictLabel,hw]
  · simpa [extendLabel,restrictLabel,hw] using (hv w (Finset.mem_compl.mpr hw)).1.symm
  · simp [extendLabel,restrictLabel,hw]
  · simpa [extendLabel,restrictLabel,hw] using (hv w (Finset.mem_compl.mpr hw)).2.symm

private theorem restrict_injective (A : Finset W) {u v : BinaryLabel W}
    (hu : u∈supportedOn A) (hv : v∈supportedOn A)
    (he : restrictLabel A u=restrictLabel A v) : u=v := by
  rw [←extend_restrict A u hu,←extend_restrict A v hv,he]

private theorem pairing_restrict (A : Finset W) (u v : BinaryLabel W)
    (hu : u∈supportedOn A) :
    labelPairing (restrictLabel A u) (restrictLabel A v)=labelPairing u v := by
  change (∑w : ↥A,u.1 w.val*v.2 w.val)+(∑w : ↥A,u.2 w.val*v.1 w.val)=_
  rw [←Finset.sum_add_distrib]
  rw [←Finset.sum_subtype A (by simp) (fun w=>u.1 w*v.2 w+u.2 w*v.1 w)]
  rw [labelPairing_apply,dotProduct,dotProduct,←Finset.sum_add_distrib]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro w _ hw
  simp [(hu w (Finset.mem_compl.mpr hw)).1,(hu w (Finset.mem_compl.mpr hw)).2]

/-- An actual channel on the selected hole is lifted by its actual word. -/
def liftChannel (A : Finset W) (B : PhysicalNormalizerChannel ↥A) : PhysicalNormalizerChannel W :=
  normalizerChannel
    (cliffordCircuitMatrix ((channelWord B).map
      (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩))) (cliffordCircuit_isClifford _)

private theorem gate_restrict (A : Finset W) (g : CliffordGate ↥A) (v : BinaryLabel W) :
    restrictLabel A (gateBinary (g.map ⟨Subtype.val,Subtype.val_injective⟩) v)=
      gateBinary g (restrictLabel A v) := by
  rw [gateBinary_formula,gateBinary_formula]
  cases g with
  | single a q =>
    cases a <;> apply Prod.ext <;> funext w <;>
      simp only [CliffordGate.map,gateBinaryFormula,restrictLabel,LinearMap.coe_mk,
        AddHom.coe_mk,Subtype.ext_iff] <;> rfl
  | cx p q hpq =>
    apply Prod.ext <;> funext w <;>
      simp only [CliffordGate.map,gateBinaryFormula,restrictLabel,LinearMap.coe_mk,
        AddHom.coe_mk,Subtype.ext_iff] <;> rfl

private theorem gate_outside (A : Finset W) (g : CliffordGate ↥A)
    (v : BinaryLabel W) (w : W) (hw : w∉A) :
    (gateBinary (g.map ⟨Subtype.val,Subtype.val_injective⟩) v).1 w=v.1 w ∧
    (gateBinary (g.map ⟨Subtype.val,Subtype.val_injective⟩) v).2 w=v.2 w := by
  have hn (q : ↥A) : w≠q.val := by intro he; exact hw (he.symm ▸ q.property)
  rw [gateBinary_formula]
  cases g with
  | single a q => cases a <;> simp [CliffordGate.map,gateBinaryFormula,hn]
  | cx p q hpq => simp [CliffordGate.map,gateBinaryFormula,hn]

private theorem word_restrict (A : Finset W) (word : List (CliffordGate ↥A)) (v : BinaryLabel W) :
    restrictLabel A (wordBinary (word.map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)) v)=
      wordBinary word (restrictLabel A v) := by
  induction word generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change restrictLabel A (wordBinary (gs.map _) (gateBinary (g.map _) v))=_
    rw [ih,gate_restrict]
    rfl

private theorem word_outside (A : Finset W) (word : List (CliffordGate ↥A))
    (v : BinaryLabel W) (w : W) (hw : w∉A) :
    (wordBinary (word.map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)) v).1 w=v.1 w ∧
    (wordBinary (word.map (CliffordGate.map ⟨Subtype.val,Subtype.val_injective⟩)) v).2 w=v.2 w := by
  induction word generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    exact ⟨(ih (gateBinary (g.map _) v)).1.trans (gate_outside A g v w hw).1,
      (ih (gateBinary (g.map _) v)).2.trans (gate_outside A g v w hw).2⟩

theorem lift_restrict (A : Finset W) (B : PhysicalNormalizerChannel ↥A) (v : BinaryLabel W) :
    restrictLabel A (labelImage (liftChannel A B) v)=labelImage B (restrictLabel A v) := by
  rw [liftChannel,labelImage_word,word_restrict]
  rfl

theorem lift_outside (A : Finset W) (B : PhysicalNormalizerChannel ↥A)
    (v : BinaryLabel W) (w : W) (hw : w∉A) :
    (labelImage (liftChannel A B) v).1 w=v.1 w ∧
    (labelImage (liftChannel A B) v).2 w=v.2 w := by
  rw [liftChannel,labelImage_word]
  exact word_outside A (channelWord B) v w hw

private theorem lift_supported_iff (A J : Finset W) (hAJ : A⊆J)
    (B : PhysicalNormalizerChannel ↥A) (v : BinaryLabel W) :
    labelImage (liftChannel A B) v∈supportedOn J ↔ v∈supportedOn J := by
  constructor <;> intro h w hw
  · have hwa : w∉A := fun ha=>(Finset.mem_compl.mp hw) (hAJ ha)
    simpa only [(lift_outside A B v w hwa).1,(lift_outside A B v w hwa).2] using h w hw
  · have hwa : w∉A := fun ha=>(Finset.mem_compl.mp hw) (hAJ ha)
    simpa only [(lift_outside A B v w hwa).1,(lift_outside A B v w hwa).2] using h w hw

private theorem transported_mul (A B : PhysicalNormalizerChannel W) :
    transportedZ (channelMul A B)=(transportedZ B).map (labelImage A).toLinearMap := by
  ext v
  constructor
  · intro hv
    obtain ⟨z,rfl⟩ := (mem_transportedZ _ v).mp hv
    exact Submodule.mem_map.mpr ⟨labelImage B (0,z),(mem_transportedZ _ _).mpr ⟨z,rfl⟩,
      (labelImage_mul A B (0,z)).symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨z,rfl⟩ := (mem_transportedZ _ v).mp hv
    exact (mem_transportedZ _ _).mpr ⟨z,labelImage_mul A B (0,z)⟩

/-- Every earlier hole rank is fixed, not just the current marginal rank. -/
def supportedSpaceEquiv (A J : Finset W) (hAJ : A⊆J)
    (B : PhysicalNormalizerChannel ↥A) (C : PhysicalNormalizerChannel W) :
    ↥(transportedZ C ⊓ supportedOn J) ≃ₗ[ZMod 2]
      ↥(transportedZ (channelMul (liftChannel A B) C) ⊓ supportedOn J) where
  toFun v := ⟨labelImage (liftChannel A B) v.val,by
    constructor
    · rw [transported_mul]
      exact Submodule.mem_map.mpr ⟨v.val,v.property.1,rfl⟩
    · exact (lift_supported_iff A J hAJ B v.val).mpr v.property.2⟩
  invFun v := ⟨(labelImage (liftChannel A B)).symm v.val,by
    constructor
    · let v0 : BinaryLabel W := v.val
      have hv : v0 ∈ transportedZ (channelMul (liftChannel A B) C) := v.property.1
      rw [transported_mul] at hv
      obtain ⟨u,hu,he⟩ := hv
      have he' : labelImage (liftChannel A B) u = v.val := he
      rw [← he', LinearEquiv.symm_apply_apply]
      exact hu
    · apply (lift_supported_iff A J hAJ B _).mp
      simpa only [LinearEquiv.apply_symm_apply] using v.property.2⟩
  left_inv v := by apply Subtype.ext; exact (labelImage _).symm_apply_apply _
  right_inv v := by apply Subtype.ext; exact (labelImage _).apply_symm_apply _
  map_add' _ _ := by apply Subtype.ext; apply map_add
  map_smul' _ _ := by apply Subtype.ext; apply map_smul

def cutDimension (J : Finset W) (C : PhysicalNormalizerChannel W) : ℕ :=
  Module.finrank (ZMod 2) ↥(transportedZ C ⊓ supportedOn J)

theorem cut_dimension_invariant (A J : Finset W) (hAJ : A⊆J)
    (B : PhysicalNormalizerChannel ↥A) (C : PhysicalNormalizerChannel W) :
    cutDimension J (channelMul (liftChannel A B) C)=cutDimension J C :=
  (supportedSpaceEquiv A J hAJ B C).finrank_eq.symm

/-- The actual local hole space, with no dimension or distribution field. -/
def localSpace (A : Finset W) (C : PhysicalNormalizerChannel W) :
    Submodule (ZMod 2) (BinaryLabel ↥A) :=
  (transportedZ C).comap (extendLabel A)

def localSpaceEquiv (A : Finset W) (C : PhysicalNormalizerChannel W) :
    localSpace A C ≃ₗ[ZMod 2] ↥(transportedZ C ⊓ supportedOn A) where
  toFun v := ⟨extendLabel A v.val,v.property,extend_supported A v.val⟩
  invFun v := ⟨restrictLabel A v.val,by
    change extendLabel A (restrictLabel A v.val)∈transportedZ C
    rw [extend_restrict A v.val v.property.2]
    exact v.property.1⟩
  left_inv v := by apply Subtype.ext; exact restrict_extend A v.val
  right_inv v := by apply Subtype.ext; exact extend_restrict A v.val v.property.2
  map_add' _ _ := by apply Subtype.ext; apply map_add
  map_smul' _ _ := by apply Subtype.ext; apply map_smul

private theorem transported_isotropic (C : PhysicalNormalizerChannel W)
    {u v : BinaryLabel W} (hu : u∈transportedZ C) (hv : v∈transportedZ C) :
    labelPairing u v=0 := by
  obtain ⟨z,rfl⟩ := (mem_transportedZ _ u).mp hu
  obtain ⟨w,rfl⟩ := (mem_transportedZ _ v).mp hv
  rw [show labelImage C=wordBinary (channelWord C) from rfl,wordBinary_pairing]
  simp [labelPairing_apply,dotProduct]

def localIso (A : Finset W) (C : PhysicalNormalizerChannel W) :
    IsoSubspace ↥A (cutDimension A C) :=
  ⟨localSpace A C,(localSpaceEquiv A C).finrank_eq,by
    intro u hu v hv
    have he := pairing_restrict A (extendLabel A u) (extendLabel A v) (extend_supported A u)
    rw [restrict_extend,restrict_extend] at he
    exact he.trans (transported_isotropic C hu hv)⟩

private theorem lift_extend (A : Finset W) (B : PhysicalNormalizerChannel ↥A)
    (v : BinaryLabel ↥A) :
    labelImage (liftChannel A B) (extendLabel A v)=extendLabel A (labelImage B v) := by
  apply restrict_injective A
  · exact (lift_supported_iff A A Finset.Subset.rfl B _).mpr (extend_supported A v)
  · exact extend_supported A _
  · rw [lift_restrict,restrict_extend,restrict_extend]

private theorem local_space_action (A : Finset W) (B : PhysicalNormalizerChannel ↥A)
    (C : PhysicalNormalizerChannel W) :
    localSpace A (channelMul (liftChannel A B) C)=
      (localSpace A C).map (labelImage B).toLinearMap := by
  ext v
  constructor
  · intro hv
    change extendLabel A v∈transportedZ (channelMul (liftChannel A B) C) at hv
    rw [transported_mul] at hv
    obtain ⟨u,hu,he⟩ := hv
    have hus : u∈supportedOn A := (lift_supported_iff A A Finset.Subset.rfl B u).mp
      (he ▸ extend_supported A v)
    refine Submodule.mem_map.mpr ⟨restrictLabel A u,?_,?_⟩
    · change extendLabel A (restrictLabel A u)∈transportedZ C
      rw [extend_restrict A u hus]
      exact hu
    · have hh := congrArg (restrictLabel A) he
      change restrictLabel A (labelImage (liftChannel A B) u) =
        restrictLabel A (extendLabel A v) at hh
      change labelImage B (restrictLabel A u) = v
      simpa only [lift_restrict,restrict_extend] using hh
  · rintro ⟨u,hu,rfl⟩
    change extendLabel A (labelImage B u)∈transportedZ (channelMul (liftChannel A B) C)
    rw [←lift_extend,transported_mul]
    exact Submodule.mem_map.mpr ⟨extendLabel A u,hu,rfl⟩

private theorem supported_mono {A J : Finset W} (hAJ : A⊆J) {v : BinaryLabel W}
    (hv : v∈supportedOn A) : v∈supportedOn J := by
  intro w hw
  exact hv w (Finset.mem_compl.mpr (fun ha=>(Finset.mem_compl.mp hw) (hAJ ha)))

/-- Deleting the emitted wire is exactly the kernel of its two ACTUAL
coordinates. No asserted next-rank relation is used in this equivalence. -/
def nextSpaceEquiv (A : Finset W) (w : ↥A) (B : PhysicalNormalizerChannel ↥A)
    (C : PhysicalNormalizerChannel W) :
    LinearMap.ker (emissionProjection (localIso A C) w B) ≃ₗ[ZMod 2]
      ↥(transportedZ (channelMul (liftChannel A B) C) ⊓ supportedOn (A.erase w.val)) where
  toFun v := ⟨extendLabel A (labelImage B v.val.val),by
    constructor
    · rw [←lift_extend,transported_mul]
      exact Submodule.mem_map.mpr ⟨extendLabel A v.val.val,v.val.property,rfl⟩
    · intro x hx
      by_cases hxa:x∈A
      · have hxw : x=w.val := by
          have hn := Finset.mem_compl.mp hx
          simpa only [Finset.mem_erase,hxa,and_true,not_not] using hn
        subst x
        have h0 := congrFun v.property 0
        have h1 := congrFun v.property 1
        constructor
        · change (labelImage B v.val.val).1 w = 0 at h0
          simpa only [extendLabel,LinearMap.coe_mk,AddHom.coe_mk,dif_pos w.property] using h0
        · change (labelImage B v.val.val).2 w = 0 at h1
          simpa only [extendLabel,LinearMap.coe_mk,AddHom.coe_mk,dif_pos w.property] using h1
      · simp [extendLabel,hxa]⟩
  invFun v :=
    ⟨⟨(labelImage B).symm (restrictLabel A v.val),by
      have hs : v.val∈supportedOn A := supported_mono (Finset.erase_subset _ _) v.property.2
      have hl : restrictLabel A v.val∈localSpace A (channelMul (liftChannel A B) C) := by
        change extendLabel A (restrictLabel A v.val)∈transportedZ _
        rw [extend_restrict A v.val hs]
        exact v.property.1
      rw [local_space_action] at hl
      obtain ⟨u,hu,he⟩ := hl
      have he' : labelImage B u = restrictLabel A v.val := he
      change (labelImage B).symm (restrictLabel A v.val) ∈ localSpace A C
      rw [← he', LinearEquiv.symm_apply_apply]
      exact hu⟩,by
      ext i
      have hz := v.property.2 w.val (Finset.mem_compl.mpr (by simp))
      fin_cases i
      · simpa [emissionProjection,restrictLabel] using hz.1
      · simpa [emissionProjection,restrictLabel] using hz.2⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change (labelImage B).symm (restrictLabel A (extendLabel A (labelImage B v.val.val)))=v.val.val
    rw [restrict_extend,LinearEquiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    change extendLabel A (labelImage B ((labelImage B).symm (restrictLabel A v.val)))=v.val
    rw [LinearEquiv.apply_symm_apply]
    exact extend_restrict A v.val (supported_mono (Finset.erase_subset _ _) v.property.2)
  map_add' u v := by
    apply Subtype.ext
    change extendLabel A (labelImage B (u.val.val + v.val.val)) =
      extendLabel A (labelImage B u.val.val) + extendLabel A (labelImage B v.val.val)
    simp only [map_add]
  map_smul' a v := by
    apply Subtype.ext
    change extendLabel A (labelImage B (a • v.val.val)) =
      a • extendLabel A (labelImage B v.val.val)
    simp only [map_smul]

/-- Loss of current local stabilizers equals the emitted projection rank. -/
theorem next_dimension_add_emission (A : Finset W) (w : ↥A)
    (B : PhysicalNormalizerChannel ↥A) (C : PhysicalNormalizerChannel W) :
    cutDimension (A.erase w.val) (channelMul (liftChannel A B) C)+
      emissionRank (localIso A C) w B=cutDimension A C := by
  have h := (emissionProjection (localIso A C) w B).finrank_range_add_finrank_ker
  rw [(nextSpaceEquiv A w B C).finrank_eq] at h
  have he := (localSpaceEquiv A C).finrank_eq
  change emissionRank (localIso A C) w B+
    cutDimension (A.erase w.val) (channelMul (liftChannel A B) C)=
    Module.finrank (ZMod 2) (localSpace A C) at h
  rw [he] at h
  change emissionRank (localIso A C) w B +
    cutDimension (A.erase w.val) (channelMul (liftChannel A B) C) = cutDimension A C at h
  omega

def transitionProbability (h d j : ℕ) : ℝ :=
  if j=0 then p0 h d else if j=1 then p1 h d else if j=2 then p2 h d else 0

private theorem emission_mass (A : Finset W) (w : ↥A) (C : PhysicalNormalizerChannel W)
    (j : ℕ) :
    eventMass (uniformChannelLaw (W:=↥A))
      (fun B=>emissionRank (localIso A C) w B=j)=
      transitionProbability A.card (cutDimension A C) j := by
  have h := emission_rank_distribution (localIso A C) w
  rw [Fintype.card_coe] at h
  by_cases h0:j=0
  · subst j; simpa [transitionProbability] using h.1
  by_cases h1:j=1
  · subst j; simpa [transitionProbability] using h.2.1
  by_cases h2:j=2
  · subst j; simpa [transitionProbability] using h.2.2
  have hz : ∀B : PhysicalNormalizerChannel ↥A,emissionRank (localIso A C) w B≠j := by
    intro B hj
    have hl := planeRank_le_two (localIso A C) (inverseAnti B (canonicalPlane w))
    rw [←emission_rank_eq_plane] at hl
    omega
  simp [eventMass,transitionProbability,h0,h1,h2,hz]

/-- A finite averaging identity, obtained from actual physical left
translation. No orbit distribution or conditional law is supplied. -/
private theorem twirl_event (A : Finset W) (Q : PhysicalNormalizerChannel W→Prop) :
    eventMass (uniformChannelLaw (W:=W)) Q=
      ∑C : PhysicalNormalizerChannel W,uniformChannelLaw.mass C*
        eventMass (uniformChannelLaw (W:=↥A))
          (fun B=>Q (channelMul (liftChannel A B) C)) := by
  have hi (B : PhysicalNormalizerChannel ↥A) :
      eventMass (uniformChannelLaw (W:=W)) Q=
        eventMass uniformChannelLaw (fun C=>Q (channelMul (liftChannel A B) C)) := by
    calc
      _ = eventMass ((uniformChannelLaw (W:=W)).push (channelMul (liftChannel A B))) Q := by
        rw [uniform_left_translation]
      _ = _ := eventMass_push _ _ _
  calc
    _=∑B : PhysicalNormalizerChannel ↥A,uniformChannelLaw.mass B*
        eventMass (uniformChannelLaw (W:=W)) Q := by
      rw [←Finset.sum_mul,uniformChannelLaw.total,one_mul]
    _=∑B : PhysicalNormalizerChannel ↥A,uniformChannelLaw.mass B*
        eventMass uniformChannelLaw (fun C=>Q (channelMul (liftChannel A B) C)) := by
      apply Finset.sum_congr rfl
      intro B _
      rw [←hi B]
    _=_ := by
      unfold eventMass
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro B _
      by_cases h:Q (channelMul (liftChannel A B) C) <;> simp [h,mul_comm]

/-- General nested-cut history return. H is used only as a concrete observable
preserved by the earned local physical action. The original history below
instantiates this condition with ALL earlier actual ranks. -/
theorem invariant_history_transition (A : Finset W) (w : ↥A)
    (H : PhysicalNormalizerChannel W→Prop)
    (hH : ∀B : PhysicalNormalizerChannel ↥A,∀C,
      H (channelMul (liftChannel A B) C) ↔ H C)
    (d j : ℕ) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>H C ∧ cutDimension A C=d ∧
      cutDimension (A.erase w.val) C+j=d)=
      transitionProbability A.card d j*
        eventMass (uniformChannelLaw (W:=W)) (fun C=>H C ∧ cutDimension A C=d) := by
  rw [twirl_event A]
  have hinner (C : PhysicalNormalizerChannel W) :
      eventMass (uniformChannelLaw (W:=↥A)) (fun B=>
        H (channelMul (liftChannel A B) C) ∧
        cutDimension A (channelMul (liftChannel A B) C)=d ∧
        cutDimension (A.erase w.val) (channelMul (liftChannel A B) C)+j=d)=
        if H C ∧ cutDimension A C=d then transitionProbability A.card d j else 0 := by
    by_cases hC:H C ∧ cutDimension A C=d
    · have hp (B : PhysicalNormalizerChannel ↥A) :
          (H (channelMul (liftChannel A B) C) ∧
            cutDimension A (channelMul (liftChannel A B) C)=d ∧
            cutDimension (A.erase w.val) (channelMul (liftChannel A B) C)+j=d) ↔
          emissionRank (localIso A C) w B=j := by
        have hd := next_dimension_add_emission A w B C
        rw [hH,cut_dimension_invariant A A Finset.Subset.rfl]
        constructor
        · intro h; omega
        · intro h; exact ⟨hC.1,hC.2,by omega⟩
      simp_rw [hp]
      rw [emission_mass,hC.2]
      simp only [hC.1,and_self,if_true]
    · have hp (B : PhysicalNormalizerChannel ↥A) :
          ¬(H (channelMul (liftChannel A B) C) ∧
            cutDimension A (channelMul (liftChannel A B) C)=d ∧
            cutDimension (A.erase w.val) (channelMul (liftChannel A B) C)+j=d) := by
        rw [hH,cut_dimension_invariant A A Finset.Subset.rfl]
        exact fun h=>hC ⟨h.1,h.2.1⟩
      simp [eventMass,hp,hC]
  simp_rw [hinner]
  unfold eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hC:H C ∧ cutDimension A C=d <;> simp [hC,mul_comm]

variable {n : ℕ} (order : W ≃ Fin (n+1))

/-- A complete rank history, including the current rank, of ONE final channel. -/
def rankHistory (c : EvaporationClock (n+1)) (C : PhysicalNormalizerChannel W) :
    Fin (c.val+1)→ℕ := fun i=>holeRank order C i.val

private theorem earlier_hole_subset (c : EvaporationClock (n+1)) (i : Fin (c.val+1)) :
    interiorSet (order:=order) c⊆interiorSet (order:=order) ⟨i.val,by omega⟩ := by
  intro w hw
  have hi := i.isLt
  simp only [interiorSet,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
  omega

private theorem current_rank_return (c : EvaporationClock (n+1)) (C : PhysicalNormalizerChannel W) :
    cutDimension (interiorSet (order:=order) c) C=holeRank order C c.val :=
  (holeRank_eq_finrank_intersection C c).symm

private theorem rank_history_invariant (c : EvaporationClock (n+1))
    (B : PhysicalNormalizerChannel ↥(interiorSet (order:=order) c))
    (C : PhysicalNormalizerChannel W) :
    rankHistory order c (channelMul (liftChannel _ B) C)=rankHistory order c C := by
  funext i
  exact (current_rank_return order ⟨i.val,by omega⟩ _).symm.trans
    ((cut_dimension_invariant _ _ (earlier_hole_subset order c i) B C).trans
      (current_rank_return order ⟨i.val,by omega⟩ C))

private def currentWire (c : EvaporationClock (n+1)) (hc : c.val<n+1) :
    ↥(interiorSet (order:=order) c) :=
  ⟨order.symm ⟨c.val,hc⟩,by simp [interiorSet]⟩

private theorem next_interior (c : EvaporationClock (n+1)) (hc : c.val<n+1) :
    (interiorSet (order:=order) c).erase (currentWire order c hc).val=
      interiorSet (order:=order) ⟨c.val+1,by omega⟩ := by
  ext w
  have hi := (order w).isLt
  simp only [Finset.mem_erase,interiorSet,Finset.mem_filter,Finset.mem_univ,true_and,currentWire]
  have he : w=order.symm ⟨c.val,hc⟩ ↔ (order w).val=c.val := by
    constructor
    · intro h; subst w; simp
    · intro h; apply order.injective; apply Fin.ext; simpa using h
  simp only [ne_eq,he]
  omega

/-- Exact division-free history-conditioned transition for the actual ranks
of ONE uniform final channel. Histories of zero mass are included. The equation
next+j=current avoids ambiguous Nat subtraction at infeasible j>d. -/
theorem original_rank_history_transition
    (c : EvaporationClock (n+1)) (hc : c.val<n+1)
    (history : Fin (c.val+1)→ℕ) (j : Fin 3) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>rankHistory order c C=history ∧
      holeRank order C (c.val+1)+j.val=history (Fin.last c.val))=
      transitionProbability (n+1-c.val) (history (Fin.last c.val)) j.val*
        eventMass (uniformChannelLaw (W:=W)) (fun C=>rankHistory order c C=history) := by
  have h := invariant_history_transition (interiorSet (order:=order) c) (currentWire order c hc)
    (fun C=>rankHistory order c C=history)
    (fun B C=>by dsimp only; rw [rank_history_invariant]) (history (Fin.last c.val)) j.val
  rw [interiorSet_card,next_interior] at h
  have hcHist (C : PhysicalNormalizerChannel W) : rankHistory order c C=history →
      cutDimension (interiorSet (order:=order) c) C=history (Fin.last c.val) := by
    intro hC
    have he := congrFun hC (Fin.last c.val)
    simpa only [rankHistory,Fin.val_last,current_rank_return] using he
  have he (C : PhysicalNormalizerChannel W) :
      (rankHistory order c C=history ∧
        cutDimension (interiorSet (order:=order) c) C=history (Fin.last c.val)) ↔
      rankHistory order c C=history := ⟨And.left,fun hC=>⟨hC,hcHist C hC⟩⟩
  have he' (C : PhysicalNormalizerChannel W) :
      (rankHistory order c C=history ∧
        cutDimension (interiorSet (order:=order) c) C=history (Fin.last c.val) ∧
        cutDimension (interiorSet (order:=order) ⟨c.val+1,by omega⟩) C+j.val=
          history (Fin.last c.val)) ↔
      (rankHistory order c C=history ∧ holeRank order C (c.val+1)+j.val=
        history (Fin.last c.val)) := by
    have hcHist' := hcHist C
    simp only [current_rank_return] at hcHist' ⊢
    exact ⟨fun hC=>⟨hC.1,hC.2.2⟩,fun hC=>⟨hC.1,hcHist' hC.1,hC.2⟩⟩
  simpa only [he,he'] using h

#print axioms lift_restrict
#print axioms lift_outside
#print axioms cut_dimension_invariant
#print axioms next_dimension_add_emission
#print axioms invariant_history_transition
#print axioms original_rank_history_transition

end SixBirdsBH.Limits.OrderingHistory
