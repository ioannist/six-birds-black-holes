import SixBirdsBH.Singularity.Localization.Projector

/-! Joined original symmetric-capacity endpoint. A finite orthonormal frame
earns the ACTUAL subspace, projector, dimension, trace and mean. The target
localization inequality is a conclusion, not a supplied frame field. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter

variable {I D C : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

def frameProjector (Φ : CMatrix I D) : CMatrix I I := Φ*Φᴴ
def frameSpace (Φ : CMatrix I D) : Submodule ℂ (I → ℂ) := Φ.mulVecLin.range

theorem frame_projector_hermitian (Φ : CMatrix I D) :
    (frameProjector Φ)ᴴ=frameProjector Φ := by simp [frameProjector]

theorem frame_projector_idempotent (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) :
    frameProjector Φ*frameProjector Φ=frameProjector Φ := by
  calc
    _=Φ*(Φᴴ*Φ)*Φᴴ := by simp [frameProjector,Matrix.mul_assoc]
    _=frameProjector Φ := by rw [hΦ];simp [frameProjector]

theorem frame_projector_fixes_iff (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (v : I → ℂ) :
    frameProjector Φ*ᵥv=v ↔ v∈frameSpace Φ := by
  constructor
  · intro h
    refine ⟨Φᴴ*ᵥv,?_⟩
    change Φ*ᵥ(Φᴴ*ᵥv)=v
    rw [Matrix.mulVec_mulVec]
    exact h
  · rintro ⟨a,rfl⟩
    change (Φ*Φᴴ)*ᵥ(Φ*ᵥa)=Φ*ᵥa
    rw [Matrix.mulVec_mulVec]
    have he : (Φ*Φᴴ)*Φ=Φ := by
      rw [Matrix.mul_assoc,hΦ,Matrix.mul_one]
    rw [he]

theorem frame_injective (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) : Function.Injective Φ.mulVecLin := by
  have hleft : Function.LeftInverse (fun v => Φᴴ*ᵥv) Φ.mulVecLin := by
    intro a
    change Φᴴ*ᵥ(Φ*ᵥa)=a
    rw [Matrix.mulVec_mulVec,hΦ,Matrix.one_mulVec]
  exact hleft.injective

theorem frame_dimension (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) :
    Module.finrank ℂ (frameSpace Φ)=Fintype.card D := by
  rw [frameSpace,LinearMap.finrank_range_of_inj (frame_injective Φ hΦ)]
  simp

theorem frame_trace (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) :
    Matrix.trace (frameProjector Φ)=(Fintype.card D : ℂ) := by
  rw [frameProjector,Matrix.trace_mul_comm,hΦ,Matrix.trace_one]

theorem frame_diagonal_sum (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) :
    (∑i,(frameProjector Φ i i).re)=(Fintype.card D : ℝ) := by
  have h := congrArg Complex.re (frame_trace Φ hΦ)
  simpa only [Matrix.trace,Matrix.diag,Complex.re_sum,Complex.natCast_re] using h

theorem frame_diagonal_nonneg (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (i : I) :
    0≤(frameProjector Φ i i).re := by
  rw [← projector_row_energy _ (frame_projector_hermitian Φ) (frame_projector_idempotent Φ hΦ) i]
  exact energy_nonneg _

def traceCandidates (Φ : CMatrix I D) (cells : C → Finset I) : Set ℝ :=
  insert 0 {x | ∃c,x=∑i∈cells c,(frameProjector Φ i i).re}
def cellTraceCapacity (Φ : CMatrix I D) (cells : C → Finset I) : ℝ := sSup (traceCandidates Φ cells)

theorem trace_candidates_bounded (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (cells : C → Finset I) :
    BddAbove (traceCandidates Φ cells) := by
  refine ⟨Fintype.card D,?_⟩
  rintro x (rfl|⟨c,rfl⟩)
  · positivity
  · rw [← frame_diagonal_sum Φ hΦ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => frame_diagonal_nonneg Φ hΦ i)

theorem trace_capacity_nonneg (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (cells : C → Finset I) :
    0≤cellTraceCapacity Φ cells :=
  le_csSup (trace_candidates_bounded Φ hΦ cells) (Or.inl rfl)

theorem localization_le_actual_trace (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (cells : C → Finset I) :
    localizationIndex (frameSpace Φ) cells≤cellTraceCapacity Φ cells := by
  apply localization_bound _ cells _ (trace_capacity_nonneg Φ hΦ cells)
  intro v hv hne c
  exact (projector_cell_ratio _ (frame_projector_hermitian Φ)
    (frame_projector_idempotent Φ hΦ) v ((frame_projector_fixes_iff Φ hΦ v).mpr hv) hne (cells c)).trans
      (le_csSup (trace_candidates_bounded Φ hΦ cells) (Or.inr ⟨c,rfl⟩))

def symmetricCapacity (Φ : CMatrix I D) (K : Nat) : ℝ :=
  (Fintype.card D : ℝ)/K+Real.sqrt ((Fintype.card I : ℝ)/K)*
    Real.sqrt (∑i,((frameProjector Φ i i).re-(Fintype.card D : ℝ)/Fintype.card I)^2)

/-- Equal-card genuine cells give exactly m/K+sqrt(N/K)||diagP-m/N||₂.
The frame proves rank=m and trace=m; μ is NOT an arbitrary parameter. -/
theorem actual_trace_le_symmetric_capacity [Fintype C]
    (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (cells : C → Finset I) (b : Nat)
    (hK : 0<Fintype.card C) (hN : 0<Fintype.card I)
    (hCard : ∀c,(cells c).card=b) (hSizes : Fintype.card C*b=Fintype.card I) :
    cellTraceCapacity Φ cells≤symmetricCapacity Φ (Fintype.card C) := by
  have hkr : (Fintype.card C : ℝ)≠0 := by exact_mod_cast ne_of_gt hK
  have hnr : (Fintype.card I : ℝ)≠0 := by exact_mod_cast ne_of_gt hN
  have hs : (Fintype.card C : ℝ)*b=Fintype.card I := by exact_mod_cast hSizes
  have hb : (b : ℝ)=(Fintype.card I : ℝ)/Fintype.card C := by
    apply (eq_div_iff hkr).mpr
    nlinarith [hs]
  have hm : (b : ℝ)*((Fintype.card D : ℝ)/Fintype.card I)=
      (Fintype.card D : ℝ)/Fintype.card C := by
    rw [hb]
    field_simp [hkr,hnr]
  apply csSup_le (show (traceCandidates Φ cells).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro x (rfl|⟨c,rfl⟩)
  · unfold symmetricCapacity
    positivity
  · have h := MetaSBTLean.cell_sum_le_centered_l2 (fun i => (frameProjector Φ i i).re)
      ((Fintype.card D : ℝ)/Fintype.card I) (cells c)
    rw [hCard,hm,hb] at h
    exact h

theorem actual_localization_clipped_capacity [Fintype C]
    (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (cells : C → Finset I) (b : Nat)
    (hK : 0<Fintype.card C) (hN : 0<Fintype.card I)
    (hCard : ∀c,(cells c).card=b) (hSizes : Fintype.card C*b=Fintype.card I) :
    localizationIndex (frameSpace Φ) cells≤ min 1 (symmetricCapacity Φ (Fintype.card C)) := by
  apply le_min
  · exact localization_bound _ cells 1 (by norm_num) (fun _ _ hv c => cell_ratio_le_one _ hv)
  · exact (localization_le_actual_trace Φ hΦ cells).trans
      (actual_trace_le_symmetric_capacity Φ hΦ cells b hK hN hCard hSizes)

theorem strict_capacity_no_needle [Fintype C]
    (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1) (cells : C → Finset I) (b : Nat)
    (hK : 0<Fintype.card C) (hN : 0<Fintype.card I)
    (hCard : ∀c,(cells c).card=b) (hSizes : Fintype.card C*b=Fintype.card I)
    (hStrict : symmetricCapacity Φ (Fintype.card C)<1)
    (v : I → ℂ) (hv : v∈frameSpace Φ) (hne : v≠0) (c : C) :
    cellEnergy (cells c) v<energy v := by
  have h := (ratio_le_localization _ cells v hv hne c).trans
    ((actual_localization_clipped_capacity Φ hΦ cells b hK hN hCard hSizes).trans (min_le_right _ _))
  exact (div_lt_one (energy_pos hne)).mp (lt_of_le_of_lt h hStrict)

theorem actual_full_route_span_capacity {R : Type*} [Fintype C]
    (routes : R → Submodule ℂ (I → ℂ)) (Φ : CMatrix I D) (hΦ : Φᴴ*Φ=1)
    (hUnion : frameSpace Φ=⨆r,routes r) (cells : C → Finset I) (b : Nat)
    (hK : 0<Fintype.card C) (hN : 0<Fintype.card I)
    (hCard : ∀c,(cells c).card=b) (hSizes : Fintype.card C*b=Fintype.card I) :
    (∀r,localizationIndex (routes r) cells≤localizationIndex (⨆r,routes r) cells) ∧
    localizationIndex (⨆r,routes r) cells≤cellTraceCapacity Φ cells ∧
    cellTraceCapacity Φ cells≤symmetricCapacity Φ (Fintype.card C) := by
  refine ⟨route_span_ledger routes cells,?_,actual_trace_le_symmetric_capacity Φ hΦ cells b hK hN hCard hSizes⟩
  rw [← hUnion]
  exact localization_le_actual_trace Φ hΦ cells

/-- Varying ambient spaces are harmless after the actual bounds are earned
depth by depth. No compactness or fixed finite pool is assumed. -/
theorem vanishing_capacity_squeeze (η cap : Nat → ℝ)
    (hη : ∀j,0≤η j) (hBound : ∀j,η j≤cap j)
    (hCap : Tendsto cap atTop (𝓝 0)) : Tendsto η atTop (𝓝 0) :=
  squeeze_zero hη hBound hCap

theorem uniform_route_vanishing {R : Nat → Type*} (η : ∀j,R j → ℝ) (cap : Nat → ℝ)
    (hBound : ∀j r,η j r≤cap j) (hCap : Tendsto cap atTop (𝓝 0)) :
    ∀ε>0,∀ᶠj in atTop,∀r,η j r<ε := by
  intro ε hε
  have he := (tendsto_order.mp hCap).2 ε hε
  filter_upwards [he] with j hj r
  exact lt_of_le_of_lt (hBound j r) hj

end SixBirdsBH.Singularity.Localization
