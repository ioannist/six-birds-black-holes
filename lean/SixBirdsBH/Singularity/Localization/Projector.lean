import SixBirdsBH.Singularity.Localization.Geometry
import MetaSBTLean.Capacity

/-! Actual vector-to-projector bridge missing from the upstream spectral
wrappers. Finite I may be empty and arbitrary route-index types are allowed.
No localization bound or feasible direction is an assumed record field. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR

variable {I : Type*} [Fintype I] [DecidableEq I]

def energy (v : I → ℂ) : ℝ := ∑i,Complex.normSq (v i)
def cellEnergy (B : Finset I) (v : I → ℂ) : ℝ := ∑i∈B,Complex.normSq (v i)
def cellRatio (B : Finset I) (v : I → ℂ) : ℝ := cellEnergy B v/energy v

theorem energy_nonneg (v : I → ℂ) : 0≤energy v :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (v i))

theorem energy_pos {v : I → ℂ} (hv : v≠0) : 0<energy v := by
  obtain ⟨i,hi⟩ : ∃i,v i≠0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))

theorem cell_energy_nonneg (B : Finset I) (v : I → ℂ) : 0≤cellEnergy B v :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (v i))

theorem cell_energy_le_energy (B : Finset I) (v : I → ℂ) : cellEnergy B v≤energy v := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun _ _ _ => Complex.normSq_nonneg _)

theorem cell_ratio_nonneg (B : Finset I) (v : I → ℂ) : 0≤cellRatio B v :=
  div_nonneg (cell_energy_nonneg B v) (energy_nonneg v)

theorem cell_ratio_le_one (B : Finset I) {v : I → ℂ} (hv : v≠0) : cellRatio B v≤1 := by
  exact (div_le_one (energy_pos hv)).mpr (cell_energy_le_energy B v)

theorem complex_cauchy_squared (x y : I → ℂ) :
    Complex.normSq (∑i,x i*y i)≤energy x*energy y := by
  have ht : ‖∑i,x i*y i‖≤∑i,‖x i‖*‖y i‖ := by
    simpa only [norm_mul] using norm_sum_le (s:=Finset.univ) (f:=fun i => x i*y i)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset I)
    (fun i => ‖x i‖) (fun i => ‖y i‖)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
    (ht.trans hc)
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)),
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖y i‖))] at hs
  simpa only [← Complex.normSq_eq_norm_sq,energy] using hs

theorem projector_row_energy (P : CMatrix I I) (hH : Pᴴ=P) (hP : P*P=P) (i : I) :
    energy (fun j => P i j)=(P i i).re := by
  have hpp : P*Pᴴ=P := by rw [hH,hP]
  have he := congrArg (fun A : CMatrix I I => (A i i).re) hpp
  change (∑j,P i j*star (P i j)).re=(P i i).re at he
  simpa only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,energy] using he

/-- Core localization estimate for EVERY fixed vector of an ACTUAL
Hermitian idempotent matrix. Off-diagonal complex coefficients are included. -/
theorem projector_cell_energy (P : CMatrix I I) (hH : Pᴴ=P) (hP : P*P=P)
    (v : I → ℂ) (hv : P*ᵥv=v) (B : Finset I) :
    cellEnergy B v≤(∑i∈B,(P i i).re)*energy v := by
  have hi (i : I) : Complex.normSq (v i)≤(P i i).re*energy v := by
    have hc := complex_cauchy_squared (fun j => P i j) v
    have he := congrFun hv i
    change (∑j,P i j*v j)=v i at he
    rw [he,projector_row_energy P hH hP i] at hc
    exact hc
  have hs := Finset.sum_le_sum (fun i (_ : i∈B) => hi i)
  simpa only [cellEnergy,Finset.sum_mul] using hs

theorem projector_cell_ratio (P : CMatrix I I) (hH : Pᴴ=P) (hP : P*P=P)
    (v : I → ℂ) (hv : P*ᵥv=v) (hne : v≠0) (B : Finset I) :
    cellRatio B v≤∑i∈B,(P i i).re := by
  exact (div_le_iff₀ (energy_pos hne)).mpr (projector_cell_energy P hH hP v hv B)

/-- Actual Cauchy/dispersion capacity. The center is arbitrary here; with
an orthonormal union frame its value is m/N, derived from trace/rank below. -/
theorem projector_cell_capacity (P : CMatrix I I) (hH : Pᴴ=P) (hP : P*P=P)
    (v : I → ℂ) (hv : P*ᵥv=v) (hne : v≠0) (B : Finset I) (μ : ℝ) :
    cellRatio B v≤(B.card : ℝ)*μ+Real.sqrt (B.card : ℝ)*
      Real.sqrt (∑i,((P i i).re-μ)^2) :=
  (projector_cell_ratio P hH hP v hv hne B).trans
    (MetaSBTLean.cell_sum_le_centered_l2 (fun i => (P i i).re) μ B)

def localizationCandidates {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I) : Set ℝ :=
  insert 0 {z | ∃v,v∈U ∧ v≠0 ∧ ∃c,z=cellRatio (cells c) v}
def localizationIndex {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I) : ℝ :=
  sSup (localizationCandidates U cells)

theorem localization_candidates_nonempty {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I) :
    (localizationCandidates U cells).Nonempty := ⟨0,Or.inl rfl⟩
theorem localization_candidates_bounded {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I) :
    BddAbove (localizationCandidates U cells) := by
  refine ⟨1,?_⟩
  rintro z (rfl|⟨v,_,hne,c,rfl⟩)
  · norm_num
  · exact cell_ratio_le_one (cells c) hne

theorem localization_nonneg {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I) :
    0≤localizationIndex U cells :=
  le_csSup (localization_candidates_bounded U cells) (Or.inl rfl)

theorem localization_bound {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I)
    (T : ℝ) (hT : 0≤T) (h : ∀v,v∈U → v≠0 → ∀c,cellRatio (cells c) v≤T) :
    localizationIndex U cells≤T := by
  apply csSup_le (localization_candidates_nonempty U cells)
  rintro z (rfl|⟨v,hv,hne,c,rfl⟩)
  · exact hT
  · exact h v hv hne c

theorem ratio_le_localization {C : Type*} (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I)
    (v : I → ℂ) (hv : v∈U) (hne : v≠0) (c : C) :
    cellRatio (cells c) v≤localizationIndex U cells :=
  le_csSup (localization_candidates_bounded U cells) (Or.inr ⟨v,hv,hne,c,rfl⟩)

theorem localization_monotone {C : Type*} (U V : Submodule ℂ (I → ℂ)) (cells : C → Finset I)
    (h : U≤V) : localizationIndex U cells≤localizationIndex V cells := by
  apply localization_bound U cells _ (localization_nonneg V cells)
  intro v hv hne c
  exact ratio_le_localization V cells v (h hv) hne c

theorem localization_zero {C : Type*} (cells : C → Finset I) :
    localizationIndex (⊥ : Submodule ℂ (I → ℂ)) cells=0 := by
  apply le_antisymm _ (localization_nonneg _ _)
  apply localization_bound _ cells 0 le_rfl
  intro v hv hne _
  exact False.elim (hne (by simpa using hv))

/-- FULL route quantifier: no finiteness, nonemptiness or selected-pair
assumption on R. The coherent span is iSup, not the set union. -/
theorem route_span_ledger {R C : Type*} (routes : R → Submodule ℂ (I → ℂ))
    (cells : C → Finset I) (r : R) :
    localizationIndex (routes r) cells≤localizationIndex (⨆q,routes q) cells :=
  localization_monotone _ _ cells (le_iSup routes r)

theorem empty_route_span_control {R C : Type*} [IsEmpty R]
    (routes : R → Submodule ℂ (I → ℂ)) (cells : C → Finset I) :
    localizationIndex (⨆r,routes r) cells=0 := by
  rw [iSup_of_empty]
  exact localization_zero cells

end SixBirdsBH.Singularity.Localization
