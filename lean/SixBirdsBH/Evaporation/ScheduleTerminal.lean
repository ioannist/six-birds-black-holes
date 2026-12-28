import SixBirdsBH.Evaporation.ScheduleEmission

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]

def terminalRadiation (order : P ≃ Fin n) : Radiation order n ≃ P where
  toFun := Subtype.val
  invFun p := ⟨p,(order p).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def terminalComplementBasis (order : P ≃ Fin n) :
    (Basis (Hole order n) × Basis E) ≃ Basis E where
  toFun := Prod.snd
  invFun e := (zeroWord _,e)
  left_inv p := by
    apply Prod.ext
    · funext h
      have hn := (order h.val).isLt
      have hh := h.property
      omega
    · rfl
  right_inv _ := rfl

omit [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E] in
theorem schedule_terminal_diagram (order : P ≃ Fin n) :
    (LegalSchedule.chart (E:=E) order n).trans
      (Equiv.prodCongr (wireBasisEquiv (terminalRadiation order))
        (terminalComplementBasis order)) = Equiv.refl (Basis P × Basis E) := by
  apply Equiv.ext
  intro p
  apply Prod.ext <;> rfl

theorem terminal_radiation_density (order : P ≃ Fin n) (ρ : Density (Basis P × Basis E)) :
    (((ρ.reindex (LegalSchedule.chart order n)).marginalRight).reindex
      (wireBasisEquiv (terminalRadiation order))) = ρ.marginalRight := by
  rw [← density_marginal_reindex_prod _ _ (terminalComplementBasis order),
    density_reindex_trans, schedule_terminal_diagram]
  rfl

theorem density_tensor_marginal {I J : Type*} [Fintype I]
    [Fintype J] (ρ : Density I) (σ : Density J) :
    (ρ.tensor σ).marginalRight = ρ := by
  apply density_ext
  ext a b
  change (∑ e, ρ.matrix a b * σ.matrix e e) = ρ.matrix a b
  have ht : (∑ e, σ.matrix e e) = 1 := σ.trace_one
  rw [← Finset.mul_sum, ht, mul_one]

namespace LegalSchedule
variable {order : P ≃ Fin n}

theorem state_physical_marginal (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) :
    (S.state ρ t).marginalRight = ρ.marginalRight.encode (S.cumulative t)
      (S.cumulative_isClifford t).1 := by
  apply density_ext
  change partialTraceRight ((S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) (Basis E))) *
    ρ.matrix * (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))ᴴ) = _
  rw [partialTraceRight_local_isometry _ (1 : CMatrix (Basis E) (Basis E)) (by simp [IsEncoding])]
  rfl

/-- At complete emission the observed system is exactly the entire physical
system. Entropy is returned to the initial physical reduced density; no endpoint
entropy or reference spectrum is supplied to this theorem. -/
theorem entropy_terminal (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) :
    S.entropy ρ n = renyiTwoBits ρ.marginalRight := by
  rw [S.entropy_of_le ρ n le_rfl]
  have h := renyiTwoBits_reindex ((S.atCut ρ n).marginalRight)
    (wireBasisEquiv (terminalRadiation order))
  unfold atCut at h
  rw [terminal_radiation_density, S.state_physical_marginal, renyiTwoBits_encode] at h
  exact h.symm

end LegalSchedule
end SixBirdsBH.Evaporation
