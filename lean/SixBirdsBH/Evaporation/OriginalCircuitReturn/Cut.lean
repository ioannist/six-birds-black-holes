import SixBirdsBH.Evaporation.CanonicalPreparation.Return
import SixBirdsBH.Evaporation.ScheduleEmission

/-! The full original schedule cut, not merely a statistic on packed bits.
Both observed and discarded wire equivalences are constructed from the actual
physical/environment chart and derived mask. No diagram or marginal criterion
is supplied as an input. Arbitrary correlated input densities are retained.
-/
noncomputable section
namespace SixBirdsBH.Evaporation.OriginalCircuitReturn
open SixBirdsBH.Evaporation SixBirdsBH.Certificates SixBirdsQGGR
open SixBirdsBH.Evaporation.CanonicalPreparation
open scoped Matrix Kronecker

variable {n e N : ℕ} (order : Fin n ≃ Fin n) (t : ℕ) (h : n+e=N)

def emitted : (Fin n ⊕ Fin e) → Prop :=
  Sum.elim (fun q => (order q).val < t) (fun _ => False)

def originalRadiationSubtype : Radiation order t ≃ {w : Fin n ⊕ Fin e // emitted order t w} where
  toFun q := ⟨.inl q.val,q.property⟩
  invFun q := match q with
    | ⟨.inl p,hp⟩ => ⟨p,hp⟩
    | ⟨.inr _,hp⟩ => False.elim hp
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨p,hp⟩
    cases p with
    | inl p => rfl
    | inr p => exact False.elim hp

def originalComplementSubtype : (Hole order t ⊕ Fin e) ≃ {w : Fin n ⊕ Fin e // ¬emitted order t w} where
  toFun
    | .inl q => ⟨.inl q.val,Nat.not_lt.mpr q.property⟩
    | .inr q => ⟨.inr q,fun hf => hf⟩
  invFun q := match q with
    | ⟨.inl p,hp⟩ => .inl ⟨p,Nat.not_lt.mp hp⟩
    | ⟨.inr p,_⟩ => .inr p
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with ⟨p,hp⟩; cases p <;> rfl

theorem emitted_iff_numeric (w : Fin n ⊕ Fin e) :
    emitted order t w ↔
      (radiationMask order t).testBit (physicalEnvironmentChart n e N h w).val = true := by
  cases w with
  | inl q =>
    change (order q).val<t ↔ (radiationMask order t).testBit q.val=true
    rw [radiationMask_bits]
    simp
  | inr q =>
    change False ↔ (radiationMask order t).testBit (n+q.val)=true
    rw [radiationMask_environment order t (n+q.val) (by omega)]
    simp

def radiationEquiv : Radiation order t ≃ RadiationWires N (radiationMask order t) :=
  (originalRadiationSubtype (e:=e) order t).trans
    ((physicalEnvironmentChart n e N h).subtypeEquiv (emitted_iff_numeric order t h))

def complementEquiv : (Hole order t ⊕ Fin e) ≃ ComplementWires N (radiationMask order t) :=
  (originalComplementSubtype (e:=e) order t).trans
    ((physicalEnvironmentChart n e N h).subtypeEquiv (fun w => not_congr (emitted_iff_numeric order t h w)))

/-- Every wire, including every discarded Ref/E_F coordinate, follows the
actual original cut. This is stronger than matching observed dimension. -/
theorem wire_cut_diagram :
    (physicalEnvironmentChart n e N h).trans (physicalOrder N (radiationMask order t)).symm =
      (scheduleCut (E:=Fin e) order t).trans
        (Equiv.sumCongr (radiationEquiv order t h) (complementEquiv order t h)) := by
  apply Equiv.ext
  intro w
  cases w with
  | inl q =>
    by_cases hq : (order q).val<t
    · have hm : (radiationMask order t).testBit (physicalEnvironmentChart n e N h (.inl q)).val=true :=
        (emitted_iff_numeric order t h (.inl q)).mp hq
      simp [Equiv.trans_apply,physicalOrder,Equiv.sumCompl,scheduleCut,physicalCut,hq,hm,
        radiationEquiv,complementEquiv,originalRadiationSubtype,originalComplementSubtype,
        Equiv.subtypeEquiv]
    · have hm : ¬(radiationMask order t).testBit (physicalEnvironmentChart n e N h (.inl q)).val=true := by
        intro hx; exact hq ((emitted_iff_numeric order t h (.inl q)).mpr hx)
      simp [Equiv.trans_apply,physicalOrder,Equiv.sumCompl,scheduleCut,physicalCut,hq,hm,
        radiationEquiv,complementEquiv,originalRadiationSubtype,originalComplementSubtype,
        Equiv.subtypeEquiv]
  | inr q =>
    have hm : ¬(radiationMask order t).testBit (physicalEnvironmentChart n e N h (.inr q)).val=true := by
      intro hx
      exact (emitted_iff_numeric order t h (.inr q)).mpr hx
    simp [Equiv.trans_apply,physicalOrder,Equiv.sumCompl,scheduleCut,hm,
      radiationEquiv,complementEquiv,originalRadiationSubtype,originalComplementSubtype,
      Equiv.subtypeEquiv]

/-- Generic basis functor law; its applicability is paid above by the
constructed wire diagram, rather than assumed of the original schedule. -/
theorem basis_of_wire_diagram {W V R B R' B' : Type*}
    (f : W ≃ V) (c : W ≃ R ⊕ B) (d : V ≃ R' ⊕ B')
    (r : R ≃ R') (b : B ≃ B') (hc : f.trans d = c.trans (Equiv.sumCongr r b)) :
    (wireBasisEquiv f).trans (cutBasisEquiv d) =
      (cutBasisEquiv c).trans (Equiv.prodCongr (wireBasisEquiv r) (wireBasisEquiv b)) := by
  change (wireBasisEquiv (f.trans d)).trans (sumBasisEquiv R' B') = _
  rw [hc]
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q <;> rfl

def complementBasis : (Basis (Hole order t) × Basis (Fin e)) ≃
    Basis (ComplementWires N (radiationMask order t)) :=
  (sumBasisEquiv (Hole order t) (Fin e)).symm.trans (wireBasisEquiv (complementEquiv order t h))

theorem basis_cut_diagram :
    (sumBasisEquiv (Fin n) (Fin e)).symm.trans
      ((wireBasisEquiv (physicalEnvironmentChart n e N h)).trans
        (cutBasisEquiv (physicalOrder N (radiationMask order t)).symm)) =
      (LegalSchedule.chart (E:=Fin e) order t).trans
        (Equiv.prodCongr (wireBasisEquiv (radiationEquiv order t h)) (complementBasis order t h)) := by
  rw [basis_of_wire_diagram _ _ _ _ _ (wire_cut_diagram order t h),
    ← Equiv.trans_assoc,product_schedule_cut]
  rfl

/-- Actual original schedule input with all correlations retained. -/
def productSource (σ : Density (Basis (Fin N))) : Density (Basis (Fin n) × Basis (Fin e)) :=
  (σ.reindex (wireBasisEquiv (physicalEnvironmentChart n e N h)).symm).reindex
    (sumBasisEquiv (Fin n) (Fin e))

/-- Full actual source/cut density diagram, before the complement trace. -/
theorem numeric_cut_density (S : LegalSchedule order) (σ : Density (Basis (Fin N))) :
    evolvedAtCut (physicalOrder N (radiationMask order t)).symm
      (legalPrefix S t (show n≤N by omega)) σ =
      (S.atCut (productSource (e:=e) h σ) t).reindex
        (Equiv.prodCongr (wireBasisEquiv (radiationEquiv order t h)) (complementBasis order t h)) := by
  unfold evolvedAtCut
  rw [legalPrefix_state (e:=e) S t h σ,density_reindex_trans,Equiv.trans_assoc,basis_cut_diagram,
    ← density_reindex_trans]
  rfl

/-- Explicit original radiation marginal, up to its proved wire bijection. -/
theorem numeric_radiation_density (S : LegalSchedule order) (σ : Density (Basis (Fin N))) :
    (evolvedAtCut (physicalOrder N (radiationMask order t)).symm
      (legalPrefix S t (show n≤N by omega)) σ).marginalRight =
      ((S.atCut (productSource (e:=e) h σ) t).marginalRight).reindex
        (wireBasisEquiv (radiationEquiv order t h)) := by
  rw [numeric_cut_density (e:=e) order t h S σ,density_marginal_reindex_prod]

#print axioms emitted_iff_numeric
#print axioms wire_cut_diagram
#print axioms basis_cut_diagram
#print axioms numeric_cut_density
#print axioms numeric_radiation_density
end SixBirdsBH.Evaporation.OriginalCircuitReturn
