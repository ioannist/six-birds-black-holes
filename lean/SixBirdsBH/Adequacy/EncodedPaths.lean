import SixBirdsBH.Adequacy.PhysicalTangent
import SixBirdsBH.Adequacy.PositiveBase

noncomputable section
open scoped Matrix ComplexOrder
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Every concrete encoded direction is a genuine two-sided affine density
perturbation at every positive-definite logical base, through the original
formation-averaged physical preparation and the same schedule. -/
theorem encoded_direction_density_path (S : LegalSchedule order) (c : EvaporationClock n)
    (τ : Density (Basis D)) (hτ : τ.matrix.PosDef) (x : EncodedDirections S c) :
    ∃ ε : ℝ,0<ε ∧ ∀ s : ℝ,|s|<ε → ∃ ρ : Density (Basis (ClassicalWires D F Z)),
      ρ.matrix=(encodedBase S c τ).matrix+s • HS.toMatrix x.val.val := by
  obtain ⟨v,rfl⟩ := (encodingEquiv S c).surjective x
  obtain ⟨ε,hε,hpath⟩ := positive_base_perturbation τ hτ v
  refine ⟨ε,hε,?_⟩
  intro s hs
  let σ : Density (Basis D) := ⟨τ.matrix+s • HS.toMatrix v.val,(hpath s hs).1,(hpath s hs).2⟩
  refine ⟨(physicalEncodingChannel S c.val).apply σ,?_⟩
  change krausMap (physicalEncodingChannel S c.val).op (τ.matrix+s • HS.toMatrix v.val)=
    krausMap (physicalEncodingChannel S c.val).op τ.matrix+
      s • krausMap (physicalEncodingChannel S c.val).op (HS.toMatrix v.val)
  rw [krausMap_add]
  congr 1
  simpa only [Complex.coe_smul] using krausMap_smul (physicalEncodingChannel S c.val).op (s : ℂ) (HS.toMatrix v.val)

/-- The probe returns the actual selected density along those same paths.
This finite affine identity supplies the physical tangent interpretation. -/
theorem access_density_path (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (τ : Density (Basis D)) (hτ : τ.matrix.PosDef)
    (v : HS.TracelessSpace (Basis D)) :
    ∃ ε : ℝ,0<ε ∧ ∀ s : ℝ,|s|<ε → ∃ ρ : Density (Basis (Selected (accessSet (order:=order) c J))),
      ρ.matrix=((accessEncodingChannel S c J).apply τ).matrix+
        s • HS.toMatrix (accessProbe S c J (encodingEquiv S c v)).val := by
  obtain ⟨ε,hε,hpath⟩ := positive_base_perturbation τ hτ v
  refine ⟨ε,hε,?_⟩
  intro s hs
  let σ : Density (Basis D) := ⟨τ.matrix+s • HS.toMatrix v.val,(hpath s hs).1,(hpath s hs).2⟩
  refine ⟨(accessEncodingChannel S c J).apply σ,?_⟩
  rw [accessProbe_encoded]
  change krausMap (accessEncodingChannel S c J).op (τ.matrix+s • HS.toMatrix v.val)=
    krausMap (accessEncodingChannel S c J).op τ.matrix+
      s • krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val)
  rw [krausMap_add]
  congr 1
  simpa only [Complex.coe_smul] using krausMap_smul (accessEncodingChannel S c J).op (s : ℂ) (HS.toMatrix v.val)

end SixBirdsBH.Adequacy
