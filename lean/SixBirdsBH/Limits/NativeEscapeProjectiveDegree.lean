import SixBirdsBH.Limits.NativeEscapeRealification
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Projective degree in the Becker–Breuillard §3 embedding is counted by
generic complementary linear intersections, component by component. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeProjectiveDegree
open NativeCutPolynomials NativeEscapeGeometry NativeEscapeRealification MvPolynomial

abbrev BBIndex (ι : Type*) := (ι ⊕ ι) ⊕ Unit
abbrev HomogeneousCoordinates (ι : Type*) := Option (BBIndex ι × BBIndex ι)
abbrev ProjectivePoint (ι : Type*) := Projectivization ℂ (HomogeneousCoordinates ι → ℂ)
abbrev HomogeneousPoly (ι : Type*) := MvPolynomial (HomogeneousCoordinates ι) ℂ

/-- The projective point `[1:diag(realification(x,y),1)]`. -/
def bbPoint {ι : Type*} (z : Variables ι → ℂ) : ProjectivePoint ι :=
  Projectivization.mk ℂ (fun v => match v with
    | none => 1
    | some (i,j) => bbAffine (block (fun a b => z (a,b,false)) (fun a b => z (a,b,true))) i j)
    (fun h => one_ne_zero (congrFun h none))

def projectiveZeros {ι : Type*} (F : Set (HomogeneousPoly ι)) : Set (ProjectivePoint ι) :=
  {w | ∀ v (hv : v ≠ 0), Projectivization.mk ℂ v hv = w → ∀ p ∈ F, eval v p = 0}

def ProjectivelyClosed {ι : Type*} (S : Set (ProjectivePoint ι)) : Prop :=
  ∃ F : Set (HomogeneousPoly ι), (∀ p ∈ F, ∃ d, p.IsHomogeneous d) ∧ S = projectiveZeros F

def projectiveClosure {ι : Type*} (V : Set (Variables ι → ℂ)) : Set (ProjectivePoint ι) :=
  projectiveZeros {p | (∃ d, p.IsHomogeneous d) ∧ bbPoint '' V ⊆ projectiveZeros {p}}

def IrreducibleClosed {ι : Type*} (S : Set (ProjectivePoint ι)) : Prop :=
  S.Nonempty ∧ ProjectivelyClosed S ∧ ∀ A B, ProjectivelyClosed A → ProjectivelyClosed B →
    S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

def component {ι : Type*} (S A : Set (ProjectivePoint ι)) : Prop :=
  IrreducibleClosed A ∧ A ⊆ S ∧ ∀ B, IrreducibleClosed B → A ⊆ B → B ⊆ S → B = A

def linearSlice {ι : Type*} [Fintype ι] {r : ℕ}
    (c : Fin r × HomogeneousCoordinates ι → ℂ) : Set (ProjectivePoint ι) :=
  {w | ∀ v (hv : v ≠ 0), Projectivization.mk ℂ v hv = w →
    ∀ i : Fin r, ∑ j, c (i,j) * v j = 0}

/-- A nonempty principal open of coefficient arrays cuts the component by
the required number of independent linear equations, with constant count. -/
def GenericSliceCard {ι : Type*} [Fintype ι] (A : Set (ProjectivePoint ι)) (r n : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin r × HomogeneousCoordinates ι) ℂ, p ≠ 0 ∧
    ∀ c, eval c p ≠ 0 →
      LinearIndependent ℂ (fun (i : Fin r) j => c (i,j)) ∧
      (A ∩ linearSlice c).Finite ∧ (A ∩ linearSlice c).ncard = n

def HasProjectiveDegree {ι : Type*} [Fintype ι] (V : Set (Variables ι → ℂ)) (d : ℕ) : Prop := by
  classical
  exact ∃ parts : Finset (Set (ProjectivePoint ι)),
    (∀ A, A ∈ parts ↔ component (projectiveClosure V) A) ∧
    ∃ counts : Set (ProjectivePoint ι) → ℕ,
      (∀ A ∈ parts, GenericSliceCard A (affineDimension (bbPoint ⁻¹' A)) (counts A)) ∧
      (∑ A ∈ parts, counts A) = d

def AffineClosed {ι : Type*} (V : Set (Variables ι → ℂ)) : Prop :=
  ∃ F : Set (NativeEscapeGeometry.Poly ι), V = {z | ∀ p ∈ F, eval z p = 0}

theorem locus_affineClosed {ι : Type*} [Fintype ι] (qs : List (NativeEscapeGeometry.Poly ι)) :
    AffineClosed (locus qs) := ⟨{p | p ∈ qs}, rfl⟩

/-- Affine Bézout in a linear projective chart, with the geometric degree
convention of BB §3 and the intersection bound of (7.1). The degree-one
linear ambient and the hypersurface degree bound are part of that input. -/
structure AffineBezout (ι : Type*) [Fintype ι] where
  degree : Set (Variables ι → ℂ) → ℕ
  geometric : ∀ V, AffineClosed V → HasProjectiveDegree V (degree V)
  space : degree Set.univ = 1
  hypersurface : ∀ q : NativeEscapeGeometry.Poly ι,
    degree {z | eval z q = 0} ≤ max 1 q.totalDegree
  intersection : ∀ V W, AffineClosed V → AffineClosed W →
    degree (V ∩ W) ≤ degree V * degree W

theorem AffineBezout.cut {ι : Type*} [Fintype ι] (geometry : AffineBezout ι)
    (qs : List (NativeEscapeGeometry.Poly ι)) (q : NativeEscapeGeometry.Poly ι) :
    geometry.degree (locus (q :: qs)) ≤ max 1 q.totalDegree * geometry.degree (locus qs) := by
  have h : locus (q :: qs) = {z | eval z q = 0} ∩ locus qs := by
    ext z
    simp [locus, List.mem_cons, forall_eq_or_imp]
  rw [h]
  refine (geometry.intersection _ _ ⟨{q}, ?_⟩ (locus_affineClosed qs)).trans
    (Nat.mul_le_mul_right _ (geometry.hypersurface q))
  ext z
  simp

/-- The coefficient and prefactor bounds concern the very same quartic
locus and the projective closure used by the theorem. -/
theorem quartic_complexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (geometry : AffineBezout ι) (hD : 2 ≤ Fintype.card ι)
    (p : NativeCutPolynomials.Polynomial ι) (hp : p.totalDegree ≤ 4) :
    let pairs := (Finset.univ : Finset (ι × ι)).toList
    let V := locus (MvPolynomial.map Complex.ofRealHom p :: detEquation ::
      pairs.map (fun ij => gramEquation ij.1 ij.2))
    HasProjectiveDegree V (geometry.degree V) ∧
    Real.sqrt (1 + (affineDimension V : ℝ)) * (geometry.degree V : ℝ) ≤
      4*(Fintype.card ι : ℝ)^(2*(Fintype.card ι)^2+1) := by
  intro pairs V
  refine ⟨geometry.geometric _ (locus_affineClosed _), ?_⟩
  apply small_degree_complexity hD (affineDimension_cap V)
  exact quartic_locus_bound geometry.degree geometry.space.le geometry.cut (by omega) p hp

#print axioms quartic_complexity

end SixBirdsBH.Limits.NativeEscapeProjectiveDegree
