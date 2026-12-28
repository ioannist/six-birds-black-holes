import SixBirdsBH.Limits.NativeEscapeRealDensity
import SixBirdsBH.Limits.NativeEscapeProjectiveDegree
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Becker–Breuillard, arXiv:2512.15364v1, Theorem 1.3, (1.2) and §3.
The real local field version uses arbitrary real matrix dimension, groups,
closed algebraic loci and independent laws. The groups are given in linear
coordinates with determinant one. Geometric irreducibility and a finite
solvable radical suffice for the connected semisimple hypothesis.

No assertion about a native probability or a special unitary group occurs
in the imported law. The predicates below describe its input objects.
The normalization of the positive parameter ε' is Corollary 1.2. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeSource
open MvPolynomial MeasureTheory ProbabilityTheory NativeEscapeCurves

variable {J d G R : Type} [Fintype J] [Fintype d] [DecidableEq d]

def ClosedSet (V : Set (J → ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial J ℂ), V = {z | ∀ p ∈ F, eval z p = 0}

def dimension (V : Set (J → ℂ)) : ℕ :=
  ((ringKrullDim ((MvPolynomial J ℂ) ⧸ vanishingIdeal ℂ V)).unbotD 0).toNat

/- The degree definition is in an arbitrary homogeneous coordinate frame.
Each component is counted at its own dimension. -/
abbrev Pt (I : Type) := Projectivization ℂ (I → ℂ)
variable {I : Type}

def zeros (F : Set (MvPolynomial I ℂ)) : Set (Pt I) :=
  {w | ∀ v (hv : v ≠ 0), Projectivization.mk ℂ v hv = w → ∀ p ∈ F, eval v p = 0}

def ClosedProjective (S : Set (Pt I)) : Prop :=
  ∃ F : Set (MvPolynomial I ℂ), (∀ p ∈ F, ∃ r, p.IsHomogeneous r) ∧ S = zeros F

def close (S : Set (Pt I)) : Set (Pt I) :=
  zeros {p | (∃ r, p.IsHomogeneous r) ∧ S ⊆ zeros {p}}

def Irreducible (S : Set (Pt I)) : Prop :=
  S.Nonempty ∧ ClosedProjective S ∧ ∀ A B, ClosedProjective A → ClosedProjective B →
    S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

def Component (S A : Set (Pt I)) : Prop :=
  Irreducible A ∧ A ⊆ S ∧ ∀ B, Irreducible B → A ⊆ B → B ⊆ S → B = A

def slice [Fintype I] {r : ℕ} (c : Fin r × I → ℂ) : Set (Pt I) :=
  {w | ∀ v (hv : v ≠ 0), Projectivization.mk ℂ v hv = w →
    ∀ i : Fin r, ∑ j, c (i,j) * v j = 0}

def Count [Fintype I] (A : Set (Pt I)) (r n : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin r × I) ℂ, p ≠ 0 ∧
    ∀ c, eval c p ≠ 0 →
      LinearIndependent ℂ (fun (i : Fin r) j => c (i,j)) ∧
      (A ∩ slice c).Finite ∧ (A ∩ slice c).ncard = n

def Degree [Fintype I] (e : (J → ℂ) → Pt I) (V : Set (J → ℂ)) (n : ℕ) : Prop := by
  classical
  exact ∃ parts : Finset (Set (Pt I)),
    (∀ A, A ∈ parts ↔ Component (close (e '' V)) A) ∧
    ∃ counts : Set (Pt I) → ℕ,
      (∀ A ∈ parts, Count A (dimension (e ⁻¹' A)) (counts A)) ∧
      (∑ A ∈ parts, counts A) = n

abbrev Coordinates (d : Type) := Option ((d ⊕ Unit) × (d ⊕ Unit))

/-- The extra diagonal coordinate of the §3 chart is 1 on SL. -/
def frame (E : (J → ℂ) →ₗ[ℂ] Matrix d d ℂ) (z : J → ℂ) : Pt (Coordinates d) :=
  Projectivization.mk ℂ (fun v => match v with
    | none => 1
    | some (i,j) => Matrix.fromBlocks (E z) 0 0 (1 : Matrix Unit Unit ℂ) i j)
    (fun h => one_ne_zero (congrFun h none))

def realLocus (x : R → J → ℝ) (F : Set (MvPolynomial J ℝ)) : Set R :=
  {u | ∀ p ∈ F, eval (x u) p = 0}

def Locus (x : R → J → ℝ) (V : Set (J → ℂ)) (Y : Set R) (A : Set (J → ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial J ℝ), Y = realLocus x F ∧
    A = V ∩ {z | ∀ p ∈ F, eval z (MvPolynomial.map Complex.ofRealHom p) = 0}

variable [Group R] [Group G]

/-- Every closed real subgroup coset in the algebraic category, with
translation on the same side as in Theorem 1.3. -/
def defect {Ω : Type} [MeasurableSpace Ω] (x : R → J → ℝ) (μ : Measure Ω) (X : Ω → R) : ℝ :=
  1 - sSup {p | ∃ H : Subgroup R, H ≠ ⊤ ∧ (∃ F, (H : Set R) = realLocus x F) ∧
    ∃ g : R, μ.real {ω | X ω ∈ (fun h => g * h) '' (H : Set R)} = p}

variable [TopologicalSpace R]

/-- Real matrix group in linear coordinates. The complex point set is
closed algebraic, given over ℝ by the density of its real points. The
linear chart has a linear inverse on its image. The topology on real
points is the coordinate subspace topology. -/
structure Presentation (x : R → J → ℝ) (z : G → J → ℂ)
    (V : Set (J → ℂ)) (E : (J → ℂ) →ₗ[ℂ] Matrix d d ℂ) : Prop where
  faithful : Function.Injective E
  real : ∀ (u : J → ℝ) i j, (E (fun k => (u k : ℂ)) i j).im = 0
  complex_closed : ClosedSet V
  complex_range : Set.range z = V
  complex_injective : Function.Injective z
  complex_det : ∀ g, (E (z g)).det = 1
  complex_mul : ∀ g h, E (z (g*h)) = E (z g) * E (z h)
  complex_one : E (z 1) = 1
  topology : Topology.IsEmbedding x
  real_range : ∀ u : J → ℝ, (fun k => (u k : ℂ)) ∈ V ↔ ∃ r, x r = u
  real_mul : ∀ g h, E (fun k => (x (g*h) k : ℂ)) =
    E (fun k => (x g k : ℂ)) * E (fun k => (x h k : ℂ))
  real_dense : ∀ p : MvPolynomial J ℂ,
    (∀ r, eval (fun k => (x r k : ℂ)) p = 0) → ∀ g, eval (z g) p = 0
  irreducible : NoSplit z
  semisimple : ∀ H : Subgroup G, H.Normal → IsSolvable H → (H : Set G).Finite

/-- Theorem 1.3 at k = ℝ. The positive dimension-only number ε' is
ε_d² / 2 of Corollary 1.2. The group and the random variables are
quantified independently of the locus. -/
def BB13 (d : Type) [Fintype d] [DecidableEq d] (ε' : ℝ) : Prop :=
  ∀ {J G R : Type} [Fintype J] [Group G] [Group R] [TopologicalSpace R]
    (x : R → J → ℝ) (z : G → J → ℂ) (V : Set (J → ℂ)) (E : (J → ℂ) →ₗ[ℂ] Matrix d d ℂ),
    Presentation x z V E →
    ∀ {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace R] [BorelSpace R]
      (μ : ProbabilityMeasure Ω) {L : ℕ} (_ : 0 < L) (X : Fin L → Ω → R),
      (∀ i, Measurable (X i)) → iIndepFun X (μ : Measure Ω) →
      ∀ (Y : Set R) (A : Set (J → ℂ)) (e : ℕ),
        Y ≠ Set.univ → Locus x V Y A → Degree (frame E) A e →
        (μ : Measure Ω).real {ω | (List.ofFn (fun i => X i ω)).prod ∈ Y} ≤
          Real.sqrt (1 + (dimension A : ℝ)) * (e : ℝ) *
            Real.exp (-(ε' / 4^((Fintype.card d)^2)) * ∑ i, defect x (μ : Measure Ω) (X i))

#print axioms BB13
#print axioms Degree

end SixBirdsBH.Limits.NativeEscapeSource
