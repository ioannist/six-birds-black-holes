import SixBirdsBH.Closure.Smoothness.JTEvenCell
import SixBirdsBH.Closure.Smoothness.JTWarmCut
import SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open Sectors
variable {e : Occ Unit → G}
variable {basis0 : Full Unit R → G} (h : Orthonormal ℂ basis0)
variable {σ : Density (Side Unit R)}
variable {μ : Tests Unit G →ₗ[ℂ] ℂ}
open ThreeRealizations PhysicalRealizationGeometry

/-- The block test in NormalFluxCompletedMemory, generalized
from one private block size to every finite reference. -/
theorem cp_blocks {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (C : Bit →CP A)
    (Y : Matrix ((I) × Qubit) ((I) × Qubit) ℂ)
    (hY : Y.PosSemidef) (v : I → A) :
    0 ≤ ∑ p : I, ∑ q : I,
      star (v p) * C (CStarMatrix.ofMatrix (fun a b => Y (p,a) (q,b))) * v q := by
  let block (X : Matrix ((I) × Qubit) ((I) × Qubit) ℂ) :
      CStarMatrix (I) (I) Bit :=
    CStarMatrix.ofMatrix fun p q => CStarMatrix.ofMatrix fun a b => X (p,a) (q,b)
  have hblock : 0 ≤ block Y := by
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
    have h : block Y = star (block S) * block S := by
      apply CStarMatrix.ext
      intro p q
      apply CStarMatrix.ext
      intro a b
      rw [CStarMatrix.mul_apply]
      let at₂ : Bit →+ ℂ := ⟨⟨fun T => T a b,rfl⟩,fun _ _ => rfl⟩
      rw [show ∀ (T : I → Bit), (∑ i, T i) a b = ∑ i, T i a b from
        fun T => map_sum at₂ T Finset.univ]
      change Y (p,a) (q,b) = ∑ r : I, ∑ t : Qubit,
        star (S (r,t) (p,a)) * S (r,t) (q,b)
      rw [hS, Matrix.mul_apply, Fintype.sum_prod_type]
      rfl
    rw [h]
    exact star_mul_self_nonneg _
  let H := (block Y).map C
  have hH : 0 ≤ H := C.map_cstarMatrix_nonneg _ hblock
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH
  have hEntry (p q : I) :
      C (CStarMatrix.ofMatrix (fun a b => Y (p,a) (q,b))) = ∑ r, star (S r p) * S r q := by
    exact congrArg (fun (Z : CStarMatrix (I) (I) A) => Z p q) hS
  let w (r : I) := ∑ q, S r q * v q
  calc
    0 ≤ ∑ r, star (w r) * w r := Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
    _ = _ := by
      simp_rw [hEntry, w, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]


def liftDecoder (C : Bit →CP A) := C.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap

theorem respects_star (C : Bit →CP A) (X : Mat Qubit) :
    liftDecoder C (star X) = star (liftDecoder C X) := by
  let L : Bit →ₚ[ℂ] A := C
  exact map_star L (CStarMatrix.ofMatrix X)

variable (B : Mat Pair →⋆ₐ[ℂ] A) (ref : Mat Qubit →⋆ₐ[ℂ] A)
    (ω ν : A →ₚ[ℂ] ℂ)
variable {N : ℝ}

/-- The actual local readout is the even logical matrix on both
parity blocks. The score belongs to the same full cut state ω
regardless of which radiation decoder is called later. -/
theorem acquired
    (p : Passage G H K N σ (originalState basis0 σ) (fun u => (μ u).re))
    (f r : Word Unit)
    (hν : Exhaust (localBit B) ref bitRead ν h μ f r)
    (g : Price (fun x => (ν x).re) (fun x => (ω x).re) (margin N/2)) :
    1 - (2*price + 8*margin N) ≤ cstarHeldMemoryBellOverlap ω (B.comp physical) ref := by
  have he := observed (localBit B) ref bitRead ν h μ f r hν
  have hu : 1 - 2*price ≤ score (localBit B) ref bitRead ν := by
    refine ge_of_tendsto' he fun n => ?_
    linarith [at_every_cut h p f r n]
  change 1 - _ ≤ score (localBit B) ref bitRead ω
  let T := test (localBit B) ref bitRead
  have hb : ‖(8:ℂ)⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul]
    norm_num
    unfold T
    linarith [test_bound (localBit B) ref bitRead unital]
  specialize g _ hb
  dsimp only [T] at g
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
  norm_num [Complex.mul_re,Complex.inv_re,Complex.inv_im] at g
  unfold score at *
  linarith

theorem budget : 2*price + 8*margin N < 1 / 64000 := by
  have hh := (settings N).2.1
  unfold price at *
  linarith

/-- C ranges over the entire postcollector algebra represented
in the joint state, including any commuting correlated waste. -/
theorem common
    (p : Passage G H K N σ (originalState basis0 σ) (fun u => (μ u).re))
    (f r : Word Unit)
    (hν : Exhaust (localBit B) ref bitRead ν h μ f r)
    (g : Price (fun x => (ν x).re) (fun x => (ω x).re) (margin N/2))
    (hω : ω 1 = 1) (hBR : ∀ X Y, Commute (B X) (ref Y))
    (region : Set A)
    (locality : ∀ X y, Commute parity X → y ∈ region → Commute (B X) y)
    (outside : ∀ X y, y ∈ region → Commute (ref X) y)
    (M pH : ℝ) (hm : 0 < M) :
    63999/64000 ≤ cstarHeldMemoryBellOverlap ω (B.comp physical) ref ∧
    ∀ C : Bit →CP A, C 1 = 1 → (∀ y, C y ∈ region) →
    ((34 : ℝ)/25 < 69/50 ∧ (69:ℝ)/50 - 34/25 = 1/50) ∧
    (∀ q ∈ Set.Icc (pH+5*M) (pH+(51/10:ℝ)*M),
      (3:ℝ)/50 < 2977/28000 ∧
      (2977:ℝ)/28000 < jtSigmaCut (69/50) pH M q ∧
      jtSigmaCut (69/50) pH M q < 43/300 ∧
      (43:ℝ)/300 < Real.pi/2 ∧
      jtPNull (69/50) pH M q < 457/300 ∧
      (7:ℝ)/150 < Real.pi/2 - jtPNull (69/50) pH M q) ∧
    ((69:ℝ)/50+547/6050 < jtTauF) ∧
    (63999/64000 ≤ cstarHeldMemoryBellOverlap ω (B.comp physical) ref ∧
      cstarDecoderBellOverlap ω ref (liftDecoder C) ≤ 32001/64000) := by
  have ha := acquired h B ref ω ν p f r hν g
  refine ⟨by linarith [budget (N:=N)],fun C hC hc => ?_⟩
  apply realization2_jt_strip_chronology_and_monogamy M pH hm ω hω (B.comp physical) ref
    (fun X Y => hBR _ _) (liftDecoder C) hC (respects_star C)
    (fun X Y => locality _ _ (even X) (hc (CStarMatrix.ofMatrix Y)))
    (fun X Y => outside X _ (hc (CStarMatrix.ofMatrix Y)))
    (cp_blocks C) 0 (2*price) (8*margin N) 0
  · linarith [budget (N:=N)]
  · linarith

#print axioms cp_blocks
#print axioms liftDecoder
#print axioms respects_star
#print axioms acquired
#print axioms budget
#print axioms common
end SixBirdsBH.Closure.Smoothness.JTCollector
