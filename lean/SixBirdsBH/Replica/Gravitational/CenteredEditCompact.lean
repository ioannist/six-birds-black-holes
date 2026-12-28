import SixBirdsBH.Replica.Gravitational.CenteredEditUniform
import SixBirdsBH.Replica.Gravitational.CenteredEditFingerprint

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {s : Setup} {I U : Type*} {F G : U → I → RV} {K : U → I → I → ℂ}

def CompactData (s : Setup) (F : U → I → RV) (n : ℕ → ℕ) (K : U → I → I → ℂ) : Prop :=
  (∀ i, ∃ B, ∀ t, ‖K t i i‖ ≤ B) ∧
  ∀ i j, TendstoUniformly (fun k t => cov s (F t i) (F t j) (n k))
    (fun t => K t i j) atTop

theorem CompactData.test (h : CompactData s F n K) (u : ℕ → U) (i j : I) :
    Tendsto (fun k => cov s (path F u i) (path F u j) (n k) - K (u (n k)) i j)
      atTop (𝓝 0) :=
  (uniformly (J:=fun d t => cov s (F t i) (F t j) d) (n:=n)
    (b:=fun t => K t i j)).mp (h.2 i j) u

theorem CompactData.bound (h : CompactData s F n K) (u : ℕ → U) (i : I) :
    ∃ B, ∀ j, (∫ w, ‖center (μ s (n j)) (path F u i (n j)) w‖^2 ∂μ s (n j)) ≤ B := by
  obtain ⟨A,hA⟩ := h.1 i
  obtain ⟨B,hB⟩ := (h.test u i i).norm.bddAbove_range
  refine ⟨B+A,fun j => ?_⟩
  have he : ‖cov s (path F u i) (path F u i) (n j)‖ ≤ B+A := by
    refine le_trans (norm_le_norm_sub_add _ (K (u (n j)) i i)) ?_
    exact add_le_add (hB ⟨j,rfl⟩) (hA _)
  rw [gram_self,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg (fun _ => sq_nonneg _))] at he
  exact he

theorem CompactData.transport (h : CompactData s F n K)
    (hx : ∀ u i, Link s (path F u i) (path G u i))
    (hn : Tendsto n atTop atTop) (hd : ∀ i, 2 ≤ n i) :
    CompactData s G n K := by
  refine ⟨h.1,fun i j => (uniformly (J:=fun d t => cov s (G t i) (G t j) d)
    (n:=n) (b:=fun t => K t i j)).mpr ?_⟩
  intro u
  have ht := ((hx u i).pair_bounded (hx u j) hn hd (h.bound u i) (h.bound u j)).add
    (h.test u i j)
  simp only [sub_add_sub_cancel,zero_add] at ht
  exact ht

theorem compact_iff (hx : ∀ u i, Link s (path F u i) (path G u i))
    (hn : Tendsto n atTop atTop) (hd : ∀ i, 2 ≤ n i) :
    CompactData s F n K ↔ CompactData s G n K :=
  ⟨fun h => h.transport hx hn hd,fun h => h.transport (fun u i => (hx u i).reverse) hn hd⟩

#print axioms CompactData
#print axioms CompactData.test
#print axioms CompactData.bound
#print axioms CompactData.transport
#print axioms compact_iff
end SixBirdsBH.Replica.Gravitational.CenteredEdit
