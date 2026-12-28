import SixBirdsBH.Replica.Gravitational.DarkJumpRows

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.DarkKernel
open Matrix Finset
open scoped Matrix BigOperators
set_option maxHeartbeats 360000

variable {I : Type*} [Fintype I] (E : I → ℝ) (B : Matrix I I ℂ)

variable {q g Ω : ℝ}

theorem kernel_test (hq : 0 < q) (hq' : q < 1) (hg : 0 < g) (hΩ : 0 < Ω) (x : I → ℂ) :
    bohrEmissionRate E (selectedBohrCoupling q B) g Ω *ᵥ x = 0 ↔
      ∀ e : Levels E, lower E B e *ᵥ restrictTo E e x = 0 := by
  rw [collective]
  constructor
  · intro hn e
    ext j
    by_cases hj : E j < e.val
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp e.property
      let ω : EmissionFrequency E := ⟨e.val - E j,mem_emission_frequencies.mpr
        ⟨sub_pos.mpr hj,i,j,by rw [he]⟩⟩
      have hh := congrFun (hn ω) j
      rw [row E B q g Ω x e j ω rfl,Pi.zero_apply,mul_eq_zero] at hh
      exact hh.resolve_left (factor_ne hq hq' hg hΩ (sub_pos.mpr hj))
    · simp [Matrix.mulVec,dotProduct,lower,hj]
  · intro hn ω
    ext j
    by_cases hj : ∃ i, E i - E j = ω.val
    · obtain ⟨i,hi⟩ := hj
      rw [row E B q g Ω x (atLevel E i) j ω hi,hn]
      simp
    · push Not at hj
      simp [Matrix.mulVec,dotProduct,bohrEmissionOperator,hj]

def glue (v : ∀ e : Levels E, Fiber E e → ℂ) (i : I) :=
  v (atLevel E i) ⟨i,rfl⟩

theorem glued (v : ∀ e : Levels E, Fiber E e → ℂ) (e : Levels E) :
    restrictTo E e (glue E v) = v e := by
  funext i
  have he : atLevel E i.val = e := Subtype.ext i.property
  obtain ⟨j,hj⟩ := i
  dsimp only at he
  subst e
  rfl

abbrev Coupled (q g Ω : ℝ) :=
  LinearMap.ker (bohrEmissionRate E (selectedBohrCoupling q B) g Ω).mulVecLin

abbrev DarkAt (e : Levels E) := LinearMap.ker (lower E B e).mulVecLin

/-- Block splitting of the actual kernel. No simplicity hypothesis. -/
def blocks (hq : 0 < q) (hq' : q < 1) (hg : 0 < g) (hΩ : 0 < Ω) :
    Coupled E B q g Ω ≃ₗ[ℂ] (∀ e : Levels E, DarkAt E B e) where
  toFun x e := ⟨restrictTo E e x.val,(kernel_test E B hq hq' hg hΩ x.val).mp x.property e⟩
  invFun v := ⟨glue E (fun e => (v e).val),by
    apply (kernel_test E B hq hq' hg hΩ _).mpr
    intro e
    rw [glued]
    exact (v e).property⟩
  left_inv x := by rfl
  right_inv v := by
    funext e
    apply Subtype.ext
    exact glued E (fun e => (v e).val) e
  map_add' x y := by rfl
  map_smul' c x := by rfl

theorem dimension (hq : 0 < q) (hq' : q < 1) (hg : 0 < g) (hΩ : 0 < Ω) :
    Module.finrank ℂ (Coupled E B q g Ω) =
      ∑ e : Levels E, (Fintype.card (Fiber E e) - (lower E B e).rank) := by
  rw [(blocks E B hq hq' hg hΩ).finrank_eq,Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro e _
  have hu := (lower E B e).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hu
  exact (Nat.sub_eq_of_eq_add' hu.symm).symm

#print axioms kernel_test
#print axioms glued
#print axioms blocks
#print axioms dimension
end SixBirdsBH.Replica.Gravitational.DarkKernel
