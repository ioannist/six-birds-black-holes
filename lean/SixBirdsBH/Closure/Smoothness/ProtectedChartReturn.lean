import SixBirdsBH.Closure.Smoothness.ProtectedOscillators
import SixBirdsBH.Closure.Smoothness.ProtectedRecovery

/-! Identification of the finite code in two normal representations.
The holder matrix units commute through the exchange. Its other seed is
constructed by transporting the joint vacuum. The complementary evolution
is the given physical U on that sector, on both slots of every matrix unit. -/
noncomputable section
open scoped Matrix Kronecker InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.ProtectedChartReturn
open SixBirdsQGGR SixBirdsBH.Evaporation ProtectedSlots ProtectedModes ProtectedOscillators

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
variable {F H G : Type} [DecidableEq F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ}

def ann (q p : Rows F H) : Rows F H := fun b i =>
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (q b i + Complex.I • p b i)

def count (q p : Rows F H) : Rows F H := fun b i =>
  (create q p b i).comp (ann q p b i)

omit [DecidableEq F] in
theorem swap_count (U : H →ₗ[ℂ] G) (q p : Rows F H) (q' p' : Rows F G)
    (hq : swapRows U q q') (hp : swapRows U p p') :
    swapRows U (count q p) (count q' p') := by
  intro b i v
  have ha := swap_create U q p q' p' hq hp
  change U (create q p b i (ann q p b i v)) = create q' p' (!b) i (ann q' p' (!b) i (U v))
  rw [ha b i]
  simp only [ann,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,hq b i,hp b i]

theorem reverse {a N : Rows F H} (h : Canonical a N) :
    Canonical (fun b => a (!b)) (fun b => N (!b)) where
  symm b i := h.symm (!b) i
  raise b i d j v := by simpa using h.raise (!b) i (!d) j v
  next b i := h.next (!b) i

variable [Fintype F] {R : Type}

structure Ground (N : Rows F H) (P : Holder → H →ₗ[ℂ] H) (v : R → H) : Prop where
  vacuum : ∀ b i t r, N b i (P t (v r)) = 0
  holder : ∀ t s r u, ⟪P t (v r),P s (v u)⟫_ℂ = if t=s then ⟪v r,v u⟫_ℂ else 0

variable (U : H →ₗ[ℂ] G) (q p : Rows F H) (q' p' : Rows F G)
    (P : Holder → H →ₗ[ℂ] H) (P' : Holder → G →ₗ[ℂ] G) (v : R → H)
    (hU : ∀ u w, ⟪U u,U w⟫_ℂ = ⟪u,w⟫_ℂ)
    (hq : swapRows U q q') (hp : swapRows U p p')
    (hP : ∀ t u, U (P t u) = P' t (U u))
    (hv : Ground (count q p) P v)

omit [Fintype F] in
include hU hq hp hP hv in
theorem transported : Ground (count q' p') P' (U ∘ v) := by
  constructor
  · intro b i t r
    have hh := swap_count U q p q' p' hq hp (!b) i (P t (v r))
    rw [hv.vacuum,map_zero,Bool.not_not,hP] at hh
    exact hh.symm
  · intro t s r u
    simp only [Function.comp_apply,← hP,hU,hv.holder]

def before (x : R × Input F n) :=
  incoming (create q p) (fun t r => P t (v r)) x.2 x.1

def after (y : R × Cut F n) :=
  outgoing (create q' p') (fun t r => P' t (U (v r))) y.2 y.1

include hv in
theorem before_gram (h : Canonical (create q p) (count q p)) (r s : R) (x y : Input F n) :
    ⟪before q p P v (r,x),before q p P v (s,y)⟫_ℂ =
      if x=y then ⟪v r,v s⟫_ℂ else 0 := by
  have he := orthogonal h (raw x).2 (raw y).2 (P x.1 (v r)) (P y.1 (v s))
    (fun b i => hv.vacuum b i _ _) (fun b i => hv.vacuum b i _ _)
  rw [hv.holder] at he
  refine he.trans ?_
  by_cases hx : x=y
  · simp [hx]
  · have hn : raw x ≠ raw y := fun hxy => hx (raw_injective hxy)
    by_cases hxy : (raw x).2 = (raw y).2
    · have hne : x.1 ≠ y.1 := fun hh => hn (Prod.ext hh hxy)
      simp [hx,hne]
    · simp [hx,hxy]

include hU hq hp hP hv in
theorem after_gram (h : Canonical (create q' p') (count q' p')) (r s : R) (x y : Cut F n) :
    ⟪after U q' p' P' v (r,x),after U q' p' P' v (s,y)⟫_ℂ =
      if x=y then ⟪v r,v s⟫_ℂ else 0 := by
  have hg := transported U q p q' p' P P' v hU hq hp hP hv
  have he := orthogonal (reverse h) (x.2.2,x.2.1) (y.2.2,y.2.1)
    (P' x.1 (U (v r))) (P' y.1 (U (v s)))
    (fun b i => hg.vacuum (!b) i x.1 r) (fun b i => hg.vacuum (!b) i y.1 s)
  have he' := hg.holder x.1 y.1 r s
  simp only [Function.comp_apply,hU] at he'
  rw [he'] at he
  refine he.trans ?_
  rcases x with ⟨a,j,k⟩
  rcases y with ⟨b,l,m⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

include hq hp hP in
theorem physical (x : R × Input F n) :
    U (before q p P v x) = after U q' p' P' v (x.1,held x.2) :=
  mode_return U q p q' p' (fun t r => P t (v r)) (fun t z => P' t z)
    (U ∘ v) hq hp (fun t r => hP t (v r)) x.2 x.1

variable [Fintype R] [DecidableEq R]

def pull {J : Type} (e : J → G) (T : G →ₗ[ℂ] G) : CMatrix J J :=
  fun i j => ⟪e i,T (e j)⟫_ℂ

theorem transfer_basis :
    transfer R F n = basisEncoding (fun x : R × Input F n => (x.1,held x.2)) := by
  ext ⟨r,y⟩ ⟨s,x⟩
  by_cases h : r = s <;>
    simp [transfer, Matrix.kroneckerMap_apply, path_entry, basisEncoding,h]

include hq hp hP in
/-- Every joint test on the exchange output, on every record block X.
A test may mix the complementary vectors, the holder and both arms. -/
theorem record_test (T : G →ₗ[ℂ] G) (X : CMatrix (R × Input F n) (R × Input F n)) :
    let W := transfer R F n
    let B := pull (after (n:=n) U q' p' P' v) T
    let A := pull (U ∘ before (n:=n) q p P v) T
    Wᴴ * B * W = A ∧ Matrix.trace (B * (W * X * Wᴴ)) = Matrix.trace (A * X) := by
  intro W B A
  have he : Wᴴ * B * W = A := by
    rw [show W = _ from transfer_basis, basisEncoding_compression]
    ext x y
    simp only [B,A,Matrix.submatrix_apply,pull,Function.comp_apply,physical U q p q' p' P P' v hq hp hP]
  refine ⟨he,?_⟩
  rw [← he, ← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

#print axioms swap_count
#print axioms reverse
#print axioms transported
#print axioms before_gram
#print axioms after_gram
#print axioms physical
#print axioms transfer_basis
#print axioms record_test
end SixBirdsBH.Closure.Smoothness.ProtectedChartReturn
