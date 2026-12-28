import SixBirdsBH.Replica.Gravitational.HardFilterKraus

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G)
variable (P : Fin 2 → Poly k)

theorem coords_inner {I : Type} [Fintype I] (Z : I → G) (x y : G)
    (hx : x ∈ Submodule.span ℂ (Set.range Z)) (hy : y ∈ Submodule.span ℂ (Set.range Z)) :
    ∑ b, (chart Z).f b x * star ((chart Z).f b y) = ⟪y,x⟫_ℂ := by
  let S := Submodule.span ℂ (Set.range Z)
  haveI : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range Z)
  let e := stdOrthonormalBasis ℂ S
  refine Eq.trans ?_ (e.sum_inner_mul_inner ⟨y,hy⟩ ⟨x,hx⟩)
  refine Finset.sum_congr rfl fun b _ => ?_
  change ⟪e b, (⟨x,hx⟩:S)⟫_ℂ * star ⟪e b, (⟨y,hy⟩:S)⟫_ℂ = _
  rw [mul_comm,Complex.star_def,inner_conj_symm]

def out (R : ℕ) (i j : Fin 2) (m : Occ k) : G :=
  (nominal P R : ℂ) • leftCut R (applied (P i) (X j)) m

theorem out_support (i j : Fin 2) (h : R ≤ K) (m : Occ k) (hm : K < number m) :
    out X P R i j m = 0 := by rw [out,finite_support _ _ h m hm,smul_zero]

theorem in_chart (h : ∀ i, R + degree (P i) ≤ K) (i j : Fin 2) (m : Box k K) :
    out X P R i j m.val ∈ Submodule.span ℂ (Set.range (samples X K)) := by
  rw [out,← filter_apply (P i) (X j) m (h i)]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun n _ => ?_))
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (j,n)))

def amp (R K : ℕ) := full P X (chart (samples X K)) R * input X (chart (samples X K))

theorem seen (h : ∀ i, R + degree (P i) ≤ K) (i j : Fin 2)
    (b : Fin (chart (samples X K)).N) (m : Box k K) :
    amp X P R K (i,some b,m) j = (chart (samples X K)).f b (out X P R i j m.val) := by
  rw [amp,occupied,Matrix.smul_apply,smul_eq_mul,out,map_smul,smul_eq_mul]
  exact congrArg (_ * ·) (filter_at (P i) (X j) m (h i) ((chart (samples X K)).f b))

theorem reserve_empty (i j : Fin 2) (m : Box k K) :
    amp X P R K (i,none,m) j = 0 := by
  rw [amp,occupied]
  simp [joint,input]

#print axioms coords_inner
#print axioms out
#print axioms out_support
#print axioms in_chart
#print axioms amp
#print axioms seen
#print axioms reserve_empty
end SixBirdsBH.Replica.Gravitational.HardFilter
