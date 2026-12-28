import SixBirdsBH.Closure.Smoothness.RetimedHistoryTransfer

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

/- A finite family of old preimages. The independence of the
    two free arguments is essential, including for non-Hermitian
    ladder coordinates. On real field rows use real coefficients. -/
variable [Fintype D]

def pull (L : S → D → ℂ) (X : D → A) : S → A := fun i => Source.signal (L i) X

def transport (L : S → D → ℂ) (v : Moments D) : Moments S :=
  ⟨fun i => ∑ j, L i j * v.one j, fun i j => pair (L i) (L j) v.two⟩

theorem evaluate (φ : A →ₗ[ℂ] ℂ) (X : D → A) (L : S → D → ℂ) :
    view φ (pull L X) = transport L (view φ X) := by
  refine congrArg₂ Moments.mk (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [pull,signal,map_sum,map_smul,smul_eq_mul,view]
  · change φ (signal (L i) X * signal (L j) X) =
      ∑ a, ∑ b, (L i a*L j b)*φ (X a*X b)
    unfold signal
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum,map_sum,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
      map_smul,smul_eq_mul,mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Pull back both operands *before* taking the expectation.
    No assertion that compression to a finite subspace is
    multiplicative is used here. -/
def backward (V : CMatrix J I) (Y : D → Square J) : D → Square I :=
  fun i => Vᴴ * Y i * V

theorem sees (V : CMatrix J I) (ρ : Square I) (Y : Square J) :
    eval (V*ρ*Vᴴ) Y = eval ρ (Vᴴ*Y*V) := by
  change (Y*(V*ρ*Vᴴ)).trace = ((Vᴴ*Y*V)*ρ).trace
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem driven (V : CMatrix J I) (hV : V*Vᴴ = 1) (ρ : Square I) (Y : D → Square J) :
    view (eval (V*ρ*Vᴴ)) Y = view (eval ρ) (backward V Y) := by
  refine congrArg₂ Moments.mk (funext fun i => sees V ρ (Y i)) ?_
  funext i j
  change eval (V*ρ*Vᴴ) (Y i*Y j) = eval ρ ((Vᴴ*Y i*V)*(Vᴴ*Y j*V))
  rw [sees]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ,hV,Matrix.one_mul]

theorem transported (V : CMatrix J I) (hV : V*Vᴴ = 1)
    (ρ : Square I) (X : D → Square J) (L : S → D → ℂ) :
    view (eval (V*ρ*Vᴴ)) (pull L X) =
      transport L (view (eval ρ) (backward V X)) := by
  rw [evaluate,driven V hV]

/-- Countercheck on the same pair. A symplectic change of scale
    keeps the mixed product while quadrupling the position square. -/
theorem squeeze (φ : A →ₗ[ℂ] ℂ) (X P : A) :
    φ (((2:ℂ) • X) * ((1/2:ℂ) • P)) = φ (X*P) ∧
    φ (((2:ℂ) • X) * ((2:ℂ) • X)) = 4*φ (X*X) := by
  simp only [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,map_smul,smul_eq_mul]
  constructor <;> ring
end Live
end Source

#print axioms Source.Live.pull
#print axioms Source.Live.transport
#print axioms Source.Live.evaluate
#print axioms Source.Live.backward
#print axioms Source.Live.sees
#print axioms Source.Live.driven
#print axioms Source.Live.transported
#print axioms Source.Live.squeeze
end SixBirdsBH.Closure.Smoothness.NarrowStation
