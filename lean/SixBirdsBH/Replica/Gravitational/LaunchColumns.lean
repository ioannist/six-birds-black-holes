import SixBirdsBH.Replica.Gravitational.LaunchTelescope

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {I : Type*} [Fintype I] {B : Marks N → Type*}
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℂ (B j)]

/-- Frequency spaces can be infinite dimensional and depend on
the actual photon count. The scalar term includes the sector
energy and the sum of frequency multipliers. -/
abbrev Blocks (B : Marks N → Type*) [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)] := ∀ j k, B k →ₗ[ℂ] B j
abbrev Chart (N : ℕ) (I : Type*) := Marks N → CMatrix I I
abbrev Gates (N : ℕ) (I : Type*) := Marks N → Marks N → CMatrix I I

def scalar (h : Blocks B) (v : ∀ j, B j) (j : Marks N) := ∑ k, h j k (v k)

def physical (h : Blocks B) (G : Gates N I) (v : ∀ j, I → B j)
    (j : Marks N) (a : I) := ∑ k, ∑ b, G j k a b • h j k (v k b)

def liftCol (F : Chart N I) (i : I) (v : ∀ j, B j) (j : Marks N) (a : I) :=
  F j a i • v j

def Local (h : Blocks B) (F : Chart N I) (G : Gates N I) :=
  ∀ j k, h j k = 0 ∨ G j k * F k = F j

theorem one_step {h : Blocks B} {F : Chart N I} {G : Gates N I} (loc : Local h F G)
    (i : I) (v : ∀ j, B j) :
    physical h G (liftCol F i v) = liftCol F i (scalar h v) := by
  funext j a
  unfold physical liftCol scalar
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases loc j k with hj | hj
  · simp [hj]
  · simp only [map_smul, smul_smul, ← Finset.sum_smul]
    exact congrArg (fun z : ℂ => z • h j k (v k)) (congrArg (fun M => M a i) hj)

theorem powers {h : Blocks B} {F : Chart N I} {G : Gates N I} (loc : Local h F G)
    (i : I) (v : ∀ j, B j) (m : ℕ) :
    (physical h G)^[m] (liftCol F i v) = liftCol F i ((scalar h)^[m] v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, one_step loc]

/-- Same coefficients on both sides. Applies to the entire bounded
chain exponential, without estimating a truncated Taylor polynomial. -/
theorem full_series {h : Blocks B} {F : Chart N I} {G : Gates N I}
    (loc : Local h F G) (i : I) (v : ∀ j, B j) (c : ℕ → ℂ) (z : ∀ j, B j)
    (hc : ∀ j, HasSum (fun m => c m • (scalar h)^[m] v j) (z j)) (j : Marks N) (a : I) :
    HasSum (fun m => c m • (physical h G)^[m] (liftCol F i v) j a) (F j a i • z j) := by
  simpa only [powers loc, liftCol, smul_comm (F j a i)] using (hc j).const_smul (F j a i)

#print axioms Blocks
#print axioms scalar
#print axioms physical
#print axioms liftCol
#print axioms Local
#print axioms one_step
#print axioms powers
#print axioms full_series
end SixBirdsBH.Replica.Gravitational.Launch
