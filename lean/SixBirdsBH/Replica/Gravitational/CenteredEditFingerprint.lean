import SixBirdsBH.Replica.Gravitational.CenteredEditGram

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


variable {s : Setup} {I : Type*} {F G : I → RV} {K : I → I → ℂ}

/-- The complete joint second moments after subtracting the individual means.
No bounded-covariance hypothesis on either source. -/
def Fingerprint (s : Setup) (F : I → RV) (n : ℕ → ℕ) (K : I → I → ℂ) : Prop :=
  ∀ i j, Tendsto (fun u => cov s (F i) (F j) (n u)) atTop (𝓝 (K i j))

theorem Fingerprint.transport (h : Fingerprint s F n K)
    (hx : ∀ i, Link s (F i) (G i)) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, 2 ≤ n i) : Fingerprint s G n K := by
  intro i j
  have ht := ((hx i).pair (hx j) hn hd (h i i) (h j j)).add (h i j)
  simpa only [sub_add_cancel,zero_add] using ht

theorem fingerprint_iff (hx : ∀ i, Link s (F i) (G i)) (hn : Tendsto n atTop atTop)
    (hd : ∀ i, 2 ≤ n i) : Fingerprint s F n K ↔ Fingerprint s G n K :=
  ⟨fun h => h.transport hx hn hd,fun h => h.transport (fun i => (hx i).reverse) hn hd⟩

def signs (F : I → RV) (a : I × Bool) : RV :=
  if a.2 then conjugate (F a.1) else F a.1

theorem with_signs (hx : ∀ i, Link s (F i) (G i)) (a : I × Bool) :
    Link s (signs F a) (signs G a) := by
  rcases a with ⟨i,_|_⟩
  · exact hx i
  · exact (hx i).conjugate

theorem bilinear (s : Setup) (F : I → RV) (d : ℕ) (i j : I) :
    cov s (signs F (i,false)) (signs F (j,true)) d =
      ∫ w, center (μ s d) (F i d) w * center (μ s d) (F j d) w ∂μ s d := by
  have hs (f : World → ℂ) : (∫ x, star (f x) ∂μ s d) = star (∫ x, f x ∂μ s d) := integral_conj
  change cov s (F i) (conjugate (F j)) d = _
  simp only [cov,exactCenteredCovC,conjugate,center,hs,←star_sub,star_star]

#print axioms Fingerprint
#print axioms Fingerprint.transport
#print axioms fingerprint_iff
#print axioms signs
#print axioms with_signs
#print axioms bilinear
end SixBirdsBH.Replica.Gravitational.CenteredEdit
