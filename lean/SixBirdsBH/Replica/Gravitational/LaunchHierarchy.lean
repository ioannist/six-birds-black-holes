import SixBirdsBH.Replica.Gravitational.NativeStageRadiation
import Mathlib.Analysis.Calculus.MeanValue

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

/-- Canonical MM band [1/2,3/2], unit gaps. Use the actual
two endpoint integrals, squared form norm and order-two
Friedrichs derivative norms. No small-coupling uniformity. -/
structure Band where
  left : ℝ
  right : ℝ
  form : ℝ
  deriv : ℝ → ℝ
  cross : ℝ → ℝ

structure Design (N : ℕ) (ε : ℝ) extends Band where
  positive : 0 < ε
  leads : 0 < N

namespace Design
variable (d : Design N ε)

def share (_ : Design N ε) : ℝ := ε / (3*N)

theorem room : 0 < d.share := div_pos d.positive
  (mul_pos (by norm_num) (by exact_mod_cast d.leads))

theorem all_shares : (N:ℝ)*(3*d.share) = ε := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast d.leads.ne'
  unfold share
  field_simp

def cap := 1 + |d.left| + |d.right| + |d.form|

def choose (i : ℕ) (t : ℝ) :=
  min (1 / (4*d.cap)) (min (d.share / (1 + |t|))
    (ε*(2:ℝ)⁻¹^i/(3*(1 + |t|))))

def duration (u : ℝ) :=
  1 + (|d.deriv u| * (1+|u|) + |u| * |d.cross u|) / d.share

def T : ℕ → ℝ
  | 0 => 0
  | i+1 => T i + d.duration (d.choose i (T i))

def g (i : ℕ) := d.choose i (d.T i)
def L (i : ℕ) := d.duration (d.g i)

theorem tick (i : ℕ) : d.T (i+1) = d.T i + d.L i := rfl

theorem length (i : ℕ) : 1 ≤ d.L i := by
  have := d.room
  unfold L duration
  exact le_add_of_nonneg_right (by positivity)

theorem increasing : StrictMono d.T := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [tick]
  linarith [d.length i]

theorem start (i : ℕ) : 0 ≤ d.T i := d.increasing.monotone (Nat.zero_le i)

theorem ceiling : 1 ≤ d.cap := by
  unfold cap
  linarith [abs_nonneg d.left,abs_nonneg d.right,abs_nonneg d.form]

theorem power (i : ℕ) : 0 < d.g i ∧ d.g i ≤ 1/(4*d.cap) ∧
    d.g i ≤ ε*(2:ℝ)⁻¹^i/(3*(1+d.T i)) ∧ d.g i*(1+d.T i) ≤ d.share := by
  have hc : 0 < d.cap := by linarith [d.ceiling]
  have hs := d.room
  have he := d.positive
  have ht := d.start i
  unfold g choose
  rw [abs_of_nonneg ht]
  exact ⟨by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_right _ _),
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))⟩

theorem legal (i : ℕ) :
    (d.g i)^2*d.left < 1/2 ∧ (d.g i)^2*d.right < 1/2 ∧
    ∀ E : ℝ, 1 ≤ E → 2*(d.g i)^2*d.form < E/2 := by
  obtain ⟨h,hc,_⟩ := d.power i
  have hD := d.ceiling
  have hw : d.g i * (4*d.cap) ≤ 1 := (le_div_iff₀ (by linarith)).mp hc
  have hg : d.g i ≤ 1/4 := by nlinarith
  have hy : (d.g i)^2*d.cap ≤ 1/16 := by
    nlinarith [mul_le_mul_of_nonneg_left hw h.le]
  have small (z : ℝ) (hz : z ≤ d.cap) : (d.g i)^2*z ≤ 1/16 :=
    (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans hy
  have ha := le_abs_self d.left
  have hb := le_abs_self d.right
  have hf := le_abs_self d.form
  have ha' := abs_nonneg d.left
  have hb' := abs_nonneg d.right
  have hf' := abs_nonneg d.form
  exact ⟨lt_of_le_of_lt (small d.left (by unfold cap; linarith)) (by norm_num),
    lt_of_le_of_lt (small d.right (by unfold cap; linarith)) (by norm_num),
    fun E hE => by linarith [small d.form (by unfold cap; linarith)]⟩
end Design

#print axioms Design.share
#print axioms Design.all_shares
#print axioms Design.choose
#print axioms Design.tick
#print axioms Design.length
#print axioms Design.increasing
#print axioms Design.start
#print axioms Design.power
#print axioms Design.legal
end SixBirdsBH.Replica.Gravitational.Launch
