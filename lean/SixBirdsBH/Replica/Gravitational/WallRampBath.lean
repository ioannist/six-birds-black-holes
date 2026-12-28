import SixBirdsBH.Replica.Gravitational.WallRampTurn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

variable {r M L : ℝ} {ψ : ℝ → ℝ}

variable {x x' y y' : ℝ} {F G : ℝ → ℝ → ℝ} {A B : ℝ}

theorem rise_size (hx : |x| ≤ b) (hy : |y| ≤ b) : |rise x y| ≤ 1+2*b := by
  rw [rise,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans ((abs_sub _ _).trans
    (by linarith))) (by linarith [abs_nonneg x])

theorem rise_first (hb : 0 ≤ b) (y : ℝ) : Lip b (1+2*b) (fun x => rise x y) := by
  intro x hx z hz
  have he : |rise x y - rise z y| ≤ |x-z| := by
    unfold rise
    grind
  exact he.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

theorem rise_last (hb : 0 ≤ b) (x : ℝ) : Lip b (1+2*b) (rise x) := by
  intro y hy z hz
  have he : |rise x y - rise x z| ≤ |y-z| := by
    unfold rise
    grind
  exact he.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

theorem positive_part (hb : 0 ≤ b) : Kink b (1+2*b) rise :=
  ⟨by unfold Function.uncurry rise;fun_prop,by linarith,fun _ hx _ hy => rise_size hx hy,
    fun y _ => rise_first hb y,fun x _ => rise_last hb x,
    fun x _ x' _ _ y _ y' _ => turn_price y y' (by linarith) x x'⟩

theorem negative_part (hb : 0 ≤ b) : Kink b (1+2*b) fall := by
  refine ⟨by unfold Function.uncurry fall;fun_prop,by linarith,fun _ hx _ hy => rise_size hy hx,
    fun y _ => rise_last hb y,fun x _ => rise_first hb x,?_⟩
  intro x hx x' hx' ho y hy y' hy'
  rw [show zig fall x x' y y' = turn x x' y - turn x x' y' by
    unfold zig turn;simp only [fall_eq];ring]
  exact turn_price y y' (by linarith) x x'

#print axioms rise_size
#print axioms rise_first
#print axioms rise_last
#print axioms positive_part
#print axioms negative_part
end SixBirdsBH.Replica.Gravitational.WallInverse
