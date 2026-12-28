import SixBirdsBH.Closure.Smoothness.ProtectedModes
import SixBirdsBH.Closure.Smoothness.LaboratoryExchange

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open SixBirdsQGGR SixBirdsBH.Evaporation
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F : Type} [Fintype F] [DecidableEq F] {n : ℕ}

open ProtectedModes ProtectedSlots LaboratoryFrame PeriodMatchedSelector
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G] [Module ℂ G]

/-- Pullbacks of resident and field tests. All four entries survive
each pass. The material half-turn is included at the end. -/
abbrev Four (A : Type) := (A × A) × (A × A)
def first {A : Type} [AddCommGroup A] (z : Four A) : Four A :=
  ((z.1.1 + z.2.1,z.1.2),(z.2.1,z.2.2-z.1.2))

def middle {A : Type} [AddCommGroup A] (z : Four A) : Four A :=
  ((z.1.1,z.1.2 + z.2.2),(z.2.1-z.1.1,z.2.2))

def routed {A : Type} [AddCommGroup A] (z : Four A) : Four A :=
  let v := first (middle (first z))
  (v.1, -v.2)

theorem exchange {A : Type} [AddCommGroup A] (z : Four A) :
    routed z = (z.2,z.1) := by
  ext <;> simp [routed,first,middle]

def probesAt (q p : Rows F V) (i : Mode F) (v : V) :=
  ((q false i v,p false i v),(q true i v,p true i v))

def carry (U : V →ₗ[ℂ] G) (z : Four V) : Four G :=
  ((U z.1.1,U z.1.2),(U z.2.1,U z.2.2))

/-- The regulator input consists of the Heisenberg equations of
the three ordered currents on the physical finite-particle core. -/
theorem acquired (U : V →ₗ[ℂ] G) (q p : Rows F V) (q' p' : Rows F G)
    (pulse : ∀ i v, probesAt q' p' i (U v) = carry U (routed (probesAt q p i v)))
    {C D : Type} (a : Holder → C → V) (b : Holder → D → G) (e : C → D)
    (seed : ∀ l c, U (a l c) = b l (e c)) (x : Input F n) (c : C) :
    U (incoming (create q p) a x c) = outgoing (create q' p') b (held x) (e c) := by
  have hh (i : Mode F) (v : V) := pulse i v
  simp only [exchange,carry,probesAt,Prod.mk.injEq] at hh
  have hq : swapRows U q q' := by
    intro l i v
    cases l
    · exact (hh i v).2.1.symm
    · exact (hh i v).1.1.symm
  have hp : swapRows U p p' := by
    intro l i v
    cases l
    · exact (hh i v).2.2.symm
    · exact (hh i v).1.2.symm
  exact mode_return U q p q' p' a b e hq hp seed x c

/-- Incoming frequencies include the scalar oscillator contribution. -/
theorem no_winding (C D n j : ℕ) {χ : ℝ} (hχ : 0 < χ) :
    frame (winding C D n j) (signed χ (duration χ 1000)) *
      contact ((n:ℝ)-j) 1000 = contact ((n:ℝ)-j) 1000 := by
  have ht : frame (winding C D n j) (time 1000) = 1 := by
    exact_mod_cast frame_closed (winding C D n j) (q:=1000) (by decide)
  rw [nominal hχ,ht,one_mul]

/-- Actual last arrival and every late collector release on this
six-wire member. No early label is used for a later diary. -/
theorem calendar {M β : ℝ} (hm : 0 < M) (l : -7*M < β) (u : β < -5*M) :
    let a := 4*(64*M)+2*β
    let r := M/1000
    4*M + 2*r < 8*M ∧
    2*(64*M)+51*M/10+16*M+3*r < 150*M ∧
    242*M < a ∧ a < 246*M ∧ a - 128*M ∈ Set.Ioo (114*M) (118*M) ∧
    ∀ j : Fin 4, a < (248+10*(j.val:ℝ))*M ∧ (248+10*(j.val:ℝ))*M < 280*M := by
  intro a r
  have h := (show 4*(64*M)+2*β < 246*M by linarith)
  refine ⟨?_,?_,?_,h,⟨?_,?_⟩,?_⟩
  · unfold r; linarith
  · unfold r; linarith
  · unfold a; linarith
  · unfold a; linarith
  · unfold a; linarith
  · intro j
    fin_cases j <;> norm_num [a] <;> constructor <;> linarith

#print axioms first
#print axioms middle
#print axioms routed
#print axioms exchange
#print axioms acquired
#print axioms no_winding
#print axioms calendar
end SixBirdsBH.Closure.Smoothness.StoppedSource
