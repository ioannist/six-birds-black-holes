import SixBirdsBH.Closure.Smoothness.OccupiedTours
/-! Proper time is not the common parameter of the two launch arms.
Normalize v by the handler's actual diagnostic pad. The interior
closed subintervals below are chosen inside the strict optical gaps. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.OccupiedWindows
set_option maxHeartbeats 600000

def padSize (lead Λ : ℝ) := min (lead/2) (1/(200*(1+Λ)))

/-- lead is the open v length in units of M and Λ an upper bound
on d(τ/M)/dv on the chosen handler pad. -/
theorem clearance {lead Λ : ℝ} (hl : 0 < lead) (hΛ : 0 < Λ) :
    let d := padSize lead Λ
    0 < d ∧ 3*d/2 < lead ∧ Λ*(9*d/8) < 1/100 := by
  intro d
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have he : d ≤ lead/2 := min_le_left _ _
  have hx : d ≤ 1/(200*(1+Λ)) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity : 0 < 200*(1+Λ))).mp hx
  refine ⟨hd,by linarith,?_⟩
  nlinarith

theorem optical {d : ℝ} (hd : 0 < d) :
    d/2+d/64 < (3/4)*(31*d/32) ∧ d/4 < 31*d/32 ∧ 3*d/4 < 31*d/32 ∧
    31*d/32 < d ∧ d < 9*d/8 ∧
    9*d/8 < 5*d/4-d/32 ∧ 5*d/4+d/32 < 3*d/2 := by
  repeat' first | constructor | linarith

/-- At the two unloads and the immutable-copy handler use disjoint
proper subslots after the actual timelike arrivals. Let W be the
positive normalized processing length up to the optical trailing edge. -/
theorem receipt {d Λ W : ℝ} (hw : 0 < W)
    (hu : Λ*(9*d/8) < 1/100) (offset : ℝ) (ho : offset+W ≤ Λ*(9*d/8))
    (n : ℕ) (i : Fin n) (x : ℝ) (hx : 0 < x) (hb : x ≤ width W n) :
    let edge := offset+(2*i.val+1:ℝ)*width W n+x
    let step := (1:ℝ)/40
    8*step < 21/100 ∧ Λ*(9*d/8) < 5*step ∧ edge-Λ*(9*d/8) ≤ 3*step := by
  intro edge step
  have hp := proper hw n i x hx hb
  dsimp [step,edge]
  exact ⟨by norm_num,by linarith,by linarith [hp.2.2]⟩

/-- Literal observer clock. Reserve both unloads and the completion
inside (4w,5w), in three consecutive disjoint proper subintervals.
The actual rate error is supplied on this supported clock alone. -/
def tick (lead : ℝ) := min (lead/16) (1/40)
def processWidth (lead : ℝ) := min (tick lead/2) (1/100)
def startTime (lead : ℝ) (j : Fin 3) :=
  4*tick lead + (tick lead-processWidth lead)/2 + j.val*(processWidth lead/3)

theorem literal {lead : ℝ} (hl : 0 < lead) :
    let w := tick lead
    let W := processWidth lead
    0 < w ∧ 8*w < lead ∧ 8*w < 21/100 ∧ 0 < W ∧ W ≤ 1/100 ∧
    (∀ j, 4*w < startTime lead j ∧ startTime lead j + W/3 < 5*w) ∧
    (∀ j k, j < k → startTime lead j + W/3 ≤ startTime lead k) := by
  intro w W
  have hw : 0 < w := lt_min (by positivity) (by norm_num)
  have he : w ≤ lead/16 := min_le_left _ _
  have hs : w ≤ 1/40 := min_le_right _ _
  have hv : W ≤ w/2 := min_le_left _ _
  have hu : 0 < W := lt_min (by positivity : 0 < w/2) (by norm_num)
  refine ⟨hw,by linarith, by linarith, hu,min_le_right _ _,?_,?_⟩
  · intro j
    change 4*w < 4*w + (w-W)/2 + j.val*(W/3) ∧ 4*w + (w-W)/2 + j.val*(W/3) + W/3 < 5*w
    fin_cases j <;> norm_num <;> constructor <;> linarith
  · intro j k h
    have hh : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from h)
    change 4*w+(w-W)/2+j.val*(W/3)+W/3 ≤ 4*w+(w-W)/2+k.val*(W/3)
    linarith [mul_le_mul_of_nonneg_right hh hu.le]

theorem trailing {lead : ℝ} (hl : 0 < lead) (j : Fin 3) (n : ℕ) (i : Fin n)
    (x : ℝ) (hx : 0 < x) (hb : x ≤ width (processWidth lead/3) n) :
    let w := tick lead
    let edge := startTime lead j+(2*i.val+1:ℝ)*width (processWidth lead/3) n+x
    4*w < edge ∧ edge < 5*w ∧ ∀ actual, actual-edge ≤ 3*w → actual < 21/100 := by
  obtain ⟨_,_,h,hw,_,hs,_⟩ := literal hl
  have hp := proper (by positivity : 0 < processWidth lead/3) n i x hx hb
  intro w edge
  have he := hs j
  dsimp only [edge,w]
  exact ⟨by linarith [hp.1],by linarith [hp.2.2],fun a ha => by linarith [hp.2.2]⟩

#print axioms literal
#print axioms trailing
#print axioms clearance
#print axioms optical
#print axioms receipt
end SixBirdsBH.Closure.Smoothness.OccupiedWindows
