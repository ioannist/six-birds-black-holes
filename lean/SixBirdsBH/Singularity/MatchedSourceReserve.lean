import SixBirdsBH.Singularity.MatchedSourceShell
import SixBirdsBH.Singularity.MatchedSourcePrices

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {b c d h k : ℝ} {D E : Form}
/-- Pointwise full quadratic price, on the very same frame. -/
def Price (T : Form) (u : ℝ) := ∀ v, test T v ≤ u * dotProduct v v

theorem Price.add (x : Price D b) (y : Price E c) : Price (D+E) (b+c) := by
  intro v
  obtain ⟨L,hL⟩ := linear v
  rw [← hL,map_add,hL,hL,add_mul]
  exact add_le_add (x _) (y _)

theorem compact (g R E : Form) (p c : ℝ) (hc : 0 < c)
    (h : ∀ v, c*dotProduct v v ≤ test (kinetic g R p) v)
    (he : Price E (c/2)) : Positive (kinetic g (R-E) p) := by
  have hx : kinetic g (R-E) p = kinetic g R p - E := by unfold kinetic; abel
  rw [hx]
  exact debit (by linarith : c/2 < c) h he

theorem charged_train {r Y s t : ℝ} (hc : 0 < c) (hr : |Y| < (r+s)/2-c/2)
    (hy : Y^2 ≤ c*((r+s)/2-c/2)/4) (ha : 3*c/2 ≤ r+t) (he : Price E (c/4)) :
    Positive (kinetic eta (spherical r Y s t-E) (upper r Y s c)) := by
  apply compact _ _ _ _ (c/2) (by positivity) (train hc hr hy ha)
  rw [show c/2/2=c/4 by ring]
  exact he

def space (v : Vec) := v 1^2 + v 2^2 + v 3^2
def leading (b c d h l : ℝ) : Form :=
  let A := radial coupling b d h
  let B := temporal coupling b d h
  let s := pressure coupling b d h
  let j := 2*coupling*h*d
  spherical (A*c^2+B-2*j*c^2-s) (A*c*l-j*c*l) (A*l^2+s) s

theorem shell_eval (b c d h l : ℝ) (v : Vec) :
    test (kinetic eta (leading b c d h l) (shifted coupling b d h)) v =
    core b c d h (c*v 0+l*v 1) (v 0) (space v) +
      shifted coupling b d h*(space v-v 0^2) := by
  simp [kinetic,test,leading,spherical,eta,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,space,core]
  ring

theorem charged_shell (hb : b ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1/4) (ht : c^2*d ≤ 1) (l : ℝ)
    (A W T S : Form) (ha : Price A (d/20)) (hw : Price W (d/20))
    (hf : Price T (d/25)) (hs : Price S (d/100)) :
    let K := kinetic eta (leading b c d h l-(A+W+T+S)) (shifted coupling b d h)
    (∀ v, d/4 * dotProduct v v ≤ test K v) ∧ Positive K := by
  intro K
  have h (v : Vec) : d/4 * dotProduct v v ≤ test K v := by
    have hu := shell_floor hb hd hd' hh hh' ht (c*v 0+l*v 1) (v 0) (space v)
      (by unfold space; positivity)
    rw [← shell_eval, show space v+v 0^2 = dotProduct v v by
      simp [space,dotProduct,Fin.sum_univ_succ]; ring] at hu
    obtain ⟨L,hL⟩ := linear v
    rw [show K = kinetic eta (leading b c d h l) (shifted coupling b d h) - (A+W+T+S) by
        unfold K kinetic; abel,← hL,map_sub,hL,hL]
    linarith only [hu, (((ha.add hw).add hf).add hs) v]
  exact ⟨h,fun v hv => (mul_pos (by positivity) (norm_pos v hv)).trans_le (h v)⟩

#print axioms Price.add
#print axioms compact
#print axioms charged_train
#print axioms shell_eval
#print axioms charged_shell
end SixBirdsBH.Singularity.MatchedSource
