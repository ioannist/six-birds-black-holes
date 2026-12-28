import SixBirdsBH.Closure.Approximate.ReceiverOutgoing

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {h : ℝ}
open scoped Matrix ComplexOrder MatrixOrder
open MeasureTheory

def ReturnClock (M h T v p : ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ a < M/5 ∧ efOutgoingNull M h a = T ∧ Ray M h T a ∧
    0 < b ∧ b < 13*M/2400 ∧ geov M h b = v ∧
    (let D := staticR M-geor M h b
     0 < D ∧ staticR M-D = geor M h b ∧
      ∀ z ∈ Icc 0 D, 0 < staticR M-z ∧ HasDerivAt (fun _ : ℝ => v) 0 z ∧
      HasDerivAt (fun y => staticR M-y) (-1) z ∧
      efMetric11 M (staticR M-z) (0,-1) (0,-1) = 0) ∧
    (let u := max a b + p
     (∫ y in (0:ℝ)..u, √(-efMetric11 M (geor M h y)
       (efGeodesicDeriv M y) (efGeodesicDeriv M y))) = u ∧ u < 21/100*M)

/-- Project only the independent geometry clauses from the older
conjunction, instantiated with a sure test on a one-point system.
The detector probability is proved separately for the actual word. -/
theorem arrive {p : ℝ} (hm : 0 < M) (ht : 0 < T) (hu : T < M/40)
    (hv : h < v) (hw : v < h+M/400) (hp : 0 ≤ p) (hc : p ≤ M/100) :
    ReturnClock M h T v p := by
  let ρ := basisState ()
  have he : (1199:ℝ)/1620 - 0 - 0 < (Matrix.trace ((1:CMatrix Unit Unit)*ρ.matrix)).re := by
    rw [Matrix.one_mul,ρ.trace_one,Complex.one_re]
    norm_num
  obtain ⟨⟨hstart,hs⟩,g,a,b,ha,ha',hT,hb,hb',hv',_,hfin,hint,_⟩ :=
    realization1_schwarzschild_proper_clock_and_k10 M h T v p hm ht.le hu hv.le hw hp hc ρ 1
      Matrix.PosSemidef.one (by rw [sub_self]; exact Matrix.PosSemidef.zero) 0 0 (by norm_num) (by norm_num) he
  have hi : geov M h 0 = h := congrArg Prod.fst hstart
  have hap : 0 < a := lt_of_le_of_ne ha (by intro h'; rw [← h',hs] at hT; linarith)
  have hbp : 0 < b := lt_of_le_of_ne hb (by intro h'; rw [← h',hstart] at hv'; exact hv.ne hv')
  have da := g a ha (by linarith)
  have db := g b hb (by linarith)
  have had := da.2.2.2.2.2.2.1
  have hbd := db.2.2.2.2.2.2.1
  have hr : 0 < geor M h a := lt_trans (by positivity) had
  have hr' : 0 < geor M h b := lt_trans (by positivity) hbd
  have hd := past h hap (by linarith) hi fun z hz =>
    ⟨(g z hz.1 hz.2).1,(g z hz.1 hz.2).2.2.2.2.2.2.2.2.1⟩
  have ho := overtake hm hap (by linarith) hd da.2.2.2.2.2.2.2.1
  rw [hT] at ho
  exact ⟨a,b,hap,ha',hT,ray hm ht hT ho hr,hbp,hb',hv',
      inward hm h v _ hr' db.2.2.2.2.2.2.2.1, hint,hfin⟩

#print axioms arrive
end SixBirdsBH.Closure.Approximate.ReceiverClock
