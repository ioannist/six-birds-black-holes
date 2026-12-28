import SixBirdsBH.Singularity.MatchedSourceReserve
import SixBirdsBH.Singularity.MatchedSourceEuler
import SixBirdsBH.Singularity.MatchedSourceFronts

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

/-- Inputs in the physical chart. Local expressions have to agree
with the same tensor being glued, after the displayed changes of frame.
No constructor takes positivity of a sourced form as a premise. -/
inductive Piece : Form → Prop where
  | shell {b c d h : ℝ} (hb : b ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
      (hh : 0 ≤ h) (hh' : h ≤ 1/4) (ht : c^2*d ≤ 1) (l : ℝ)
      (A W T S : Form) (ha : Price A (d/20)) (hw : Price W (d/20))
      (hf : Price T (d/25)) (hs : Price S (d/100)) :
      Piece (kinetic eta (leading b c d h l-(A+W+T+S)) (shifted coupling b d h))
  | train {r Y s t c : ℝ} {E : Form} (hc : 0 < c) (hr : |Y| < (r+s)/2-c/2)
      (hy : Y^2 ≤ c*((r+s)/2-c/2)/4) (ha : 3*c/2 ≤ r+t) (he : Price E (c/4)) :
      Piece (kinetic eta (spherical r Y s t-E) (upper r Y s c))
  | ordinary (g R E : Form) (p c : ℝ) (hc : 0 < c)
      (h : ∀ v, c*dotProduct v v ≤ test (kinetic g R p) v)
      (he : Price E (c/2)) :
      Piece (kinetic g (R-E) p)
  | late {γ W Z₀ c : ℝ} (r s R a : ℝ) (E : Form)
      (hc : 0 < c) (hw : 0 < W) (hz : 0 < Z₀)
      (hg : 0 ≤ γ) (hg' : γ ≤ 1)
      (hr : c*W ≤ r) (hs : c*Z₀ ≤ s) (ha : c*W ≤ a+R)
      (hm : Eᵀ = E) (hk : |E 0 0| ≤ c*W/2) (hn : |E 1 1| ≤ c*Z₀/2)
      (hp : |E 0 1 + alAngularTrace E / 2| ≤ c * rate γ W Z₀ / 32)
      (ht : ∀ i j, |alAnisotropy E i j| ≤ c * rate γ W Z₀ / 32)
      (hK : ∀ j ∈ ({2,3} : Finset (Fin 4)), |E 0 j| ≤ c*W/16)
      (hN : ∀ j ∈ ({2,3} : Finset (Fin 4)), |E 1 j| ≤ c*Real.sqrt (Z₀*W)/16) :
      Piece (let A := (!![r,R,0,0;R,s,0,0;0,0,a,0;0,0,0,a] : Form) - E
             al3Kinetic A (A 0 1 + γ * Real.sqrt (A 0 0 * A 1 1) / 2))
  | chart {K : Form} (T U : Form) (ht : U*T = 1) (h : Piece K) :
      Piece (Tᵀ*K*T)

theorem Piece.positive {K} (h : Piece K) : Positive K := by
  induction h with
  | shell hb hd hd' hh hh' ht l A W T S ha hw hf hs =>
    exact (charged_shell hb hd hd' hh hh' ht l A W T S ha hw hf hs).2
  | train hc hr hy ha he => exact charged_train hc hr hy ha he
  | ordinary g R E p c hc h he => exact compact g R E p c hc h he
  | late r s R a E hc hw hz hg hg' hr hs ha hm hk hn hp ht hK hN =>
    exact installed r s R a E hc hw hz hg hg' hr hs ha hm hk hn hp ht hK hN
  | chart T U ht _ ih => exact labels ih T U ht

theorem member (g j R T J U : Form) (κ : ℝ)
    (hi : j*g = 1) (hk : κ ≠ 0) (hj : J*U = 1) (hu : U*J = 1)
    (w p : Fin 10 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, 0 < w i → Piece (kinetic g (remainder g j R T κ) (p i))) :
    let P := ∑ i, w i * p i
    let K := kinetic g (remainder g j R T κ) P
    let k := Uᵀ * K * U
    Positive k ∧ Jᵀ*k*J = K ∧
    rev g j R = κ • (T + κ⁻¹ • material g j (Jᵀ*k*J) P) := by
  intro P K k
  have hh := ten g (remainder g j R T κ) w p hw hs (fun i a => (h i a).positive) U J hj
  have he : Jᵀ*k*J = K := fixed_labels J U K hu
  refine ⟨hh.2,he,?_⟩
  rw [he]
  exact pointwise hi R T P hk

#print axioms Piece.positive
#print axioms member
end SixBirdsBH.Singularity.MatchedSource
