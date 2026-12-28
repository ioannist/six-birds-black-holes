import SixBirdsBH.Closure.Smoothness.RetimedPhysicalCharts

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open SixBirdsBH.Singularity.Retirement Shield Readout MeasureTheory
variable {p : Frozen} {b a : ℝ} {w : Clock}

/-- The selected far endpoint. No flux or comparison envelope
is supplied from outside the retirement construction. -/
structure Date (p : Frozen) (b a : ℝ) (w : Clock) where
  U : ℝ
  L : ℝ → ℝ
  discrepancy : ℝ → ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < U
  hlo : 0 < lo
  ordered : lo ≤ hi
  radius : ∀ u ∈ Ici U, lo*u^(-w.σ) ≤ w.q u ∧ w.q u ≤ hi*u^(-w.σ)
  close : Tendsto discrepancy atTop (𝓝 0)
  price : ∀ u ∈ Ici U, bondi p b a w u = w.star*total p b a*w.q u*(1+discrepancy u)
  deriv : ∀ u ∈ Ici U, HasDerivAt (bondi p b a w) (-L u) u
  loses : ∀ u ∈ Ici U, 0 < L u
  at_r : ∀ u ∈ Ici U, Tendsto (enclosed p b a w u) atTop (𝓝 (bondi p b a w u))

theorem select (tube : Tube p b) (ha : 0 < a) (hk : a < p.k) (hw : w.Fits) :
    0 < total p b a ∧ Nonempty (Date p b a w) := by
  obtain ⟨L,hL,_,_,_⟩ := Readout.strict_loss tube ha hk hw
  obtain ⟨hpos,δ,hd,hδ⟩ := Shield.asymptotic tube w ha hk hw
  obtain ⟨c,C,U,hc,hC,hU,hU',hh⟩ := Shield.envelope w
  obtain ⟨V,_,_,_,hv,_⟩ := Shield.at_infinity tube w ha hk hw
  refine ⟨hpos,⟨⟨max U V,L,δ,c,C,hU.trans_le (le_max_left _ _),hc,hC,
    fun u hu => hh u ((le_max_left U V).trans (show max U V ≤ u from hu)),hd,fun u _ => hδ u,?_,?_,?_⟩⟩⟩
  · exact fun u hu => (hL u (hU'.trans ((le_max_left U V).trans (show max U V ≤ u from hu)))).1
  · exact fun u hu => (hL u (hU'.trans ((le_max_left U V).trans (show max U V ≤ u from hu)))).2
  · exact fun u hu => hv u ((le_max_right U V).trans (show max U V ≤ u from hu))

def Date.balance (z : Date p b a w) : Prop :=
  (Tendsto (fun u => bondi p b a w u / (w.star * total p b a * w.q u))
    atTop (𝓝 1)) ∧
  Tendsto (bondi p b a w) atTop (𝓝 0) ∧
  IntegrableOn z.L (Ioi z.U) volume ∧
  (∫ u in Ioi z.U, z.L u) = bondi p b a w z.U

#print axioms Date
#print axioms select
#print axioms Date.balance
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
