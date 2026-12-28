import SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium
import SixBirdsBH.Replica.Gravitational.BohrBeyOrdered

/-! Specialization of Bourgade–Erdős–Yau's global rigidity theorem. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
open Asymptotics Filter MeasureTheory Set BohrBeyEquilibrium BohrSpectralQuantiles
open BohrThermalEmissionContinuumReturn
open scoped ENNReal Topology Asymptotics

/-- The equilibrium and regularity hypotheses of BEY (2.3)–(2.5), (7.1).
The energy uses an additive constant for the off-diagonal kernel. The
diagonal has infinite energy by definition. -/
structure RegularPotential (V : ℝ → ℝ) (ρ : ℝ → ℝ) (μ : ProbabilityMeasure ℝ)
    (A B : ℝ) : Prop where
  endpoints : A < B
  smooth : ContDiff ℝ 4 V
  curvature : ∃ W : ℝ, 0 ≤ W ∧ ∀ x, -2*W ≤ iteratedDeriv 2 V x
  growth : ∃ α : ℝ, 0 < α ∧ ∃ R : ℝ, ∀ x, R < |x| → (2+α)*Real.log (1+|x|) < V x
  density_continuous : Continuous ρ
  density : (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  interior : ∀ x ∈ Ioo A B, 0 < ρ x
  outside : ∀ x ∉ Icc A B, ρ x = 0
  edge : ∃ sA sB : ℝ, 0 < sA ∧ 0 < sB ∧
    ∃ rA rB : ℝ → ℝ, (fun t => rA t-1) =O[𝓝 (0:ℝ)] (fun t => t) ∧
      (fun t => rB t-1) =O[𝓝 (0:ℝ)] (fun t => t) ∧
      ∀ t ∈ Icc 0 (B-A), ρ (A+t) = sA*Real.sqrt t*rA t ∧ ρ (B-t) = sB*Real.sqrt t*rB t
  equilibrium : ∃ M : ℝ,
    (∀ x y, x ≠ y → 0 ≤ V x/2 + V y/2 - Real.log |x-y| + (M+1)) ∧
    extendedEnergy V M μ ≠ ⊤ ∧
    ∀ ν : ProbabilityMeasure ℝ, ν ≠ μ → extendedEnergy V M μ < extendedEnergy V M ν

/-- Equation (2.2), with the original ordered simplex and with β left
general as in the published theorem. -/
def orderedGibbsLaw (β : ℝ) (V : ℝ → ℝ) (D : ℕ) : Measure (Fin D → ℝ) :=
  let w := (volume.restrict {x : Fin D → ℝ | StrictMono x}).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-β*(D:ℝ)*BohrBeyOrdered.energy V x)))
  (w univ)⁻¹ • w

/-- Imported BEY arXiv:1306.5728v3, Theorem 2.4 and (2.11). Index i.val+1
is the paper's rank k. Its classical locations obey (2.6). -/
def BeyTheorem24 : Prop :=
  ∀ (β : ℝ), 0 < β →
  ∀ (V ρ : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (A B : ℝ), RegularPotential V ρ μ A B →
  ∀ (γ : ∀ D, Fin D → ℝ),
    (∀ D i, γ D i ∈ Icc A B ∧ (μ : Measure ℝ).real (Iic (γ D i)) = (i.val+1:ℝ)/D) →
  ∀ ξ : ℝ, 0 < ξ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ D, N₀ ≤ D → ∀ i : Fin D,
      (orderedGibbsLaw β V D).real {x |
        (D:ℝ)^(-(2/3:ℝ)+ξ) * ((min (i.val+1) (D+1-(i.val+1)) : ℕ):ℝ)^(-(1/3):ℝ) <
          |x i-γ D i|} ≤ Real.exp (-(D:ℝ)^c)

theorem raw_regular {lam c M : ℝ} (hl : 0 < lam) (hc : 0 < c)
    (hM : ∀ x, 3*x^2-M ≤ bohrC4GlobalPotential (canonicalHeatQ lam) c x)
    (hf : extendedEnergy (bohrC4GlobalPotential (canonicalHeatQ lam) c) M (qLaw hl) ≠ ⊤)
    (hmin : ∀ ν : ProbabilityMeasure ℝ, ν ≠ qLaw hl →
      extendedEnergy (bohrC4GlobalPotential (canonicalHeatQ lam) c) M (qLaw hl) <
      extendedEnergy (bohrC4GlobalPotential (canonicalHeatQ lam) c) M ν) :
    RegularPotential (bohrC4GlobalPotential (canonicalHeatQ lam) c) (bohrRawQDensity lam)
      (qLaw hl) (-bohrRawRadius lam) (bohrRawRadius lam) := by
  let a := bohrRawRadius lam
  have ha := (bohr_raw_radius_lt_wall hl).1
  obtain ⟨hb,hg⟩ := BohrBeyPotential.bey_conditions hl hc
  obtain ⟨hC,R,hR,hshape⟩ := BohrBeyPotential.bey_raw_edge_shape hl
  refine ⟨by linarith, (bohr_c4_global_potential_properties hl hc).1,hb, ⟨1,one_pos,?_⟩,
    density_cont hl,rfl,?_,?_,?_,⟨M,fun x y _ => pairEnergy_nonneg hM (x,y),hf,hmin⟩⟩
  · convert hg using 1
    norm_num
  · exact fun x hx => (bohr_raw_q_density_support hl).1.mpr (abs_lt.mpr hx)
  · exact fun x hx => (bohr_raw_q_density_support hl).2 (le_of_not_ge fun h => hx (abs_le.mp h))
  · refine ⟨_,_,hC,hC,R,R,hR,hR,?_⟩
    intro t ht
    have H := hshape t ⟨ht.1,by linarith [ht.2]⟩
    exact ⟨H.2,H.1⟩

/-- Apply the published law before the dimension sequence is chosen.
The very same continuation supplies the variational field and the
per-slot rigidity hypothesis used by the clipping proof. -/
theorem selected_rigidity (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    ∃ c cRig : ℝ, 0 < c ∧ 0 < cRig ∧
      let V := bohrC4GlobalPotential q c
      (∀ x ∈ Icc (-a) a, 2*BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (a/2)) ∧
      (∀ x, a < |x| → 2*BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (a/2)) ∧
      ∃ N₀ : ℕ, ∀ D, N₀ ≤ D → ∀ i : Fin D,
        (bohrGlobalRawLaw D V).real {x | bohrRawRigidityRadius i < |x i - classicalLocation hl i|} ≤
          Real.exp (-(D:ℝ)^cRig) := by
  intro a q
  obtain ⟨c,hc,hinside,houtside,M,hM,hfin,hmin⟩ := selected_unique_equilibrium hl
  let V := bohrC4GlobalPotential q c
  have hreg := raw_regular hl hc hM hfin hmin
  let γ (D : ℕ) (i : Fin D) := classicalLocation hl i
  have hγ : ∀ D i, γ D i ∈ Icc (-a) a ∧ (qLaw hl : Measure ℝ).real (Iic (γ D i)) = (i.val+1:ℝ)/D :=
    fun D i => ⟨abs_le.mp (raw_locations hl i).1,qLaw_classical_rank hl i⟩
  obtain ⟨cRig,hRig,N₀,hN₀⟩ := bey 2 (by norm_num) V _ _ _ _ hreg γ hγ (1/3) (by norm_num)
  refine ⟨c,cRig,hc,hRig,hinside,houtside,N₀,?_⟩
  intro D hD i
  have H := hN₀ D hD i
  have eqLaw : orderedGibbsLaw 2 V D = bohrGlobalRawLaw D V :=
    BohrBeyOrdered.eq22_law (Nat.zero_lt_of_lt i.isLt) V
  rw [eqLaw,BohrBeyOrdered.eq211_radius] at H
  exact H


/-- Substitute the exact sequence and slots used by the clipping master.
In particular, its positive exponent and its finite-dimensional
per-slot rigidity hypothesis are consequences of the same import. -/
theorem rigidity_for_clipping (bey : BeyTheorem24) {lam : ℝ} (hl : 0 < lam)
    (D : ℕ → ℕ) (hDlim : Tendsto D atTop atTop) :
    let a := bohrRawRadius lam
    let q := canonicalHeatQ lam
    ∃ c cRig : ℝ, 0 < c ∧ 0 < cRig ∧
      let V := bohrC4GlobalPotential q c
      (∀ x ∈ Icc (-a) a, 2*BohrExteriorEquilibrium.logPotential lam x - V x = 2*Real.log (a/2)) ∧
      (∀ x, a < |x| → 2*BohrExteriorEquilibrium.logPotential lam x - V x < 2*Real.log (a/2)) ∧
      (∀ n (i : Fin (D n)), |classicalLocation hl i| ≤ a) ∧
      (∀ᶠ n in atTop, ∀ i : Fin (D n),
        (bohrGlobalRawLaw (D n) V).real {x |
          bohrRawRigidityRadius i < |x i-classicalLocation hl i|} ≤ Real.exp (-(D n:ℝ)^cRig)) := by
  intro a q
  obtain ⟨c,cRig,hc,hRig,hEq,hGap,N₀,hN₀⟩ := selected_rigidity bey hl
  refine ⟨c,cRig,hc,hRig,hEq,hGap,fun _ i => (raw_locations hl i).1,?_⟩
  exact (hDlim.eventually_ge_atTop N₀).mono fun n hn i => hN₀ _ hn i

#print axioms rigidity_for_clipping
#print axioms selected_rigidity
end SixBirdsBH.Replica.Gravitational.BohrBeyRigidity
