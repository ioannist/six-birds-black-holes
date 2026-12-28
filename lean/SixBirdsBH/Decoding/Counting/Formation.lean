import SixBirdsBH.Decoding.Counting.Fidelity

/-! Exact formation-average return. Physical formation weights are distinct
from the measure on diary-label permutations. One common complete decoder is
used before and after the mixture argument. Only positively weighted rows are
returned; a zero-weight countercontrol is retained explicitly. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.Counting.Formation
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.Counting.Fidelity
variable {F I : Type*} [Fintype F] [Fintype I] [DecidableEq I]

/-- Actual linearity of the trace readout, not a supplied row-response law. -/
theorem trace_fidelity_mixture (P rho : Density I) (rows : F → Density I)
    (w : F → ℝ) (hmix : rho.matrix=∑f,(w f : ℂ) • (rows f).matrix) :
    (Matrix.trace (P.matrix*rho.matrix)).re=
      ∑f,w f*(Matrix.trace (P.matrix*(rows f).matrix)).re := by
  rw [hmix,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Matrix.mul_smul,Matrix.trace_smul]
  simp [smul_eq_mul]

/-- Extremality is earned from normalization, PSD saturation and positive
weights. Rows outside the physical support are deliberately excluded. -/
theorem unit_mixture_supported_pure (P rho : Density I) (hp : HasPureKet P)
    (rows : F → Density I) (w : F → ℝ) (hw : ∀f,0≤w f)
    (hsum : ∑f,w f=1) (hmix : rho.matrix=∑f,(w f : ℂ) • (rows f).matrix)
    (hf : (Matrix.trace (P.matrix*rho.matrix)).re=1) :
    ∀f,0<w f → rows f=P := by
  have havg := trace_fidelity_mixture P rho rows w hmix
  have hgap : ∑f,w f*(1-(Matrix.trace (P.matrix*(rows f).matrix)).re)=0 := by
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hsum,←havg,hf]
    ring
  have hnonneg (f : F) : 0≤w f*(1-(Matrix.trace (P.matrix*(rows f).matrix)).re) :=
    mul_nonneg (hw f) (sub_nonneg.mpr (pure_fidelity_upper P (rows f) hp))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ => hnonneg f)).mp hgap
  intro f hpos
  apply unit_pure_fidelity_exact P (rows f) hp
  have he := hz f (Finset.mem_univ f)
  have hh : 1-(Matrix.trace (P.matrix*(rows f).matrix)).re=0 :=
    (mul_eq_zero.mp he).resolve_left (ne_of_gt hpos)
  linarith

/-- The ordinary finite uniform formation law has full support. -/
theorem unit_uniform_mixture_pure [Nonempty F] (P rho : Density I) (hp : HasPureKet P)
    (rows : F → Density I)
    (hmix : rho.matrix=(Fintype.card F : ℂ)⁻¹ • ∑f,(rows f).matrix)
    (hf : (Matrix.trace (P.matrix*rho.matrix)).re=1) : ∀f,rows f=P := by
  let w : F → ℝ := fun _ => (Fintype.card F : ℝ)⁻¹
  have hn : (0 : ℝ)<Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hw (f : F) : 0<w f := inv_pos.mpr hn
  have hs : ∑f,w f=1 := by
    simp [w,ne_of_gt hn]
  have hm : rho.matrix=∑f,(w f : ℂ) • (rows f).matrix := by
    rw [hmix,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp [w]
  exact fun f => unit_mixture_supported_pure P rho hp rows w (fun f => (hw f).le) hs hm hf f (hw f)

section Channels
variable {A K : Type*} [Fintype A] [DecidableEq A] [Fintype K]

/-- The physical channel transports the actual input mixture before applying
pure-output extremality. Its Kraus environment is discarded as usual. -/
theorem channel_transports_mixture (M : KrausFamily A I K) (rho : Density A)
    (rows : F → Density A) (w : F → ℝ)
    (hmix : rho.matrix=∑f,(w f : ℂ) • (rows f).matrix) :
    (M.apply rho).matrix=∑f,(w f : ℂ) • (M.apply (rows f)).matrix := by
  change krausMap M.op rho.matrix=_
  rw [hmix,krausMap_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact krausMap_smul M.op (w f : ℂ) (rows f).matrix

theorem common_decoder_supported_pure (M : KrausFamily A I K)
    (P : Density I) (hp : HasPureKet P) (rho : Density A)
    (rows : F → Density A) (w : F → ℝ) (hw : ∀f,0≤w f)
    (hsum : ∑f,w f=1) (hmix : rho.matrix=∑f,(w f : ℂ) • (rows f).matrix)
    (hf : (Matrix.trace (P.matrix*(M.apply rho).matrix)).re=1) :
    ∀f,0<w f → M.apply (rows f)=P :=
  unit_mixture_supported_pure P (M.apply rho) hp (fun f => M.apply (rows f)) w hw hsum
    (channel_transports_mixture M rho rows w hmix) hf
end Channels

section CoherentReturn
variable {R A G : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype G]
  {K : F → Type*} [∀f,Fintype (K f)]

/-- A single decoder's unit Bell fidelity on the formation average earns the
ALL-operator return for EVERY positively weighted formation component. -/
theorem averaged_unit_fidelity_conditioned_all_operators
    (N : ∀f,KrausFamily R A (K f)) (M : KrausFamily A R G)
    (rho : Density (R × A)) (w : F → ℝ) (hw : ∀f,0≤w f) (hsum : ∑f,w f=1)
    (hmix : rho.matrix=∑f,(w f : ℂ) • (((N f).withReference R).apply (bellDensity R)).matrix)
    (hf : (Matrix.trace ((bellDensity R).matrix*((M.withReference R).apply rho).matrix)).re=1)
    (f : F) (hpos : 0<w f) (P : CMatrix R R) :
    krausMap M.op (krausMap (N f).op P)=P := by
  have he := common_decoder_supported_pure (M.withReference R) (bellDensity R)
    (show HasPureKet (bellDensity R) from ⟨_,rfl⟩) rho
    (fun f => ((N f).withReference R).apply (bellDensity R)) w hw hsum hmix hf f hpos
  have hr := M.recovery_left_inverse (((N f).withReference R).apply (bellDensity R)) he P
  rw [←(N f).encodedOperator_apply,encodedOperator_bell] at hr
  exact hr

/-- This is the pointwise source-catalogue response required by counting.
No formation-dependent decoder or response hypothesis has been introduced. -/
theorem averaged_unit_fidelity_conditioned_basis
    (N : ∀f,KrausFamily R A (K f)) (M : KrausFamily A R G)
    (rho : Density (R × A)) (w : F → ℝ) (hw : ∀f,0≤w f) (hsum : ∑f,w f=1)
    (hmix : rho.matrix=∑f,(w f : ℂ) • (((N f).withReference R).apply (bellDensity R)).matrix)
    (hf : (Matrix.trace ((bellDensity R).matrix*((M.withReference R).apply rho).matrix)).re=1)
    (f : F) (hpos : 0<w f) (r : R) : M.apply ((N f).apply (basisState r))=basisState r :=
  density_ext (averaged_unit_fidelity_conditioned_all_operators N M rho w hw hsum hmix hf f hpos
    (basisState r).matrix)
end CoherentReturn

/-- Positive support is essential: the unseen row may be orthogonal while
its zero-weight mixture still equals the target with unit fidelity. -/
theorem zero_weight_row_control :
    let P : Density Bool := basisState false
    let rows : Bool → Density Bool := fun b => basisState b
    let w : Bool → ℝ := fun b => if b then 0 else 1
    (∑b,w b)=1 ∧ P.matrix=(∑b,(w b : ℂ) • (rows b).matrix) ∧
      (Matrix.trace (P.matrix*P.matrix)).re=1 ∧ rows true≠P := by
  dsimp
  refine ⟨by simp [Fintype.sum_bool],?_,?_,?_⟩
  · simp [Fintype.sum_bool]
  · norm_num [basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.mul_apply,Fintype.sum_bool]
  · intro he
    have hh := congrArg (fun rho : Density Bool => rho.matrix true true) he
    norm_num [basisState,Density.pure,Matrix.vecMulVec] at hh

#print axioms trace_fidelity_mixture
#print axioms unit_mixture_supported_pure
#print axioms unit_uniform_mixture_pure
#print axioms channel_transports_mixture
#print axioms common_decoder_supported_pure
#print axioms averaged_unit_fidelity_conditioned_all_operators
#print axioms averaged_unit_fidelity_conditioned_basis
#print axioms zero_weight_row_control
end SixBirdsBH.Decoding.Counting.Formation
