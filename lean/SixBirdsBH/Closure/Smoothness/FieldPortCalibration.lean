import SixBirdsBH.Closure.Smoothness.GroupedBellRecords
import SixBirdsBH.Closure.Smoothness.OrderedBareHistory

/-! Calibration before the two words. Work in a common purification with
the complete (unconditioned) flag instrument. The inverse-squeezed number
distribution is a property of the prepared field, not a Bell statistic. -/
noncomputable section
open scoped Matrix ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.FieldPortCalibration
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling FilteredPortSource
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

/-- Coordinate order qA, pA, qB, pB. -/
def energy (V : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (5/8) * (V 0 0 + V 1 1 + V 2 2 + V 3 3) + (3/4) * (V 0 2 - V 1 3) - 1

theorem entry_budget (V V₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, |V i j - V₀ i j| < (1/400-energy V₀)/4) :
    energy V < 1/400 := by
  simp only [abs_lt,energy] at *
  linarith [(h 0 0).2, (h 1 1).2, (h 2 2).2, (h 3 3).2, (h 0 2).2, (h 1 3).1]

theorem vacuum (p : ℕ → ℝ) (e : ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : HasSum p 1) (he : HasSum (fun i : ℕ => (i:ℝ)*p i) e) : 1 - p 0 ≤ e := by
  have hh : HasSum (fun i : ℕ => if i = 0 then p 0 else 0) (p 0) := by
    simpa using (hasSum_ite_eq (0:ℕ) (p 0))
  apply hasSum_le _ (ht.sub hh) he
  intro i
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, if_false, sub_zero]
    exact le_mul_of_one_le_left (hp i) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

abbrev Algebra (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  CMatrix Ports Ports →⋆ₐ[ℂ] (H →L[ℂ] H)

omit [CompleteSpace H] in
/-- No dimension factor: sum the two cross tests before using the norm. -/
theorem vector_bound (x y : H) (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) :
    (⟪x,A x⟫_ℂ).re - (⟪y,A y⟫_ℂ).re ≤ ‖x-y‖ * ‖x+y‖ := by
  have hh (u v : H) : (⟪u,A v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hA)) (norm_nonneg _)))
  have a := hh (x-y) (x+y)
  have b := hh (x+y) (x-y)
  rw [mul_comm ‖x+y‖] at b
  simp only [map_add, map_sub, inner_sub_left, inner_add_left, inner_add_right, inner_sub_right,
    Complex.add_re, Complex.sub_re] at a b
  linarith

omit [CompleteSpace H] in
theorem price (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : 1 - (⟪x,y⟫_ℂ).re^2 < 1/400) :
    ‖x-y‖ * ‖x+y‖ < 1/10 := by
  have he : (‖x-y‖ * ‖x+y‖)^2 = 4 * (1-(⟪x,y⟫_ℂ).re^2) := by
    rw [mul_pow, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hx, hy]
    change (1^2 - 2 * (⟪x,y⟫_ℂ).re + 1^2) * (1^2 + 2 * (⟪x,y⟫_ℂ).re + 1^2) = _
    ring
  nlinarith [sq_nonneg (‖x-y‖ * ‖x+y‖ - 1/10)]

/-- Diagonal high occupations all set the same two failure flags. Their
orthogonal residual vector remains in the Stinespring environment. -/
def filtered (J : Ports → L → H) (v w : L) : H :=
  (Real.sqrt (8/9) : ℂ) • J successZero v +
    ((Real.sqrt (8/9) : ℂ)/3) • J successOne v +
    (1/9:ℂ) • J FilteredPortSource.failure w

theorem source_functional (T : CMatrix Ports Ports) :
    (T * source.matrix).trace =
      (8/9)*T successZero successZero + (8/27)*T successZero successOne +
      (8/27)*T successOne successZero + (8/81)*T successOne successOne +
      (1/81)*T FilteredPortSource.failure FilteredPortSource.failure := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, source_entry,
    mul_add, ite_and, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- Matrix coefficient rule for the physical port tensor factor. -/
def Chart (π : Algebra H) (J : Ports → L → H) : Prop :=
  ∀ (T : CMatrix Ports Ports) i j v w, ⟪J i v, π T (J j w)⟫_ℂ = T i j * ⟪v,w⟫_ℂ

theorem nominal (π : Algebra H) (J : Ports → L → H) (hj : Chart π J)
    (v w : L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (T : CMatrix Ports Ports) :
    ⟪filtered J v w,π T (filtered J v w)⟫_ℂ = (T * source.matrix).trace := by
  have how : ⟪w,v⟫_ℂ = 0 := by rw [← inner_conj_symm, ho, map_zero]
  have hs : (Real.sqrt (8/9) : ℂ)^2 = 8/9 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold Chart at hj
  simp only [filtered, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hj, ho, how, inner_self_eq_norm_sq_to_K,
    hv, hw, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, source_functional]
  ring_nf
  simp only [hs]
  ring

theorem nominal_unit (π : Algebra H) (J : Ports → L → H) (hj : Chart π J)
    (v w : L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0) :
    ‖filtered J v w‖ = 1 := by
  have h := nominal π J hj v w hv hw ho 1
  rw [map_one, Matrix.one_mul, source.trace_one] at h
  change ⟪filtered J v w,filtered J v w⟫_ℂ = 1 at h
  have hr : ‖filtered J v w‖^2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    rfl
  nlinarith [norm_nonneg (filtered J v w)]

/-- The state price comes from the full vacuum class, not from either
of its eventual readouts. Use a phase-aligned purification of the vacuum
projection. The full purifier remains in the multiplicity space. -/
theorem calibrated (π : Algebra H) (J : Ports → L → H) (hj : Chart π J)
    (v w : L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (x : H) (hx : ‖x‖ = 1) (ρ : Density Ports)
    (hρ : ∀ T, (T * ρ.matrix).trace = ⟪x,π T x⟫_ℂ)
    (V V₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : ∀ i j, |V i j - V₀ i j| < (1/400-energy V₀)/4)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1)
    (he : HasSum (fun i : ℕ => (i:ℝ)*p i) (energy V))
    (h0 : p 0 = (⟪x,filtered J v w⟫_ℂ).re^2) :
    (1/2:ℝ)*traceNorm (ρ.matrix-source.matrix) < 1/20 := by
  letI : CStarAlgebra (Matrix Ports Ports ℂ) := {}
  obtain ⟨T,hT,h⟩ := traceNorm_attained (ρ.matrix-source.matrix)
  have hA := (NonUnitalStarAlgHom.norm_apply_le π T).trans hT
  have hu := nominal_unit π J hj v w hv hw ho
  have hd := (vacuum p (energy V) hp ht he).trans_lt (entry_budget V V₀ hV)
  rw [h0] at hd
  have hb := (vector_bound x (filtered J v w) (π T) hA).trans_lt (price x _ hx hu hd)
  rw [Matrix.mul_sub, Matrix.trace_sub, hρ, ← nominal π J hj v w hv hw ho,
    Complex.sub_re] at h
  linarith

#print axioms entry_budget
#print axioms vacuum
#print axioms vector_bound
#print axioms price
#print axioms source_functional
#print axioms nominal
#print axioms nominal_unit
#print axioms calibrated
end SixBirdsBH.Closure.Smoothness.FieldPortCalibration
