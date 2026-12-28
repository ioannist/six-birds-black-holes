import SixBirdsBH.Replica.Gravitational.ThermalWindowDomain

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Flow
variable (f : Flow H)

omit [CompleteSpace H] in
theorem compare {x : H} (hx : x ∈ f.vac ∨ x ∈ f.one) (hT : 0 ≤ T)
    {c : ℝ} (hb : ∀ t, ‖f.V (f.W t x)‖ ≤ c) :
    ‖f.U T x - f.W T x‖ ≤ |f.η| * c*T := by
  let y (t : ℝ) := f.U (T-t) (f.W t x)
  let v (s : ℝ) := (Complex.I*f.η) • f.U (T-s) (f.V (f.W s x))
  have hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (v t) (Set.Icc 0 T) t :=
    fun t _ => (f.path x hx T t).hasDerivWithinAt
  have hn : ∀ t ∈ Set.Ico 0 T, ‖v t‖ ≤ |f.η| * c := by
    intro t _
    simp only [v,norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hn T (Set.right_mem_Icc.mpr hT)
  rw [norm_sub_rev]
  simpa only [y,sub_zero,sub_self,f.start,f.initial] using he

omit [CompleteSpace H] in
theorem early {x : H} (hx : x ∈ f.vac) (hT : 0 ≤ T) :
    ‖f.U T x - f.W T x‖ ≤ |f.η| * ‖x‖*T := f.compare (.inl hx) hT (f.first_input hx)

def term (x : H) (T : ℝ) (L : ℝ → H ≃ₗᵢ[ℂ] H) (s : ℝ) :=
  (Complex.I*f.η) • L (T-s) (f.V (f.W s x))

theorem duhamel {x : H} (hx : x ∈ f.vac) (T : ℝ) :
    (∫ s in (0:ℝ)..T, f.term x T f.U s) = f.W T x - f.U T x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f.U (T-t) (f.W t x)) (f' := f.term x T f.U)
    (fun s _ => f.path x (.inl hx) T s) (f.integrable x hx T f.U (by simp))
  simpa only [sub_self,f.start,sub_zero,f.initial] using he

end Flow

#print axioms Flow.compare
#print axioms Flow.early
#print axioms Flow.term
#print axioms Flow.duhamel
end SixBirdsBH.Replica.Gravitational.ThermalWindow
