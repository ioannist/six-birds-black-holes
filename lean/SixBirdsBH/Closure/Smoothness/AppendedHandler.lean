import SixBirdsBH.Closure.Smoothness.InstalledBellAndPrefix

/-! Handler output as part of the actual measured instrument.
An imperfect computation need not agree with the ideal predicate.
Even the event requiring agreement on an accepted input has the floor. -/
noncomputable section
open scoped Matrix ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.AppendedHandler
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling SixBirdsBH.Instruments
open FilteredPortSource CompletedFlaggedBell GroupedBellRecords NormalRecordPrices
open MatchedPortReadouts FieldPortCalibration OrderedBareHistory FourDReadouts
open InstalledReadouts WholeRadiationChart ActiveBareLimits JointWordErrors
open SixBirdsBH.Access.TerminalField RawBareReadouts
set_option synthInstance.maxSize 1850
set_option maxHeartbeats 1900000

open InstalledBellAndPrefix

abbrev Delivered := Fine × Bool

/-- Only the comparator has a deterministic result bit. -/
def appendIdeal {I : Type} (X : CQ Fine I) : CQ Delivered I :=
  fun z => if z.2 = decide (z.1 ∈ completedRecords) then X z.1 else 0

def yes (checked : Bool) : Finset Delivered :=
  Finset.univ.filter fun z => z.2 = true ∧ (checked = false ∨ z.1 ∈ completedRecords)

theorem failed (c : Fine) (hc : c.2 ≠ (0,0)) (b : Bool) : (c,b) ∉ yes true := by
  simp [yes,completedRecords,hc]

variable {I : Type} [Fintype I]

theorem normalized_append (X : CQ Fine I) :
    ∑ z, ((appendIdeal X z).trace).re = ∑ c, ((X c).trace).re := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : c ∈ completedRecords <;> simp [appendIdeal,h]

theorem ideal_result (X : CQ Fine I) (b : Bool) :
    mass (yes b) (appendIdeal X) = mass completedRecords X := by
  rw [mass,yes,Finset.sum_filter,Fintype.sum_prod_type,mass,
    ← Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun c => c ∈ completedRecords)]
  · rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    apply Finset.sum_congr rfl
    intro c hc
    simp [appendIdeal,hc]
  · intro c _ h
    by_contra hc
    simp [appendIdeal,hc] at h

variable {N : ℕ} {u : ℝ} {R : Type} [Fintype R] [DecidableEq R]
  {T : Type} [Fintype T] [LinearOrder T]

theorem measured_bit (ρ : Density (Port R))
    (hc : (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20)
    (X : CQ Delivered (Port R)) (hn : ∑ c, (X c).trace.re = 1) (hu : u ≤ 1/1024)
    (h : record N u (33/64000) X (appendIdeal (blocks (test R) ρ))) (b : Bool) :
    147559/207360 < mass (yes b) X := by
  have hh := (abs_le.mp (mass_stability (yes b) X (appendIdeal (blocks (test R) ρ))
    (hn.trans ((normalized_append _).trans (normalized _ _)).symm))).1
  rw [ideal_result,marginal] at hh
  linarith [record_bound h,ideal_mass (ports ρ) hc]

theorem with_prefix (ρ : Density (Port R))
    (hc : (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20)
    (X : CQ Delivered (Port R)) (hn : ∑ c, (X c).trace.re = 1) (hu : u ≤ 1/1024)
    (h : record N u (33/64000) X (appendIdeal (blocks (test R) ρ)))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8*step < 21/100) (hr : reference < 5*step) (ha : actual-reference ≤ 3*step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ) (receipt release : T)
    (hcal : schedule N u (outer (ports ρ)) (Density.pure f hf) P receipt release) :
    (∀ b, 147559/207360 < mass (yes b) X) ∧ scale*actual < 21/100*scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  refine ⟨measured_bit ρ hc X hn hu h,?_,WholeBareCalendar.margins (ports ρ) f hf P receipt release hc
    (timeline hu hcal)⟩
  rw [mul_comm scale]
  exact mul_lt_mul_of_pos_right (by linarith) hM

/-- Allow any additional fixed count m of flat-gate preparation,
restoration, padding or recording calls in the same reservation.
The 47 fallback calls precede the split. They are charged on each word. -/
theorem reservations {M : ℝ} (hm : 0 < M) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧
      (6605+(m:ℝ))*η < M/100 ∧ (47+(m:ℝ))*ξ < w := by
  refine ⟨M/(200*(6605+(m:ℝ))),w/(2*(47+(m:ℝ))),by positivity,by positivity,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

/- The extra phase in the scratch-uncomputing Toffoli. It is
obtained with the same central one-body occupation generator. -/
open PhysicalProcessor OccupiedContact Real in
theorem eighth_turn :
    let z := Complex.exp ((π:ℂ)/4*Complex.I)
    let W := SpectralContact.run (-P) 0 (-π/4)
    W *ᵥ ket 0 = ket 0 ∧ W *ᵥ ket 1 = z • ket 1 ∧ z^4 = -1 ∧ z^8 = 1 := by
  intro z W
  have he : z^4 = -1 := by
    unfold z
    rw [← Complex.exp_nat_mul,show (↑(4:ℕ):ℂ)*((π:ℂ)/4*Complex.I) = π*Complex.I by
      push_cast; ring,Complex.exp_pi_mul_I]
  have hw : W = NormedSpace.exp (((π:ℂ)/4*Complex.I) • P) := by
    simp [W,SpectralContact.run,neg_div,neg_smul]
  rw [hw]
  refine ⟨?_,?_,he,by rw [show 8 = 4*2 from rfl, pow_mul, he]; norm_num⟩
  · have h := eigen (((π:ℂ)/4*Complex.I) • P) (ket 0) 0 (by
      funext i; fin_cases i <;> simp [P,ket])
    simpa using h
  · exact eigen _ _ _ (by
      rw [Matrix.smul_mulVec]
      congr 1
      funext i
      fin_cases i <;> simp [P,ket])

#print axioms eighth_turn

#print axioms failed
#print axioms normalized_append
#print axioms ideal_result
#print axioms measured_bit
#print axioms with_prefix
#print axioms reservations

end SixBirdsBH.Closure.Smoothness.AppendedHandler
