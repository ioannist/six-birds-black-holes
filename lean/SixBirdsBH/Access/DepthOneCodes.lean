import SixBirdsBH.Access.XZBlindness

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Instruments SixBirdsBH.Decoding
variable {W B : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype B] [DecidableEq B]

theorem depth_one_y_readout_equal (ρ σ : Density (Basis W)) (c : ℂ)
    (he : ρ.matrix-σ.matrix=c • FiniteTensor.matrix (fun _ : W => yMatrix))
    (w : List (MultiInstruction W)) (hw : multiDepth w≤1) (decode : MultiHistory w → B) :
    multiReadout w decode ρ=multiReadout w decode σ := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : MultiHistory w,if decode h=b then (multiProgram w).probability h ρ else 0)=
    ∑ h : MultiHistory w,if decode h=b then (multiProgram w).probability h σ else 0
  simp_rw [depth_one_y_blind ρ σ c he w hw]

/-- Every free classical map and every returned quantum output subset is
included. The cap is zero; extra ancillas require a new obstruction proof. -/
theorem depth_one_zero_ancilla_codes_equal (ρ σ : Density (Basis W)) (c : ℂ)
    (he : ρ.matrix-σ.matrix=c • FiniteTensor.matrix (fun _ : W => yMatrix))
    (code : MultiCode W B 0 1) : codeReadout code ρ=codeReadout code σ := by
  rcases code with ⟨⟨a,ha⟩,⟨w,hw⟩,out,decode⟩
  have ha0 : a=0 := by omega
  subst a
  change realizedReadout 0 w out decode ρ=realizedReadout 0 w out decode σ
  rw [zero_ancilla_readout,zero_ancilla_readout]
  apply depth_one_y_readout_equal ρ σ c he w _ decode
  exact (@mem_multiBoundedWords (AncillaWires W 0) (ancillaWireFintype 0)
    (ancillaWireDecidable 0) w 1).mp hw

end SixBirdsBH.Access
