import SixBirdsBH.Decoding.QuantumCode

noncomputable section
set_option maxHeartbeats 800000
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {W D : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- Regrading changes only the proof of admissibility, preserving the actual
program, preparation, quantum output and output-wire chart. -/
def QuantumCode.weaken {a d a' d' : ℕ} (c : QuantumCode W D a d)
    (ha : a≤a') (hd : d≤d') : QuantumCode W D a' d' :=
  ⟨⟨⟨c.1.1.val,by have := c.1.1.isLt; omega⟩,
    ⟨c.1.2.1.val,(mem_multiBoundedWords (W:=AncillaWires W c.1.1.val) c.1.2.1.val d').mpr
      (((mem_multiBoundedWords (W:=AncillaWires W c.1.1.val) c.1.2.1.val d).mp c.1.2.1.property).trans hd)⟩,
    c.1.2.2.1,c.1.2.2.2⟩,c.2⟩

theorem QuantumCode.weaken_run {a d a' d' : ℕ} (c : QuantumCode W D a d)
    (ha : a≤a') (hd : d≤d') (ρ : Density (Basis D × Basis W)) :
    quantumCodeRun (QuantumCode.weaken c ha hd) ρ=quantumCodeRun c ρ := rfl

theorem quantum_exact_at_monotone (ρ : Density (Basis D × Basis W))
    {a d a' d' : ℕ} (h : QuantumExactAt ρ a d) (ha : a≤a') (hd : d≤d') : QuantumExactAt ρ a' d' := by
  obtain ⟨c,hc⟩ := h
  exact ⟨QuantumCode.weaken c ha hd,hc⟩

theorem quantum_approx_at_monotone (ρ : Density (Basis D × Basis W)) (ε : ℝ)
    {a d a' d' : ℕ} (h : QuantumApproxAt ρ a d ε) (ha : a≤a') (hd : d≤d') : QuantumApproxAt ρ a' d' ε := by
  obtain ⟨c,hc⟩ := h
  exact ⟨QuantumCode.weaken c ha hd,hc⟩

theorem quantum_zero_word {a : ℕ} (c : QuantumCode W D a 0) : c.1.2.1.val=[] :=
  List.length_eq_zero_iff.mp (Nat.le_zero.mp ((mem_multiBoundedWords (W:=AncillaWires W c.1.1.val) c.1.2.1.val 0).mp c.1.2.1.property))

end SixBirdsBH.Decoding
