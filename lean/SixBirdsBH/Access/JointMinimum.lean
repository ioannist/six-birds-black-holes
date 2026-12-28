import SixBirdsBH.Access.JointExteriorReadout

noncomputable section
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
variable {W B : Type*} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]

/-- Change only a proved upper bound on the same physical code. -/
def codeAtLargerDepth {cap d e : ℕ} (c : MultiCode W B cap d) (h : d≤e) : MultiCode W B cap e :=
  ⟨c.1,⟨c.2.1.val,(@mem_multiBoundedWords (AncillaWires W c.1.val)
    (ancillaWireFintype _) (ancillaWireDecidable _) _ e).mpr
      (((@mem_multiBoundedWords (AncillaWires W c.1.val) (ancillaWireFintype _)
        (ancillaWireDecidable _) _ d).mp c.2.1.property).trans h)⟩,c.2.2⟩

theorem larger_depth_same_readout {cap d e : ℕ} (c : MultiCode W B cap d) (h : d≤e)
    (ρ : Density (Basis W)) : codeReadout (codeAtLargerDepth c h) ρ=codeReadout c ρ := rfl

def JointExteriorCodeAt (d : ℕ) : Prop := ∃ c : MultiCode Bool Bool 0 d,∀ b,
  codeReadout c (jointExteriorInput b)=FiniteLaw.point b

/-- Exact total-instruction minimum for the declared zero-ancilla language;
both the lower bound and the finite existence witness are source-coupled. -/
theorem joint_exterior_exact_minimum (d : ℕ) : JointExteriorCodeAt d ↔ 2≤d := by
  constructor
  · rintro ⟨c,hc⟩
    by_contra hn
    have hd : d≤1 := by omega
    apply joint_exterior_depth_one_no_diary_code
    exact ⟨codeAtLargerDepth c hd,fun b => (larger_depth_same_readout c hd _).trans (hc b)⟩
  · intro hd
    exact ⟨codeAtLargerDepth jointYYCode hd,fun b =>
      (larger_depth_same_readout jointYYCode hd _).trans (joint_yy_code_readout b)⟩

theorem original_joint_exterior_exact_minimum (d : ℕ) :
    (∃ c : MultiCode Bool Bool 0 d,∀ b,
      codeReadout c ((jointRadiation b).reindex twoBasisEquiv.symm)=FiniteLaw.point b) ↔ 2≤d := by
  simpa only [joint_radiation_return] using joint_exterior_exact_minimum d

end SixBirdsBH.Access
