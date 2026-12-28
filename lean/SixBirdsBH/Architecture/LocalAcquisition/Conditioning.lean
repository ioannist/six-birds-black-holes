import SixBirdsBH.Architecture.LocalAcquisition.Source
import SixBirdsBH.Foundation.ClockLaw

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Architecture.LocalAcquisition
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Architecture SixBirdsBH.Access SixBirdsBH.Instruments
set_option maxHeartbeats 1200000
variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

/-- The empty selected subset is a legal context, including at empty radiation. -/
def emptyProbe : LocalProbe W k :=
  ⟨⟨∅,by simp⟩,(fun _ => 0),zeroWord _⟩

/-- A genuine source-independent full-support setting law. This is a finite
probability law, not a claim of an exact native-G random coin implementation. -/
def fullSupportSettings : FiniteLaw (LocalProbe W k) := by
  letI : Nonempty (LocalProbe W k) := ⟨emptyProbe⟩
  exact FiniteLaw.uniform _

theorem full_support_settings_positive (p : LocalProbe W k) :
    0<(fullSupportSettings (W:=W) (k:=k)).mass p := by
  letI : Nonempty (LocalProbe W k) := ⟨emptyProbe⟩
  change 0<(Fintype.card (LocalProbe W k) : ℝ)⁻¹
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

def probeConditional (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W)) (p : LocalProbe W k) :=
  (taggedLaw π ρ).conditional Prod.fst (fun tag => FiniteLaw.point tag.2) p

theorem weighted_probe_conditional (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W))
    (p : LocalProbe W k) (b : Bool) :
    π.mass p*(probeConditional π ρ p).mass b=(taggedLocalInstrument π).probability (p,b) ρ := by
  have h := (taggedLaw π ρ).weighted_conditional Prod.fst
    (fun tag => FiniteLaw.point tag.2) p b
  rw [tagged_setting_marginal] at h
  have hn : (∑ tag : LocalProbe W k × Bool,if tag.1=p then
      (taggedLaw π ρ).mass tag*(FiniteLaw.point tag.2).mass b else 0)=
      (taggedLaw π ρ).mass (p,b) := by
    simp [Fintype.sum_prod_type,FiniteLaw.point,mul_ite,ite_mul]
  rw [hn] at h
  exact h

/-- Exact law-level conditioning at a positively sampled setting. No finite
sample or single-shot estimation of this probability is asserted. -/
theorem supported_probe_conditional (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W))
    (p : LocalProbe W k) (hp : 0<π.mass p) :
    (probeConditional π ρ p).mass true=localProbeProbability p ρ := by
  apply (mul_left_cancel₀ hp.ne')
  rw [weighted_probe_conditional,tagged_true]

theorem supported_probability_bin (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W))
    (p : LocalProbe W k) (hp : 0<π.mass p) (N : ℕ) :
    probabilityBin N ((probeConditional π ρ p).mass true)=localProfile k N ρ p := by
  rw [supported_probe_conditional π ρ p hp]
  rfl

theorem null_setting_masses (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W))
    (p : LocalProbe W k) (hp : π.mass p=0) (b : Bool) :
    (taggedLocalInstrument π).probability (p,b) ρ=0 := by
  rw [tagged_probability,hp,zero_mul]

/-- The library's total posterior at a null setting falls back to the original
law; it is not a fictitious zero conditional row. -/
theorem null_setting_posterior (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W))
    (p : LocalProbe W k) (hp : π.mass p=0) :
    (taggedLaw π ρ).posterior Prod.fst p=taggedLaw π ρ := by
  have hm : ((taggedLaw π ρ).push Prod.fst).mass p=0 := by
    rw [tagged_setting_marginal]
    exact hp
  simp only [FiniteLaw.posterior,dif_pos hm]

theorem null_setting_conditional (π : FiniteLaw (LocalProbe W k)) (ρ : Density (Basis W))
    (p : LocalProbe W k) (hp : π.mass p=0) :
    probeConditional π ρ p=(taggedLaw π ρ).mixture (fun tag => FiniteLaw.point tag.2) := by
  unfold probeConditional FiniteLaw.conditional
  rw [null_setting_posterior π ρ p hp]

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

theorem original_tagged_law (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k)) :
    (originalTaggedInstrument (E:=E) t π).outcomeLaw (originalTaggedInput S ρ₀ t)=
      taggedLaw π (S.atCut ρ₀ t).marginalRight := by
  apply FiniteLaw.ext
  intro ⟨p,b⟩
  exact (original_tagged_probability S ρ₀ t π p b).trans (tagged_probability π p b _).symm

theorem original_reference_record_entry (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k))
    (p q : LocalProbe (Radiation order t) k) (b c : Bool)
    (r s : Basis (Hole order t) × Basis E) :
    (referenceRecord (taggedLocalInstrument π) (originalTaggedInput S ρ₀ t)).matrix
        ((p,b),r) ((q,c),s)=
      if (p,b)=(q,c) then π.mass p • Matrix.trace ((localBinaryPOVM p).effect b*
        referenceBlock (originalTaggedInput S ρ₀ t) r s) else 0 :=
  tagged_reference_entry π _ p q b c r s

/-- Conditioning the ACTUAL source/instrument outcome law returns the original
local profile; the setting is fixed before this arbitrary correlated source. -/
theorem original_actual_conditional_bin (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k))
    (p : LocalProbe (Radiation order t) k) (hp : 0<π.mass p) (N : ℕ) :
    probabilityBin N ((((originalTaggedInstrument (E:=E) t π).outcomeLaw (originalTaggedInput S ρ₀ t)).conditional
      Prod.fst (fun tag => FiniteLaw.point tag.2) p).mass true)=
        localProfile k N (S.atCut ρ₀ t).marginalRight p := by
  rw [original_tagged_law]
  exact supported_probability_bin π _ p hp N

theorem original_supported_probability_bin (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (π : FiniteLaw (LocalProbe (Radiation order t) k))
    (p : LocalProbe (Radiation order t) k) (hp : 0<π.mass p) (N : ℕ) :
    probabilityBin N ((probeConditional π (S.atCut ρ₀ t).marginalRight p).mass true)=
      localProfile k N (S.atCut ρ₀ t).marginalRight p :=
  supported_probability_bin π _ p hp N

end SixBirdsBH.Architecture.LocalAcquisition
#print axioms SixBirdsBH.Architecture.LocalAcquisition.weighted_probe_conditional
#print axioms SixBirdsBH.Architecture.LocalAcquisition.supported_probe_conditional
#print axioms SixBirdsBH.Architecture.LocalAcquisition.supported_probability_bin
#print axioms SixBirdsBH.Architecture.LocalAcquisition.null_setting_masses
#print axioms SixBirdsBH.Architecture.LocalAcquisition.null_setting_posterior
#print axioms SixBirdsBH.Architecture.LocalAcquisition.null_setting_conditional
#print axioms SixBirdsBH.Architecture.LocalAcquisition.original_supported_probability_bin

#print axioms SixBirdsBH.Architecture.LocalAcquisition.full_support_settings_positive

#print axioms SixBirdsBH.Architecture.LocalAcquisition.original_tagged_law
#print axioms SixBirdsBH.Architecture.LocalAcquisition.original_reference_record_entry
#print axioms SixBirdsBH.Architecture.LocalAcquisition.original_actual_conditional_bin
