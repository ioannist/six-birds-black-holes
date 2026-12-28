import SixBirdsBH.Replica.Gravitational.BohrEmissionInstrument
import Mathlib.Data.Nat.Log

/-! Packet dimensions and charged static widths of the selected
streaming receiver. Coincident Bohr differences use one packet label. -/
noncomputable section
open Finset

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I]

theorem bohr_packet_card_bound (E : I → ℝ) :
    Fintype.card (Option (EmissionFrequency E)) ≤
      1 + (Fintype.card I * (Fintype.card I - 1)) / 2 := by
  classical
  let positive := (univ : Finset (I × I)).filter (fun p => E p.2 < E p.1)
  let negative := positive.map (Equiv.prodComm I I).toEmbedding
  have himage : emissionFrequencies E = positive.image (fun p => E p.1 - E p.2) := by
    ext w
    simp only [mem_emission_frequencies, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
      positive]
    aesop
  have hcard : (emissionFrequencies E).card ≤ positive.card := by
    rw [himage]
    exact Finset.card_image_le
  have hdis : Disjoint positive negative := by
    apply Finset.disjoint_left.mpr
    intro p hp hneg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hneg
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hq).2
    exact (lt_asymm h₁) h₂
  have hcover : positive ∪ negative ⊆ (univ : Finset I).offDiag := by
    intro p hp
    simp only [mem_offDiag, mem_univ, true_and]
    rcases Finset.mem_union.mp hp with hp | hp
    · have hlt := (Finset.mem_filter.mp hp).2
      intro he
      exact hlt.ne (congrArg E he.symm)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      have hlt := (Finset.mem_filter.mp hq).2
      exact fun he => hlt.ne (congrArg E he)
  have hsum := Finset.card_le_card hcover
  have hmul : Fintype.card I * (Fintype.card I - 1) =
      Fintype.card I * Fintype.card I - Fintype.card I := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [card_union_of_disjoint hdis, show negative.card = positive.card from Finset.card_map _,
    offDiag_card, card_univ, ← hmul] at hsum
  have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
    (by simpa [Nat.mul_two] using hsum :
      positive.card * 2 ≤ Fintype.card I * (Fintype.card I - 1))
  simp only [Fintype.card_option, Fintype.card_coe]
  omega

def bohrPacketWires (E : I → ℝ) : ℕ :=
  Nat.clog 2 (Fintype.card (Option (EmissionFrequency E)))

/-- Every actual frequency packet has a fixed binary-register encoding at
the ceiling-log width used in the resource bill. -/
def bohrPacketEncoding (E : I → ℝ) :
    Option (EmissionFrequency E) ↪ Fin (2 ^ bohrPacketWires E) := by
  let e := (Fintype.equivFin (Option (EmissionFrequency E))).toEmbedding.trans
    (Fin.castLEEmb (Nat.le_pow_clog (by norm_num : 1 < 2) _))
  exact e.trans (Equiv.swap (e none) 0).toEmbedding

theorem bohr_packet_vacuum_encoded_zero (E : I → ℝ) :
    bohrPacketEncoding E none = 0 := by
  exact Equiv.swap_apply_left _ _

/-- For a nontrivial qubit diary the packet width is bounded by the
two-diary memory width. The static layout still charges every packet. -/
theorem bohr_packet_wires_le (E : I → ℝ) {d : ℕ}
    (hI : Fintype.card I = 2 ^ d) :
    bohrPacketWires E ≤ 2 * d := by
  apply Nat.clog_le_of_le_pow
  have h := bohr_packet_card_bound E
  rw [hI] at h
  rw [Nat.mul_comm, pow_mul, pow_two]
  have hpos : 0 < 2 ^ d := by positivity
  have hone : 1 ≤ 2 ^ d := hpos
  have hsub : 2 ^ d * (2 ^ d - 1) + 2 ^ d = 2 ^ d * 2 ^ d := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hone]
  omega

#print axioms bohr_packet_card_bound
#print axioms bohrPacketEncoding
#print axioms bohr_packet_vacuum_encoded_zero
#print axioms bohr_packet_wires_le

end SixBirdsBH.Replica.Gravitational
