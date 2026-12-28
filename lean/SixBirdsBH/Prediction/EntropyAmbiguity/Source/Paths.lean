import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Swap
import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Mask

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Evaporation.GeometricFrontier

theorem swap_zero4 (x : Basis (Fin 4)) : swapBits (0 : Fin 4) 1 x=zeroWord (Fin 4) ↔ x=zeroWord (Fin 4) := by
  constructor
  · intro h
    have hh:=congrArg (swapBits (0 : Fin 4) 1) h
    simpa [swapBits_invol,swapBits,zeroWord] using hh
  · intro h;subst x;rfl

theorem swap_flag02 : swapBits (0 : Fin 4) 1 (pairFlag (0 : Fin 4) 2)=pairFlag (1 : Fin 4) 2 := by
  funext q
  fin_cases q <;> norm_num [swapBits,pairFlag,Equiv.swap_apply_def] <;> decide

theorem swap_flag4 (x : Basis (Fin 4)) :
    swapBits (0 : Fin 4) 1 x=pairFlag (0 : Fin 4) 2 ↔ x=pairFlag (1 : Fin 4) 2 := by
  constructor
  · intro h
    have hh:=congrArg (swapBits (0 : Fin 4) 1) h
    simpa only [swapBits_invol,swap_flag02] using hh
  · intro h;subst x
    have hh:=congrArg (swapBits (0 : Fin 4) 1) swap_flag02
    simpa only [swapBits_invol] using hh.symm

theorem swapped_catKet4 (x : Basis (Fin 4)) :
    catKet (zeroWord (Fin 4)) (pairFlag (0 : Fin 4) 2) (swapBits (0 : Fin 4) 1 x)=
      catKet (zeroWord (Fin 4)) (pairFlag (1 : Fin 4) 2) x := by
  simp only [catKet,swap_zero4,swap_flag4]

theorem C_full_density : circuitZeroDensity (rootLeftWord4 bellWord localSwap)=
    catDensity (zeroWord (Fin 4)) (pairFlag (1 : Fin 4) 2) (pairFlag_ne_zero 1 2) := by
  apply density_ext
  ext x y
  change ((basisState (zeroWord (Fin 4))).encode
    (cliffordCircuitMatrix (pairWord (0 : Fin 4) 2 (by decide) bellWord ++
      pairWord (0 : Fin 4) 1 (by decide) localSwap)) _).matrix x y = _
  rw [SixBirdsBH.Examples.basis_encoded_matrix,pair_swap_zero_column,pair_swap_zero_column,
    pair_bell_column,pair_bell_column,swapped_catKet4,swapped_catKet4]
  rfl

theorem zero_actual_cut_entropy (t : ℕ) :
    renyiTwoBits (((circuitZeroDensity ([] : List (CliffordGate (Fin 4)))).reindex
      (numericOriginalCut4 t)).marginalRight)=0 := by
  unfold circuitZeroDensity
  simp only [cliffordCircuitMatrix]
  rw [density_encode_identity,basisState_reindex]
  change renyiTwoBits ((basisState (zeroWord (Radiation originalOrder4 t),zeroWord (Hole originalOrder4 t))).marginalRight)=0
  rw [← basisState_tensor,density_tensor_marginal]
  exact (basisState_hasPureKet _).entropy_zero

theorem right_empty_prefix4 (w0 wL : List (CliffordGate Bool)) (t : ℕ) :
    prefixWord4 w0 wL [] t=if t=0 then [] else rootLeftWord4 w0 wL := by
  by_cases h0 : t=0 <;> by_cases h2 : t≤2 <;>
    simp [prefixWord4,fullWord4,pairWord,h0,h2]

def scheduleA := originalNetworkSchedule4 [] [] []
def scheduleB := originalNetworkSchedule4 bellWord [] []
def scheduleC := originalNetworkSchedule4 bellWord localSwap []
def scheduleD := originalNetworkSchedule4 [] bellWord []

theorem original_A_entropy (t : ℕ) : scheduleA.entropy originalZeroInput4 t=0 := by
  rw [scheduleA,original_zero_entropy4]
  simp only [prefixWord4,rootLeftWord4,fullWord4,pairWord,List.map_nil,List.nil_append]
  split_ifs <;> exact zero_actual_cut_entropy _

theorem original_B_entropy (t : ℕ) : scheduleB.entropy originalZeroInput4 t=
    if t=1 ∨ t=2 then 1 else 0 := by
  rw [scheduleB,original_zero_entropy4,right_empty_prefix4]
  by_cases h0 : min t 4=0
  · simp only [if_pos h0]
    rw [zero_actual_cut_entropy]
    have ht : t=0 := by omega
    simp [ht]
  · simp only [if_neg h0]
    change renyiTwoBits (((circuitZeroDensity (pairWord (0 : Fin 4) 2 (by decide) bellWord)).reindex
      (numericOriginalCut4 (min t 4))).marginalRight) = _
    rw [pair_bell_density,actual_pair_cut_entropy]
    norm_num
    split_ifs <;> simp_all <;> omega

theorem original_C_entropy (t : ℕ) : scheduleC.entropy originalZeroInput4 t=
    if t=2 then 1 else 0 := by
  rw [scheduleC,original_zero_entropy4,right_empty_prefix4]
  by_cases h0 : min t 4=0
  · simp only [if_pos h0]
    rw [zero_actual_cut_entropy]
    have ht : t=0 := by omega
    simp [ht]
  · simp only [if_neg h0]
    rw [C_full_density,actual_pair_cut_entropy]
    norm_num
    split_ifs <;> simp_all <;> omega

theorem original_D_entropy (t : ℕ) : scheduleD.entropy originalZeroInput4 t=
    if t=1 then 1 else 0 := by
  rw [scheduleD,original_zero_entropy4,right_empty_prefix4]
  by_cases h0 : min t 4=0
  · simp only [if_pos h0]
    rw [zero_actual_cut_entropy]
    have ht : t=0 := by omega
    simp [ht]
  · simp only [if_neg h0]
    change renyiTwoBits (((circuitZeroDensity (pairWord (0 : Fin 4) 1 (by decide) bellWord)).reindex
      (numericOriginalCut4 (min t 4))).marginalRight) = _
    rw [pair_bell_density,actual_pair_cut_entropy]
    norm_num
    split_ifs <;> simp_all <;> omega

#print axioms C_full_density
#print axioms zero_actual_cut_entropy
#print axioms right_empty_prefix4
#print axioms original_A_entropy
#print axioms original_B_entropy
#print axioms original_C_entropy
#print axioms original_D_entropy
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
