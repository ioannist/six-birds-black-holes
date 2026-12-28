import SixBirdsBH.Replica.Gravitational.FermionBlend
import Mathlib.Analysis.Convex.Integral

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory
variable {ι : Type} [Fintype ι] (W : ι → List (Fin 2))

def values : Set (ι → ℝ) := (fun z : Tests => z ∘ W) '' bank

theorem half_closed {x y : ι → ℝ} (hx : x ∈ closure (values W)) (hy : y ∈ closure (values W)) :
    (fun j => (x j + y j)/2) ∈ closure (values W) := by
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_seq_limit.mp hy
  have hh : Tendsto (fun n j => (u n j + v n j)/2) atTop (𝓝 (fun j => (x j + y j)/2)) :=
    tendsto_pi_nhds.mpr fun j =>
      ((tendsto_pi_nhds.mp hu' j).add (tendsto_pi_nhds.mp hv' j)).div_const _
  refine isClosed_closure.mem_of_tendsto hh (.of_forall fun n => ?_)
  obtain ⟨a,ha,ha'⟩ := hu n
  obtain ⟨b,hb,hb'⟩ := hv n
  rw [←ha',←hb']
  exact subset_closure ⟨_,balance ha hb,rfl⟩

theorem convex : Convex ℝ (closure (values W)) := by
  intro x hx y hy a b ha hb he
  let z (t : ℝ) := t • x + (1-t) • y
  let U := z ⁻¹' closure (values W)
  have hc : IsClosed U := isClosed_closure.preimage (show Continuous z by unfold z; fun_prop)
  have h0 : (0:ℝ) ∈ U := by simpa [U,z] using hy
  have h1 : (1:ℝ) ∈ U := by simpa [U,z] using hx
  have hle : a ≤ 1 := by linarith
  obtain ⟨l,hl⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest
    (show (Icc 0 a ∩ U).Nonempty from ⟨0,⟨le_rfl,ha⟩,h0⟩)
  obtain ⟨r,hr⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc a 1 ∩ U).Nonempty from ⟨1,⟨hle,le_rfl⟩,h1⟩)
  obtain ⟨⟨hl0,hla⟩,hu⟩ := hl.1
  obtain ⟨⟨har,hr1⟩,hv⟩ := hr.1
  have hm : (l+r)/2 ∈ U := by
    have hm : z ((l+r)/2) = fun j => (z l j + z r j)/2 := by
      ext j; simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    exact show z _ ∈ _ from hm.symm ▸ half_closed W hu hv
  have heq : a = l := by
    rcases le_total ((l+r)/2) a with h|h
    · linarith [hl.2 (show (l+r)/2 ∈ Icc 0 a ∩ U from ⟨⟨by linarith,h⟩,hm⟩)]
    linarith [hr.2 (show (l+r)/2 ∈ Icc a 1 ∩ U from ⟨⟨h,by linarith⟩,hm⟩)]
  rw [show b = 1-a by linarith,heq]
  exact hu

#print axioms convex
end SixBirdsBH.Replica.Gravitational.Fermion
