import SixBirdsBH.Closure.Smoothness.TrainSeries

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {f g : ℕ → ℝ} {a b z : ℝ}

def Agree (f g : ℕ → ℝ) :=
  ∀ z ∈ Ioo (0:ℝ) 1, ∃ t, Series f z t ∧ Series g z t

theorem Agree.head (h : Agree f g) (hf : Summable f) (hg : Summable g) :
    f 0 = g 0 := by
  apply tendsto_nhds_unique (zeroth hf)
  apply (zeroth hg).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with z hz
  obtain ⟨t,ht,hu⟩ := h z hz
  exact hu.tsum_eq.trans ht.tsum_eq.symm

theorem Agree.shift (h : Agree f g) (he : f 0 = g 0) :
    Agree (fun n => f (n+1)) (fun n => g (n+1)) := by
  intro z hz
  obtain ⟨t,ht,hu⟩ := h z hz
  exact ⟨_,tail ht hz.1.ne',he.symm ▸ tail hu hz.1.ne'⟩

theorem Agree.all (h : Agree f g) (hf : Summable f) (hg : Summable g) :
    f = g := by
  funext n
  induction n generalizing f g with
  | zero => exact h.head hf hg
  | succ n ih =>
    exact ih (h.shift (h.head hf hg)) ((summable_nat_add_iff 1).2 hf)
      ((summable_nat_add_iff 1).2 hg)

theorem free (hf : Series f 1 a) : Summable f := by
  simpa using hf.summable

theorem constant : ∃ f : ℕ → ℝ, ∀ z : ℝ, Series f z 1 := by
  refine ⟨fun n => if n = 0 then 1 else 0,fun z => ?_⟩
  have h := hasSum_ite_eq (0:ℕ) (1:ℝ)
  unfold Series
  convert h using 1
  funext n
  by_cases hn : n = 0 <;> simp [hn]

#print axioms Agree.head
#print axioms Agree.shift
#print axioms Agree.all
#print axioms free
#print axioms constant
end SixBirdsBH.Closure.Smoothness.CompactReader
