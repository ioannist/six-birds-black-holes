import SixBirdsBH.Decoding.MultiwirePrograms

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

def sdgValue (b : Qubit) : ℂ := if b=0 then 1 else -Complex.I

theorem sdg_diagonal : OneGate.sdg.matrix=Matrix.diagonal sdgValue := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [OneGate.matrix,SingleClifford.matrix,sdgValue,Matrix.diagonal_apply]

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem placed_sdg_diagonal (q : W) :
    (PlacedGate.single .sdg q).matrix=Matrix.diagonal (fun b : Basis W => sdgValue (b q)) := by
  ext a b
  change (CliffordGate.single .sdg q).matrix a b=_
  rw [singleGate_matrix_apply]
  change OneGate.sdg.matrix (a q) (b q)*_= _
  rw [sdg_diagonal]
  by_cases hab : a=b
  · subst b; simp [Matrix.diagonal_apply]
  · by_cases hq : a q=b q
    · have hr : (fun w : {w : W // w≠q} => a w.val)≠(fun w => b w.val) := by
        intro he
        apply hab
        funext w
        by_cases hw : w=q
        · simpa [hw] using hq
        · exact congrFun he ⟨w,hw⟩
      simp [Matrix.diagonal_apply,hq,hr,hab]
    · simp [Matrix.diagonal_apply,hq,hab]

def phaseGateValue (g : PlacedGate W) (b : Basis W) : ℂ :=
  match g with | .single _ q => sdgValue (b q) | .cx _ => 1

theorem phase_word_diagonal (w : List (PlacedGate W))
    (hw : ∀ g∈w,∃ q : W,g=.single .sdg q) :
    placedWordMatrix w=Matrix.diagonal (fun b => (w.map (fun g => phaseGateValue g b)).prod) := by
  induction w with
  | nil => simp [placedWordMatrix]
  | cons g w ih =>
    obtain ⟨q,rfl⟩ := hw g (List.mem_cons_self ..)
    rw [placedWordMatrix,ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)),placed_sdg_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext a b
    simp [phaseGateValue,Matrix.diagonal_apply,mul_comm]

def yWires (s : W → Fin 4) : Finset W := Finset.univ.filter (fun w => s w=2)
def yGates (s : W → Fin 4) : Finset (PlacedGate W) :=
  (yWires s).image (fun w => .single .sdg w)

def yGateLayer (s : W → Fin 4) (h : ∃ w,s w=2) : GateLayer W :=
  ⟨yGates s,by
    obtain ⟨q,hq⟩ := h
    exact ⟨.single .sdg q,Finset.mem_image.mpr ⟨q,by simp [yWires,hq],rfl⟩⟩,by
    intro g hg k hk hne
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hk
    rw [Set.disjoint_left]
    intro x hx hy
    exact hne (congrArg (PlacedGate.single OneGate.sdg) (hx.symm.trans hy))⟩

def frameValue (s : W → Fin 4) (b : Basis W) : ℂ := ∏ q∈yWires s,sdgValue (b q)

theorem y_layer_diagonal (s : W → Fin 4) (h : ∃ w,s w=2) :
    gateLayerMatrix (yGateLayer s h)=Matrix.diagonal (frameValue s) := by
  unfold gateLayerMatrix
  have hg : ∀ g∈gateLayerWord (yGateLayer s h),∃ q : W,g=.single .sdg q := by
    intro g hg
    have hm : g∈yGates s := by simpa [gateLayerWord,yGateLayer] using hg
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨q,rfl⟩
  rw [phase_word_diagonal _ hg]
  congr 1
  funext b
  unfold gateLayerWord
  rw [← List.prod_toFinset _ ((yGateLayer s h).val.sort_nodup gateLE)]
  simp only [gateLayerWord,Finset.sort_toFinset,yGateLayer]
  unfold yGates frameValue
  rw [Finset.prod_image]
  · rfl
  · intro q hq r hr he
    cases he
    rfl

end SixBirdsBH.Access
