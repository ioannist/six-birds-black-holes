import SixBirdsBH.Replica.Gravitational.HardFilterOrbit

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable {n : ℕ} {c : Code H} {a : U → H → H} {f : Fin n → U}
namespace HardRep
variable (v : HardRep c a f)

def data (j : Fin 2) (m : Occ (Modes.count f)) := v.coord m (c.col j)

theorem one (j : Fin 2) : HasSum (fun m => ‖v.data j m‖^2) 1 := by
  simpa only [data,c.normalized,one_pow] using v.parseval (c.col j)

theorem word_action (j : Fin 2) (w : Word n) :
    (fun m => v.coord m (word a f w (c.col j))) = mixedWord (Modes.coeffs f) w (v.data j) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    funext m
    rw [word,v.letter,mixedWord,Finset.sum_apply,Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ih]
    rfl

theorem poly_action (j : Fin 2) (p : Poly n) (m : Occ (Modes.count f)) :
    v.coord m (evalPoly a f p (c.col j)) = mixed (Modes.coeffs f) p (v.data j) m := by
  induction p with
  | nil => simp [evalPoly,mixed]
  | cons hd t ih =>
    rcases hd with ⟨z,w⟩
    rw [evalPoly,map_add,map_smul,ih,congrFun (v.word_action j w) m,mixed]
    rfl

theorem convert_rows {δ : ℝ} (p : Fin 2 → Poly n)
    (h : ∀ i j, ‖evalPoly a f (p i) (c.col j) - (if i = j then c.col 0 else 0)‖ ≤ δ) :
    ∃ Q : Fin 2 → Poly (Modes.count f),
      (∀ i (X : Occ (Modes.count f) → H), applied (Q i) X = mixed (Modes.coeffs f) (p i) X) ∧
      Good v.data Q δ := by
  obtain ⟨Q,hQ⟩ := common (G := H) (Modes.coeffs f) p
  refine ⟨Q,hQ,fun i j => ?_⟩
  let y := evalPoly a f (p i) (c.col j) - (if i = j then c.col 0 else 0)
  refine ⟨‖y‖^2,?_,pow_le_pow_left₀ (norm_nonneg y) (h i j) 2⟩
  have he (m) : defect v.data (fun l => applied (Q i) (v.data l)) i j m = v.coord m y := by
    rw [defect,hQ,← v.poly_action]
    by_cases hij : i = j <;> simp [y,ideal,hij,data]
  simp_rw [he]
  exact v.parseval y
end HardRep

#print axioms HardRep.data
#print axioms HardRep.one
#print axioms HardRep.word_action
#print axioms HardRep.poly_action
#print axioms HardRep.convert_rows
end SixBirdsBH.Replica.Gravitational.HardFilter
