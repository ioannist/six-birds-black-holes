import SixBirdsBH.Recovery.MeasurePrepare
import SixBirdsBH.Recovery.FormationEncoding
import SixBirdsBH.Recovery.CoherentClassicalOrder

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

variable {I A K L : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype K] [Fintype L]

theorem KrausFamily.toFin_map (M : KrausFamily A I K) (P : CMatrix A A) :
    krausMap M.toFin.op P=krausMap M.op P := by
  exact (Fintype.equivFin K).symm.sum_comp (fun k => M.op k*P*(M.op k)ᴴ)

/-- A diagonal matrix is its actual operator expansion in computational
basis projectors. Coefficients are allowed to be complex. -/
theorem diagonal_matrix_decomposition (P : CMatrix I I) (hP : P.IsDiag) :
    P=∑ i,P i i • (basisState i).matrix := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.sum_apply,Matrix.smul_apply,
      ite_mul,mul_ite,apply_ite]
  · simp [hP hij,basisState,Density.pure,Matrix.vecMulVec,Matrix.sum_apply,Matrix.smul_apply,
      ite_mul,mul_ite,apply_ite,hij,Ne.symm hij]

theorem diagonal_channel_left_inverse (E : KrausFamily I A K) (M : KrausFamily A I L)
    (h : ∀ i,krausMap M.op (krausMap E.op (basisState i).matrix)=(basisState i).matrix)
    (P : CMatrix I I) (hP : P.IsDiag) : krausMap M.op (krausMap E.op P)=P := by
  conv_lhs => rw [diagonal_matrix_decomposition P hP]
  simp only [krausMap_sum,krausMap_smul,h]
  exact (diagonal_matrix_decomposition P hP).symm

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_projective_witness (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : ClassicalDescriptive S c J) :
    ∃ M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool)),
      (∀ a,M.effect a*M.effect a=M.effect a) ∧ ∀ (d : D → Bool) (f : F → Bool) (a : D → Bool),
        outcomeProbability M (some a) (classicalAccessDensity S c J d f)=if d=a then 1 else 0 := by
  obtain ⟨α,hα,hflat⟩ := classical_access_common_flat S c J
  obtain ⟨M,hproj,hM⟩ := flat_catalog_descent_gives_projective
    (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst α hα
    (fun l => hflat l.1 l.2)
    (fun l l' => classical_access_equal_or_orthogonal S c J l.1 l'.1 l.2 l'.2) h
  exact ⟨M,hproj,fun d f a => hM (d,f) a⟩

/-- Original uniform hidden-formation encoding on each diagonal basis input. -/
theorem accessEncodingChannel_basis (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (d : D → Bool) :
    krausMap (accessEncodingChannel S c J).op (basisState (flagWord d)).matrix=
      (averagedClassicalAccessDensity S c J d).matrix := by
  rw [accessEncodingChannel,uniformFamily_map,classical_access_average_matrix]
  simp_rw [← conditionedAccessChannel_response,encoded_classical_access]

/-- One complete, total physical decoder works for every original formation
label. The ordinary fallback is included even off the reached source support. -/
theorem classical_physical_decoder (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : ClassicalOperational S c J) :
    ∃ M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D)
      (Option (D → Bool) × Basis (Selected (accessSet (order:=order) c J))),
      ∀ (d : D → Bool) (f : F → Bool),
        krausMap M.op (classicalAccessDensity S c J d f).matrix=(basisState (flagWord d)).matrix := by
  obtain ⟨M,hproj,hM⟩ := classical_projective_witness S c J
    ((classical_descriptive_iff_operational S c J).mpr h)
  refine ⟨measurePrepareFamily M hproj (classicalOutcome flagWord (zeroWord D)),?_⟩
  intro d f
  exact certain_measurePrepare_return M hproj flagWord (zeroWord D) _ d (hM d f)

/-- The physical classical decoder is a left inverse on every diagonal
logical operator, not on unconstrained logical coherences. -/
theorem classical_physical_diagonal_left_inverse (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : ClassicalOperational S c J) :
    ∃ k : ℕ,∃ M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) (Fin k),
      ∀ P : CMatrix (Basis D) _,P.IsDiag →
        krausMap M.op (krausMap (accessEncodingChannel S c J).op P)=P := by
  obtain ⟨M,hM⟩ := classical_physical_decoder S c J h
  have hb (d : D → Bool) :
      krausMap M.op (krausMap (accessEncodingChannel S c J).op (basisState (flagWord d)).matrix)=
        (basisState (flagWord d)).matrix := by
    rw [accessEncodingChannel_basis,classical_access_average_matrix,krausMap_smul,krausMap_sum]
    simp_rw [hM d]
    have hn : (Fintype.card (F → Bool) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      inv_mul_cancel₀ hn,one_smul]
  refine ⟨Fintype.card _,M.toFin,?_⟩
  intro P hP
  rw [M.toFin_map]
  apply diagonal_channel_left_inverse (accessEncodingChannel S c J) M ?_ P hP
  intro i
  obtain ⟨d,hd⟩ := (flagWordEquiv D).surjective i
  rw [flagWordEquiv_apply] at hd
  rw [← hd]
  exact hb d

end SixBirdsBH.Recovery
