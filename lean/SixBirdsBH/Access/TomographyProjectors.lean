import SixBirdsBH.Access.TomographyEffects

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

/-- The actual spectral projectors, derived from completeness and the proved
signed spectral return. The identity-labelled dummy Z test is excluded. -/
theorem local_tomography_effect (s : Fin 4) (hs : s≠0) (b : Qubit) :
    (localTomographyPOVM s).effect b=(1/2 : ℂ) •
      ((1 : CMatrix Qubit Qubit)+(if b=0 then (1 : ℂ) else -1) • localPauli s) := by
  ext i j
  have hc := congrArg (fun M : CMatrix Qubit Qubit => M i j) (localTomographyPOVM s).complete
  have ht := congrArg (fun M : CMatrix Qubit Qubit => M i j) (local_tomography_spectral s)
  fin_cases s
  all_goals try { norm_num at hs }
  all_goals fin_cases b
  all_goals norm_num [localSign,Fin.sum_univ_succ,Qubit,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul] at hs hc ht ⊢
  all_goals first | solve | linear_combination (1/2 : ℂ)*hc+(1/2 : ℂ)*ht
                  | solve | linear_combination (1/2 : ℂ)*hc-(1/2 : ℂ)*ht

end SixBirdsBH.Access
