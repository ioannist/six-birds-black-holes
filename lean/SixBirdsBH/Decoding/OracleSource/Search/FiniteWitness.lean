import SixBirdsBH.Decoding.OracleSource.Basic

namespace SixBirdsBH.Decoding.OracleSource.Search

/-- A procedure attempting to construct a witness.  Failure to return a
witness has no negative meaning until completeness is separately proved. -/
structure SearchProcedure (Instance Witness : Type) where
  run : Instance → Option Witness

/-- Soundness of a witness-producing procedure. -/
def Sound {Instance Witness : Type}
    (S : SearchProcedure Instance Witness)
    (valid : Instance → Witness → Prop) : Prop :=
  ∀ i w, S.run i = some w → valid i w

/-- Completeness on a precisely named scope. -/
def CompleteOn {Instance Witness : Type}
    (S : SearchProcedure Instance Witness)
    (valid : Instance → Witness → Prop)
    (scope : Instance → Prop) : Prop :=
  ∀ i, scope i → (∃ w, valid i w) → ∃ w, S.run i = some w

/-- Finding cost belongs to the constructor/search procedure, not to the
checker that consumes the returned witness. -/
structure FindingCost (Instance Witness : Type)
    (S : SearchProcedure Instance Witness) where
  profile : Instance → ResourceProfile
  chargedToSearch : True

/-- A null result from a merely sound search procedure does not itself refute
existence of a valid witness. -/
def NullResult {Instance Witness : Type}
    (S : SearchProcedure Instance Witness) (i : Instance) : Prop :=
  S.run i = none

end SixBirdsBH.Decoding.OracleSource.Search
