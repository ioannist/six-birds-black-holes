import SixBirdsBH.Interior.ZeroRecovery
import SixBirdsBH.Interior.Record

/-! The actual finite T7 source, low return, minimax catalogs and acquired
record representation share their constructed inputs. Physical recognition
of an old black hole is a separate obligation. -/
noncomputable section
namespace SixBirdsBH.Interior
open SixBirdsQGGR NonIsometric Surrogates Tolerance
open B3.Residual B3.Capacity

theorem actual_finite_interior_return :
    ¬IsEncoding V ∧ rhoU≠rhoV ∧
    collisionFamily.apply rhoU=collisionFamily.apply rhoV ∧
    (∀ ρ : Density (Fin 2),
      collisionFamily.apply (ρ.encode lowInclusion low_inclusion_isometry)=ρ) ∧
    GlobalRadius lowPackage loss low_feasible=0 ∧
    GlobalRadius pairPackage loss pair_feasible=3/5 ∧
    GlobalRadius midpointPackage loss midpoint_feasible=3/10 ∧
    GlobalRadius rawFixedPackage loss raw_fixed_feasible=24/25 ∧
    GlobalRadius channelFixedPackage loss channel_fixed_feasible=24/25 ∧
    GlobalRadius productPackage loss product_feasible=3/5 ∧
    OnePass Record.candidate ∧ ReadFaithful Record.candidate ∧
    Bounded Record.candidate Record.representation Record.widths :=
  ⟨rawV_not_isometry,actual_sources_distinct,normalized_density_collision,
    channel_low_all_densities,low_zero_radius_from_constructed_factor,
    pair_radius,midpoint_radius,raw_fixed_radius,channel_fixed_radius,product_radius,
    Record.candidate_onepass,Record.candidate_readfaithful,Record.actual_bounded⟩

end SixBirdsBH.Interior
