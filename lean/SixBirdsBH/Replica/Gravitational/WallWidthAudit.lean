import SixBirdsBH.Replica.Gravitational.WallWidthAligned
import SixBirdsBH.Replica.Gravitational.WallWidthAll
import SixBirdsBH.Replica.Gravitational.WallWidthAverage
import SixBirdsBH.Replica.Gravitational.WallWidthBare
import SixBirdsBH.Replica.Gravitational.WallWidthBranch
import SixBirdsBH.Replica.Gravitational.WallWidthCells
import SixBirdsBH.Replica.Gravitational.WallWidthCenter
import SixBirdsBH.Replica.Gravitational.WallWidthCharge
import SixBirdsBH.Replica.Gravitational.WallWidthCompare
import SixBirdsBH.Replica.Gravitational.WallWidthDecay
import SixBirdsBH.Replica.Gravitational.WallWidthDisplaced
import SixBirdsBH.Replica.Gravitational.WallWidthExpectation
import SixBirdsBH.Replica.Gravitational.WallWidthField
import SixBirdsBH.Replica.Gravitational.WallWidthFirst
import SixBirdsBH.Replica.Gravitational.WallWidthInverse
import SixBirdsBH.Replica.Gravitational.WallWidthMass
import SixBirdsBH.Replica.Gravitational.WallWidthMatrix
import SixBirdsBH.Replica.Gravitational.WallWidthMehler
import SixBirdsBH.Replica.Gravitational.WallWidthOutput
import SixBirdsBH.Replica.Gravitational.WallWidthRandom
import SixBirdsBH.Replica.Gravitational.WallWidthSchedule
import SixBirdsBH.Replica.Gravitational.WallWidthSecond
import SixBirdsBH.Replica.Gravitational.WallWidthSource
import SixBirdsBH.Replica.Gravitational.WallWidthThird
import SixBirdsBH.Replica.Gravitational.WallWidthTrace
import SixBirdsBH.Replica.Gravitational.WallWidthReturn
import SixBirdsBH.Replica.Gravitational.WallWidthPosterior
import SixBirdsBH.Replica.Gravitational.WallWidthPhysical

/- Focused rejecting audit of all 86 existing WallWidth declarations and all 9 new M1 WIDTH exports. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Aligned.mesh
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.totalSpan
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.span_nn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chamber_mesh
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WidthOn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.WidthOn.of_close
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.displaced_width
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.return_average
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.energy_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.heat_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bare_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bath_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.average_heat_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chart_single_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chart_bare_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rareCharge
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.on_every_branch
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.newSlot
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Aligned
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.index_spread
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cell_gap
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rank_spread
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.centreLeft
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.centreRight
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.middle_floor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.profile_minimum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lowerScale
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lowerScale_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bad_cost
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.twice_bad
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.compare_draw
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Stages.room
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.averaged_prices
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.good_distance
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.spread
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.expect_rates
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.wind_raw_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placed_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.single_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateA_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.power_width
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.inverse_width
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.middle_density
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.quantile_mass
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.block_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rotated_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cumulant_cont
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rotated_entry_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.paired_cont_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.intensity_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cumulant_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.factor_prod
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mehler_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.image_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.avgFirst
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.avgSecond
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.avgTrace
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.avg_subtract
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chart_select
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.measurable_rates
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.slotsAt
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.CellsAt
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.slots_real
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cells_real
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Stages
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.actual_stages
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Stages.applies
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.double_measurable
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateQ_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.FibreOf
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rankEquiv
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.asBlocks
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.chartCore
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedSquare
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedSingle
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedBare
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.placedDouble
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateA
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateQ
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateC
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.triple_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rateC_meas
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.trace_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rareConstant
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.rare_le_fee
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.expect_trace_bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.width_return
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.moving_quotient_limit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.constant_quotient_limit
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.width_posterior
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.width_posterior_const
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_width_return
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_width_posterior
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_width_posterior_const
