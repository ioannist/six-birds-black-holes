import SixBirdsBH.Replica.Gravitational.WallMehlerUniform
import SixBirdsBH.Replica.Gravitational.WallMehlerSeries
import SixBirdsBH.Replica.Gravitational.WallMehlerCut
import SixBirdsBH.Replica.Gravitational.WallMehlerMargin
import SixBirdsBH.Replica.Gravitational.WallMehlerFactor
import SixBirdsBH.Replica.Gravitational.WallMehlerProduct
import SixBirdsBH.Replica.Gravitational.WallMehlerWindow
import SixBirdsBH.Replica.Gravitational.WallMehlerSource
import SixBirdsBH.Replica.Gravitational.WallMehlerBath
import SixBirdsBH.Replica.Gravitational.WallMehlerMatch
import SixBirdsBH.Replica.Gravitational.WallMehlerEquality
import SixBirdsBH.Replica.Gravitational.WallMehlerSums
import SixBirdsBH.Replica.Gravitational.WallMehlerRaw

/- Focused rejecting audit, including the concrete operations. -/
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Plane
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.LocalSeries
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sectionD
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.LocalSeries.deriv
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.section_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.LocalSeries.bound
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.leadingOne
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.leadingTwo
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.one_population
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.two_population
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ratioLimits
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.physical_raw
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pre
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.post
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pre_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.post_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.matchOn
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.pre_matches
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.post_matches
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.positivePartRatio
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.ratio_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.bath_identity
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.extendedTag
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.extended_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.tag_matches
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.Tags
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.energy
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.thermal
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.priceFactor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.unitDrop
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.weightTag
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.incoming
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.outgoing
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drop_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.drop_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.thermal_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.thermal_pos
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.denom_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patchK
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.window
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.window_large
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.window_margin
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patch_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.patch_matches
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.powers
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.sumLogs
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.powers_le
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.powers_in
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.powers_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.logs_product
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.logs_local
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.logs_smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.factor_split
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.lower_factor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.margin_small
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.term
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.term_regular
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.term_local
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gapPolynomial
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.margin
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.cosh_identity
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.room
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.positive_margin
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.gap_monotone
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.logFloor
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.floor_positive
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.logFloor_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.logFloor_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fade
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mask
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fade_center
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.fade_out
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.mask_reg
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.masked_out
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.LocalSeries.converges
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.LocalSeries.smooth
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.oneTag
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.twoTags
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.one_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.two_sum
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.observed_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.population_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.avg_eq
#print axioms SixBirdsBH.Replica.Gravitational.WallInverse.raw_congr
