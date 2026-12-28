import SixBirdsBH.Limits.OptimizedBudget.GramTuple
import SixBirdsBH.Limits.OptimizedBudget.GramTupleCard
import SixBirdsBH.Limits.OptimizedBudget.GramTupleCompletion
import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import SixBirdsBH.Limits.OptimizedBudget.TupleBallEntropy
import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryRates
import SixBirdsBH.Limits.OptimizedBudget.GramTupleTails
import SixBirdsBH.Limits.OptimizedBudget.DiaryTuples
import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryFinite
import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryProfile

/-! Original high-formation access-budget profiles for every FIXED finite
diary. Actual corrected rows, physical Gram-tuple laws, finite counts and
both original threshold estimates are constructed. Positive actual clocks
include normalized time zero; the actual clock-zero law remains separate.
Other formation and ensemble regimes retain their own proof obligations. -/
