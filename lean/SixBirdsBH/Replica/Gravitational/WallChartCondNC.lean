import SixBirdsBH.Replica.Gravitational.WallChartNativeQ6

/-!
# M4B.3 Conditional Noncrossing Lift, Geodesic-to-NC Identification (§5 Step A), and Exact Degree-≤ 6 Native Cumulant Identity

Establishes three foundational structural bridges shared by M4B.3 §§4.3 and 5:

1. **Section 1 (Commutative `FactorProd` Algebra & Conditional NC Lift):**
   - Defines the commutative associative product `FactorProd J₀ J` on `{1, 0, old α, joint u}`,
     proves the exact telescoping identity `FactorProd.weight_telescope`, and defines the
     Kreweras-complement conditional NC lift `condNCCactusValAux` / `condNCCactusVal` /
     `condNCMoment` on `RootedCactus`.
   - Proves the exact factorization `condNCCactusValAux T w acc = condNCCactusCore T w * weight (acc * rightSpineProd T w)`
     and the exact all-old reduction `condNCMoment (old ∘ αs) = coarseCondMoment J₀ m αs`.
2. **Section 2 (Right-Spine Gluing, Cyclic Rotation Bijection, and Exact `rescaledGeodesicMean = condNCMoment`):**
   - Constructs the exact `glueRightSpine` / `splitRightSpine` bijection and proves the
     position-0 first-joint recurrence `condNCMoment (joint u :: rest) = ...` for EVERY table `m`.
   - Constructs the cyclic rotation bijection `rotRight : RootedCactus (k + 1) ≃ RootedCactus (k + 1)`,
     proves cyclic invariance of `coarseCumulant` and `condNCMoment` for any cyclically invariant `m`,
     and deduces **M4B.3 §5 Step A**:
     `rescaledGeodesicMean n₀ nCell (coarseCondMoment J₀ m) w = condNCMoment J₀ n₀ nCell m w`
     (and `J₀ * geodesicWordMean n₀ nCell m w = condNCMoment J₀ n₀ nCell m w`) for ALL nonempty words
     `w` of ANY length `k ≥ 1`.
   - Also proves cyclic invariance of `coarseMoment` and `nativeCoarseMoment`.
3. **Section 3 (Exact `k ≤ 6` Native Cumulant Identity & `J₀`-Independent Projective Chebyshev Decomposition):**
   - Proves `nativeCumulantCellAvg hl hJ₀ k = 0` for odd `k`, `nativeCumulantCellAvg hl hJ₀ 2 = 1`,
     and the **exact** identity `normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k = nativeCumulantCellAvg hl hJ₀ k`
     for all `k ≤ 6` (zero coarsening error through degree 6).
   - Extracts the `J₀`-independent projective Chebyshev series for `nativeCumulantCellAvg hl hJ₀ k`
     from `nativeQCumulant_chebRep hl k` with uniform norm ceiling `(nativeQCumulant_chebRep hl k).norm`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory Set Real Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Replica.Gravitational.SourceLimit
open BohrBeyEquilibrium
open BohrBeyPotential

set_option maxHeartbeats 1200000

/-! ### Section 1: `FactorProd` Commutative Monoid Algebra and Conditional NC Lift -/

section CondNCLift

/-- Product of `WordFactor J₀ J` projectors inside a Kreweras block:
`one` (empty product), `zero` (incompatible projectors), or `elem f` (reduced single projector). -/
inductive FactorProd (J₀ J : ℕ) : Type
  | one : FactorProd J₀ J
  | zero : FactorProd J₀ J
  | elem (f : WordFactor J₀ J) : FactorProd J₀ J
  deriving DecidableEq

/-- Exact multiplication of two `WordFactor` projectors (`P_α P_β = δ_{α=β} P_α`,
`P_α B_u = δ_{α=u.1} B_u`, `B_u B_v = δ_{u=v} B_u`). -/
def mulWordFactor {J₀ J : ℕ} : WordFactor J₀ J → WordFactor J₀ J → FactorProd J₀ J
  | WordFactor.old α, WordFactor.old β => if α = β then .elem (.old α) else .zero
  | WordFactor.old α, WordFactor.joint v => if α = v.1 then .elem (.joint v) else .zero
  | WordFactor.joint u, WordFactor.old β => if u.1 = β then .elem (.joint u) else .zero
  | WordFactor.joint u, WordFactor.joint v => if u = v then .elem (.joint u) else .zero

/-- Commutative associative multiplication on `FactorProd J₀ J`. -/
def FactorProd.mul {J₀ J : ℕ} : FactorProd J₀ J → FactorProd J₀ J → FactorProd J₀ J
  | .one, y => y
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .elem a, .elem b => mulWordFactor a b

theorem FactorProd.one_mul {J₀ J : ℕ} (x : FactorProd J₀ J) : FactorProd.mul .one x = x := rfl

theorem FactorProd.mul_one {J₀ J : ℕ} (x : FactorProd J₀ J) : FactorProd.mul x .one = x := by
  cases x <;> rfl

theorem FactorProd.zero_mul {J₀ J : ℕ} (x : FactorProd J₀ J) : FactorProd.mul .zero x = .zero := by
  cases x <;> rfl

theorem FactorProd.mul_zero {J₀ J : ℕ} (x : FactorProd J₀ J) : FactorProd.mul x .zero = .zero := by
  cases x <;> rfl

theorem FactorProd.mul_comm {J₀ J : ℕ} (x y : FactorProd J₀ J) :
    FactorProd.mul x y = FactorProd.mul y x := by
  cases x with
  | one => simp [FactorProd.one_mul, FactorProd.mul_one]
  | zero => simp [FactorProd.zero_mul, FactorProd.mul_zero]
  | elem a =>
    cases y with
    | one => simp [FactorProd.one_mul, FactorProd.mul_one]
    | zero => simp [FactorProd.zero_mul, FactorProd.mul_zero]
    | elem b =>
      cases a <;> cases b <;> simp only [FactorProd.mul, mulWordFactor] <;> split_ifs <;> simp_all

theorem FactorProd.mul_assoc {J₀ J : ℕ} (x y z : FactorProd J₀ J) :
    FactorProd.mul (FactorProd.mul x y) z = FactorProd.mul x (FactorProd.mul y z) := by
  cases x with
  | one => simp [FactorProd.one_mul]
  | zero => simp [FactorProd.zero_mul]
  | elem a =>
    cases y with
    | one => simp [FactorProd.one_mul, FactorProd.mul_one]
    | zero => simp [FactorProd.zero_mul, FactorProd.mul_zero]
    | elem b =>
      cases z with
      | one => simp [FactorProd.mul_one]
      | zero => simp [FactorProd.mul_zero]
      | elem c =>
        cases a <;> cases b <;> cases c <;>
          simp only [FactorProd.mul, mulWordFactor] <;>
          repeat (split_ifs <;> simp_all) <;>
          all_goals (intro h; subst h; simp_all)

/-- Conditional expectation weight `E_{J₀}` of a `FactorProd`:
`1` on `one` or `old α`, `0` on `zero`, and `nCell u / n₀` on `joint u`. -/
def FactorProd.weight {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ) : FactorProd J₀ J → ℂ
  | .one => 1
  | .zero => 0
  | .elem (WordFactor.old _) => 1
  | .elem (WordFactor.joint u) => ((nCell u / (n₀ : ℝ) : ℝ) : ℂ)

/-- Product of a list of `WordFactor`s in `FactorProd J₀ J`. -/
def FactorProd.ofList {J₀ J : ℕ} : List (WordFactor J₀ J) → FactorProd J₀ J
  | [] => .one
  | f :: rest => FactorProd.mul (.elem f) (FactorProd.ofList rest)

theorem FactorProd.ofList_append {J₀ J : ℕ} (l₁ l₂ : List (WordFactor J₀ J)) :
    FactorProd.ofList (l₁ ++ l₂) = FactorProd.mul (FactorProd.ofList l₁) (FactorProd.ofList l₂) := by
  induction l₁ with
  | nil => simp [FactorProd.ofList, FactorProd.one_mul]
  | cons f rest ih => simp [FactorProd.ofList, ih, FactorProd.mul_assoc]

/-- **Exact One-Block Telescoping Identity:**
for any `u : Fin J₀ × Fin J` and list `fs : List (WordFactor J₀ J)`,
`W(joint u · ∏ fs) - (n_u/n₀) W(old u.1 · ∏ fs)` equals the sum over `r` with `fs[r] = joint v`
(`v.1 = u.1`) of `δ_{u=v} W(joint u · ∏ fs[<r]) W(old u.1 · ∏ fs[>r]) - W(joint u · ∏ fs[<r]) W(joint v · ∏ fs[>r])`. -/
theorem FactorProd.weight_telescope {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (u : Fin J₀ × Fin J) (fs : List (WordFactor J₀ J)) :
    FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList fs)) -
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
        FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1)) (FactorProd.ofList fs)) =
      ∑ r : Fin fs.length,
        match fs.get r with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            (if u = v then
              FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList (fs.take r.val))) *
              FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1)) (FactorProd.ofList (fs.drop (r.val + 1))))
             else 0) -
            FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList (fs.take r.val))) *
            FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint v)) (FactorProd.ofList (fs.drop (r.val + 1))))
          else 0 := by
  induction fs with
  | nil =>
    simp [FactorProd.ofList, FactorProd.mul_one, FactorProd.weight]
  | cons f tl ih =>
    change _ = ∑ r : Fin (tl.length + 1), _
    rw [Fin.sum_univ_succ]
    have h0_get : (f :: tl).get (0 : Fin (tl.length + 1)) = f := rfl
    have hsucc_get : ∀ r : Fin tl.length, (f :: tl).get r.succ = tl.get r := fun _ => rfl
    have htake0 : (f :: tl).take 0 = [] := rfl
    have hdrop1 : (f :: tl).drop 1 = tl := rfl
    have htake_s : ∀ r : Fin tl.length, (f :: tl).take r.succ.val = f :: tl.take r.val := fun _ => rfl
    have hdrop_s : ∀ r : Fin tl.length, (f :: tl).drop (r.succ.val + 1) = tl.drop (r.val + 1) := fun _ => rfl
    cases f with
    | old α =>
      simp only [h0_get, hsucc_get, htake_s, hdrop_s, zero_add]
      by_cases hα : α = u.1
      · subst hα
        have hju : FactorProd.mul (.elem (.joint u)) (.elem (.old u.1)) = .elem (.joint u) := by
          simp [FactorProd.mul, mulWordFactor]
        have hou : FactorProd.mul (J := J) (.elem (.old u.1)) (.elem (.old u.1)) = .elem (.old u.1) := by
          simp [FactorProd.mul, mulWordFactor]
        simp only [FactorProd.ofList, ← FactorProd.mul_assoc, hju, hou]
        exact ih
      · have hju : FactorProd.mul (.elem (.joint u)) (.elem (.old α)) = .zero := by
          simp [FactorProd.mul, mulWordFactor, Ne.symm hα]
        have hou : FactorProd.mul (J := J) (.elem (.old u.1)) (.elem (.old α)) = .zero := by
          simp [FactorProd.mul, mulWordFactor, Ne.symm hα]
        simp only [FactorProd.ofList, ← FactorProd.mul_assoc, hju, hou, FactorProd.zero_mul,
          FactorProd.weight]
        rw [show (0 : ℂ) - ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * 0 = 0 by ring]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        cases tl.get r with
        | old _ => rfl
        | joint v => by_cases hv1 : v.1 = u.1 <;> by_cases huv : u = v <;> simp [hv1, huv]
    | joint v₀ =>
      simp only [Fin.val_zero, zero_add, h0_get, hsucc_get, htake0, hdrop1, htake_s, hdrop_s]
      by_cases hv1 : v₀.1 = u.1
      · by_cases huv : u = v₀
        · subst huv
          have hju : FactorProd.mul (.elem (.joint u)) (.elem (.joint u)) = .elem (.joint u) := by
            simp [FactorProd.mul, mulWordFactor]
          have hou : FactorProd.mul (.elem (.old u.1)) (.elem (.joint u)) = .elem (.joint u) := by
            simp [FactorProd.mul, mulWordFactor]
          have hwu : FactorProd.weight n₀ nCell (.elem (.joint u)) = ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) := rfl
          simp only [↓reduceIte, FactorProd.ofList, ← FactorProd.mul_assoc, hju, hou,
            FactorProd.mul_one]
          rw [← ih, hwu]
          ring
        · have hju : FactorProd.mul (.elem (.joint u)) (.elem (.joint v₀)) = .zero := by
            simp [FactorProd.mul, mulWordFactor, huv]
          have hou : FactorProd.mul (.elem (.old u.1)) (.elem (.joint v₀)) = .elem (.joint v₀) := by
            simp [FactorProd.mul, mulWordFactor, hv1]
          have hwu : FactorProd.weight n₀ nCell (.elem (.joint u)) = ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) := rfl
          have hw0 : FactorProd.weight n₀ nCell (J := J) .zero = 0 := rfl
          have hrest0 : (∑ r : Fin tl.length,
              match tl.get r with
              | WordFactor.old _ => (0 : ℂ)
              | WordFactor.joint v =>
                if v.1 = u.1 then
                  (if u = v then
                    FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList (.joint v₀ :: tl.take r.val))) *
                    FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1)) (FactorProd.ofList (tl.drop (r.val + 1))))
                   else 0) -
                  FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList (.joint v₀ :: tl.take r.val))) *
                  FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint v)) (FactorProd.ofList (tl.drop (r.val + 1))))
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            cases tl.get r with
            | old _ => rfl
            | joint v =>
              simp only [FactorProd.ofList, ← FactorProd.mul_assoc, hju, FactorProd.zero_mul,
                hw0]
              split_ifs <;> simp
          rw [hrest0, add_zero]
          simp only [hv1, huv, ↓reduceIte, FactorProd.ofList, ← FactorProd.mul_assoc, hju, hou,
            FactorProd.zero_mul, FactorProd.mul_one, hwu, hw0]
      · have huv : u ≠ v₀ := fun h => hv1 (by rw [h])
        have hju : FactorProd.mul (.elem (.joint u)) (.elem (.joint v₀)) = .zero := by
          simp [FactorProd.mul, mulWordFactor, huv]
        have hou : FactorProd.mul (.elem (.old u.1)) (.elem (.joint v₀)) = .zero := by
          simp [FactorProd.mul, mulWordFactor, Ne.symm hv1]
        have hw0 : FactorProd.weight n₀ nCell (J := J) .zero = 0 := rfl
        simp only [hv1, ↓reduceIte, zero_add, FactorProd.ofList, ← FactorProd.mul_assoc,
          hju, hou, FactorProd.zero_mul, hw0]
        rw [show (0 : ℂ) - ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * 0 = 0 by ring]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        cases tl.get r with
        | old _ => rfl
        | joint v => by_cases hv1 : v.1 = u.1 <;> by_cases huv : u = v <;> simp [hv1, huv]

/-- Subword of `w : Fin k → WordFactor J₀ J` inside gap `s` of `V ⊆ Fin k`. -/
def gapWord {J₀ J k : ℕ} (V : Finset (Fin k)) (w : Fin k → WordFactor J₀ J) (s : Fin V.card) :
    Fin (gapLen V s) → WordFactor J₀ J :=
  fun t => w ⟨gapStart V s + 1 + t.val, by
    have h2 := gapEnd_le V s
    have ht := t.isLt
    unfold gapLen at ht
    omega⟩

/-- Recursive Kreweras-complement conditional NC value of a rooted cactus `T : RootedCactus k`
on word `w : Fin k → WordFactor J₀ J` with outer boundary accumulator `acc : FactorProd J₀ J`. -/
def condNCCactusValAux (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) :
    {k : ℕ} → RootedCactus k → (Fin k → WordFactor J₀ J) → FactorProd J₀ J → ℂ
  | 0, RootedCactus.empty, _, acc => FactorProd.weight n₀ nCell acc
  | k + 1, RootedCactus.node V _ children, w, acc =>
      let αs : Fin (k + 1) → Fin J₀ := fun i => (w i).oldLabel
      coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
      ∏ s : Fin V.card,
        let fR : FactorProd J₀ J :=
          if hs : s.val + 1 < V.card then .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
          else FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))
        if _hpos : 0 < gapLen V s then
          condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
        else
          FactorProd.weight n₀ nCell fR

/-- Top-level conditional NC cactus value (`acc = FactorProd.one`). -/
def condNCCactusVal (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) {k : ℕ} (T : RootedCactus k) (w : Fin k → WordFactor J₀ J) : ℂ :=
  condNCCactusValAux J₀ n₀ nCell m T w .one

/-- Full conditional NC moment (sum of `condNCCactusVal` over all `T : RootedCactus w.length`). -/
def condNCMoment (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) (w : List (WordFactor J₀ J)) : ℂ :=
  ∑ T : RootedCactus w.length, condNCCactusVal J₀ n₀ nCell m T (fun i => w.get i)

/-- Product of `WordFactor`s along the right spine (the Kreweras block `C_0(T)` containing `0`). -/
def rightSpineProd {J₀ J : ℕ} :
    {k : ℕ} → RootedCactus k → (Fin k → WordFactor J₀ J) → FactorProd J₀ J
  | 0, RootedCactus.empty, _ => .one
  | k + 1, RootedCactus.node V h0 children, w =>
      let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
      if _hpos : 0 < gapLen V sLast then
        FactorProd.mul (.elem (w ⟨0, Nat.succ_pos k⟩)) (rightSpineProd (children sLast) (gapWord V w sLast))
      else
        .elem (w ⟨0, Nat.succ_pos k⟩)

/-- Cast a `RootedCactus` along a Nat equality. -/
def _root_.SixBirdsBH.Replica.Gravitational.WallCoarse.RootedCactus.cast {m n : ℕ} (h : m = n) (T : RootedCactus m) : RootedCactus n :=
  h ▸ T

theorem _root_.SixBirdsBH.Replica.Gravitational.WallCoarse.RootedCactus.cast_rfl {m : ℕ} (T : RootedCactus m) : T.cast rfl = T := rfl

/-- List of indices in the right-spine Kreweras block `C_0(T)` (strictly increasing, starting with `0`). -/
def rightSpineIndices : {k : ℕ} → RootedCactus (k + 1) → List (Fin (k + 1))
  | k, RootedCactus.node V h0 children =>
      let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
      match hg : gapLen V sLast with
      | 0 => [⟨0, Nat.succ_pos k⟩]
      | g + 1 =>
          ⟨0, Nat.succ_pos k⟩ ::
            (rightSpineIndices (hg ▸ children sLast)).map fun t =>
              ⟨gapStart V sLast + 1 + t.val, by
                have h2 := gapEnd_le V sLast
                have ht := t.isLt
                unfold gapLen at hg
                omega⟩
termination_by k _ => k
decreasing_by
  have := gapLen_lt V sLast
  omega

theorem rightSpineIndices_eq_zero {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (hg : gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = 0) :
    rightSpineIndices (RootedCactus.node V h0 children) = [⟨0, Nat.succ_pos k⟩] := by
  rw [rightSpineIndices]
  split
  · rfl
  · next g hg' => omega

theorem rightSpineIndices_eq_succ {k g : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (hg : gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = g + 1) :
    rightSpineIndices (RootedCactus.node V h0 children) =
      ⟨0, Nat.succ_pos k⟩ ::
        (rightSpineIndices ((children ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩).cast hg)).map fun t =>
          ⟨gapStart V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ + 1 + t.val, by
            have h2 := gapEnd_le V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩
            have h1 := gapStart_lt_gapEnd V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩
            have ht := t.isLt
            unfold gapLen at hg
            omega⟩ := by
  rw [rightSpineIndices]
  split
  · next hg' => omega
  · next g' hg' =>
    have hgg : g = g' := by omega
    subst hgg; rfl

theorem rightSpineProd_eq_ofList {J₀ J : ℕ} :
    ∀ {k : ℕ} (T : RootedCactus (k + 1)) (w : Fin (k + 1) → WordFactor J₀ J),
      rightSpineProd T w = FactorProd.ofList ((rightSpineIndices T).map w)
  | k, RootedCactus.node V h0 children, w => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    cases hg : gapLen V sLast with
    | zero =>
      rw [rightSpineProd, rightSpineIndices_eq_zero V h0 children hg, dif_neg (by change ¬ 0 < gapLen V sLast; omega)]
      simp [FactorProd.ofList, FactorProd.mul_one]
    | succ g =>
      rw [rightSpineProd, rightSpineIndices_eq_succ V h0 children hg, dif_pos (by change 0 < gapLen V sLast; omega)]
      simp only [List.map_cons, List.map_map, FactorProd.ofList]
      congr 1
      have hlt_k : g < k := by have := gapLen_lt V sLast; omega
      have hcast : ∀ (m : ℕ) (hm : m = g + 1) (T' : RootedCactus m) (w' : Fin m → WordFactor J₀ J),
          rightSpineProd T' w' = FactorProd.ofList ((rightSpineIndices (T'.cast hm)).map fun t => w' (t.cast hm.symm)) := by
        intro m hm T' w'; subst hm; exact rightSpineProd_eq_ofList T' w'
      rw [hcast (gapLen V sLast) hg (children sLast) (gapWord V w sLast)]
      congr 1

/-- Core factor of `condNCCactusValAux` (product of all cumulants and all non-`C_0(T)` Kreweras block weights),
independent of `acc`. -/
def condNCCactusCore (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) :
    {k : ℕ} → RootedCactus k → (Fin k → WordFactor J₀ J) → ℂ
  | 0, RootedCactus.empty, _ => 1
  | k + 1, RootedCactus.node V h0 children, w =>
      let αs : Fin (k + 1) → Fin J₀ := fun i => (w i).oldLabel
      let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
      let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
      coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
      (∏ s ∈ Finset.univ.erase sLast,
        if hs : s.val + 1 < V.card then
          let fR : FactorProd J₀ J := .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
          if _hpos : 0 < gapLen V s then
            condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
          else
            FactorProd.weight n₀ nCell fR
        else 1) *
      (if _hpos : 0 < gapLen V sLast then
        condNCCactusCore J₀ n₀ nCell m (children sLast) (gapWord V w sLast)
      else 1)

/-- **Exact Factorization Lemma:**
`condNCCactusValAux T w acc = condNCCactusCore T w * FactorProd.weight (acc * rightSpineProd T w)`. -/
theorem condNCCactusValAux_eq_core_mul_weight (J₀ : ℕ) {J : ℕ} (n₀ : ℕ)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) :
    ∀ {k : ℕ} (T : RootedCactus k) (w : Fin k → WordFactor J₀ J) (acc : FactorProd J₀ J),
      condNCCactusValAux J₀ n₀ nCell m T w acc =
        condNCCactusCore J₀ n₀ nCell m T w *
          FactorProd.weight n₀ nCell (FactorProd.mul acc (rightSpineProd T w))
  | 0, RootedCactus.empty, _, acc => by
    simp [condNCCactusValAux, condNCCactusCore, rightSpineProd, FactorProd.mul_one]
  | k + 1, RootedCactus.node V h0 children, w, acc => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    rw [condNCCactusValAux, condNCCactusCore, rightSpineProd]
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ sLast)]
    have hnot_lt : ¬ (sLast.val + 1 < V.card) := by dsimp only [sLast]; omega
    have hlt_erase : ∀ s ∈ Finset.univ.erase sLast, s.val + 1 < V.card := fun s hs => by
      have hne : s ≠ sLast := Finset.ne_of_mem_erase hs
      have hnv : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h)
      have := s.isLt; omega
    have herase_eq : (∏ s ∈ Finset.univ.erase sLast,
          let fR : FactorProd J₀ J :=
            if hs : s.val + 1 < V.card then .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
            else FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))
          if _hpos : 0 < gapLen V s then
            condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
          else FactorProd.weight n₀ nCell fR) =
        ∏ s ∈ Finset.univ.erase sLast,
          if hs : s.val + 1 < V.card then
            let fR : FactorProd J₀ J := .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
            if _hpos : 0 < gapLen V s then
              condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
            else FactorProd.weight n₀ nCell fR
          else 1 := by
      refine Finset.prod_congr rfl fun s hs => ?_
      simp only [dif_pos (hlt_erase s hs)]
    rw [herase_eq, dif_neg hnot_lt]
    by_cases hpos : 0 < gapLen V sLast
    · rw [dif_pos hpos, dif_pos hpos, dif_pos hpos]
      rw [condNCCactusValAux_eq_core_mul_weight J₀ n₀ nCell m (children sLast) (gapWord V w sLast)
        (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))), FactorProd.mul_assoc]
      ring
    · rw [dif_neg hpos, dif_neg hpos, dif_neg hpos]; ring

/-- Updating `w ⟨0, _⟩` to another factor with the SAME `oldLabel` leaves `condNCCactusCore` unchanged! -/
theorem condNCCactusCore_congr_zero (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) :
    ∀ {k : ℕ} (T : RootedCactus (k + 1)) (w₁ w₂ : Fin (k + 1) → WordFactor J₀ J),
      (w₁ ⟨0, Nat.succ_pos k⟩).oldLabel = (w₂ ⟨0, Nat.succ_pos k⟩).oldLabel →
      (∀ i : Fin (k + 1), i ≠ ⟨0, Nat.succ_pos k⟩ → w₁ i = w₂ i) →
      condNCCactusCore J₀ n₀ nCell m T w₁ = condNCCactusCore J₀ n₀ nCell m T w₂
  | k, RootedCactus.node V h0 children, w₁, w₂, h0eq, hrest => by
    have hold : (fun i => (w₁ i).oldLabel) = (fun i => (w₂ i).oldLabel) := by
      funext i
      by_cases hi : i = ⟨0, Nat.succ_pos k⟩
      · subst hi; exact h0eq
      · rw [hrest i hi]
    have hgap : ∀ s : Fin V.card, gapWord V w₁ s = gapWord V w₂ s := fun s => by
      funext t; unfold gapWord
      exact hrest _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    rw [condNCCactusCore, condNCCactusCore]
    dsimp only
    rw [hold]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      split_ifs with hs hpos
      · have hne0 : outerIdx V ⟨s.val + 1, hs⟩ ≠ ⟨0, Nat.succ_pos k⟩ := by
          have h0idx := outerIdx_zero_eq_zero V h0
          intro h
          have hinj := (outerIdx_strictMono V).injective (h.trans h0idx.symm)
          have := congrArg Fin.val hinj; dsimp only at this; omega
        rw [hrest _ hne0, hgap s]
      · have hne0 : outerIdx V ⟨s.val + 1, hs⟩ ≠ ⟨0, Nat.succ_pos k⟩ := by
          have h0idx := outerIdx_zero_eq_zero V h0
          intro h
          have hinj := (outerIdx_strictMono V).injective (h.trans h0idx.symm)
          have := congrArg Fin.val hinj; dsimp only at this; omega
        rw [hrest _ hne0]
      · rfl
    · split_ifs with hpos
      · rw [hgap]
      · rfl

/-- Exact all-old relation between `cactusArrayVal` and `condNCCactusValAux`:
for any `αs : Fin k → Fin J₀` (`k ≥ 1`) and `acc = .elem (.old α₀)`:
`cactusArrayVal J₀ m T αs = (J₀ : ℂ)^(k - 1) * condNCCactusVal J₀ n₀ nCell m T (old ∘ αs)`. -/
theorem condNCCactusValAux_allOld (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) :
    ∀ {k : ℕ} (hk : 0 < k) (T : RootedCactus k) (αs : Fin k → Fin J₀) (β : Fin J₀),
      (J₀ : ℂ) ^ (k - 1) *
        condNCCactusValAux J₀ n₀ nCell m T (fun i => WordFactor.old (αs i)) (.elem (.old β)) =
      (if αs ⟨0, hk⟩ = β then 1 else 0) * cactusArrayVal J₀ m T αs
  | 0, hk, _, _, _ => absurd hk (lt_irrefl 0)
  | k + 1, _, RootedCactus.node V h0 children, αs, β => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    have hpow_sum : (V.card - 1) + ∑ s : Fin V.card, gapLen V s = k := by
      have := card_add_sum_gapLen V h0; omega
    unfold condNCCactusValAux cactusArrayVal normCumulantArray
    simp only [WordFactor.oldLabel]
    have hmul_prod : (J₀ : ℂ) ^ k * (coarseCumulant J₀ m V.card (outerBlockLabels V αs) *
          ∏ s : Fin V.card,
            let fR : FactorProd J₀ J :=
              if hs : s.val + 1 < V.card then .elem (.old (αs (outerIdx V ⟨s.val + 1, hs⟩)))
              else FactorProd.mul (.elem (.old β)) (.elem (.old (αs ⟨0, Nat.succ_pos k⟩)))
            if _hpos : 0 < gapLen V s then
              condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V (fun i => .old (αs i)) s) fR
            else FactorProd.weight n₀ nCell fR) =
        ((J₀ : ℂ) ^ (V.card - 1) * coarseCumulant J₀ m V.card (outerBlockLabels V αs)) *
          ∏ s : Fin V.card,
            (J₀ : ℂ) ^ (gapLen V s) *
              (let fR : FactorProd J₀ J :=
                if hs : s.val + 1 < V.card then .elem (.old (αs (outerIdx V ⟨s.val + 1, hs⟩)))
                else FactorProd.mul (.elem (.old β)) (.elem (.old (αs ⟨0, Nat.succ_pos k⟩)))
              if _hpos : 0 < gapLen V s then
                condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V (fun i => .old (αs i)) s) fR
              else FactorProd.weight n₀ nCell fR) := by
      conv_lhs => arg 1; rw [← hpow_sum]
      rw [pow_add, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]; ring
    rw [Nat.add_sub_cancel, hmul_prod]
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hnot_lt : ¬ (sLast.val + 1 < V.card) := by dsimp only [sLast]; omega
    have hlt_erase : ∀ s ∈ Finset.univ.erase sLast, s.val + 1 < V.card := fun s hs => by
      have hne : s ≠ sLast := Finset.ne_of_mem_erase hs
      have hnv : s.val ≠ V.card - 1 := fun h => hne (Fin.ext h)
      have := s.isLt; omega
    have hfactor : ∀ s : Fin V.card,
        (J₀ : ℂ) ^ (gapLen V s) *
          (let fR : FactorProd J₀ J :=
            if hs : s.val + 1 < V.card then .elem (.old (αs (outerIdx V ⟨s.val + 1, hs⟩)))
            else FactorProd.mul (.elem (.old β)) (.elem (.old (αs ⟨0, Nat.succ_pos k⟩)))
          if _hpos : 0 < gapLen V s then
            condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V (fun i => .old (αs i)) s) fR
          else FactorProd.weight n₀ nCell fR) =
        (if s = sLast then (if αs ⟨0, Nat.succ_pos k⟩ = β then 1 else 0) else 1) *
          (if hpos : 0 < gapLen V s then
            normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k) V s) *
            cactusArrayVal J₀ m (children s) (gapSubword V αs s)
          else 1) := by
      intro s
      by_cases hsL : s = sLast
      · subst hsL
        simp only [↓reduceIte, dif_neg hnot_lt, FactorProd.mul, mulWordFactor]
        by_cases hαβ : β = αs ⟨0, Nat.succ_pos k⟩
        · subst hαβ
          simp only [↓reduceIte]
          by_cases hpos : 0 < gapLen V sLast
          · rw [dif_pos hpos, dif_pos hpos]
            have hpow : (J₀ : ℂ) ^ (gapLen V sLast) = (J₀ : ℂ) * (J₀ : ℂ) ^ (gapLen V sLast - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            have hrec := condNCCactusValAux_allOld J₀ n₀ nCell m hpos (children sLast) (gapSubword V αs sLast) (αs ⟨0, Nat.succ_pos k⟩)
            have hgw : gapWord V (fun i => WordFactor.old (J := J) (αs i)) sLast = fun t => WordFactor.old (J := J) (gapSubword V αs sLast t) := rfl
            rw [hpow, mul_assoc, hgw, hrec]
            have hgr : gapRightIdx (Nat.succ_pos k) V sLast = ⟨0, Nat.succ_pos k⟩ := by
              unfold gapRightIdx; rw [dif_neg hnot_lt]
            have hgl : gapSubword V αs sLast ⟨0, hpos⟩ = αs (gapLeftIdx V sLast hpos) := by
              simp [gapSubword, gapLeftIdx]
            rw [hgr, hgl]; unfold normEqFactor
            split_ifs <;> ring
          · rw [dif_neg hpos, dif_neg hpos]
            have h0 : gapLen V sLast = 0 := Nat.eq_zero_of_not_pos hpos
            simp [h0, FactorProd.weight]
        · have hne : αs ⟨0, Nat.succ_pos k⟩ ≠ β := Ne.symm hαβ
          simp only [if_neg hαβ, if_neg hne, zero_mul]
          by_cases hpos : 0 < gapLen V sLast
          · rw [dif_pos hpos, condNCCactusValAux_eq_core_mul_weight, FactorProd.zero_mul,
              FactorProd.weight, mul_zero, mul_zero]
          · rw [dif_neg hpos, FactorProd.weight, mul_zero]
      · have hs_lt : s.val + 1 < V.card := hlt_erase s (Finset.mem_erase.mpr ⟨hsL, Finset.mem_univ s⟩)
        simp only [if_neg hsL, one_mul, dif_pos hs_lt]
        by_cases hpos : 0 < gapLen V s
        · rw [dif_pos hpos, dif_pos hpos]
          have hpow : (J₀ : ℂ) ^ (gapLen V s) = (J₀ : ℂ) * (J₀ : ℂ) ^ (gapLen V s - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hpos]
          have hrec := condNCCactusValAux_allOld J₀ n₀ nCell m hpos (children s) (gapSubword V αs s)
            (αs (outerIdx V ⟨s.val + 1, hs_lt⟩))
          have hgw : gapWord V (fun i => WordFactor.old (J := J) (αs i)) s = fun t => WordFactor.old (J := J) (gapSubword V αs s t) := rfl
          rw [hpow, mul_assoc, hgw, hrec]
          have hgr : gapRightIdx (Nat.succ_pos k) V s = outerIdx V ⟨s.val + 1, hs_lt⟩ := by
            unfold gapRightIdx; rw [dif_pos hs_lt]
          have hgl : gapSubword V αs s ⟨0, hpos⟩ = αs (gapLeftIdx V s hpos) := by
            simp [gapSubword, gapLeftIdx]
          rw [hgr, hgl]; unfold normEqFactor
          split_ifs <;> ring
        · rw [dif_neg hpos, dif_neg hpos]
          have h0 : gapLen V s = 0 := Nat.eq_zero_of_not_pos hpos
          simp [h0, FactorProd.weight]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    have hp1 : (∏ s : Fin V.card, if s = sLast then (if αs ⟨0, Nat.succ_pos k⟩ = β then (1 : ℂ) else 0) else 1) =
        if αs ⟨0, Nat.succ_pos k⟩ = β then 1 else 0 := by simp
    rw [hp1]; ring

theorem condNCCactusVal_allOld (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) {k : ℕ} (hk : 0 < k) (T : RootedCactus k) (αs : Fin k → Fin J₀) :
    (J₀ : ℂ) ^ (k - 1) * condNCCactusVal J₀ n₀ nCell m T (fun i => WordFactor.old (αs i)) =
      cactusArrayVal J₀ m T αs := by
  unfold condNCCactusVal
  have heq : condNCCactusValAux J₀ n₀ nCell m T (fun i => WordFactor.old (αs i)) .one =
      condNCCactusValAux J₀ n₀ nCell m T (fun i => WordFactor.old (αs i)) (.elem (.old (αs ⟨0, hk⟩))) := by
    cases k with
    | zero => omega
    | succ k' =>
      cases T with
      | node V h0 children =>
        rw [condNCCactusValAux_eq_core_mul_weight, condNCCactusValAux_eq_core_mul_weight]
        congr 1; congr 1
        rw [FactorProd.one_mul]
        rw [rightSpineProd]
        have hself : FactorProd.mul (J := J) (.elem (.old (αs ⟨0, Nat.succ_pos k'⟩)))
            (.elem (.old (αs ⟨0, Nat.succ_pos k'⟩))) = .elem (.old (αs ⟨0, Nat.succ_pos k'⟩)) := by
          simp [FactorProd.mul, mulWordFactor]
        split_ifs
        · rw [← FactorProd.mul_assoc, hself]
        · rw [hself]
  rw [heq, condNCCactusValAux_allOld J₀ n₀ nCell m hk T αs (αs ⟨0, hk⟩), if_pos rfl, one_mul]

/-- Exact all-old base case: `condNCMoment` on an old-only word equals `coarseCondMoment J₀ m`. -/
theorem condNCMoment_allOld {J₀ J : ℕ} (hJ₀ : 0 < J₀) (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) {w : List (WordFactor J₀ J)} (hne : w ≠ [])
    (hnone : splitFirstJoint w = Option.none) :
    condNCMoment J₀ n₀ nCell m w = coarseCondMoment J₀ m (w.map WordFactor.oldLabel) := by
  have hk : 0 < w.length := List.length_pos_iff.mpr hne
  have hall : ∀ i : Fin w.length, w.get i = WordFactor.old ((w.get i).oldLabel) := by
    intro i
    have hjc0 : jointCount w = 0 := (splitFirstJoint_none_iff w).mp hnone
    have hmem : w.get i ∈ w := List.get_mem w i
    have hno_joint : ∀ f ∈ w, ∀ u, f ≠ WordFactor.joint u := by
      clear hmem i hnone hk hne
      induction w with
      | nil => intro _ hf; cases hf
      | cons a rest ih =>
        intro f hf u
        cases a with
        | joint v => simp [jointCount] at hjc0
        | old α =>
          simp only [jointCount] at hjc0
          rcases List.mem_cons.mp hf with rfl | htl
          · exact fun h => by cases h
          · exact ih hjc0 f htl u
    cases hwi : w.get i with
    | old α => rfl
    | joint u => exact absurd hwi (hno_joint (w.get i) hmem u)
  let αs : Fin w.length → Fin J₀ := fun i => (w.get i).oldLabel
  have hw_eq : (fun i : Fin w.length => w.get i) = fun i => WordFactor.old (αs i) :=
    funext hall
  have hJ₀ne : (J₀ : ℂ) ^ (w.length - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hJ₀.ne')
  apply mul_left_cancel₀ hJ₀ne
  unfold condNCMoment
  rw [hw_eq, Finset.mul_sum]
  simp_rw [condNCCactusVal_allOld J₀ n₀ nCell m hk _ αs]
  rw [sum_cactusArrayVal_eq_normMomentArray J₀ m w.length hk αs]
  unfold normMomentArray coarseCondMoment
  have hlist : List.ofFn αs = w.map WordFactor.oldLabel := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [αs]
  rw [hlist, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

end CondNCLift

/-! ### Section 2: Right-Spine Gluing, Cyclic Rotation Bijection, and Exact `rescaledGeodesicMean = condNCMoment` -/

section GeodesicIdentity

/-- Embed `V : Finset (Fin (p + 1))` into `Fin (p + 1 + (q + 1))` via `Fin.castAdd (q + 1)`. -/
def liftBlockRight {p q : ℕ} (V : Finset (Fin (p + 1))) : Finset (Fin (p + 1 + (q + 1))) :=
  V.map ⟨Fin.castAdd (q + 1), Fin.castAdd_injective (p + 1) (q + 1)⟩

theorem liftBlockRight_card {p q : ℕ} (V : Finset (Fin (p + 1))) :
    (liftBlockRight (q := q) V).card = V.card :=
  Finset.card_map _

theorem liftBlockRight_mem_zero {p q : ℕ} {V : Finset (Fin (p + 1))}
    (h0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) ∈ V) :
    (⟨0, Nat.succ_pos (p + 1 + q)⟩ : Fin (p + 1 + (q + 1))) ∈ liftBlockRight (q := q) V :=
  Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos p⟩, h0, Fin.ext rfl⟩

theorem liftBlockRight_outerIdx {p q : ℕ} (V : Finset (Fin (p + 1))) (s : Fin (liftBlockRight (q := q) V).card) :
    outerIdx (liftBlockRight (q := q) V) s =
      (outerIdx V (s.cast (liftBlockRight_card V))).castAdd (q + 1) := by
  have hsort : outerSorted (liftBlockRight (q := q) V) =
      (outerSorted V).map (Fin.castAdd (q + 1)) := by
    unfold outerSorted
    have hsorted : List.Pairwise (· ≤ ·) ((V.sort (· ≤ ·)).map (Fin.castAdd (q + 1))) :=
      (V.pairwise_sort (· ≤ ·)).map _ fun _ _ hab => hab
    have hnd : ((V.sort (· ≤ ·)).map (Fin.castAdd (q + 1))).Nodup :=
      (V.sort_nodup (· ≤ ·)).map (Fin.castAdd_injective _ _)
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort _ _) hsorted ?_
    have hperm : ∀ x, x ∈ (liftBlockRight (q := q) V).sort (· ≤ ·) ↔
        x ∈ (V.sort (· ≤ ·)).map (Fin.castAdd (q + 1)) := fun x => by
      simp [Finset.mem_sort, liftBlockRight]
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr hperm
  unfold outerIdx
  simp only [List.get_eq_getElem, hsort, List.getElem_map]
  rfl

theorem liftBlockRight_gapStart {p q : ℕ} (V : Finset (Fin (p + 1))) (s : Fin (liftBlockRight (q := q) V).card) :
    gapStart (liftBlockRight (q := q) V) s = gapStart V (s.cast (liftBlockRight_card V)) := by
  unfold gapStart; rw [liftBlockRight_outerIdx]; rfl

theorem liftBlockRight_gapLen_lt {p q : ℕ} (V : Finset (Fin (p + 1)))
    (s : Fin (liftBlockRight (q := q) V).card) (hs : s.val + 1 < V.card) :
    gapLen (liftBlockRight (q := q) V) s = gapLen V (s.cast (liftBlockRight_card V)) := by
  have hcard := liftBlockRight_card (q := q) V
  have hs' : s.val + 1 < (liftBlockRight (q := q) V).card := by omega
  have hs_c : (s.cast (liftBlockRight_card V)).val + 1 < V.card := hs
  unfold gapLen gapEnd
  rw [dif_pos hs', dif_pos hs_c, liftBlockRight_gapStart, liftBlockRight_outerIdx]
  rfl

theorem liftBlockRight_gapLen_last {p q : ℕ} (V : Finset (Fin (p + 1)))
    (s : Fin (liftBlockRight (q := q) V).card) (hs : ¬ s.val + 1 < V.card) :
    gapLen (liftBlockRight (q := q) V) s = gapLen V (s.cast (liftBlockRight_card V)) + (q + 1) := by
  have hcard := liftBlockRight_card (q := q) V
  have hs' : ¬ s.val + 1 < (liftBlockRight (q := q) V).card := by omega
  have hs_c : ¬ (s.cast (liftBlockRight_card V)).val + 1 < V.card := hs
  have hgs : gapStart V (s.cast (liftBlockRight_card V)) < p + 1 := (outerIdx V _).isLt
  unfold gapLen gapEnd
  rw [dif_neg hs', dif_neg hs_c, liftBlockRight_gapStart]
  omega

/-- Glue `T_R : RootedCactus (q + 1)` onto the bottom of the right spine of `T_L : RootedCactus (p + 1)`. -/
def glueRightSpine {q : ℕ} : {p : ℕ} → RootedCactus (p + 1) → RootedCactus (q + 1) → RootedCactus (p + 1 + q + 1)
  | p, RootedCactus.node V h0 children, T_R =>
      RootedCactus.node (liftBlockRight (q := q) V) (liftBlockRight_mem_zero h0) fun s =>
        if hs : s.val + 1 < V.card then
          (children (s.cast (liftBlockRight_card V))).cast (liftBlockRight_gapLen_lt V s hs).symm
        else
          let s' : Fin V.card := s.cast (liftBlockRight_card V)
          match hg : gapLen V s' with
          | 0 =>
            T_R.cast (by
              have hl := liftBlockRight_gapLen_last (q := q) V s hs
              rw [show s.cast (liftBlockRight_card V) = s' from rfl, hg, zero_add] at hl
              exact hl.symm)
          | g + 1 =>
            have _hlt : g + 1 < p + 1 := by have := gapLen_lt V s'; omega
            (glueRightSpine ((children s').cast hg) T_R).cast (by
              have hl := liftBlockRight_gapLen_last (q := q) V s hs
              rw [show s.cast (liftBlockRight_card V) = s' from rfl, hg] at hl
              exact hl.symm)
termination_by p _ _ => p

private theorem glueRightSpine_last_zero {p q : ℕ} (V : Finset (Fin (p + 1)))
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) (T_R : RootedCactus (q + 1))
    (s : Fin (liftBlockRight (q := q) V).card) (hs : ¬ s.val + 1 < V.card)
    (hg0 : gapLen V (s.cast (liftBlockRight_card V)) = 0) :
    ((match hg : gapLen V (s.cast (liftBlockRight_card V)) with
    | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs; rw [hg, zero_add] at hl; exact hl.symm)
    | g + 1 => (glueRightSpine ((children (s.cast (liftBlockRight_card V))).cast hg) T_R).cast (by
        have hl := liftBlockRight_gapLen_last (q := q) V s hs; rw [hg] at hl; exact hl.symm)) :
        RootedCactus (gapLen (liftBlockRight (q := q) V) s)) =
    T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs; rw [hg0, zero_add] at hl; exact hl.symm) := by
  split
  · rfl
  · next g hg => omega

private theorem glueRightSpine_last_succ {p q g : ℕ} (V : Finset (Fin (p + 1)))
    (children : ∀ s : Fin V.card, RootedCactus (gapLen V s)) (T_R : RootedCactus (q + 1))
    (s : Fin (liftBlockRight (q := q) V).card) (hs : ¬ s.val + 1 < V.card)
    (hgs : gapLen V (s.cast (liftBlockRight_card V)) = g + 1) :
    ((match hg : gapLen V (s.cast (liftBlockRight_card V)) with
    | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs; rw [hg, zero_add] at hl; exact hl.symm)
    | g' + 1 => (glueRightSpine ((children (s.cast (liftBlockRight_card V))).cast hg) T_R).cast (by
        have hl := liftBlockRight_gapLen_last (q := q) V s hs; rw [hg] at hl; exact hl.symm)) :
        RootedCactus (gapLen (liftBlockRight (q := q) V) s)) =
    (glueRightSpine ((children (s.cast (liftBlockRight_card V))).cast hgs) T_R).cast (by
      have hl := liftBlockRight_gapLen_last (q := q) V s hs; rw [hgs] at hl; exact hl.symm) := by
  split
  · next hg => omega
  · next g' hg =>
    have hgg : g = g' := by omega
    subst hgg; rfl

/-- Right-spine indices of `glueRightSpine T_L T_R` are the concatenation of `rightSpineIndices T_L`
and `rightSpineIndices T_R` shifted by `p + 1`! -/
theorem rightSpineIndices_glueRightSpine :
    ∀ {p q : ℕ} (T_L : RootedCactus (p + 1)) (T_R : RootedCactus (q + 1)),
      rightSpineIndices (glueRightSpine T_L T_R) =
        (rightSpineIndices T_L).map (Fin.castAdd (q + 1)) ++
        (rightSpineIndices T_R).map (Fin.natAdd (p + 1))
  | p, q, RootedCactus.node V h0 children, T_R => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    let sLast' : Fin (liftBlockRight (q := q) V).card :=
      ⟨(liftBlockRight (q := q) V).card - 1, Nat.sub_lt (by rw [liftBlockRight_card]; exact hr) Nat.one_pos⟩
    have hsLast_cast : sLast'.cast (liftBlockRight_card V) = sLast := by
      ext; simp [sLast', sLast, liftBlockRight_card]
    have hnot_lt : ¬ sLast'.val + 1 < V.card := by simp [sLast', liftBlockRight_card]; omega
    have hgl_last := liftBlockRight_gapLen_last (q := q) V sLast' hnot_lt
    have hgs_last : gapStart (liftBlockRight (q := q) V) sLast' = gapStart V sLast := by
      rw [liftBlockRight_gapStart, hsLast_cast]
    have hcast_trans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (X : RootedCactus a),
        (X.cast h1).cast h2 = X.cast (h1.trans h2) := by
      intro a b c h1 h2 X; subst h1; subst h2; rfl
    rw [glueRightSpine]
    cases hg : gapLen V sLast with
    | zero =>
      have hg' : gapLen V (sLast'.cast (liftBlockRight_card V)) = 0 := by rw [hsLast_cast, hg]
      have hgl_q : gapLen (liftBlockRight (q := q) V) sLast' = q + 1 := by omega
      have hgs_p : gapStart V sLast + 1 = p + 1 := by
        have h1 : gapEnd V sLast = p + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
        have h2 := gapStart_lt_gapEnd V sLast
        unfold gapLen at hg; omega
      rw [rightSpineIndices_eq_succ _ _ _ hgl_q, rightSpineIndices_eq_zero V h0 children hg]
      simp only [List.map_singleton, List.singleton_append]
      congr 1
      have hch_eq : ((if hs : sLast'.val + 1 < V.card then
            (children (sLast'.cast (liftBlockRight_card V))).cast (liftBlockRight_gapLen_lt V sLast' hs).symm
          else
            match hg'' : gapLen V (sLast'.cast (liftBlockRight_card V)) with
            | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs; rw [hg'', zero_add] at hl; exact hl.symm)
            | g + 1 => (glueRightSpine ((children (sLast'.cast (liftBlockRight_card V))).cast hg'') T_R).cast (by
                have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs; rw [hg''] at hl; exact hl.symm)).cast hgl_q) = T_R := by
        rw [dif_neg hnot_lt, glueRightSpine_last_zero V children T_R sLast' hnot_lt hg', hcast_trans, RootedCactus.cast_rfl]
      rw [hch_eq]
      refine List.map_congr_left fun t _ => Fin.ext ?_
      dsimp only [Fin.natAdd]; change gapStart (liftBlockRight (q := q) V) sLast' + 1 + t.val = p + 1 + t.val
      omega
    | succ g' =>
      have hg' : gapLen V (sLast'.cast (liftBlockRight_card V)) = g' + 1 := by rw [hsLast_cast, hg]
      have hgl_gq : gapLen (liftBlockRight (q := q) V) sLast' = (g' + 1 + q) + 1 := by omega
      have hgs_p : gapStart V sLast + 1 + (g' + 1) = p + 1 := by
        have h1 : gapEnd V sLast = p + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
        have h2 := gapStart_lt_gapEnd V sLast
        unfold gapLen at hg; omega
      rw [rightSpineIndices_eq_succ _ _ _ hgl_gq, rightSpineIndices_eq_succ V h0 children hg]
      simp only [List.map_cons, List.cons_append]
      congr 1
      have hch_eq : ((if hs : sLast'.val + 1 < V.card then
            (children (sLast'.cast (liftBlockRight_card V))).cast (liftBlockRight_gapLen_lt V sLast' hs).symm
          else
            match hg'' : gapLen V (sLast'.cast (liftBlockRight_card V)) with
            | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs; rw [hg'', zero_add] at hl; exact hl.symm)
            | g + 1 => (glueRightSpine ((children (sLast'.cast (liftBlockRight_card V))).cast hg'') T_R).cast (by
                have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs; rw [hg''] at hl; exact hl.symm)).cast hgl_gq) =
          glueRightSpine ((children sLast).cast hg) T_R := by
        rw [dif_neg hnot_lt, glueRightSpine_last_succ V children T_R sLast' hnot_lt hg', hcast_trans, RootedCactus.cast_rfl]
        have hsub : ∀ (a b : Fin V.card) (hab : a = b) (ha : gapLen V a = g' + 1) (hb : gapLen V b = g' + 1),
            (children a).cast ha = (children b).cast hb := by intro a b hab _ _; subst hab; rfl
        rw [hsub _ _ hsLast_cast hg' hg]
      have hlt_p : g' < p := by have := gapLen_lt V sLast; omega
      rw [hch_eq, rightSpineIndices_glueRightSpine ((children sLast).cast hg) T_R, List.map_append]
      simp only [List.map_map]
      congr 1
      · refine List.map_congr_left fun t _ => Fin.ext ?_
        change gapStart (liftBlockRight (q := q) V) sLast' + 1 + t.val = gapStart V sLast + 1 + t.val
        omega
      · refine List.map_congr_left fun t _ => Fin.ext ?_
        change gapStart (liftBlockRight (q := q) V) sLast' + 1 + (g' + 1 + t.val) = p + 1 + t.val
        omega
termination_by p _ _ _ => p

/-- Multiplicativity of `condNCCactusCore` under `glueRightSpine`:
`core (glueRightSpine T_L T_R) w = core T_L w_L * core T_R w_R`! -/
theorem condNCCactusCore_glueRightSpine (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) :
    ∀ {p q : ℕ} (T_L : RootedCactus (p + 1)) (T_R : RootedCactus (q + 1))
      (w : Fin (p + 1 + (q + 1)) → WordFactor J₀ J),
      condNCCactusCore J₀ n₀ nCell m (glueRightSpine T_L T_R) w =
        condNCCactusCore J₀ n₀ nCell m T_L (fun i => w (i.castAdd (q + 1))) *
        condNCCactusCore J₀ n₀ nCell m T_R (fun j => w (j.natAdd (p + 1)))
  | p, q, RootedCactus.node V h0 children, T_R, w => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    let V' := liftBlockRight (q := q) V
    have hV'c : V'.card = V.card := liftBlockRight_card V
    let sLast' : Fin V'.card := ⟨V'.card - 1, Nat.sub_lt (by rw [hV'c]; exact hr) Nat.one_pos⟩
    have hsLast_cast : sLast'.cast hV'c = sLast := by ext; simp [sLast', sLast, hV'c]
    have hnot_lt : ¬ sLast'.val + 1 < V.card := by simp [sLast', hV'c]; omega
    let wL : Fin (p + 1) → WordFactor J₀ J := fun i => w (i.castAdd (q + 1))
    let wR : Fin (q + 1) → WordFactor J₀ J := fun j => w (j.natAdd (p + 1))
    rw [glueRightSpine]
    conv_lhs => rw [condNCCactusCore]
    conv_rhs => arg 1; rw [condNCCactusCore]
    dsimp only
    -- 1. Root cumulant matches!
    have hcum_eq : coarseCumulant J₀ m V'.card (outerBlockLabels V' (fun i => (w i).oldLabel)) =
        coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (wL i).oldLabel)) := by
      have haux : ∀ (n : ℕ) (hn : n = V.card) (f : Fin n → Fin J₀),
          (∀ s : Fin n, f s = outerBlockLabels V (fun i => (wL i).oldLabel) (s.cast hn)) →
          coarseCumulant J₀ m n f = coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (wL i).oldLabel)) := by
        intro n hn f hf; subst hn; congr 1; funext s; exact hf s
      refine haux V'.card hV'c _ fun s => ?_
      unfold outerBlockLabels; rw [liftBlockRight_outerIdx]
    -- 2. Non-last gaps match!
    have hprod_eq : (∏ s ∈ Finset.univ.erase sLast',
          if hs : s.val + 1 < V'.card then
            if _hpos : 0 < gapLen V' s then
              condNCCactusValAux J₀ n₀ nCell m
                (if hs1 : s.val + 1 < V.card then
                  (children (s.cast hV'c)).cast (liftBlockRight_gapLen_lt V s hs1).symm
                else
                  match hg : gapLen V (s.cast hV'c) with
                  | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs1; rw [hg, zero_add] at hl; exact hl.symm)
                  | g + 1 => (glueRightSpine ((children (s.cast hV'c)).cast hg) T_R).cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs1; rw [hg] at hl; exact hl.symm))
                (gapWord V' w s) (.elem (w (outerIdx V' ⟨s.val + 1, hs⟩)))
            else FactorProd.weight n₀ nCell (.elem (w (outerIdx V' ⟨s.val + 1, hs⟩)))
          else 1) =
        ∏ s ∈ Finset.univ.erase sLast,
          if hs : s.val + 1 < V.card then
            if _hpos : 0 < gapLen V s then
              condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V wL s) (.elem (wL (outerIdx V ⟨s.val + 1, hs⟩)))
            else FactorProd.weight n₀ nCell (.elem (wL (outerIdx V ⟨s.val + 1, hs⟩)))
          else 1 := by
      refine Finset.prod_bij (fun s _ => s.cast hV'c) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_erase] at hs ⊢
        exact ⟨fun h => hs.1 (by ext; simpa [sLast', sLast, hV'c] using congrArg Fin.val h), Finset.mem_univ _⟩
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro s hs
        refine ⟨s.cast hV'c.symm, ?_, by ext; rfl⟩
        rw [Finset.mem_erase] at hs ⊢
        exact ⟨fun h => hs.1 (by ext; simpa [sLast', sLast, hV'c] using congrArg Fin.val h), Finset.mem_univ _⟩
      · intro s hs
        have hlt : s.val + 1 < V.card := by
          have hne := (Finset.mem_erase.mp hs).1
          have hnv : s.val ≠ V'.card - 1 := fun h => hne (Fin.ext h)
          have := s.isLt; omega
        have hlt' : s.val + 1 < V'.card := by omega
        have hlt_c : (s.cast hV'c).val + 1 < V.card := hlt
        dsimp only
        rw [dif_pos hlt', dif_pos hlt_c]
        have hgl := liftBlockRight_gapLen_lt (q := q) V s hlt
        have houter : w (outerIdx V' ⟨s.val + 1, hlt'⟩) = wL (outerIdx V ⟨(s.cast hV'c).val + 1, hlt⟩) := by
          rw [liftBlockRight_outerIdx]; rfl
        rw [houter]
        by_cases hpos : 0 < gapLen V (s.cast hV'c)
        · have hpos' : 0 < gapLen V' s := by rw [hgl]; exact hpos
          rw [dif_pos hpos', dif_pos hpos, dif_pos hlt]
          have haux : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
              (f2 : Fin a → WordFactor J₀ J) (acc : FactorProd J₀ J),
              (∀ t : Fin a, f1 (t.cast hab) = f2 t) →
              condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 acc =
                condNCCactusValAux J₀ n₀ nCell m T0 f2 acc := by
            intro a b hab T0 f1 f2 acc hf; subst hab; congr 1; funext t; exact hf t
          refine haux _ _ hgl.symm _ _ _ _ fun t => ?_
          unfold gapWord wL; congr 1; ext; dsimp only [Fin.castAdd]; rw [liftBlockRight_gapStart]; simp
        · have hpos' : ¬ 0 < gapLen V' s := by rw [hgl]; exact hpos
          rw [dif_neg hpos', dif_neg hpos]
    -- 3. Last gap matches `core (ch sLast) * core T_R`!
    have hgl_last := liftBlockRight_gapLen_last (q := q) V sLast' hnot_lt
    rw [hsLast_cast] at hgl_last
    have hpos' : 0 < gapLen V' sLast' := by dsimp only [V']; omega
    change ((coarseCumulant J₀ m V'.card (outerBlockLabels V' (fun i => (w i).oldLabel)) *
        ∏ s ∈ Finset.univ.erase sLast',
          if hs : s.val + 1 < V'.card then
            if _hpos : 0 < gapLen V' s then
              condNCCactusValAux J₀ n₀ nCell m
                (if hs1 : s.val + 1 < V.card then
                  (children (s.cast hV'c)).cast (liftBlockRight_gapLen_lt V s hs1).symm
                else
                  match hg : gapLen V (s.cast hV'c) with
                  | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs1; rw [hg, zero_add] at hl; exact hl.symm)
                  | g + 1 => (glueRightSpine ((children (s.cast hV'c)).cast hg) T_R).cast (by have hl := liftBlockRight_gapLen_last (q := q) V s hs1; rw [hg] at hl; exact hl.symm))
                (gapWord V' w s) (.elem (w (outerIdx V' ⟨s.val + 1, hs⟩)))
            else FactorProd.weight n₀ nCell (.elem (w (outerIdx V' ⟨s.val + 1, hs⟩)))
          else 1) *
        if _hpos : 0 < gapLen V' sLast' then
          condNCCactusCore J₀ n₀ nCell m
            (if hs1 : sLast'.val + 1 < V.card then
              (children (sLast'.cast hV'c)).cast (liftBlockRight_gapLen_lt V sLast' hs1).symm
            else
              match hg : gapLen V (sLast'.cast hV'c) with
              | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs1; rw [hg, zero_add] at hl; exact hl.symm)
              | g + 1 => (glueRightSpine ((children (sLast'.cast hV'c)).cast hg) T_R).cast (by have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs1; rw [hg] at hl; exact hl.symm))
            (gapWord V' w sLast')
        else 1) =
      ((coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (wL i).oldLabel)) *
        ∏ s ∈ Finset.univ.erase sLast,
          if hs : s.val + 1 < V.card then
            if _hpos : 0 < gapLen V s then
              condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V wL s) (.elem (wL (outerIdx V ⟨s.val + 1, hs⟩)))
            else FactorProd.weight n₀ nCell (.elem (wL (outerIdx V ⟨s.val + 1, hs⟩)))
          else 1) *
        if _hpos : 0 < gapLen V sLast then
          condNCCactusCore J₀ n₀ nCell m (children sLast) (gapWord V wL sLast)
        else 1) * condNCCactusCore J₀ n₀ nCell m T_R wR
    rw [hcum_eq, hprod_eq, dif_pos hpos']
    have hlast_eq : condNCCactusCore J₀ n₀ nCell m
          (if hs : sLast'.val + 1 < V.card then
            (children (sLast'.cast hV'c)).cast (liftBlockRight_gapLen_lt V sLast' hs).symm
          else
            match hg : gapLen V (sLast'.cast hV'c) with
            | 0 => T_R.cast (by have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs; rw [hg, zero_add] at hl; exact hl.symm)
            | g + 1 => (glueRightSpine ((children (sLast'.cast hV'c)).cast hg) T_R).cast (by have hl := liftBlockRight_gapLen_last (q := q) V sLast' hs; rw [hg] at hl; exact hl.symm))
          (gapWord V' w sLast') =
        (if _hpos : 0 < gapLen V sLast then
          condNCCactusCore J₀ n₀ nCell m (children sLast) (gapWord V wL sLast)
        else 1) * condNCCactusCore J₀ n₀ nCell m T_R wR := by
      rw [dif_neg hnot_lt]
      have hcast_core : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
          (f2 : Fin a → WordFactor J₀ J),
          (∀ t : Fin a, f1 (t.cast hab) = f2 t) →
          condNCCactusCore J₀ n₀ nCell m (T0.cast hab) f1 = condNCCactusCore J₀ n₀ nCell m T0 f2 := by
        intro a b hab T0 f1 f2 hf; subst hab; congr 1; funext t; exact hf t
      have hgs_last : gapStart V' sLast' = gapStart V sLast := by rw [liftBlockRight_gapStart, hsLast_cast]
      obtain ⟨m0, hg⟩ : ∃ m0, gapLen V sLast = m0 := ⟨_, rfl⟩
      cases m0 with
      | zero =>
        have hg' : gapLen V (sLast'.cast hV'c) = 0 := by rw [hsLast_cast, hg]
        rw [glueRightSpine_last_zero V children T_R sLast' hnot_lt hg', dif_neg (by omega), one_mul]
        have hgs_p : gapStart V sLast + 1 = p + 1 := by
          have h1 : gapEnd V sLast = p + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
          have h2 := gapStart_lt_gapEnd V sLast
          unfold gapLen at hg; omega
        refine hcast_core (q + 1) (gapLen V' sLast') _ T_R _ wR fun t => ?_
        unfold gapWord wR; congr 1; ext; simp only [Fin.val_cast, Fin.natAdd]; omega
      | succ g =>
        have hg' : gapLen V (sLast'.cast hV'c) = g + 1 := by rw [hsLast_cast, hg]
        rw [glueRightSpine_last_succ V children T_R sLast' hnot_lt hg', dif_pos (by omega)]
        have hgs_p : gapStart V sLast + 1 + (g + 1) = p + 1 := by
          have h1 : gapEnd V sLast = p + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
          have h2 := gapStart_lt_gapEnd V sLast
          unfold gapLen at hg; omega
        rw [hcast_core (g + 1 + q + 1) (gapLen V' sLast') _ (glueRightSpine ((children (sLast'.cast hV'c)).cast hg') T_R)
          (gapWord V' w sLast') (fun t => w ⟨gapStart V sLast + 1 + t.val, by omega⟩) (fun t => by
            unfold gapWord; congr 1; ext; simp [hgs_last])]
        have hlt_p : g < p := by have := gapLen_lt V sLast; omega
        rw [condNCCactusCore_glueRightSpine J₀ n₀ nCell m ((children (sLast'.cast hV'c)).cast hg') T_R]
        congr 1
        · rw [hcast_core (gapLen V (sLast'.cast hV'c)) (g + 1) hg' (children (sLast'.cast hV'c))
            (fun i => w ⟨gapStart V sLast + 1 + (i.castAdd (q + 1)).val, by omega⟩)
            (gapWord V wL (sLast'.cast hV'c)) (fun t => by
              unfold gapWord; dsimp only [wL]; congr 1; ext; simp [hsLast_cast])]
          have hsub : ∀ (a b : Fin V.card) (hab : a = b),
              condNCCactusCore J₀ n₀ nCell m (children a) (gapWord V wL a) =
                condNCCactusCore J₀ n₀ nCell m (children b) (gapWord V wL b) := by
            intro a b hab; subst hab; rfl
          exact hsub (sLast'.cast hV'c) sLast hsLast_cast
        · congr 1; funext j; unfold wR; congr 1; ext; simp only [Fin.natAdd]; omega
    rw [hlast_eq]; ring
termination_by p _ _ _ _ => p

/-- Split a cactus `T : RootedCactus (k + 1)` at any nonzero right-spine index `j ∈ (rightSpineIndices T).tail`
into `(T_L : RootedCactus j.val, T_R : RootedCactus (k + 1 - j.val))`. -/
theorem glueRightSpine_bijective (k : ℕ) :
    Function.Bijective (fun x : Σ p : Fin k, RootedCactus (p.val + 1) × RootedCactus (k - p.val) =>
      let T : RootedCactus (k + 1) := (glueRightSpine x.2.1 (x.2.2.cast (by omega : k - x.1.val = (k - x.1.val - 1) + 1))).cast (by omega)
      (⟨T, ⟨⟨x.1.val + 1, by omega⟩, by
        have hmem : (⟨x.1.val + 1, by omega⟩ : Fin (k + 1)) ∈ rightSpineIndices T := by
          have hcast_in : ∀ {a b : ℕ} (hab : a = b) (T' : RootedCactus (a + 1)) (idx : Fin (a + 1)),
              idx ∈ rightSpineIndices T' → idx.cast (congrArg Nat.succ hab) ∈ rightSpineIndices (T'.cast (congrArg Nat.succ hab)) := by
            intro a b hab T' idx hidx; subst hab; exact hidx
          have h0in : ∀ {m : ℕ} (T' : RootedCactus (m + 1)), (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ∈ rightSpineIndices T' := by
            intro m T'; cases T' with
            | node V h0 ch => rw [rightSpineIndices]; split <;> simp
          have h1 : (⟨0, Nat.succ_pos _⟩ : Fin (k - x.1.val - 1 + 1)).natAdd (x.1.val + 1) ∈
              rightSpineIndices (glueRightSpine x.2.1 (x.2.2.cast (by omega : k - x.1.val = (k - x.1.val - 1) + 1))) := by
            rw [rightSpineIndices_glueRightSpine, List.mem_append]
            exact Or.inr (List.mem_map.mpr ⟨_, h0in _, rfl⟩)
          have h2 := hcast_in (show x.1.val + 1 + (k - x.1.val - 1) = k by omega) _ _ h1
          convert h2 using 1
        exact ⟨hmem, Nat.succ_pos _⟩⟩⟩ : Σ T : RootedCactus (k + 1), { j : Fin (k + 1) // j ∈ rightSpineIndices T ∧ 0 < j.val })) := by
  -- Wait: use `Fintype`! First prove `rightSpineIndices` is strictly increasing (hence nodup),
  -- and construct the explicit two-sided inverse `splitRightSpine` by induction on `k`!
  -- Actually, proving `Function.Bijective` via an explicit left-and-right inverse `splitRightSpine`
  -- is even cleaner and avoids counting! Let's prove `glueRightSpine_inj` and `glueRightSpine_surj`!
  -- First, helper: `T = node V h0 ch` has `gapStart V sLast + 1 ≤ j` for every nonzero `j ∈ rightSpineIndices T`!
  have hmem_cast : ∀ {a b : ℕ} (hab : a = b) (T' : RootedCactus (a + 1)) (idx : Fin (a + 1)),
      idx ∈ rightSpineIndices T' ↔ idx.cast (congrArg Nat.succ hab) ∈ rightSpineIndices (T'.cast (congrArg Nat.succ hab)) := by
    intro a b hab T' idx; subst hab; rfl
  -- Direct surjectivity + injectivity by strong induction on `k`!
  have hmain : ∀ (n : ℕ),
      (∀ {p q : ℕ} (hpq : p + 1 + (q + 1) = n + 1)
          (T_L₁ T_L₂ : RootedCactus (p + 1)) (T_R₁ T_R₂ : RootedCactus (q + 1)),
          glueRightSpine T_L₁ T_R₁ = glueRightSpine T_L₂ T_R₂ → T_L₁ = T_L₂ ∧ T_R₁ = T_R₂) ∧
      (∀ (T : RootedCactus (n + 1)) (j : Fin (n + 1)), j ∈ rightSpineIndices T → ∀ (hjpos : 0 < j.val),
          ∃ (T_L : RootedCactus (j.val - 1 + 1)) (T_R : RootedCactus (n - j.val + 1)),
            (glueRightSpine T_L T_R).cast (by have := j.isLt; omega) = T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      constructor
      · intro p q hpq T_L₁ T_L₂ T_R₁ T_R₂ heq
        cases T_L₁ with | node V₁ h0₁ ch₁ =>
        cases T_L₂ with | node V₂ h0₂ ch₂ =>
        rw [glueRightSpine, glueRightSpine] at heq
        injection heq with _ hV' hch'
        have hVeq : V₁ = V₂ := by
          ext x
          have hmem : x.castAdd (q + 1) ∈ liftBlockRight (q := q) V₁ ↔ x.castAdd (q + 1) ∈ liftBlockRight (q := q) V₂ := by
            rw [hV']
          simpa [liftBlockRight] using hmem
        subst hVeq
        have hch_eq : ∀ s : Fin (liftBlockRight (q := q) V₁).card,
            (if hs : s.val + 1 < V₁.card then
              (ch₁ (s.cast (liftBlockRight_card V₁))).cast (liftBlockRight_gapLen_lt V₁ s hs).symm
            else
              match hg : gapLen V₁ (s.cast (liftBlockRight_card V₁)) with
              | 0 => T_R₁.cast (by have hl := liftBlockRight_gapLen_last (q := q) V₁ s hs; rw [hg, zero_add] at hl; exact hl.symm)
              | g + 1 => (glueRightSpine ((ch₁ (s.cast (liftBlockRight_card V₁))).cast hg) T_R₁).cast (by have hl := liftBlockRight_gapLen_last (q := q) V₁ s hs; rw [hg] at hl; exact hl.symm)) =
            (if hs : s.val + 1 < V₁.card then
              (ch₂ (s.cast (liftBlockRight_card V₁))).cast (liftBlockRight_gapLen_lt V₁ s hs).symm
            else
              match hg : gapLen V₁ (s.cast (liftBlockRight_card V₁)) with
              | 0 => T_R₂.cast (by have hl := liftBlockRight_gapLen_last (q := q) V₁ s hs; rw [hg, zero_add] at hl; exact hl.symm)
              | g + 1 => (glueRightSpine ((ch₂ (s.cast (liftBlockRight_card V₁))).cast hg) T_R₂).cast (by have hl := liftBlockRight_gapLen_last (q := q) V₁ s hs; rw [hg] at hl; exact hl.symm)) :=
          fun s => congrFun (eq_of_heq hch') s
        have hcast_inj : ∀ {a b : ℕ} (hab : a = b) (x y : RootedCactus a), x.cast hab = y.cast hab → x = y := by
          intro a b hab x y h; subst hab; exact h
        let hr : 0 < V₁.card := Finset.card_pos.mpr ⟨_, h0₁⟩
        let sLast : Fin V₁.card := ⟨V₁.card - 1, Nat.sub_lt hr Nat.one_pos⟩
        let sLast' : Fin (liftBlockRight (q := q) V₁).card := sLast.cast (liftBlockRight_card V₁).symm
        have hnot_lt : ¬ sLast'.val + 1 < V₁.card := by simp [sLast', sLast]; omega
        have hlast := hch_eq sLast'
        rw [dif_neg hnot_lt, dif_neg hnot_lt] at hlast
        have hsL_eq : sLast'.cast (liftBlockRight_card V₁) = sLast := by ext; simp [sLast']
        have hlast_res : ch₁ sLast = ch₂ sLast ∧ T_R₁ = T_R₂ := by
          cases hg : gapLen V₁ (sLast'.cast (liftBlockRight_card V₁)) with
          | zero =>
            rw [glueRightSpine_last_zero V₁ ch₁ T_R₁ sLast' hnot_lt hg,
                glueRightSpine_last_zero V₁ ch₂ T_R₂ sLast' hnot_lt hg] at hlast
            have hR := hcast_inj _ T_R₁ T_R₂ hlast
            have hgl0 : gapLen V₁ sLast = 0 := by rw [← hsL_eq, hg]
            have hch0 : ∀ (m0 : ℕ) (hm0 : m0 = 0) (A B : RootedCactus m0), A = B := by
              intro m0 hm0 A B; subst hm0; cases A; cases B; rfl
            exact ⟨hch0 (gapLen V₁ sLast) hgl0 (ch₁ sLast) (ch₂ sLast), hR⟩
          | succ g =>
            rw [glueRightSpine_last_succ V₁ ch₁ T_R₁ sLast' hnot_lt hg,
                glueRightSpine_last_succ V₁ ch₂ T_R₂ sLast' hnot_lt hg] at hlast
            have he2 := hcast_inj _ _ _ hlast
            have hlt_n : g + 1 + q < n := by have := gapLen_lt V₁ (sLast'.cast (liftBlockRight_card V₁)); omega
            have ⟨hAB, hR⟩ := (ih (g + 1 + q) hlt_n).1 (by omega) _ _ T_R₁ T_R₂ he2
            have hch_eq_cast := hcast_inj hg _ _ hAB
            rw [hsL_eq] at hch_eq_cast
            exact ⟨hch_eq_cast, hR⟩
        refine ⟨?_, hlast_res.2⟩
        congr 1; funext s
        by_cases hs : s.val + 1 < V₁.card
        · let s' : Fin (liftBlockRight (q := q) V₁).card := s.cast (liftBlockRight_card V₁).symm
          have hs' : s'.val + 1 < V₁.card := hs
          have h1 := hch_eq s'
          rw [dif_pos hs', dif_pos hs'] at h1
          have h2 := hcast_inj (liftBlockRight_gapLen_lt V₁ s' hs').symm _ _ h1
          simpa [s'] using h2
        · have hs_eq : s = sLast := by ext; have := s.isLt; dsimp [sLast]; omega
          rw [hs_eq]; exact hlast_res.1
      · intro T j hj hjpos
        cases T with | node V h0 ch =>
        let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
        let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
        have hcast_node : ∀ {a b : ℕ} (hab : a = b) (W₁ : Finset (Fin (a + 1))) (hw₁ : ⟨0, Nat.succ_pos a⟩ ∈ W₁)
            (c₁ : ∀ s : Fin W₁.card, RootedCactus (gapLen W₁ s))
            (W₂ : Finset (Fin (b + 1))) (hw₂ : ⟨0, Nat.succ_pos b⟩ ∈ W₂)
            (c₂ : ∀ s : Fin W₂.card, RootedCactus (gapLen W₂ s))
            (hW : ∀ x : Fin (a + 1), x ∈ W₁ ↔ x.cast (congrArg Nat.succ hab) ∈ W₂),
            (∀ s : Fin W₁.card, ∀ hlen : gapLen W₁ s = gapLen W₂ (s.cast (by
                have : W₁.card = W₂.card := by
                  refine Finset.card_bij (fun x _ => x.cast (congrArg Nat.succ hab)) ?_ ?_ ?_
                  · intro x hx; exact (hW x).mp hx
                  · intro a₁ _ b₁ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro y hy; exact ⟨y.cast (congrArg Nat.succ hab.symm), (hW _).mpr (by simpa using hy), by ext; rfl⟩
                exact this)),
              (c₁ s).cast hlen = c₂ _) →
            (RootedCactus.node W₁ hw₁ c₁).cast (congrArg Nat.succ hab) = RootedCactus.node W₂ hw₂ c₂ := by
          intro a b hab W₁ hw₁ c₁ W₂ hw₂ c₂ hW hc
          subst hab
          have hWeq : W₁ = W₂ := by ext x; exact hW x
          subst hWeq
          rw [RootedCactus.cast_rfl]
          congr 1; funext s; exact hc s rfl
        have hcast_trans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (X : RootedCactus a),
            (X.cast h1).cast h2 = X.cast (h1.trans h2) := by
          intro a b c h1 h2 X; subst h1; subst h2; rfl
        cases hm0 : gapLen V sLast with
        | zero =>
          rw [rightSpineIndices_eq_zero V h0 ch hm0, List.mem_singleton] at hj
          have hj0 : j.val = 0 := by simpa using congrArg Fin.val hj
          omega
        | succ g =>
          rw [rightSpineIndices_eq_succ V h0 ch hm0, List.mem_cons, List.mem_map] at hj
          rcases hj with rfl | ⟨t, ht_in, ht_eq⟩
          · exact absurd hjpos (lt_irrefl 0)
          · let T0 : RootedCactus (g + 1) := (ch sLast).cast hm0
            have hj_val : j.val = gapStart V sLast + 1 + t.val := (congrArg Fin.val ht_eq).symm
            have hgs_lt : gapStart V sLast < j.val := by omega
            have hV_le : ∀ x ∈ V, x.val < j.val := fun x hx => by
              obtain ⟨s, hs⟩ := exists_outerIdx_of_mem V hx
              have hle : s ≤ sLast := by change s.val ≤ V.card - 1; have := s.isLt; omega
              have h1 : x.val ≤ gapStart V sLast := by
                rw [← hs]; exact (outerIdx_strictMono V).monotone hle
              omega
            let V_L : Finset (Fin (j.val - 1 + 1)) :=
              V.attach.map ⟨fun x => ⟨x.1.val, by have := hV_le x.1 x.2; omega⟩,
                fun a b h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))⟩
            have hVL_card : V_L.card = V.card := by simp [V_L]
            have hVL_0 : (⟨0, Nat.succ_pos (j.val - 1)⟩ : Fin (j.val - 1 + 1)) ∈ V_L :=
              Finset.mem_map.mpr ⟨⟨⟨0, Nat.succ_pos n⟩, h0⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
            have hVL_outer : ∀ s : Fin V_L.card, (outerIdx V_L s).val = (outerIdx V (s.cast hVL_card)).val := by
              intro s
              have hsort : (outerSorted V_L).map Fin.val = (outerSorted V).map Fin.val := by
                unfold outerSorted
                refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
                  ((V_L.pairwise_sort (· ≤ ·)).map Fin.val fun _ _ h => h)
                  ((V.pairwise_sort (· ≤ ·)).map Fin.val fun _ _ h => h) ?_
                refine (List.perm_ext_iff_of_nodup
                  ((V_L.sort_nodup (· ≤ ·)).map Fin.val_injective)
                  ((V.sort_nodup (· ≤ ·)).map Fin.val_injective)).mpr fun m => ?_
                simp only [List.mem_map, Finset.mem_sort, V_L, Finset.mem_map, Finset.mem_attach,
                  true_and, Subtype.exists, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
                · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.val, by have := hV_le a ha; omega⟩, ⟨a, ha, rfl⟩, rfl⟩
              have h1 := congrArg (fun l : List ℕ => l[s.val]?) hsort
              simp only [List.getElem?_map,
                List.getElem?_eq_getElem (by rw [outerSorted_length]; exact s.isLt),
                List.getElem?_eq_getElem (by rw [outerSorted_length, ← hVL_card]; exact s.isLt),
                Option.map_some, Option.some.injEq] at h1
              exact h1
            have hVL_gs : ∀ s : Fin V_L.card, gapStart V_L s = gapStart V (s.cast hVL_card) := hVL_outer
            have hVL_gl_lt : ∀ s : Fin V_L.card, s.val + 1 < V_L.card → gapLen V_L s = gapLen V (s.cast hVL_card) := by
              intro s hs
              have hs' : (s.cast hVL_card).val + 1 < V.card := by simpa [hVL_card] using hs
              unfold gapLen gapEnd; rw [dif_pos hs, dif_pos hs', hVL_gs, hVL_outer]; rfl
            have hVL_gl_last : ∀ s : Fin V_L.card, ¬ s.val + 1 < V_L.card → gapLen V_L s = t.val := by
              intro s hs
              have hs_eq : s.cast hVL_card = sLast := by ext; have := s.isLt; dsimp [sLast]; omega
              unfold gapLen gapEnd; rw [dif_neg hs, hVL_gs, hs_eq]; omega
            have hW_iff : ∀ x : Fin (j.val - 1 + 1 + (n - j.val + 1)),
                x ∈ liftBlockRight (q := n - j.val) V_L ↔
                x.cast (congrArg Nat.succ (by omega : j.val - 1 + 1 + (n - j.val) = n)) ∈ V := by
              intro x; simp [liftBlockRight, V_L]; constructor
              · rintro ⟨a, ha, rfl⟩; convert ha using 1
              · intro hx
                have hxl := hV_le (x.cast (congrArg Nat.succ (by omega : j.val - 1 + 1 + (n - j.val) = n))) hx
                exact ⟨⟨x.val, by simp only [Fin.val_cast] at hxl; omega⟩, hx, by ext; simp⟩
            have hcard_eq : (liftBlockRight (q := n - j.val) V_L).card = V.card := by
              rw [liftBlockRight_card, hVL_card]
            have hsub_ch : ∀ (u v : Fin V.card) (huv : u = v) (h1 : gapLen V u = gapLen V v),
                (ch u).cast h1 = ch v := by intro u v huv _; subst huv; rfl
            by_cases ht0 : t.val = 0
            · let ch_L : ∀ s : Fin V_L.card, RootedCactus (gapLen V_L s) := fun s =>
                if hs : s.val + 1 < V_L.card then
                  (ch (s.cast hVL_card)).cast (hVL_gl_lt s hs).symm
                else
                  RootedCactus.empty.cast (by rw [hVL_gl_last s hs, ht0])
              let T_L : RootedCactus (j.val - 1 + 1) := RootedCactus.node V_L hVL_0 ch_L
              have hg_eq : g + 1 = n - j.val + 1 := by
                have hge : gapEnd V sLast = n + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
                have h1 := gapStart_lt_gapEnd V sLast; unfold gapLen at hm0; omega
              let T_R : RootedCactus (n - j.val + 1) := T0.cast hg_eq
              refine ⟨T_L, T_R, ?_⟩
              unfold glueRightSpine
              dsimp only [T_L, T_R]
              refine hcast_node (by omega : j.val - 1 + 1 + (n - j.val) = n) _ _ _ V h0 ch hW_iff ?_
              intro s hlen
              by_cases hs : s.val + 1 < V_L.card
              · rw [dif_pos hs]; dsimp only [ch_L]
                have hs' : (s.cast (liftBlockRight_card V_L)).val + 1 < V_L.card := hs
                rw [dif_pos hs', hcast_trans, hcast_trans]
                have hidx : (s.cast (liftBlockRight_card V_L)).cast hVL_card = s.cast hcard_eq := by ext; rfl
                exact hsub_ch _ _ hidx _
              · rw [dif_neg hs]
                have hgl0 : gapLen V_L (s.cast (liftBlockRight_card V_L)) = 0 := by
                  rw [hVL_gl_last _ hs, ht0]
                have hs_last : s.cast hcard_eq = sLast := by ext; have := s.isLt; dsimp [sLast]; omega
                rw [glueRightSpine_last_zero V_L ch_L (T0.cast hg_eq) s hs hgl0, hcast_trans, hcast_trans]
                dsimp only [T0]
                rw [hcast_trans]
                exact hsub_ch sLast (s.cast hcard_eq) hs_last.symm _
            · have hgt_pos : 0 < t.val := Nat.pos_of_ne_zero ht0
              have hlt_n : g < n := by have := gapLen_lt V sLast; omega
              obtain ⟨T0_L, T0_R, hT0_glue⟩ := (ih g hlt_n).2 T0 t ht_in hgt_pos
              let ch_L : ∀ s : Fin V_L.card, RootedCactus (gapLen V_L s) := fun s =>
                if hs : s.val + 1 < V_L.card then
                  (ch (s.cast hVL_card)).cast (hVL_gl_lt s hs).symm
                else
                  T0_L.cast (by rw [hVL_gl_last s hs]; omega)
              let T_L : RootedCactus (j.val - 1 + 1) := RootedCactus.node V_L hVL_0 ch_L
              have htr_eq : g - t.val + 1 = n - j.val + 1 := by
                have hge : gapEnd V sLast = n + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
                have h1 := gapStart_lt_gapEnd V sLast; unfold gapLen at hm0; omega
              let T_R : RootedCactus (n - j.val + 1) := T0_R.cast htr_eq
              refine ⟨T_L, T_R, ?_⟩
              unfold glueRightSpine
              dsimp only [T_L, T_R]
              refine hcast_node (by omega : j.val - 1 + 1 + (n - j.val) = n) _ _ _ V h0 ch hW_iff ?_
              intro s hlen
              by_cases hs : s.val + 1 < V_L.card
              · rw [dif_pos hs]; dsimp only [ch_L]
                have hs' : (s.cast (liftBlockRight_card V_L)).val + 1 < V_L.card := hs
                rw [dif_pos hs', hcast_trans, hcast_trans]
                have hidx : (s.cast (liftBlockRight_card V_L)).cast hVL_card = s.cast hcard_eq := by ext; rfl
                exact hsub_ch _ _ hidx _
              · rw [dif_neg hs]
                have hs' : ¬ (s.cast (liftBlockRight_card V_L)).val + 1 < V_L.card := hs
                have hgl_t : gapLen V_L (s.cast (liftBlockRight_card V_L)) = (t.val - 1) + 1 := by
                  rw [hVL_gl_last _ hs]; omega
                have hs_last : s.cast hcard_eq = sLast := by ext; have := s.isLt; dsimp [sLast]; omega
                have hglue_cast : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
                    (L : RootedCactus (a₁ + 1)) (R : RootedCactus (b₁ + 1)),
                    glueRightSpine (L.cast (congrArg Nat.succ ha)) (R.cast (congrArg Nat.succ hb)) =
                      (glueRightSpine L R).cast (by omega) := by
                  intro a₁ b₁ a₂ b₂ ha hb L R; subst ha; subst hb; rfl
                rw [glueRightSpine_last_succ V_L ch_L (T0_R.cast htr_eq) s hs hgl_t]
                dsimp only [ch_L]
                have hcancel : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (X : RootedCactus a),
                    (X.cast h1).cast h2 = X := fun h1 _ _ => by subst h1; rfl
                rw [dif_neg hs', hcancel]
                have hgc := hglue_cast rfl (by omega : g - t.val = n - j.val) T0_L T0_R
                rw [show T0_R.cast htr_eq = T0_R.cast (congrArg Nat.succ (by omega : g - t.val = n - j.val)) from rfl]
                rw [show T0_L = T0_L.cast (congrArg Nat.succ (rfl : t.val - 1 = t.val - 1)) from rfl]
                rw [hgc, hcast_trans, hcast_trans]
                have hsplit : RootedCactus.cast (by rw [hs_last, hm0]; omega : t.val - 1 + 1 + (g - t.val + 1) = gapLen V (s.cast hcard_eq))
                      (glueRightSpine T0_L T0_R) =
                    (RootedCactus.cast (by omega : t.val - 1 + 1 + (g - t.val + 1) = g + 1)
                      (glueRightSpine T0_L T0_R)).cast (by rw [hs_last, hm0]) :=
                  (hcast_trans _ _ _).symm
                rw [hsplit, hT0_glue]
                dsimp only [T0]
                rw [hcast_trans]
                exact hsub_ch sLast (s.cast hcard_eq) hs_last.symm _
  -- Assemble `Function.Bijective` from `(hmain k).1` and `(hmain k).2`!
  have hcast_inj : ∀ {a b : ℕ} (hab : a = b) (x y : RootedCactus a), x.cast hab = y.cast hab → x = y := by
    intro a b hab x y h; subst hab; exact h
  have hcast_trans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (X : RootedCactus a),
      (X.cast h1).cast h2 = X.cast (h1.trans h2) := by
    intro a b c h1 h2 X; subst h1; subst h2; rfl
  constructor
  · rintro ⟨p₁, T_L₁, T_R₁⟩ ⟨p₂, T_L₂, T_R₂⟩ heq
    have hp_eq : p₁ = p₂ := by
      have h1 := congrArg (fun z : Σ T : RootedCactus (k + 1), { j : Fin (k + 1) // j ∈ rightSpineIndices T ∧ 0 < j.val } => z.2.1.val) heq
      dsimp only at h1; exact Fin.ext (by omega)
    subst hp_eq
    have hT_eq : (glueRightSpine T_L₁ (T_R₁.cast (by have := p₁.isLt; omega : k - p₁.val = (k - p₁.val - 1) + 1))).cast
          (by have := p₁.isLt; omega : p₁.val + 1 + (k - p₁.val - 1 + 1) = k + 1) =
        (glueRightSpine T_L₂ (T_R₂.cast (by have := p₁.isLt; omega : k - p₁.val = (k - p₁.val - 1) + 1))).cast
          (by have := p₁.isLt; omega : p₁.val + 1 + (k - p₁.val - 1 + 1) = k + 1) :=
      congrArg Sigma.fst heq
    have hT_eq' := hcast_inj _ _ _ hT_eq
    have ⟨hL, hR⟩ := (hmain k).1 (by have := p₁.isLt; omega) T_L₁ T_L₂ _ _ hT_eq'
    have hR' := hcast_inj _ T_R₁ T_R₂ hR
    subst hL; subst hR'; rfl
  · rintro ⟨T, ⟨j, hj_in, hj_pos⟩⟩
    obtain ⟨T_L, T_R, hglue⟩ := (hmain k).2 T j hj_in hj_pos
    let p : Fin k := ⟨j.val - 1, by have := j.isLt; omega⟩
    let T_R' : RootedCactus (k - p.val) := T_R.cast (by dsimp only [p]; have := j.isLt; omega)
    refine ⟨⟨p, T_L, T_R'⟩, ?_⟩
    have hT_eq : (glueRightSpine T_L (T_R'.cast (by have := p.isLt; omega : k - p.val = (k - p.val - 1) + 1))).cast
          (by have := p.isLt; omega : p.val + 1 + (k - p.val - 1 + 1) = k + 1) = T := by
      have hR_eq : T_R'.cast (by have := p.isLt; omega : k - p.val = (k - p.val - 1) + 1) =
          T_R.cast (congrArg Nat.succ (by dsimp only [p]; have := j.isLt; omega : k - j.val = k - p.val - 1)) := by
        dsimp only [T_R']; rw [hcast_trans]
      have hglue_cast : ∀ {b₁ b₂ : ℕ} (hb : b₁ = b₂) (R : RootedCactus (b₁ + 1)),
          glueRightSpine T_L (R.cast (congrArg Nat.succ hb)) = (glueRightSpine T_L R).cast (by omega) := by
        intro b₁ b₂ hb R; subst hb; rfl
      rw [hR_eq, hglue_cast (by dsimp only [p]; have := j.isLt; omega), hcast_trans]
      exact hglue
    have hsub_heq : ∀ {a b : RootedCactus (k + 1)} (hab : a = b)
        (x : { j : Fin (k + 1) // j ∈ rightSpineIndices a ∧ 0 < j.val })
        (y : { j : Fin (k + 1) // j ∈ rightSpineIndices b ∧ 0 < j.val }),
        x.1 = y.1 → HEq x y := by
      intro a b hab x y hxy; subst hab; exact heq_of_eq (Subtype.ext hxy)
    refine Sigma.ext hT_eq ?_
    exact hsub_heq hT_eq _ _ (Fin.ext (by dsimp only [p]; omega))

/-- Every `rightSpineIndices T` starts with `0` and is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem rightSpineIndices_head_and_pairwise :
    ∀ {k : ℕ} (T : RootedCactus (k + 1)),
      ∃ tl : List (Fin (k + 1)),
        rightSpineIndices T = ⟨0, Nat.succ_pos k⟩ :: tl ∧
        List.Pairwise (· < ·) (⟨0, Nat.succ_pos k⟩ :: tl)
  | k, RootedCactus.node V h0 children => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    cases hm0 : gapLen V sLast with
    | zero =>
      rw [rightSpineIndices_eq_zero V h0 children hm0]
      exact ⟨[], rfl, by simp⟩
    | succ g =>
      rw [rightSpineIndices_eq_succ V h0 children hm0]
      have hlt_k : g < k := by have := gapLen_lt V sLast; omega
      obtain ⟨tl0, htl0_eq, htl0_pw⟩ := rightSpineIndices_head_and_pairwise ((children sLast).cast hm0)
      refine ⟨_, rfl, ?_⟩
      rw [List.pairwise_cons]
      constructor
      · intro x hx
        rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
        change (0 : ℕ) < gapStart V sLast + 1 + t.val; omega
      · rw [htl0_eq]
        exact List.Pairwise.map _ (fun a b hab => by
          change gapStart V sLast + 1 + a.val < gapStart V sLast + 1 + b.val
          have : a.val < b.val := hab; omega) htl0_pw
termination_by k _ => k

/-- **Position-0 First-Joint Recurrence for `condNCMoment`:**
for EVERY table `m` (no cyclic invariance needed yet!), `condNCMoment (joint u :: rest)`
obeys the exact same recursion as `rescaledGeodesicMean` when `pre = []`! -/
theorem condNCMoment_joint_cons {J₀ J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) (u : Fin J₀ × Fin J) (rest : List (WordFactor J₀ J)) :
    condNCMoment J₀ n₀ nCell m (WordFactor.joint u :: rest) =
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
        condNCMoment J₀ n₀ nCell m (WordFactor.old u.1 :: rest) +
      ∑ p : Fin rest.length,
        match rest.get p with
        | WordFactor.old _ => 0
        | WordFactor.joint v =>
          if v.1 = u.1 then
            (if u = v then
              condNCMoment J₀ n₀ nCell m (WordFactor.joint u :: rest.take p.val) *
              condNCMoment J₀ n₀ nCell m (WordFactor.old u.1 :: rest.drop (p.val + 1))
             else 0) -
            condNCMoment J₀ n₀ nCell m (WordFactor.joint u :: rest.take p.val) *
            condNCMoment J₀ n₀ nCell m (WordFactor.joint v :: rest.drop (p.val + 1))
          else 0 := by
  let k := rest.length
  let w : List (WordFactor J₀ J) := WordFactor.joint u :: rest
  let w0 : List (WordFactor J₀ J) := WordFactor.old u.1 :: rest
  have hw_len : w.length = k + 1 := rfl
  have hw0_len : w0.length = k + 1 := rfl
  let wfn : Fin (k + 1) → WordFactor J₀ J := fun i => w.get (i.cast hw_len.symm)
  let w0fn : Fin (k + 1) → WordFactor J₀ J := fun i => w0.get (i.cast hw0_len.symm)
  have hwfn0 : wfn ⟨0, Nat.succ_pos k⟩ = WordFactor.joint u := rfl
  have hw0fn0 : w0fn ⟨0, Nat.succ_pos k⟩ = WordFactor.old u.1 := rfl
  have hw_eq_ne0 : ∀ i : Fin (k + 1), i ≠ ⟨0, Nat.succ_pos k⟩ → wfn i = w0fn i := by
    intro i hi
    rcases Fin.eq_succ_of_ne_zero hi with ⟨p, rfl⟩
    rfl
  -- Define the telescope term for any `(T, j)` with `j ∈ rightSpineIndices T` and `0 < j.val`.
  -- For a given `T`, `rightSpineIndices T = 0 :: tl`, and `j` sits at a unique position `r` in `tl`,
  -- splitting `tl` into `(tl.filter (· < j), tl.filter (j < ·))`!
  let splitTerm (T : RootedCactus (k + 1)) (j : Fin (k + 1)) : ℂ :=
    let tl := (rightSpineIndices T).tail
    let lBefore := (tl.filter fun x => decide (x < j)).map wfn
    let lAfter := (tl.filter fun x => decide (j < x)).map wfn
    condNCCactusCore J₀ n₀ nCell m T wfn *
      match wfn j with
      | WordFactor.old _ => 0
      | WordFactor.joint v =>
        if v.1 = u.1 then
          (if u = v then
            FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList lBefore)) *
            FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1)) (FactorProd.ofList lAfter))
           else 0) -
          FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList lBefore)) *
          FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint v)) (FactorProd.ofList lAfter))
        else 0
  -- Step 1: Per-cactus telescoping gives `val(T, w) - (n_u/n₀) val(T, w0) = ∑_{j ∈ rs(T), j > 0} splitTerm T j`.
  have hperT : ∀ T : RootedCactus (k + 1),
      condNCCactusVal J₀ n₀ nCell m T wfn -
        ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * condNCCactusVal J₀ n₀ nCell m T w0fn =
      ∑ j : { j : Fin (k + 1) // j ∈ rightSpineIndices T ∧ 0 < j.val }, splitTerm T j.1 := by
    intro T
    obtain ⟨tl, htl_eq, htl_pw⟩ := rightSpineIndices_head_and_pairwise T
    have htl_lt : List.Pairwise (· < ·) tl := (List.pairwise_cons.mp htl_pw).2
    have htl_pos : ∀ x ∈ tl, 0 < x.val := fun x hx => (List.pairwise_cons.mp htl_pw).1 x hx
    have htl_nd : tl.Nodup := htl_lt.imp fun h => ne_of_lt h
    have hcore_eq : condNCCactusCore J₀ n₀ nCell m T w0fn = condNCCactusCore J₀ n₀ nCell m T wfn :=
      (condNCCactusCore_congr_zero J₀ n₀ nCell m T wfn w0fn rfl hw_eq_ne0).symm
    have htl_map : tl.map w0fn = tl.map wfn := List.map_congr_left fun x hx =>
      (hw_eq_ne0 x (fun h => by have := htl_pos x hx; rw [h] at this; exact lt_irrefl 0 this)).symm
    unfold condNCCactusVal
    rw [condNCCactusValAux_eq_core_mul_weight, condNCCactusValAux_eq_core_mul_weight,
      FactorProd.one_mul, FactorProd.one_mul, hcore_eq,
      rightSpineProd_eq_ofList, rightSpineProd_eq_ofList, htl_eq,
      List.map_cons, List.map_cons, hwfn0, hw0fn0, htl_map,
      FactorProd.ofList, FactorProd.ofList,
      show condNCCactusCore J₀ n₀ nCell m T wfn *
          FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList (tl.map wfn))) -
          ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * (condNCCactusCore J₀ n₀ nCell m T wfn *
          FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1)) (FactorProd.ofList (tl.map wfn)))) =
        condNCCactusCore J₀ n₀ nCell m T wfn *
          (FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u)) (FactorProd.ofList (tl.map wfn))) -
          ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) *
            FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1)) (FactorProd.ofList (tl.map wfn)))) by ring]
    rw [FactorProd.weight_telescope n₀ nCell u (tl.map wfn), Finset.mul_sum]
    -- Reindex `r : Fin (tl.map wfn).length` to `j : { j // j ∈ rightSpineIndices T ∧ 0 < j.val }`!
    have hlen_map : (tl.map wfn).length = tl.length := List.length_map _
    refine Finset.sum_bij (fun r _ => ⟨tl.get (r.cast hlen_map), by
        exact List.mem_cons_of_mem _ (List.get_mem tl _),
        htl_pos _ (List.get_mem tl _)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ _ r₂ _ heq
      have h1 : tl.get (r₁.cast hlen_map) = tl.get (r₂.cast hlen_map) := congrArg Subtype.val heq
      have h2 := (List.nodup_iff_injective_get.mp htl_nd) h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · rintro ⟨j, hj_in, hj_pos⟩ _
      rw [List.mem_cons] at hj_in
      have hj_tl : j ∈ tl := hj_in.resolve_left (fun h => by rw [h] at hj_pos; exact lt_irrefl 0 hj_pos)
      obtain ⟨r0, hr0⟩ := List.mem_iff_get.mp hj_tl
      refine ⟨r0.cast hlen_map.symm, Finset.mem_univ _, Subtype.ext ?_⟩
      simpa using hr0
    · intro r _
      let r0 : Fin tl.length := r.cast hlen_map
      let j : Fin (k + 1) := tl.get r0
      have hget : (tl.map wfn).get r = wfn j := by simp [j, r0, List.get_eq_getElem]
      -- Since `tl` is strictly increasing, `tl.take r0 = tl.filter (· < j)` and `tl.drop (r0 + 1) = tl.filter (j < ·)`!
      have htake_eq : tl.take r0.val = tl.filter (fun x => decide (x < j)) := by
        have hlt_ord : ∀ a b : Fin tl.length, a < b → tl.get a < tl.get b := fun a b hab =>
          List.pairwise_iff_get.mp htl_lt a b hab
        have h1 : ∀ (l : List (Fin (k + 1))) (hl : List.Pairwise (· < ·) l) (i : Fin l.length),
            l.take i.val = l.filter (fun x => decide (x < l.get i)) := by
          intro l
          induction l with
          | nil => intro _ i; exact Fin.elim0 i
          | cons a bs ih =>
            intro hl i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · simp only [List.take_zero, Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero]
              symm; rw [List.filter_eq_nil_iff]
              intro x hx
              simp only [decide_eq_true_eq, not_lt]
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hl).1 x hmem)
            · simp only [Fin.val_succ, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_succ, List.filter_cons]
              have ha_lt : a < bs[i'.val] := (List.pairwise_cons.mp hl).1 _ (List.getElem_mem _)
              rw [if_pos (decide_eq_true ha_lt)]
              congr 1
              exact ih (List.pairwise_cons.mp hl).2 i'
        exact h1 tl htl_lt r0
      have hdrop_eq : tl.drop (r0.val + 1) = tl.filter (fun x => decide (j < x)) := by
        have h1 : ∀ (l : List (Fin (k + 1))) (hl : List.Pairwise (· < ·) l) (i : Fin l.length),
            l.drop (i.val + 1) = l.filter (fun x => decide (l.get i < x)) := by
          intro l
          induction l with
          | nil => intro _ i; exact Fin.elim0 i
          | cons a bs ih =>
            intro hl i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
            · simp only [Fin.val_zero, zero_add, List.drop_succ_cons, List.drop_zero,
                List.get_eq_getElem, List.getElem_cons_zero, List.filter_cons, lt_irrefl,
                decide_false, Bool.false_eq_true, ↓reduceIte]
              symm; rw [List.filter_eq_self]
              intro x hx
              exact decide_eq_true ((List.pairwise_cons.mp hl).1 x hx)
            · simp only [Fin.val_succ, List.drop_succ_cons, List.get_eq_getElem, List.getElem_cons_succ, List.filter_cons]
              have ha_lt : a < bs[i'.val] := (List.pairwise_cons.mp hl).1 _ (List.getElem_mem _)
              rw [if_neg (by simp [not_lt.mpr ha_lt.le])]
              exact ih (List.pairwise_cons.mp hl).2 i'
        exact h1 tl htl_lt r0
      have htake_map : (tl.map wfn).take r.val = (tl.filter (fun x => decide (x < j))).map wfn := by
        rw [← List.map_take, ← htake_eq]; rfl
      have hdrop_map : (tl.map wfn).drop (r.val + 1) = (tl.filter (fun x => decide (j < x))).map wfn := by
        rw [← List.map_drop, ← hdrop_eq]; rfl
      dsimp only [splitTerm]
      rw [htl_eq, List.tail_cons, hget, htake_map, hdrop_map]
  -- Step 2: Sum over `T`, collapse to sigma sum, reindex via `glueRightSpine_bijective k`!
  have hdiff_eq : condNCMoment J₀ n₀ nCell m w -
        ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * condNCMoment J₀ n₀ nCell m w0 =
      ∑ x : Σ T : RootedCactus (k + 1), { j : Fin (k + 1) // j ∈ rightSpineIndices T ∧ 0 < j.val },
        splitTerm x.1 x.2.1 := by
    unfold condNCMoment
    have hsum_cast : ∀ (n : ℕ) (hn : n = k + 1) (f : Fin n → WordFactor J₀ J) (g : Fin (k + 1) → WordFactor J₀ J),
        (∀ i : Fin n, f i = g (i.cast hn)) →
        (∑ T : RootedCactus n, condNCCactusVal J₀ n₀ nCell m T f) =
        ∑ T : RootedCactus (k + 1), condNCCactusVal J₀ n₀ nCell m T g := by
      intro n hn f g hfg; subst hn; congr 1; funext T; congr 1; funext i; exact hfg i
    rw [hsum_cast w.length hw_len (fun i => w.get i) wfn (fun _ => rfl),
      hsum_cast w0.length hw0_len (fun i => w0.get i) w0fn (fun _ => rfl),
      Finset.mul_sum, ← Finset.sum_sub_distrib, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun T _ => hperT T
  -- Apply `glueRightSpine_bijective k` to rewrite the sigma sum!
  let eGlue := Equiv.ofBijective _ (glueRightSpine_bijective k)
  rw [show condNCMoment J₀ n₀ nCell m w =
      ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * condNCMoment J₀ n₀ nCell m w0 +
      (condNCMoment J₀ n₀ nCell m w - ((nCell u / (n₀ : ℝ) : ℝ) : ℂ) * condNCMoment J₀ n₀ nCell m w0) by ring,
    hdiff_eq]
  congr 1
  rw [← Equiv.sum_comp eGlue, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  -- Evaluate `splitTerm (eGlue ⟨p, T_L, T_R⟩).1 ⟨p.val + 1, _⟩`!
  have hterm_eq : ∀ (T_L : RootedCactus (p.val + 1)) (T_R : RootedCactus (k - p.val)),
      splitTerm (eGlue ⟨p, T_L, T_R⟩).1 (eGlue ⟨p, T_L, T_R⟩).2.1 =
      match rest.get p with
      | WordFactor.old _ => 0
      | WordFactor.joint v =>
        if v.1 = u.1 then
          (if u = v then
            condNCCactusVal J₀ n₀ nCell m T_L (fun i => (WordFactor.joint u :: rest.take p.val).get (i.cast (by simp [List.length_take]; omega))) *
            condNCCactusVal J₀ n₀ nCell m T_R (fun j => (WordFactor.old u.1 :: rest.drop (p.val + 1)).get (j.cast (by simp [List.length_drop]; omega)))
           else 0) -
          condNCCactusVal J₀ n₀ nCell m T_L (fun i => (WordFactor.joint u :: rest.take p.val).get (i.cast (by simp [List.length_take]; omega))) *
          condNCCactusVal J₀ n₀ nCell m T_R (fun j => (WordFactor.joint v :: rest.drop (p.val + 1)).get (j.cast (by simp [List.length_drop]; omega)))
        else 0 := by
    intro T_L T_R
    let q := k - p.val - 1
    have hq_eq : k - p.val = q + 1 := by dsimp only [q]; omega
    have hsum_k : p.val + 1 + (q + 1) = k + 1 := by dsimp only [q]; omega
    let T_R' : RootedCactus (q + 1) := T_R.cast hq_eq
    let T0 : RootedCactus (p.val + 1 + (q + 1)) := glueRightSpine T_L T_R'
    let T : RootedCactus (k + 1) := T0.cast hsum_k
    have hT_def : (eGlue ⟨p, T_L, T_R⟩).1 = T := rfl
    have hj_def : (eGlue ⟨p, T_L, T_R⟩).2.1 = ⟨p.val + 1, by omega⟩ := rfl
    -- Cast `core` and `rightSpineIndices` across `hsum_k`!
    have hcast_core : ∀ {a b : ℕ} (hab : a = b) (X : RootedCactus a) (f : Fin b → WordFactor J₀ J),
        condNCCactusCore J₀ n₀ nCell m (X.cast hab) f =
          condNCCactusCore J₀ n₀ nCell m X (fun i => f (i.cast hab)) := by
      intro a b hab X f; subst hab; rfl
    have hcast_rsi : ∀ {a b : ℕ} (hab : a = b) (X : RootedCactus (a + 1)),
        rightSpineIndices (X.cast (congrArg Nat.succ hab)) =
          (rightSpineIndices X).map (Fin.cast (congrArg Nat.succ hab)) := by
      intro a b hab X; subst hab; simp [WallCoarse.RootedCactus.cast, show Fin.cast rfl = id from funext fun _ => rfl]
    have hcore_T : condNCCactusCore J₀ n₀ nCell m T wfn =
        condNCCactusCore J₀ n₀ nCell m T_L (fun i => wfn ⟨i.val, by omega⟩) *
        condNCCactusCore J₀ n₀ nCell m T_R' (fun i => wfn ⟨p.val + 1 + i.val, by omega⟩) := by
      dsimp only [T, T0]
      rw [hcast_core hsum_k (glueRightSpine T_L T_R') wfn,
        condNCCactusCore_glueRightSpine J₀ n₀ nCell m T_L T_R']
      rfl
    obtain ⟨tlL, htlL_eq, htlL_pw⟩ := rightSpineIndices_head_and_pairwise T_L
    obtain ⟨tlR, htlR_eq, htlR_pw⟩ := rightSpineIndices_head_and_pairwise T_R'
    have htlL_pos : ∀ x ∈ tlL, 0 < x.val := fun x hx => (List.pairwise_cons.mp htlL_pw).1 x hx
    have htlR_pos : ∀ x ∈ tlR, 0 < x.val := fun x hx => (List.pairwise_cons.mp htlR_pw).1 x hx
    have hrs_T : rightSpineIndices T =
        ⟨0, Nat.succ_pos k⟩ ::
        ((tlL.map fun x => (⟨x.val, by omega⟩ : Fin (k + 1))) ++
         ⟨p.val + 1, by omega⟩ :: (tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1)))) := by
      dsimp only [T, T0]
      rw [hcast_rsi (by omega : p.val + 1 + q = k) (glueRightSpine T_L T_R'),
        rightSpineIndices_glueRightSpine T_L T_R', htlL_eq, htlR_eq]
      simp only [List.map_cons, List.cons_append, List.map_append, List.map_map]
      refine congrArg (List.cons _) (congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => Fin.ext rfl)
        (congrArg₂ List.cons (Fin.ext (by simp)) (List.map_congr_left fun y _ => Fin.ext (by simp))))
    have hfilt_before : ((rightSpineIndices T).tail.filter fun x => decide (x < ⟨p.val + 1, by omega⟩)) =
        tlL.map fun x => (⟨x.val, by omega⟩ : Fin (k + 1)) := by
      rw [hrs_T, List.tail_cons, List.filter_append, List.filter_cons]
      have h1 : (tlL.map fun x => (⟨x.val, by omega⟩ : Fin (k + 1))).filter
          (fun x => decide (x < ⟨p.val + 1, by omega⟩)) =
          tlL.map fun x => (⟨x.val, by omega⟩ : Fin (k + 1)) := by
        rw [List.filter_eq_self]
        intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        exact decide_eq_true (show a.val < p.val + 1 from a.isLt)
      have h2 : (tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1))).filter
          (fun x => decide (x < ⟨p.val + 1, by omega⟩)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
        simp only [decide_eq_true_eq, not_lt]
        change p.val + 1 ≤ p.val + 1 + b.val; omega
      rw [h1, h2, if_neg (by simp), List.append_nil]
    have hfilt_after : ((rightSpineIndices T).tail.filter fun x => decide (⟨p.val + 1, by omega⟩ < x)) =
        tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1)) := by
      rw [hrs_T, List.tail_cons, List.filter_append, List.filter_cons]
      have h1 : (tlL.map fun x => (⟨x.val, by omega⟩ : Fin (k + 1))).filter
          (fun x => decide (⟨p.val + 1, by omega⟩ < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        simp only [decide_eq_true_eq, not_lt]
        change a.val ≤ p.val + 1; omega
      have h2 : (tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1))).filter
          (fun x => decide (⟨p.val + 1, by omega⟩ < x)) =
          tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1)) := by
        rw [List.filter_eq_self]
        intro x hx; rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        have hbpos := htlR_pos b hb
        exact decide_eq_true (show p.val + 1 < p.val + 1 + b.val by omega)
      rw [h1, h2, if_neg (by simp), List.nil_append]
    -- Match `wfn ⟨p.val + 1, _⟩ = rest.get p`, and identify `wL_fn`, `wR_old`, `wR_joint`!
    have hw_at_p : wfn ⟨p.val + 1, by omega⟩ = rest.get p := rfl
    let wLfn : Fin (p.val + 1) → WordFactor J₀ J :=
      fun i => (WordFactor.joint u :: rest.take p.val).get (i.cast (by simp [List.length_take]; omega))
    have hwL_eq : (fun i : Fin (p.val + 1) => wfn ⟨i.val, by omega⟩) = wLfn := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rfl
      · simp [wfn, w, wLfn, List.get_eq_getElem, List.getElem_take]
    dsimp only [splitTerm]
    rw [hj_def, hT_def, hfilt_before, hfilt_after, hcore_T, hw_at_p, hwL_eq]
    cases hgp : rest.get p with
    | old α => simp
    | joint v =>
      dsimp only
      by_cases hv : v.1 = u.1
      · rw [if_pos hv, if_pos hv]
        let wR_old : Fin (k - p.val) → WordFactor J₀ J :=
          fun j => (WordFactor.old u.1 :: rest.drop (p.val + 1)).get (j.cast (by simp [List.length_drop]; omega))
        let wR_joint : Fin (k - p.val) → WordFactor J₀ J :=
          fun j => (WordFactor.joint v :: rest.drop (p.val + 1)).get (j.cast (by simp [List.length_drop]; omega))
        have hwR_joint_eq : (fun i : Fin (q + 1) => wfn ⟨p.val + 1 + i.val, by omega⟩) =
            fun i => wR_joint (i.cast hq_eq.symm) := by
          funext i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · change wfn ⟨p.val + 1, by omega⟩ = WordFactor.joint v; rw [hw_at_p, hgp]
          · simp only [wfn, w, wR_joint, List.get_eq_getElem, Fin.val_cast, Fin.val_succ]
            rw [List.getElem_cons_succ, List.getElem_drop]
            exact List.getElem_cons_succ (a := WordFactor.joint u) (as := rest) (i := p.val + 1 + i'.val) _
        have hcore_R_cast : ∀ (f : Fin (k - p.val) → WordFactor J₀ J),
            condNCCactusCore J₀ n₀ nCell m T_R' (fun i => f (i.cast hq_eq.symm)) =
              condNCCactusCore J₀ n₀ nCell m T_R f := by
          intro f; dsimp only [T_R']; rw [hcast_core hq_eq T_R]; rfl
        have hval_L : condNCCactusVal J₀ n₀ nCell m T_L wLfn =
            condNCCactusCore J₀ n₀ nCell m T_L wLfn *
              FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint u))
                (FactorProd.ofList ((tlL.map fun x => (⟨x.val, by omega⟩ : Fin (k + 1))).map wfn))) := by
          unfold condNCCactusVal
          rw [condNCCactusValAux_eq_core_mul_weight, FactorProd.one_mul, rightSpineProd_eq_ofList, htlL_eq,
            List.map_cons, FactorProd.ofList]
          congr 2
          congr 1
          rw [List.map_map]
          exact congrArg FactorProd.ofList (List.map_congr_left fun x _ => (congrFun hwL_eq x).symm)
        have hval_R_cast : ∀ (f : Fin (k - p.val) → WordFactor J₀ J),
            condNCCactusVal J₀ n₀ nCell m T_R f =
              condNCCactusVal J₀ n₀ nCell m T_R' (fun i => f (i.cast hq_eq.symm)) := by
          intro f; dsimp only [T_R']
          have haux : ∀ {a b : ℕ} (hab : a = b) (X : RootedCactus a) (g : Fin a → WordFactor J₀ J),
              condNCCactusVal J₀ n₀ nCell m X g =
                condNCCactusVal J₀ n₀ nCell m (X.cast hab) (fun i => g (i.cast hab.symm)) := by
            intro a b hab X g; subst hab; rfl
          exact haux hq_eq T_R f
        have hval_R_joint : condNCCactusVal J₀ n₀ nCell m T_R wR_joint =
            condNCCactusCore J₀ n₀ nCell m T_R wR_joint *
              FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.joint v))
                (FactorProd.ofList ((tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1))).map wfn))) := by
          rw [hval_R_cast wR_joint]
          unfold condNCCactusVal
          rw [condNCCactusValAux_eq_core_mul_weight, FactorProd.one_mul, rightSpineProd_eq_ofList, htlR_eq,
            List.map_cons, FactorProd.ofList, hcore_R_cast wR_joint]
          congr 2
          congr 1
          rw [List.map_map]
          exact congrArg FactorProd.ofList (List.map_congr_left fun y _ => (congrFun hwR_joint_eq y).symm)
        have hval_R_old : condNCCactusVal J₀ n₀ nCell m T_R wR_old =
            condNCCactusCore J₀ n₀ nCell m T_R wR_joint *
              FactorProd.weight n₀ nCell (FactorProd.mul (.elem (.old u.1))
                (FactorProd.ofList ((tlR.map fun y => (⟨p.val + 1 + y.val, by omega⟩ : Fin (k + 1))).map wfn))) := by
          rw [hval_R_cast wR_old]
          unfold condNCCactusVal
          rw [condNCCactusValAux_eq_core_mul_weight, FactorProd.one_mul, rightSpineProd_eq_ofList, htlR_eq,
            List.map_cons, FactorProd.ofList, hcore_R_cast wR_old]
          have hcore_eq_R : condNCCactusCore J₀ n₀ nCell m T_R wR_old =
              condNCCactusCore J₀ n₀ nCell m T_R wR_joint := by
            have h1 : condNCCactusCore J₀ n₀ nCell m T_R' (fun i => wR_old (i.cast hq_eq.symm)) =
                condNCCactusCore J₀ n₀ nCell m T_R' (fun i => wR_joint (i.cast hq_eq.symm)) :=
              condNCCactusCore_congr_zero J₀ n₀ nCell m T_R' _ _ hv.symm fun i hi => by
                rcases Fin.eq_succ_of_ne_zero hi with ⟨i', rfl⟩; rfl
            rwa [hcore_R_cast wR_old, hcore_R_cast wR_joint] at h1
          rw [hcore_eq_R]
          congr 2
          congr 1
          rw [List.map_map]
          refine congrArg FactorProd.ofList (List.map_congr_left fun y hy => ?_)
          have hypos := htlR_pos y hy
          have hyne : y ≠ ⟨0, Nat.succ_pos q⟩ := fun h => by rw [h] at hypos; exact lt_irrefl 0 hypos
          rcases Fin.eq_succ_of_ne_zero hyne with ⟨y', rfl⟩
          exact (congrFun hwR_joint_eq y'.succ).symm
        rw [hwR_joint_eq, hcore_R_cast wR_joint, hval_L, hval_R_joint, hval_R_old]
        by_cases huv : u = v <;> simp [huv] <;> ring
      · simp [hv]
  simp_rw [hterm_eq]
  -- Pull the `match rest.get p` outside the double sum over `(T_L, T_R)`!
  cases hgp : rest.get p with
  | old α => simp
  | joint v =>
    dsimp only
    by_cases hv : v.1 = u.1
    · simp_rw [if_pos hv]
      have hcast_sum : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → WordFactor J₀ J) (g : Fin b → WordFactor J₀ J),
          (∀ i : Fin a, f i = g (i.cast hab)) →
          (∑ T : RootedCactus a, condNCCactusVal J₀ n₀ nCell m T f) =
          ∑ T : RootedCactus b, condNCCactusVal J₀ n₀ nCell m T g := by
        intro a b hab f g hfg; subst hab; congr 1; funext T; congr 1; funext i; exact hfg i
      have hL_sum : (∑ T_L : RootedCactus (p.val + 1),
            condNCCactusVal J₀ n₀ nCell m T_L (fun i => (WordFactor.joint u :: rest.take p.val).get (i.cast (by simp [List.length_take]; omega)))) =
          condNCMoment J₀ n₀ nCell m (WordFactor.joint u :: rest.take p.val) := by
        unfold condNCMoment
        exact hcast_sum (by simp [List.length_take]; omega) _ _ fun _ => rfl
      have hRo_sum : (∑ T_R : RootedCactus (k - p.val),
            condNCCactusVal J₀ n₀ nCell m T_R (fun j => (WordFactor.old u.1 :: rest.drop (p.val + 1)).get (j.cast (by simp [List.length_drop]; omega)))) =
          condNCMoment J₀ n₀ nCell m (WordFactor.old u.1 :: rest.drop (p.val + 1)) := by
        unfold condNCMoment
        exact hcast_sum (by simp [List.length_drop]; omega) _ _ fun _ => rfl
      have hRj_sum : (∑ T_R : RootedCactus (k - p.val),
            condNCCactusVal J₀ n₀ nCell m T_R (fun j => (WordFactor.joint v :: rest.drop (p.val + 1)).get (j.cast (by simp [List.length_drop]; omega)))) =
          condNCMoment J₀ n₀ nCell m (WordFactor.joint v :: rest.drop (p.val + 1)) := by
        unfold condNCMoment
        exact hcast_sum (by simp [List.length_drop]; omega) _ _ fun _ => rfl
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hL_sum, hRo_sum, hRj_sum]
      · simp only [huv, ↓reduceIte, zero_sub, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hL_sum, hRj_sum]
    · simp [hv]

/-! #### Cyclic Rotation Bijection on `RootedCactus` and Exact `rescaledGeodesicMean = condNCMoment` -/

/-- Lift `V : Finset (Fin (p + 1))` into `Fin (p + m + 1)` via `⟨i.val, _⟩` (for any `m : ℕ`). -/
def liftBlockM {p : ℕ} (m : ℕ) (V : Finset (Fin (p + 1))) : Finset (Fin (p + m + 1)) :=
  V.map ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem liftBlockM_card {p : ℕ} (m : ℕ) (V : Finset (Fin (p + 1))) :
    (liftBlockM m V).card = V.card :=
  Finset.card_map _

theorem liftBlockM_mem_zero {p : ℕ} (m : ℕ) {V : Finset (Fin (p + 1))}
    (h0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) ∈ V) :
    (⟨0, Nat.succ_pos (p + m)⟩ : Fin (p + m + 1)) ∈ liftBlockM m V :=
  Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos p⟩, h0, Fin.ext rfl⟩

theorem liftBlockM_outerIdx {p : ℕ} (m : ℕ) (V : Finset (Fin (p + 1))) (s : Fin (liftBlockM m V).card) :
    outerIdx (liftBlockM m V) s = ⟨(outerIdx V (s.cast (liftBlockM_card m V))).val, by omega⟩ := by
  let emb : Fin (p + 1) ↪ Fin (p + m + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsort : outerSorted (liftBlockM m V) = (outerSorted V).map emb := by
    unfold outerSorted
    have hsorted : List.Pairwise (· ≤ ·) ((V.sort (· ≤ ·)).map emb) :=
      (V.pairwise_sort (· ≤ ·)).map _ fun _ _ hab => hab
    have hnd : ((V.sort (· ≤ ·)).map emb).Nodup :=
      (V.sort_nodup (· ≤ ·)).map emb.injective
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort _ _) hsorted ?_
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => by
      simp [Finset.mem_sort, liftBlockM, emb]
  have h1 := congrArg (fun l : List (Fin (p + m + 1)) => l[s.val]?) hsort
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem (by rw [outerSorted_length]; exact s.isLt),
    List.getElem?_eq_getElem (by rw [outerSorted_length, ← liftBlockM_card m V]; exact s.isLt),
    Option.map_some, Option.some.injEq] at h1
  exact h1

theorem liftBlockM_gapStart {p : ℕ} (m : ℕ) (V : Finset (Fin (p + 1))) (s : Fin (liftBlockM m V).card) :
    gapStart (liftBlockM m V) s = gapStart V (s.cast (liftBlockM_card m V)) := by
  unfold gapStart; rw [liftBlockM_outerIdx]

theorem liftBlockM_gapLen_lt {p : ℕ} (m : ℕ) (V : Finset (Fin (p + 1)))
    (s : Fin (liftBlockM m V).card) (hs : s.val + 1 < V.card) :
    gapLen (liftBlockM m V) s = gapLen V (s.cast (liftBlockM_card m V)) := by
  have hcard := liftBlockM_card m V
  have hs' : s.val + 1 < (liftBlockM m V).card := by omega
  have hs_c : (s.cast (liftBlockM_card m V)).val + 1 < V.card := hs
  unfold gapLen gapEnd; rw [dif_pos hs', dif_pos hs_c, liftBlockM_gapStart, liftBlockM_outerIdx]
  rfl

theorem liftBlockM_gapLen_last {p : ℕ} (m : ℕ) (V : Finset (Fin (p + 1)))
    (s : Fin (liftBlockM m V).card) (hs : ¬ s.val + 1 < V.card) :
    gapLen (liftBlockM m V) s = gapLen V (s.cast (liftBlockM_card m V)) + m := by
  have hcard := liftBlockM_card m V
  have hs' : ¬ s.val + 1 < (liftBlockM m V).card := by omega
  have hs_c : ¬ (s.cast (liftBlockM_card m V)).val + 1 < V.card := hs
  have hgs : gapStart V (s.cast (liftBlockM_card m V)) < p + 1 := (outerIdx V _).isLt
  unfold gapLen gapEnd; rw [dif_neg hs', dif_neg hs_c, liftBlockM_gapStart]; omega

/-- Graft ANY `R : RootedCactus m` (including `m = 0`) into the last (empty) gap of a root block
`V : Finset (Fin (p + 1))` with `gapLen V sLast = 0`. -/
def graftLast {p m : ℕ} (V : Finset (Fin (p + 1)))
    (h0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) ∈ V)
    (hlast0 : ∀ s : Fin V.card, ¬ s.val + 1 < V.card → gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (R : RootedCactus m) : RootedCactus (p + m + 1) :=
  RootedCactus.node (liftBlockM m V) (liftBlockM_mem_zero m h0) fun s =>
    if hs : s.val + 1 < V.card then
      (ch (s.cast (liftBlockM_card m V))).cast (liftBlockM_gapLen_lt m V s hs).symm
    else
      R.cast (by
        have h1 := liftBlockM_gapLen_last m V s hs
        rw [hlast0 _ hs, zero_add] at h1
        exact h1.symm)

theorem finCycNext_injective {k : ℕ} : Function.Injective (finCycNext (k := k)) := by
  intro a b h
  have := congrArg finCycPrev h
  simpa [finCycPrev_finCycNext] using this

theorem finCycNext_val_lt {k : ℕ} (i : Fin (k + 1)) (hi : i.val < k) :
    (finCycNext i).val = i.val + 1 := by
  unfold finCycNext; dsimp only; exact Nat.mod_eq_of_lt (by omega)

theorem finCycNext_val_last {k : ℕ} :
    (finCycNext (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).val = 0 := by
  unfold finCycNext; dsimp only; exact Nat.mod_self (k + 1)

/-- Shift `Fin (g + 1)` into `Fin (k + 1)` fixing `0` and adding `p + 1` to positive indices. -/
def shiftW {k p g : ℕ} (hpg : p + 1 + (g + 1) = k + 1) (w : Fin (g + 1)) : Fin (k + 1) :=
  if w.val = 0 then ⟨0, Nat.succ_pos k⟩ else ⟨p + 1 + w.val, by omega⟩

theorem shiftW_strictMono {k p g : ℕ} (hpg : p + 1 + (g + 1) = k + 1) :
    StrictMono (shiftW hpg) := by
  intro a b hab
  have hlt : a.val < b.val := hab
  unfold shiftW
  by_cases ha : a.val = 0
  · rw [if_pos ha, if_neg (by omega)]; change (0 : ℕ) < p + 1 + b.val; omega
  · rw [if_neg ha, if_neg (by omega)]; change p + 1 + a.val < p + 1 + b.val; omega

theorem shiftW_outerIdx {k p g : ℕ} (hpg : p + 1 + (g + 1) = k + 1)
    (W : Finset (Fin (g + 1))) (s : Fin (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩).card) :
    outerIdx (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩) s =
      shiftW hpg (outerIdx W (s.cast (Finset.card_map _))) := by
  let emb : Fin (g + 1) ↪ Fin (k + 1) := ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩
  have hsort : outerSorted (W.map emb) = (outerSorted W).map (shiftW hpg) := by
    unfold outerSorted
    have hsorted : List.Pairwise (· ≤ ·) ((W.sort (· ≤ ·)).map (shiftW hpg)) :=
      (W.pairwise_sort (· ≤ ·)).map _ fun _ _ hab => (shiftW_strictMono hpg).monotone hab
    have hnd : ((W.sort (· ≤ ·)).map (shiftW hpg)).Nodup :=
      (W.sort_nodup (· ≤ ·)).map (shiftW_strictMono hpg).injective
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort _ _) hsorted ?_
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => by
      simp [Finset.mem_sort, emb]
  have h1 := congrArg (fun l : List (Fin (k + 1)) => l[s.val]?) hsort
  dsimp only [emb] at h1
  simp only [List.getElem?_map,
    List.getElem?_eq_getElem (by rw [outerSorted_length]; exact s.isLt),
    List.getElem?_eq_getElem (by rw [outerSorted_length, ← Finset.card_map emb]; exact s.isLt),
    Option.map_some, Option.some.injEq] at h1
  exact h1

theorem shiftW_gapLen_zero {k p g : ℕ} (hpg : p + 1 + (g + 1) = k + 1)
    (W : Finset (Fin (g + 1))) (h0W : (⟨0, Nat.succ_pos g⟩ : Fin (g + 1)) ∈ W)
    (s : Fin (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩).card) (hs0 : s.val = 0) :
    gapLen (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩) s =
      (p + 1) + gapLen W (s.cast (Finset.card_map _)) := by
  let W' := W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩
  have hcard : W'.card = W.card := Finset.card_map _
  have hs0' : s.cast hcard = ⟨0, Finset.card_pos.mpr ⟨_, h0W⟩⟩ := Fin.ext hs0
  have hgsW : gapStart W (s.cast hcard) = 0 := by
    unfold gapStart; rw [hs0', outerIdx_zero_eq_zero W h0W]
  have hgsW' : gapStart W' s = 0 := by
    unfold gapStart; rw [shiftW_outerIdx, hs0', outerIdx_zero_eq_zero W h0W]; simp [shiftW]
  unfold gapLen gapEnd
  rw [hgsW', hgsW]
  by_cases h1 : s.val + 1 < W'.card
  · have h1' : (s.cast hcard).val + 1 < W.card := by simpa [hcard] using h1
    rw [dif_pos h1, dif_pos h1', shiftW_outerIdx]
    have hgt0 : (outerIdx W ⟨(s.cast hcard).val + 1, h1'⟩).val ≠ 0 := by
      have hlt := outerIdx_strictMono W (show (⟨0, Finset.card_pos.mpr ⟨_, h0W⟩⟩ : Fin W.card) <
        ⟨(s.cast hcard).val + 1, h1'⟩ from by change 0 < s.val + 1; omega)
      rw [outerIdx_zero_eq_zero W h0W] at hlt
      have : (0 : ℕ) < (outerIdx W ⟨(s.cast hcard).val + 1, h1'⟩).val := hlt
      omega
    have hge1 : 1 ≤ (outerIdx W ⟨(s.cast hcard).val + 1, h1'⟩).val := Nat.pos_of_ne_zero hgt0
    unfold shiftW
    have hcast_eq : (⟨s.val + 1, h1⟩ : Fin W'.card).cast hcard = ⟨(s.cast hcard).val + 1, h1'⟩ := rfl
    rw [hcast_eq, if_neg hgt0]; dsimp only; omega
  · have h1' : ¬ (s.cast hcard).val + 1 < W.card := by simpa [hcard] using h1
    rw [dif_neg h1, dif_neg h1']; omega

theorem shiftW_gapLen_pos {k p g : ℕ} (hpg : p + 1 + (g + 1) = k + 1)
    (W : Finset (Fin (g + 1))) (h0W : (⟨0, Nat.succ_pos g⟩ : Fin (g + 1)) ∈ W)
    (s : Fin (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩).card) (hspos : 0 < s.val) :
    gapLen (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩) s =
      gapLen W (s.cast (Finset.card_map _)) := by
  let W' := W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩
  have hcard : W'.card = W.card := Finset.card_map _
  have hne0 : ∀ t : Fin W.card, 0 < t.val → (outerIdx W t).val ≠ 0 := fun t ht => by
    have hlt := outerIdx_strictMono W (show (⟨0, Finset.card_pos.mpr ⟨_, h0W⟩⟩ : Fin W.card) < t from ht)
    rw [outerIdx_zero_eq_zero W h0W] at hlt
    have : (0 : ℕ) < (outerIdx W t).val := hlt; omega
  have hgsW' : gapStart W' s = p + 1 + gapStart W (s.cast hcard) := by
    unfold gapStart; rw [shiftW_outerIdx]; unfold shiftW
    rw [if_neg (hne0 _ hspos)]
  unfold gapLen gapEnd; rw [hgsW']
  by_cases h1 : s.val + 1 < W'.card
  · have h1' : (s.cast hcard).val + 1 < W.card := by simpa [hcard] using h1
    rw [dif_pos h1, dif_pos h1', shiftW_outerIdx]; unfold shiftW
    have hcast_eq : (⟨s.val + 1, h1⟩ : Fin W'.card).cast hcard = ⟨(s.cast hcard).val + 1, h1'⟩ := rfl
    rw [hcast_eq, if_neg (hne0 _ (by dsimp; omega))]; dsimp only; omega
  · have h1' : ¬ (s.cast hcard).val + 1 < W.card := by simpa [hcard] using h1
    rw [dif_neg h1, dif_neg h1']; omega

theorem rotBlock_outerIdx {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (hk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ V)
    (s : Fin (V.map ⟨finCycNext, finCycNext_injective⟩).card) :
    outerIdx (V.map ⟨finCycNext, finCycNext_injective⟩) s =
      finCycNext (outerIdx V (finCycPrev (s.cast (Finset.card_map _)))) := by
  let V' := V.map ⟨finCycNext, finCycNext_injective⟩
  have hcard : V'.card = V.card := Finset.card_map _
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_eq : outerIdx V sLast = ⟨k, Nat.lt_succ_self k⟩ := by
    obtain ⟨t, ht⟩ := exists_outerIdx_of_mem V hk
    have hle : t ≤ sLast := by change t.val ≤ V.card - 1; have := t.isLt; omega
    have h1 := (outerIdx_strictMono V).monotone hle
    have h2 : (outerIdx V sLast).val ≤ k := by have := (outerIdx V sLast).isLt; omega
    have h3 : k ≤ (outerIdx V sLast).val := by rw [ht] at h1; exact h1
    exact Fin.ext (le_antisymm h2 h3)
  let rotList : List (Fin (k + 1)) :=
    List.ofFn fun i : Fin V.card => finCycNext (outerIdx V (finCycPrev i))
  have hsorted : List.Pairwise (· ≤ ·) rotList := by
    rw [List.pairwise_iff_get]
    intro a b hab
    have hlt : a.val < b.val := hab
    have ha_len : a.val < V.card := by simpa [rotList] using a.isLt
    have hb_len : b.val < V.card := by simpa [rotList] using b.isLt
    simp only [rotList, List.get_eq_getElem, List.getElem_ofFn]
    by_cases ha0 : a.val = 0
    · have hprev_a : finCycPrev (⟨a.val, ha_len⟩ : Fin V.card) = sLast := by
        ext; simp [finCycPrev, ha0, sLast]
      rw [hprev_a, hlast_eq]
      change (finCycNext ⟨k, Nat.lt_succ_self k⟩).val ≤ _
      rw [finCycNext_val_last]; exact Nat.zero_le _
    · have hprev_a : (finCycPrev (⟨a.val, ha_len⟩ : Fin V.card)).val = a.val - 1 := by
        simp [finCycPrev, ha0]
      have hprev_b : (finCycPrev (⟨b.val, hb_len⟩ : Fin V.card)).val = b.val - 1 := by
        simp [finCycPrev, show b.val ≠ 0 by omega]
      have hpa_lt_pb : finCycPrev (⟨a.val, ha_len⟩ : Fin V.card) < finCycPrev (⟨b.val, hb_len⟩ : Fin V.card) := by
        change (finCycPrev _).val < (finCycPrev _).val; omega
      have hpb_lt_last : finCycPrev (⟨b.val, hb_len⟩ : Fin V.card) < sLast := by
        change (finCycPrev _).val < V.card - 1; omega
      have h1 : outerIdx V (finCycPrev ⟨a.val, ha_len⟩) < outerIdx V (finCycPrev ⟨b.val, hb_len⟩) :=
        outerIdx_strictMono V hpa_lt_pb
      have h2 : outerIdx V (finCycPrev ⟨b.val, hb_len⟩) < outerIdx V sLast :=
        outerIdx_strictMono V hpb_lt_last
      rw [hlast_eq] at h2
      change (finCycNext _).val ≤ (finCycNext _).val
      rw [finCycNext_val_lt _ (lt_trans h1 h2), finCycNext_val_lt _ h2]
      have : (outerIdx V (finCycPrev ⟨a.val, ha_len⟩)).val < (outerIdx V (finCycPrev ⟨b.val, hb_len⟩)).val := h1
      omega
  have hnd : rotList.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b hab
    simp only [rotList, List.get_eq_getElem, List.getElem_ofFn] at hab
    have h1 := finCycNext_injective hab
    have h2 := (outerIdx_strictMono V).injective h1
    have h3 : (⟨a.val, by simpa [rotList] using a.isLt⟩ : Fin V.card) =
        ⟨b.val, by simpa [rotList] using b.isLt⟩ := by
      have := congrArg finCycNext h2
      simpa [finCycNext_finCycPrev] using this
    exact Fin.ext (by simpa using congrArg Fin.val h3)
  have hsort : outerSorted V' = rotList := by
    unfold outerSorted
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort _ _) hsorted ?_
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => ?_
    simp only [Finset.mem_sort, V', Finset.mem_map, Function.Embedding.coeFn_mk, rotList, List.mem_ofFn]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨t, ht⟩ := exists_outerIdx_of_mem V ha
      exact ⟨finCycNext t, by rw [finCycPrev_finCycNext, ht]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨outerIdx V (finCycPrev i), outerIdx_mem V _, rfl⟩
  have h1 := congrArg (fun l : List (Fin (k + 1)) => l[s.val]?) hsort
  dsimp only [V'] at h1
  simp only [List.getElem?_eq_getElem (by rw [outerSorted_length]; exact s.isLt),
    rotList, List.getElem?_ofFn, show s.val < V.card by rw [← hcard]; exact s.isLt,
    ↓reduceDIte, Option.some.injEq] at h1
  exact h1

theorem rotBlock_gapLen {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (hk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ V)
    (s : Fin (V.map ⟨finCycNext, finCycNext_injective⟩).card) :
    gapLen (V.map ⟨finCycNext, finCycNext_injective⟩) s =
      gapLen V (finCycPrev (s.cast (Finset.card_map _))) := by
  let V' := V.map ⟨finCycNext, finCycNext_injective⟩
  have hcard : V'.card = V.card := Finset.card_map _
  have hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_eq : outerIdx V sLast = ⟨k, Nat.lt_succ_self k⟩ := by
    obtain ⟨t, ht⟩ := exists_outerIdx_of_mem V hk
    have hle : t ≤ sLast := by change t.val ≤ V.card - 1; have := t.isLt; omega
    have h1 := (outerIdx_strictMono V).monotone hle
    have h2 : (outerIdx V sLast).val ≤ k := by have := (outerIdx V sLast).isLt; omega
    have h3 : k ≤ (outerIdx V sLast).val := by rw [ht] at h1; exact h1
    exact Fin.ext (le_antisymm h2 h3)
  by_cases hs0 : s.val = 0
  · have hprev : finCycPrev (s.cast hcard) = sLast := by ext; simp [finCycPrev, hs0, sLast]
    rw [hprev]
    have hR : gapLen V sLast = 0 := by
      unfold gapLen gapEnd gapStart; rw [dif_neg (by dsimp [sLast]; omega), hlast_eq]; dsimp; omega
    rw [hR]
    unfold gapLen gapEnd gapStart
    rw [rotBlock_outerIdx V h0 hk s, hprev, hlast_eq, finCycNext_val_last]
    by_cases h1 : s.val + 1 < V'.card
    · rw [dif_pos h1, rotBlock_outerIdx V h0 hk ⟨s.val + 1, h1⟩]
      have hprev1 : finCycPrev ((⟨s.val + 1, h1⟩ : Fin V'.card).cast hcard) = ⟨0, hr⟩ := by
        ext; simp [finCycPrev, hs0]
      rw [hprev1, outerIdx_zero_eq_zero V h0]
      have hkpos : 0 < k := by
        by_contra hk0; have hk0' : k = 0 := by omega
        subst hk0'
        have hle1 : V.card ≤ 1 := by
          have := Finset.card_le_univ V; simpa using this
        omega
      rw [finCycNext_val_lt _ hkpos]; rfl
    · rw [dif_neg h1]
      have hcard1 : V.card = 1 := by omega
      have h0k : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
        (Finset.card_le_one.mp hcard1.le) _ h0 _ hk
      have hk0 : k = 0 := (congrArg Fin.val h0k).symm
      omega
  · have hprev_val : (finCycPrev (s.cast hcard)).val = s.val - 1 := by simp [finCycPrev, hs0]
    have hprev_lt : finCycPrev (s.cast hcard) < sLast := by
      change (finCycPrev _).val < V.card - 1; have hs_lt : s.val < V.card := hcard ▸ s.isLt; omega
    have ho_lt : (outerIdx V (finCycPrev (s.cast hcard))).val < k := by
      have h := outerIdx_strictMono V hprev_lt; rw [hlast_eq] at h; exact h
    have hgs' : gapStart V' s = gapStart V (finCycPrev (s.cast hcard)) + 1 := by
      unfold gapStart; rw [rotBlock_outerIdx V h0 hk s, finCycNext_val_lt _ ho_lt]
    have hprev_lt_card : (finCycPrev (s.cast hcard)).val + 1 < V.card := by have := s.isLt; omega
    unfold gapLen gapEnd; rw [hgs', dif_pos hprev_lt_card]
    by_cases h1 : s.val + 1 < V'.card
    · rw [dif_pos h1, rotBlock_outerIdx V h0 hk ⟨s.val + 1, h1⟩]
      have hprev_succ : finCycPrev ((⟨s.val + 1, h1⟩ : Fin V'.card).cast hcard) =
          ⟨(finCycPrev (s.cast hcard)).val + 1, hprev_lt_card⟩ := by
        ext; simp [finCycPrev, hs0]; omega
      rw [hprev_succ]
      have hsucc_lt : (⟨(finCycPrev (s.cast hcard)).val + 1, hprev_lt_card⟩ : Fin V.card) < sLast := by
        change (finCycPrev _).val + 1 < V.card - 1; omega
      have ho_lt2 : (outerIdx V ⟨(finCycPrev (s.cast hcard)).val + 1, hprev_lt_card⟩).val < k := by
        have h := outerIdx_strictMono V hsucc_lt; rw [hlast_eq] at h; exact h
      rw [finCycNext_val_lt _ ho_lt2]; omega
    · rw [dif_neg h1]
      have hsucc_eq : (⟨(finCycPrev (s.cast hcard)).val + 1, hprev_lt_card⟩ : Fin V.card) = sLast := by
        ext; have := s.isLt; dsimp [sLast]; omega
      rw [hsucc_eq, hlast_eq]; dsimp; omega

/-- Case 1 (`gapLen V sLast = 0`) of right cyclic rotation `rotRight`. -/
def rotRightCase0 {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (hg : gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = 0) :
    RootedCactus (k + 1) :=
  let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ V := by
    have hge : gapEnd V sLast = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
    have hlt := gapStart_lt_gapEnd V sLast
    have hgs : gapStart V sLast = k := by change gapLen V sLast = 0 at hg; unfold gapLen at hg; omega
    have heq : outerIdx V sLast = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hgs
    rw [← heq]; exact outerIdx_mem V sLast
  let V' := V.map ⟨finCycNext, finCycNext_injective⟩
  have h0' : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V' :=
    Finset.mem_map.mpr ⟨⟨k, Nat.lt_succ_self k⟩, hk, Fin.ext finCycNext_val_last⟩
  RootedCactus.node V' h0' fun s =>
    (ch (finCycPrev (s.cast (Finset.card_map _)))).cast (rotBlock_gapLen V h0 hk s).symm

/-- Case 2 (`gapLen V sLast = g + 1`) of right cyclic rotation `rotRight`. -/
def rotRightCaseSucc {k g : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (hg : gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = g + 1)
    (TR : RootedCactus (g + 1)) : RootedCactus (k + 1) :=
  let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
  let p := gapStart V sLast
  have hge : gapEnd V sLast = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
  have hlt_ge := gapStart_lt_gapEnd V sLast
  have hpg : p + 1 + (g + 1) = k + 1 := by change gapLen V sLast = g + 1 at hg; dsimp only [p]; unfold gapLen at hg; omega
  have hV_le : ∀ x ∈ V, x.val ≤ p := fun x hx => by
    obtain ⟨t, ht⟩ := exists_outerIdx_of_mem V hx
    have hle : t ≤ sLast := by change t.val ≤ V.card - 1; have := t.isLt; omega
    rw [← ht]; exact (outerIdx_strictMono V).monotone hle
  let V_L : Finset (Fin (p + 1)) :=
    V.attach.map ⟨fun x => ⟨x.1.val, by have := hV_le x.1 x.2; omega⟩,
      fun a b h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))⟩
  have hVL_card : V_L.card = V.card := by simp [V_L]
  have hVL_0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) ∈ V_L :=
    Finset.mem_map.mpr ⟨⟨⟨0, Nat.succ_pos k⟩, h0⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
  have hVL_outer : ∀ s : Fin V_L.card, (outerIdx V_L s).val = (outerIdx V (s.cast hVL_card)).val := by
    intro s
    have hsort : (outerSorted V_L).map Fin.val = (outerSorted V).map Fin.val := by
      unfold outerSorted
      refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        ((V_L.pairwise_sort (· ≤ ·)).map Fin.val fun _ _ h => h)
        ((V.pairwise_sort (· ≤ ·)).map Fin.val fun _ _ h => h) ?_
      refine (List.perm_ext_iff_of_nodup
        ((V_L.sort_nodup (· ≤ ·)).map Fin.val_injective)
        ((V.sort_nodup (· ≤ ·)).map Fin.val_injective)).mpr fun m => ?_
      simp only [List.mem_map, Finset.mem_sort, V_L, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.val, by have := hV_le a ha; omega⟩, ⟨a, ha, rfl⟩, rfl⟩
    have h1 := congrArg (fun l : List ℕ => l[s.val]?) hsort
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by rw [outerSorted_length]; exact s.isLt),
      List.getElem?_eq_getElem (by rw [outerSorted_length, ← hVL_card]; exact s.isLt),
      Option.map_some, Option.some.injEq] at h1
    exact h1
  have hVL_gl_lt : ∀ s : Fin V_L.card, s.val + 1 < V_L.card → gapLen V_L s = gapLen V (s.cast hVL_card) := by
    intro s hs
    have hs' : (s.cast hVL_card).val + 1 < V.card := by simpa [hVL_card] using hs
    unfold gapLen gapEnd gapStart; rw [dif_pos hs, dif_pos hs', hVL_outer, hVL_outer]; rfl
  have hVL_gl_last : ∀ s : Fin V_L.card, ¬ s.val + 1 < V_L.card → gapLen V_L s = 0 := by
    intro s hs
    have hs_eq : s.cast hVL_card = sLast := by ext; have := s.isLt; dsimp [sLast]; omega
    unfold gapLen gapEnd gapStart; rw [dif_neg hs, hVL_outer, hs_eq]; dsimp only [p]; unfold gapStart; omega
  let ch_L : ∀ s : Fin V_L.card, RootedCactus (gapLen V_L s) := fun s =>
    if hs : s.val + 1 < V_L.card then (ch (s.cast hVL_card)).cast (hVL_gl_lt s hs).symm
    else RootedCactus.empty.cast (hVL_gl_last s hs).symm
  match TR with
  | RootedCactus.node W h0W chW =>
    let W' := W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩
    have h0W' : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ W' :=
      Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos g⟩, h0W, by simp [shiftW]⟩
    RootedCactus.node W' h0W' fun s =>
      if hs0 : s.val = 0 then
        (graftLast V_L hVL_0 hVL_gl_last ch_L (chW (s.cast (Finset.card_map _)))).cast
          (by
            have hsh : gapLen W' s = (p + 1) + gapLen W (s.cast (Finset.card_map _)) :=
              shiftW_gapLen_zero hpg W h0W s hs0
            omega)
      else
        (chW (s.cast (Finset.card_map _))).cast
          (shiftW_gapLen_pos hpg W h0W s (Nat.pos_of_ne_zero hs0)).symm

/-- **Right Cyclic Rotation on `RootedCactus (k + 1)`:**
moves vertex `i ↦ finCycNext i` (`0 ↦ 1, ..., k - 1 ↦ k, k ↦ 0`), preserving noncrossing blocks
and mapping right-spine Kreweras blocks to gap-0 Kreweras blocks! -/
def rotRight : {k : ℕ} → RootedCactus (k + 1) → RootedCactus (k + 1)
  | k, RootedCactus.node V h0 ch =>
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    match hg : gapLen V sLast with
    | 0 => rotRightCase0 V h0 ch hg
    | g + 1 =>
      have _hgk : g < k := by
        have hge : gapEnd V sLast = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
        have hlt_ge := gapStart_lt_gapEnd V sLast
        unfold gapLen at hg; omega
      rotRightCaseSucc V h0 ch hg (rotRight ((ch sLast).cast hg))
termination_by k _ => k

theorem rotRight_eq_case0 {k : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (hg : gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = 0) :
    rotRight (RootedCactus.node V h0 ch) = rotRightCase0 V h0 ch hg := by
  rw [rotRight]
  split
  · rfl
  · next g hg' => omega

theorem rotRight_eq_caseSucc {k g : ℕ} (V : Finset (Fin (k + 1)))
    (h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ V)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (hg : gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = g + 1) :
    rotRight (RootedCactus.node V h0 ch) =
      rotRightCaseSucc V h0 ch hg (rotRight ((ch ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩).cast hg)) := by
  rw [rotRight]
  split
  · next hg' => omega
  · next g' hg' =>
    have hgg : g = g' := by omega
    subst hgg; rfl

/-- **Bijectivity of `rotRight`:**
proved by proving injectivity by strong induction on `k` and applying `Fintype.bijective_iff_injective_and_card`! -/
theorem rotRight_injective :
    ∀ (k : ℕ), Function.Injective (rotRight (k := k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T₁ T₂ heq
    cases T₁ with | node V₁ h0₁ ch₁ =>
    cases T₂ with | node V₂ h0₂ ch₂ =>
    let hr₁ : 0 < V₁.card := Finset.card_pos.mpr ⟨_, h0₁⟩
    let hr₂ : 0 < V₂.card := Finset.card_pos.mpr ⟨_, h0₂⟩
    let sLast₁ : Fin V₁.card := ⟨V₁.card - 1, Nat.sub_lt hr₁ Nat.one_pos⟩
    let sLast₂ : Fin V₂.card := ⟨V₂.card - 1, Nat.sub_lt hr₂ Nat.one_pos⟩
    have hcast_inj : ∀ {a b : ℕ} (hab : a = b) (x y : RootedCactus a), x.cast hab = y.cast hab → x = y := by
      intro a b hab x y h; subst hab; exact h
    -- Helper: extract whether `1 ∈ root(rotRight T)` (true iff `gapLen = 0` when `k > 0`)!
    cases hg₁ : gapLen V₁ sLast₁ with
    | zero =>
      rw [rotRight_eq_case0 V₁ h0₁ ch₁ hg₁] at heq
      cases hg₂ : gapLen V₂ sLast₂ with
      | zero =>
        rw [rotRight_eq_case0 V₂ h0₂ ch₂ hg₂] at heq
        unfold rotRightCase0 at heq
        dsimp only at heq
        -- Both Case 1!
        injection heq with _ hV' hch'
        have hVeq : V₁ = V₂ := by
          ext x
          have hmem : finCycNext x ∈ V₁.map ⟨finCycNext, finCycNext_injective⟩ ↔
              finCycNext x ∈ V₂.map ⟨finCycNext, finCycNext_injective⟩ := by rw [hV']
          simpa using hmem
        subst hVeq
        congr 1; funext s
        let s' : Fin (V₁.map ⟨finCycNext, finCycNext_injective⟩).card :=
          (finCycNext s).cast (Finset.card_map _).symm
        have hch_s' := congrFun (eq_of_heq hch') s'
        have hprev_eq : finCycPrev (s'.cast (Finset.card_map _)) = s := by
          dsimp only [s']; simpa using finCycPrev_finCycNext s
        have h2 := hcast_inj _ _ _ hch_s'
        have hsub_ch : ∀ (a b : Fin V₁.card) (hab : a = b), ch₁ a = ch₂ a → ch₁ b = ch₂ b := by
          intro a b hab h; subst hab; exact h
        exact hsub_ch _ _ hprev_eq h2
      | succ g₂ =>
        rw [rotRight_eq_caseSucc V₂ h0₂ ch₂ hg₂] at heq
        unfold rotRightCase0 rotRightCaseSucc at heq
        dsimp only at heq
        -- Case 1 vs Case 2: `k > 0`, `1 ∈ V₁'`, `1 ∉ W₂'` → contradiction!
        have hge₂ : gapEnd V₂ sLast₂ = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast₂]; omega)]
        have hlt₂ := gapStart_lt_gapEnd V₂ sLast₂
        have hkpos : 0 < k := by unfold gapLen at hg₂; omega
        have h1_in_lhs : (⟨1, by omega⟩ : Fin (k + 1)) ∈ V₁.map ⟨finCycNext, finCycNext_injective⟩ :=
          Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos k⟩, h0₁, Fin.ext (finCycNext_val_lt _ hkpos)⟩
        -- Extract `W₂'` from the RHS match!
        revert heq
        generalize rotRight ((ch₂ sLast₂).cast hg₂) = TR₂'
        cases TR₂' with | node W₂ h0W₂ chW₂ =>
        intro heq
        injection heq with _ hVW _
        rw [hVW] at h1_in_lhs
        rcases Finset.mem_map.mp h1_in_lhs with ⟨w, _, hw⟩
        dsimp only [Function.Embedding.coeFn_mk] at hw
        unfold shiftW at hw
        split_ifs at hw <;> have := congrArg Fin.val hw <;> dsimp only at this <;> omega
    | succ g₁ =>
      rw [rotRight_eq_caseSucc V₁ h0₁ ch₁ hg₁] at heq
      cases hg₂ : gapLen V₂ sLast₂ with
      | zero =>
        rw [rotRight_eq_case0 V₂ h0₂ ch₂ hg₂] at heq
        unfold rotRightCase0 rotRightCaseSucc at heq
        dsimp only at heq
        -- Case 2 vs Case 1: symmetric contradiction!
        have hge₁ : gapEnd V₁ sLast₁ = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast₁]; omega)]
        have hlt₁ := gapStart_lt_gapEnd V₁ sLast₁
        have hkpos : 0 < k := by unfold gapLen at hg₁; omega
        have h1_in_rhs : (⟨1, by omega⟩ : Fin (k + 1)) ∈ V₂.map ⟨finCycNext, finCycNext_injective⟩ :=
          Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos k⟩, h0₂, Fin.ext (finCycNext_val_lt _ hkpos)⟩
        revert heq
        generalize rotRight ((ch₁ sLast₁).cast hg₁) = TR₁'
        cases TR₁' with | node W₁ h0W₁ chW₁ =>
        intro heq
        injection heq with _ hVW _
        rw [← hVW] at h1_in_rhs
        rcases Finset.mem_map.mp h1_in_rhs with ⟨w, _, hw⟩
        dsimp only [Function.Embedding.coeFn_mk] at hw
        unfold shiftW at hw
        split_ifs at hw <;> have := congrArg Fin.val hw <;> dsimp only at this <;> omega
      | succ g₂ =>
        rw [rotRight_eq_caseSucc V₂ h0₂ ch₂ hg₂] at heq
        unfold rotRightCaseSucc at heq
        dsimp only at heq
        -- Both Case 2! Recover `p₁ = p₂`, `V₁ = V₂`, `ch₁ = ch₂` on `< sLast`, and `rotRight (ch₁ sLast) = rotRight (ch₂ sLast)`!
        let p₁ := gapStart V₁ sLast₁
        let p₂ := gapStart V₂ sLast₂
        have hge₁ : gapEnd V₁ sLast₁ = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast₁]; omega)]
        have hge₂ : gapEnd V₂ sLast₂ = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast₂]; omega)]
        have hlt₁ := gapStart_lt_gapEnd V₁ sLast₁
        have hlt₂ := gapStart_lt_gapEnd V₂ sLast₂
        have hpg₁ : p₁ + 1 + (g₁ + 1) = k + 1 := by dsimp only [p₁]; unfold gapLen at hg₁; omega
        have hpg₂ : p₂ + 1 + (g₂ + 1) = k + 1 := by dsimp only [p₂]; unfold gapLen at hg₂; omega
        revert heq
        generalize hTR₁ : rotRight ((ch₁ sLast₁).cast hg₁) = TR₁'
        generalize hTR₂ : rotRight ((ch₂ sLast₂).cast hg₂) = TR₂'
        cases TR₁' with | node W₁ h0W₁ chW₁ =>
        cases TR₂' with | node W₂ h0W₂ chW₂ =>
        intro heq
        injection heq with _ hW'eq hchW'eq
        -- Step A: Compare child `0` of both sides! They are `graftLast V_L1 ...` and `graftLast V_L2 ...`!
        let W₁' := W₁.map ⟨shiftW hpg₁, (shiftW_strictMono hpg₁).injective⟩
        let W₂' := W₂.map ⟨shiftW hpg₂, (shiftW_strictMono hpg₂).injective⟩
        have h0W₁' : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ W₁' :=
          Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos g₁⟩, h0W₁, by simp [shiftW]⟩
        have h0W₂' : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ W₂' :=
          Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos g₂⟩, h0W₂, by simp [shiftW]⟩
        let z₁ : Fin W₁'.card := ⟨0, Finset.card_pos.mpr ⟨_, h0W₁'⟩⟩
        let z₂ : Fin W₂'.card := ⟨0, Finset.card_pos.mpr ⟨_, h0W₂'⟩⟩
        have hlen0 : gapLen W₁' z₁ = gapLen W₂' z₂ := by
          have h1 : ∀ (A B : Finset (Fin (k + 1))) (hAB : A = B) (ha : 0 < A.card) (hb : 0 < B.card),
              gapLen A ⟨0, ha⟩ = gapLen B ⟨0, hb⟩ := by intro A B hAB _ _; subst hAB; rfl
          exact h1 W₁' W₂' hW'eq _ _
        have haux_ch0 : ∀ (A B : Finset (Fin (k + 1))) (hAB : A = B)
            (f₁ : ∀ s : Fin A.card, RootedCactus (gapLen A s))
            (f₂ : ∀ s : Fin B.card, RootedCactus (gapLen B s)),
            HEq f₁ f₂ → ∀ (ha : 0 < A.card) (hb : 0 < B.card), HEq (f₁ ⟨0, ha⟩) (f₂ ⟨0, hb⟩) := by
          intro A B hAB f₁ f₂ hf ha hb; subst hAB; cases eq_of_heq hf; rfl
        have hch0_heq := haux_ch0 W₁' W₂' hW'eq _ _ hchW'eq
          (Finset.card_pos.mpr ⟨_, h0W₁'⟩) (Finset.card_pos.mpr ⟨_, h0W₂'⟩)
        simp only [dif_pos rfl] at hch0_heq
        -- Helper: for two `node`s of possibly equal sizes that are `HEq`, their root blocks have the same `Fin.val` image!
        have hroot_vals : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
            (U₁ : Finset (Fin (m₁ + 1))) (hu₁ : ⟨0, Nat.succ_pos m₁⟩ ∈ U₁) (cu₁ : ∀ s : Fin U₁.card, RootedCactus (gapLen U₁ s))
            (U₂ : Finset (Fin (m₂ + 1))) (hu₂ : ⟨0, Nat.succ_pos m₂⟩ ∈ U₂) (cu₂ : ∀ s : Fin U₂.card, RootedCactus (gapLen U₂ s)),
            HEq (RootedCactus.node U₁ hu₁ cu₁) (RootedCactus.node U₂ hu₂ cu₂) →
            (∀ x : ℕ, (∃ a ∈ U₁, a.val = x) ↔ (∃ b ∈ U₂, b.val = x)) := by
          intro m₁ m₂ hm U₁ hu₁ cu₁ U₂ hu₂ cu₂ h
          subst hm
          have h1 := eq_of_heq h
          injection h1 with _ hU _
          subst hU; intro x; rfl
        have hcast_heq : ∀ {a b : ℕ} (hab : a = b) (X : RootedCactus a), HEq (X.cast hab) X := by
          intro a b hab X; subst hab; rfl
        have hch0_raw := (hcast_heq _ _).symm.trans (hch0_heq.trans (hcast_heq _ _))
        have hV_vals : ∀ x : ℕ, (∃ a ∈ V₁, a.val = x) ↔ (∃ b ∈ V₂, b.val = x) := by
          have hlen_eq : p₁ + 1 + gapLen W₁ (z₁.cast (Finset.card_map _)) =
              p₂ + 1 + gapLen W₂ (z₂.cast (Finset.card_map _)) := by
            rw [← shiftW_gapLen_zero hpg₁ W₁ h0W₁ z₁ rfl, ← shiftW_gapLen_zero hpg₂ W₂ h0W₂ z₂ rfl]
            exact hlen0
          have hrv := hroot_vals (by omega : p₁ + gapLen W₁ (z₁.cast (Finset.card_map _)) =
              p₂ + gapLen W₂ (z₂.cast (Finset.card_map _))) _ _ _ _ _ _ hch0_raw
          intro x
          have hx := hrv x
          simp only [liftBlockM, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
            Function.Embedding.coeFn_mk] at hx
          constructor
          · rintro ⟨a, ha, rfl⟩
            obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hba⟩ := hx.mp ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
            exact ⟨b, hb, hba⟩
          · rintro ⟨b, hb, rfl⟩
            obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hab⟩ := hx.mpr ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
            exact ⟨a, ha, hab⟩
        have hVeq : V₁ = V₂ := by
          ext a; constructor
          · intro ha; obtain ⟨b, hb, hba⟩ := (hV_vals a.val).mp ⟨a, ha, rfl⟩
            rwa [Fin.ext hba] at hb
          · intro hb; obtain ⟨a', ha', hab⟩ := (hV_vals a.val).mpr ⟨a, hb, rfl⟩
            rwa [Fin.ext hab] at ha'
        subst hVeq
        have hg_eq : g₁ = g₂ := Nat.succ.inj (hg₁.symm.trans hg₂)
        subst hg_eq
        -- Now `p₁ = p₂` and `hpg₁ = hpg₂`! Recover `W₁ = W₂` from `hW'eq`!
        have hWeq : W₁ = W₂ := by
          ext w
          have hmem : shiftW hpg₁ w ∈ W₁' ↔ shiftW hpg₁ w ∈ W₂' := by dsimp only [W₁', W₂']; rw [hW'eq]
          simpa [W₁', W₂', (shiftW_strictMono hpg₁).injective.eq_iff] using hmem
        subst hWeq
        -- Recover `chW₁ = chW₂` (at `s = 0` from `hch0_raw`, at `s > 0` from `hchW'eq`)!
        have hchW_eq : chW₁ = chW₂ := by
          funext s
          by_cases hs0 : s.val = 0
          · have hs_eq : s = z₁.cast (Finset.card_map _) := Fin.ext hs0
            rw [hs_eq]
            have hgraft_eq : graftLast _ _ _ _ (chW₁ (z₁.cast (Finset.card_map _))) =
                graftLast _ _ _ _ (chW₂ (z₁.cast (Finset.card_map _))) := eq_of_heq hch0_raw
            unfold graftLast at hgraft_eq
            injection hgraft_eq with _ _ hch_graft
            have h1 := congrFun hch_graft
              ⟨V₁.card - 1, by rw [liftBlockM_card, Finset.card_map, Finset.card_attach]; exact Nat.sub_lt hr₁ Nat.one_pos⟩
            have hnot_lt : ¬ (V₁.card - 1) + 1 < V₁.card := by omega
            simp only [Finset.card_map, Finset.card_attach, dif_neg hnot_lt] at h1
            exact hcast_inj _ _ _ h1
          · let s' : Fin W₁'.card := s.cast (Finset.card_map _).symm
            have hs'0 : s'.val ≠ 0 := hs0
            have h1 := congrFun (eq_of_heq hchW'eq) s'
            simp only [dif_neg hs'0] at h1
            exact hcast_inj _ _ _ h1
        subst hchW_eq
        -- Now `rotRight ((ch₁ sLast₁).cast hg₁) = rotRight ((ch₂ sLast₁).cast hg₂)` → by IH `ch₁ sLast₁ = ch₂ sLast₁`!
        have hgk : g₁ < k := by omega
        have hTR_eq : (ch₁ sLast₁).cast hg₁ = (ch₂ sLast₁).cast hg₂ :=
          ih g₁ hgk (hTR₁.trans hTR₂.symm)
        have hlast_ch : ch₁ sLast₁ = ch₂ sLast₁ := hcast_inj hg₁ _ _ hTR_eq
        -- Extract `ch₁ s = ch₂ s` for `s < sLast₁` directly from `eq_of_heq hch0_raw`!
        have hch_all : ∀ s : Fin V₁.card, ch₁ s = ch₂ s := by
          intro s
          by_cases hs : s.val + 1 < V₁.card
          · have hge := eq_of_heq hch0_raw
            unfold graftLast at hge
            injection hge with _ _ hch_g
            have h1 := congrFun hch_g
              ⟨s.val, by rw [liftBlockM_card, Finset.card_map, Finset.card_attach]; exact s.isLt⟩
            simp only [Finset.card_map, Finset.card_attach, dif_pos hs] at h1
            have h2 := hcast_inj _ _ _ h1
            simp only [Fin.val_cast] at h2
            rw [dif_pos hs, dif_pos hs] at h2
            have h3 := hcast_inj _ _ _ h2
            exact h3
          · have hs_eq : s = sLast₁ := by ext; have := s.isLt; dsimp [sLast₁]; omega
            rw [hs_eq]; exact hlast_ch
        congr 1; funext s; exact hch_all s

theorem rotRight_bijective (k : ℕ) : Function.Bijective (rotRight (k := k)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨rotRight_injective k, rfl⟩

/-- Gap-0 variant of `condNCCactusValAux`: identical to `condNCCactusVal`, EXCEPT the extra
accumulator `acc` multiplies the Kreweras block in gap `0` of the root block! -/
def condNCCactusValGap0 (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) :
    {k : ℕ} → RootedCactus (k + 1) → (Fin (k + 1) → WordFactor J₀ J) → FactorProd J₀ J → ℂ
  | k, RootedCactus.node V h0 children, w, acc =>
    coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (w i).oldLabel)) *
      ∏ s : Fin V.card,
        let fR0 : FactorProd J₀ J :=
          if hs : s.val + 1 < V.card then .elem (w (outerIdx V ⟨s.val + 1, hs⟩))
          else .elem (w ⟨0, Nat.succ_pos k⟩)
        let fR : FactorProd J₀ J :=
          if s.val = 0 then FactorProd.mul acc fR0 else fR0
        if _hpos : 0 < gapLen V s then
          condNCCactusValAux J₀ n₀ nCell m (children s) (gapWord V w s) fR
        else
          FactorProd.weight n₀ nCell fR

theorem condNCCactusValGap0_one (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) {k : ℕ} (T : RootedCactus (k + 1)) (w : Fin (k + 1) → WordFactor J₀ J) :
    condNCCactusValGap0 J₀ n₀ nCell m T w .one = condNCCactusVal J₀ n₀ nCell m T w := by
  cases T with | node V h0 children =>
  rw [condNCCactusValGap0, condNCCactusVal, condNCCactusValAux]
  congr 1; refine Finset.prod_congr rfl fun s _ => ?_
  by_cases hs0 : s.val = 0 <;> by_cases hs : s.val + 1 < V.card <;>
    simp [hs0, hs, FactorProd.one_mul]

/-- Value of `condNCCactusValAux` on `graftLast`: factors cleanly into `core` of the left root block
times the grafted child `R` with accumulator `acc * .elem (w 0)`! -/
theorem condNCCactusValAux_graftLast (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) {p l : ℕ}
    (V : Finset (Fin (p + 1))) (h0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) ∈ V)
    (hlast0 : ∀ s : Fin V.card, ¬ s.val + 1 < V.card → gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (R : RootedCactus l)
    (w : Fin (p + l + 1) → WordFactor J₀ J) (acc : FactorProd J₀ J) :
    condNCCactusValAux J₀ n₀ nCell m (graftLast V h0 hlast0 ch R) w acc =
      condNCCactusCore J₀ n₀ nCell m (RootedCactus.node V h0 ch) (fun i => w ⟨i.val, by omega⟩) *
        if 0 < l then
          condNCCactusValAux J₀ n₀ nCell m R (fun j => w ⟨p + 1 + j.val, by omega⟩)
            (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos (p + l)⟩)))
        else
          FactorProd.weight n₀ nCell (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos (p + l)⟩))) := by
  let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
  let V' := liftBlockM l V
  have hV'c : V'.card = V.card := liftBlockM_card l V
  let sLast' : Fin V'.card := ⟨V'.card - 1, Nat.sub_lt (by rw [hV'c]; exact hr) Nat.one_pos⟩
  have hsLast_cast : sLast'.cast hV'c = sLast := by ext; simp [sLast', sLast, hV'c]
  have hnot_lt : ¬ sLast'.val + 1 < V.card := by simp [sLast', hV'c]; omega
  let wL : Fin (p + 1) → WordFactor J₀ J := fun i => w ⟨i.val, by omega⟩
  rw [graftLast, condNCCactusValAux, condNCCactusCore]
  dsimp only
  have hgl0 : ¬ 0 < gapLen V sLast := by
    rw [hlast0 sLast (by dsimp [sLast]; omega)]; exact lt_irrefl 0
  rw [dif_neg hgl0, mul_one]
  -- 1. Root cumulant matches!
  have hcum_eq : coarseCumulant J₀ m V'.card (outerBlockLabels V' (fun i => (w i).oldLabel)) =
      coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (wL i).oldLabel)) := by
    have h1 : ∀ (n : ℕ) (hn : n = V.card) (f : Fin n → Fin J₀),
        (∀ s : Fin n, f s = outerBlockLabels V (fun i => (wL i).oldLabel) (s.cast hn)) →
        coarseCumulant J₀ m n f = coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (wL i).oldLabel)) := by
      intro n hn f hf; subst hn; congr 1; funext s; exact hf s
    refine h1 V'.card hV'c _ fun s => ?_
    unfold outerBlockLabels; rw [liftBlockM_outerIdx]
  rw [hcum_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ sLast')]
  -- 2. Non-last gaps match!
  have hprod_eq : (∏ s ∈ Finset.univ.erase sLast',
        let fR : FactorProd J₀ J :=
          if hs : s.val + 1 < V'.card then .elem (w (outerIdx V' ⟨s.val + 1, hs⟩))
          else FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos (p + l)⟩))
        if _hpos : 0 < gapLen V' s then
          condNCCactusValAux J₀ n₀ nCell m
            (if hs1 : s.val + 1 < V.card then (ch (s.cast hV'c)).cast (liftBlockM_gapLen_lt l V s hs1).symm
             else R.cast (by have h1 := liftBlockM_gapLen_last l V s hs1; rw [hlast0 _ hs1, zero_add] at h1; exact h1.symm))
            (gapWord V' w s) fR
        else FactorProd.weight n₀ nCell fR) =
      ∏ s ∈ Finset.univ.erase sLast,
        if hs : s.val + 1 < V.card then
          if _hpos : 0 < gapLen V s then
            condNCCactusValAux J₀ n₀ nCell m (ch s) (gapWord V wL s) (.elem (wL (outerIdx V ⟨s.val + 1, hs⟩)))
          else FactorProd.weight n₀ nCell (.elem (wL (outerIdx V ⟨s.val + 1, hs⟩)))
        else 1 := by
    refine Finset.prod_bij (fun s _ => s.cast hV'c) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_erase] at hs ⊢
      exact ⟨fun h => hs.1 (by ext; simpa [sLast', sLast, hV'c] using congrArg Fin.val h), Finset.mem_univ _⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro s hs; refine ⟨s.cast hV'c.symm, ?_, by ext; rfl⟩
      rw [Finset.mem_erase] at hs ⊢
      exact ⟨fun h => hs.1 (by ext; simpa [sLast', sLast, hV'c] using congrArg Fin.val h), Finset.mem_univ _⟩
    · intro s hs
      have hlt : s.val + 1 < V.card := by
        have hne := (Finset.mem_erase.mp hs).1
        have hnv : s.val ≠ V'.card - 1 := fun h => hne (Fin.ext h)
        have := s.isLt; omega
      have hlt' : s.val + 1 < V'.card := by omega
      have hlt_c : (s.cast hV'c).val + 1 < V.card := hlt
      dsimp only
      rw [dif_pos hlt', dif_pos hlt_c]
      have hgl := liftBlockM_gapLen_lt l V s hlt
      have houter : w (outerIdx V' ⟨s.val + 1, hlt'⟩) = wL (outerIdx V ⟨(s.cast hV'c).val + 1, hlt⟩) := by
        rw [liftBlockM_outerIdx]; rfl
      rw [houter]
      by_cases hpos : 0 < gapLen V (s.cast hV'c)
      · have hpos' : 0 < gapLen V' s := by rw [hgl]; exact hpos
        rw [dif_pos hpos', dif_pos hpos, dif_pos hlt]
        have haux : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
            (f2 : Fin a → WordFactor J₀ J) (ac : FactorProd J₀ J),
            (∀ t : Fin a, f1 (t.cast hab) = f2 t) →
            condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 ac =
              condNCCactusValAux J₀ n₀ nCell m T0 f2 ac := by
          intro a b hab T0 f1 f2 ac hf; subst hab; congr 1; funext t; exact hf t
        refine haux _ _ hgl.symm _ _ _ _ fun t => ?_
        unfold gapWord wL; congr 1; ext; dsimp only; rw [liftBlockM_gapStart]; simp
      · have hpos' : ¬ 0 < gapLen V' s := by rw [hgl]; exact hpos
        rw [dif_neg hpos', dif_neg hpos]
  -- 3. Last gap `sLast'` matches `if 0 < l then condNCCactusValAux R ... else weight ...`!
  have hgl_last : gapLen V' sLast' = l := by
    have h1 := liftBlockM_gapLen_last l V sLast' hnot_lt
    rw [hlast0 _ hnot_lt, zero_add] at h1; exact h1
  have hgs_p : gapStart V' sLast' + 1 = p + 1 := by
    have h1 : gapEnd V sLast = p + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
    have h2 := gapStart_lt_gapEnd V sLast
    have h3 : gapLen V sLast = 0 := hlast0 sLast (by dsimp [sLast]; omega)
    rw [liftBlockM_gapStart, hsLast_cast]; unfold gapLen at h3; omega
  have hlast_eq : (let fR : FactorProd J₀ J :=
        if hs : sLast'.val + 1 < V'.card then .elem (w (outerIdx V' ⟨sLast'.val + 1, hs⟩))
        else FactorProd.mul acc (.elem (w ⟨0, by omega⟩))
      if _hpos : 0 < gapLen V' sLast' then
        condNCCactusValAux J₀ n₀ nCell m
          (if hs1 : sLast'.val + 1 < V.card then (ch (sLast'.cast hV'c)).cast (liftBlockM_gapLen_lt l V sLast' hs1).symm
           else R.cast (by have h1 := liftBlockM_gapLen_last l V sLast' hs1; rw [hlast0 _ hs1, zero_add] at h1; exact h1.symm))
          (gapWord V' w sLast') fR
      else FactorProd.weight n₀ nCell fR) =
      if 0 < l then
        condNCCactusValAux J₀ n₀ nCell m R (fun j => w ⟨p + 1 + j.val, by omega⟩)
          (FactorProd.mul acc (.elem (w ⟨0, by omega⟩)))
      else
        FactorProd.weight n₀ nCell (FactorProd.mul acc (.elem (w ⟨0, by omega⟩))) := by
    dsimp only
    have hnot_lt' : ¬ sLast'.val + 1 < V'.card := by omega
    rw [dif_neg hnot_lt']
    by_cases hl : 0 < l
    · have hpos' : 0 < gapLen V' sLast' := by rw [hgl_last]; exact hl
      rw [dif_pos hpos', if_pos hl, dif_neg hnot_lt]
      have haux : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
          (f2 : Fin a → WordFactor J₀ J) (ac : FactorProd J₀ J),
          (∀ t : Fin a, f1 (t.cast hab) = f2 t) →
          condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 ac =
            condNCCactusValAux J₀ n₀ nCell m T0 f2 ac := by
        intro a b hab T0 f1 f2 ac hf; subst hab; congr 1; funext t; exact hf t
      refine haux l (gapLen V' sLast') hgl_last.symm R _ _ _ fun t => ?_
      unfold gapWord; congr 1; ext; simp only [Fin.val_cast]; omega
    · have hpos' : ¬ 0 < gapLen V' sLast' := by rw [hgl_last]; exact hl
      rw [dif_neg hpos', if_neg hl]
  dsimp only [V', sLast', sLast, wL] at hprod_eq hlast_eq
  rw [hprod_eq, hlast_eq]; ring

/-- **Core Cyclic Invariance Bridge for `rotRight`:**
if `coarseCumulant J₀ m r` is cyclically invariant for all `r ≤ bound`, then for any `T` whose
blocks all have size `≤ bound`, `condNCCactusValGap0 (rotRight T) (w ∘ finCycPrev) acc = condNCCactusValAux T w acc`! -/
theorem condNCCactusValGap0_rotRight (J₀ : ℕ) {J : ℕ} (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ) (bound : ℕ)
    (hcyc : ∀ r ≤ bound, ∀ αs : Fin r → Fin J₀,
      coarseCumulant J₀ m r (fun i => αs (finCycPrev i)) = coarseCumulant J₀ m r αs) :
    ∀ {k : ℕ} (T : RootedCactus (k + 1)) (hbd : ∀ (V : Finset (Fin (k + 1))) (h0) (ch),
        T = RootedCactus.node V h0 ch → V.card ≤ bound)
      (w : Fin (k + 1) → WordFactor J₀ J) (acc : FactorProd J₀ J),
      (∀ (V : Finset (Fin (k + 1))) (h0) (ch), T = RootedCactus.node V h0 ch →
        ∀ g, gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = g + 1 →
        g + 1 ≤ bound) →
      condNCCactusValGap0 J₀ n₀ nCell m (rotRight T) (fun i => w (finCycPrev i)) acc =
        condNCCactusValAux J₀ n₀ nCell m T w acc
  | k, RootedCactus.node V h0 ch, hbd, w, acc, hbd_child => by
    let hr : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
    let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hr Nat.one_pos⟩
    let w' : Fin (k + 1) → WordFactor J₀ J := fun i => w (finCycPrev i)
    cases hg0 : gapLen V sLast with
    | zero =>
      rw [rotRight_eq_case0 V h0 ch hg0]
      unfold rotRightCase0
      dsimp only
      -- Case 1 (`gapLen V sLast = 0`): every gap shifts by `+1` and root cumulant shifts by `finCycPrev`!
      have hk : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ V := by
        have hge : gapEnd V sLast = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
        have hlt := gapStart_lt_gapEnd V sLast
        have hgs : gapStart V sLast = k := by unfold gapLen at hg0; omega
        have heq : outerIdx V sLast = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hgs
        rw [← heq]; exact outerIdx_mem V sLast
      let V' := V.map ⟨finCycNext, finCycNext_injective⟩
      have hV'c : V'.card = V.card := Finset.card_map _
      rw [condNCCactusValGap0, condNCCactusValAux]
      dsimp only
      -- 1a. Root cumulant matches by `hcyc V.card (hbd ...)`!
      have hcum : coarseCumulant J₀ m V'.card (outerBlockLabels V' (fun i => (w' i).oldLabel)) =
          coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (w i).oldLabel)) := by
        have h1 : ∀ (n : ℕ) (hn : n = V.card) (f : Fin n → Fin J₀),
            (∀ s : Fin n, f s = outerBlockLabels V (fun i => (w i).oldLabel) (finCycPrev (s.cast hn))) →
            coarseCumulant J₀ m n f = coarseCumulant J₀ m V.card (outerBlockLabels V (fun i => (w i).oldLabel)) := by
          intro n hn f hf; subst hn
          have hfeq : f = fun s => outerBlockLabels V (fun i => (w i).oldLabel) (finCycPrev s) := funext hf
          rw [hfeq]; exact hcyc V.card (hbd V h0 ch rfl) _
        refine h1 V'.card hV'c _ fun s => ?_
        unfold outerBlockLabels w'
        dsimp only
        rw [rotBlock_outerIdx V h0 hk s, finCycPrev_finCycNext]
      rw [hcum]; congr 1
      -- 1b. Reindex product over `s : Fin V'.card` to `t = finCycPrev (s.cast hV'c) : Fin V.card`!
      refine Finset.prod_bij (fun s _ => finCycPrev (s.cast hV'c)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        have h1 := congrArg finCycNext hab
        simp only [finCycNext_finCycPrev] at h1
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · intro t _
        exact ⟨(finCycNext t).cast hV'c.symm, Finset.mem_univ _, by simpa using finCycPrev_finCycNext t⟩
      · intro s _
        let t : Fin V.card := finCycPrev (s.cast hV'c)
        have hgl := rotBlock_gapLen V h0 hk s
        dsimp only
        -- Check `fR` on both sides!
        have hfR_eq : (if s.val = 0 then
              FactorProd.mul acc (if hs : s.val + 1 < V'.card then .elem (w' (outerIdx V' ⟨s.val + 1, hs⟩)) else .elem (w' ⟨0, Nat.succ_pos k⟩))
            else
              if hs : s.val + 1 < V'.card then .elem (w' (outerIdx V' ⟨s.val + 1, hs⟩)) else .elem (w' ⟨0, Nat.succ_pos k⟩)) =
            if ht : t.val + 1 < V.card then .elem (w (outerIdx V ⟨t.val + 1, ht⟩))
            else FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩)) := by
          by_cases hs0 : s.val = 0
          · have ht_last : t = sLast := by ext; simp [t, finCycPrev, hs0, sLast]
            have hnot_lt : ¬ t.val + 1 < V.card := by rw [ht_last]; dsimp [sLast]; omega
            rw [if_pos hs0, dif_neg hnot_lt]
            congr 1
            by_cases h1 : s.val + 1 < V'.card
            · rw [dif_pos h1, rotBlock_outerIdx V h0 hk ⟨s.val + 1, h1⟩]
              have hp1 : finCycPrev ((⟨s.val + 1, h1⟩ : Fin V'.card).cast hV'c) = ⟨0, hr⟩ := by
                ext; simp [finCycPrev, hs0]
              rw [hp1, outerIdx_zero_eq_zero V h0]
              dsimp only [w']; rw [finCycPrev_finCycNext]
            · rw [dif_neg h1]
              have hcard1 : V.card = 1 := by omega
              have h0k : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
                (Finset.card_le_one.mp hcard1.le) ⟨0, Nat.succ_pos k⟩ h0 ⟨k, Nat.lt_succ_self k⟩ hk
              have hk0 : k = 0 := (congrArg Fin.val h0k).symm
              dsimp only [w']; congr 1; congr 1; ext; simp [finCycPrev, hk0]
          · have ht_val : t.val = s.val - 1 := by simp [t, finCycPrev, hs0]
            have hlt_s : s.val < V.card := (s.cast hV'c).isLt
            have ht_lt : t.val + 1 < V.card := by omega
            rw [if_neg hs0, dif_pos ht_lt]
            by_cases h1 : s.val + 1 < V'.card
            · rw [dif_pos h1, rotBlock_outerIdx V h0 hk ⟨s.val + 1, h1⟩]
              have hp1 : finCycPrev ((⟨s.val + 1, h1⟩ : Fin V'.card).cast hV'c) = ⟨t.val + 1, ht_lt⟩ := by
                ext; simp [finCycPrev, hs0, ht_val]; omega
              rw [hp1]; dsimp only [w']; rw [finCycPrev_finCycNext]
            · rw [dif_neg h1]
              have ht_succ : (⟨t.val + 1, ht_lt⟩ : Fin V.card) = sLast := by
                ext; dsimp [sLast]; omega
              have hlast_eq : outerIdx V sLast = ⟨k, Nat.lt_succ_self k⟩ := by
                obtain ⟨u, hu⟩ := exists_outerIdx_of_mem V hk
                have hle : u ≤ sLast := by change u.val ≤ V.card - 1; have := u.isLt; omega
                have h1' : (outerIdx V u).val ≤ (outerIdx V sLast).val := (outerIdx_strictMono V).monotone hle
                have h2' : (outerIdx V sLast).val ≤ k := by have := (outerIdx V sLast).isLt; omega
                have h3' : k ≤ (outerIdx V sLast).val := by rw [hu] at h1'; exact h1'
                exact Fin.ext (by dsimp; omega)
              rw [ht_succ, hlast_eq]
              dsimp only [w']
              exact congrArg FactorProd.elem (congrArg w (Fin.ext (by simp [finCycPrev])))
        rw [hfR_eq]
        by_cases hpos : 0 < gapLen V t
        · have hpos' : 0 < gapLen V' s := by rw [hgl]; exact hpos
          rw [dif_pos hpos', dif_pos hpos]
          have hsne0 : s.val ≠ 0 := by
            intro hs0
            have ht_last : t = sLast := by ext; simp [t, finCycPrev, hs0, sLast]
            rw [ht_last, hg0] at hpos; exact lt_irrefl 0 hpos
          have ht_lt_last : t < sLast := by
            change t.val < V.card - 1; have : t.val = s.val - 1 := by simp [t, finCycPrev, hsne0]
            have hlt_s : s.val < V.card := (s.cast hV'c).isLt
            omega
          have ho_lt : (outerIdx V t).val < k := by
            obtain ⟨u, hu⟩ := exists_outerIdx_of_mem V hk
            have hle : u ≤ sLast := by change u.val ≤ V.card - 1; have := u.isLt; omega
            have hlast_eq : (outerIdx V sLast).val = k := by
              have h1 : (outerIdx V u).val ≤ (outerIdx V sLast).val := (outerIdx_strictMono V).monotone hle
              have h2 := (outerIdx V sLast).isLt
              rw [hu] at h1; dsimp only at h1; omega
            have hlt := outerIdx_strictMono V ht_lt_last; omega
          have hgs' : gapStart V' s = gapStart V t + 1 := by
            unfold gapStart; rw [rotBlock_outerIdx V h0 hk s, finCycNext_val_lt _ ho_lt]
          have haux : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
              (f2 : Fin a → WordFactor J₀ J) (ac : FactorProd J₀ J),
              (∀ j : Fin a, f1 (j.cast hab) = f2 j) →
              condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 ac =
                condNCCactusValAux J₀ n₀ nCell m T0 f2 ac := by
            intro a b hab T0 f1 f2 ac hf; subst hab; congr 1; funext j; exact hf j
          refine haux _ _ hgl.symm (ch t) (gapWord V' w' s) (gapWord V w t) _ fun j => ?_
          unfold gapWord w'; congr 1; ext; simp [finCycPrev, hgs']
        · have hpos' : ¬ 0 < gapLen V' s := by rw [hgl]; exact hpos
          rw [dif_neg hpos', dif_neg hpos]
    | succ g =>
      have hg := hg0
      rw [rotRight_eq_caseSucc V h0 ch hg]
      unfold rotRightCaseSucc
      dsimp only
      -- Case 2 (`gapLen V sLast = g + 1`): factor BOTH sides as `core(T_L, w_L) * (T_R / T_R' at acc * w 0)` and apply IH!
      let p := gapStart V sLast
      have hge : gapEnd V sLast = k + 1 := by unfold gapEnd; rw [dif_neg (by dsimp [sLast]; omega)]
      have hlt_ge := gapStart_lt_gapEnd V sLast
      have hpg : p + 1 + (g + 1) = k + 1 := by dsimp only [p]; unfold gapLen at hg; omega
      have hgk : g < k := by omega
      have hV_le : ∀ x ∈ V, x.val ≤ p := fun x hx => by
        obtain ⟨t, ht⟩ := exists_outerIdx_of_mem V hx
        have hle : t ≤ sLast := by change t.val ≤ V.card - 1; have := t.isLt; omega
        rw [← ht]; exact (outerIdx_strictMono V).monotone hle
      let V_L : Finset (Fin (p + 1)) :=
        V.attach.map ⟨fun x => ⟨x.1.val, by have := hV_le x.1 x.2; omega⟩,
          fun a b h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))⟩
      have hVL_card : V_L.card = V.card := by simp [V_L]
      have hVL_0 : (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) ∈ V_L :=
        Finset.mem_map.mpr ⟨⟨⟨0, Nat.succ_pos k⟩, h0⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
      have hVL_outer : ∀ s : Fin V_L.card, (outerIdx V_L s).val = (outerIdx V (s.cast hVL_card)).val := by
        intro s
        have hsort : (outerSorted V_L).map Fin.val = (outerSorted V).map Fin.val := by
          unfold outerSorted
          refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
            ((V_L.pairwise_sort (· ≤ ·)).map Fin.val fun _ _ h => h)
            ((V.pairwise_sort (· ≤ ·)).map Fin.val fun _ _ h => h) ?_
          refine (List.perm_ext_iff_of_nodup
            ((V_L.sort_nodup (· ≤ ·)).map Fin.val_injective)
            ((V.sort_nodup (· ≤ ·)).map Fin.val_injective)).mpr fun m => ?_
          simp only [List.mem_map, Finset.mem_sort, V_L, Finset.mem_map, Finset.mem_attach,
            true_and, Subtype.exists, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.val, by have := hV_le a ha; omega⟩, ⟨a, ha, rfl⟩, rfl⟩
        have h1 := congrArg (fun l : List ℕ => l[s.val]?) hsort
        simp only [List.getElem?_map,
          List.getElem?_eq_getElem (by rw [outerSorted_length]; exact s.isLt),
          List.getElem?_eq_getElem (by rw [outerSorted_length, ← hVL_card]; exact s.isLt),
          Option.map_some, Option.some.injEq] at h1
        exact h1
      have hVL_gl_lt : ∀ s : Fin V_L.card, s.val + 1 < V_L.card → gapLen V_L s = gapLen V (s.cast hVL_card) := by
        intro s hs
        have hs' : (s.cast hVL_card).val + 1 < V.card := by simpa [hVL_card] using hs
        unfold gapLen gapEnd gapStart; rw [dif_pos hs, dif_pos hs', hVL_outer, hVL_outer]; rfl
      have hVL_gl_last : ∀ s : Fin V_L.card, ¬ s.val + 1 < V_L.card → gapLen V_L s = 0 := by
        intro s hs
        have hs_eq : s.cast hVL_card = sLast := by ext; have := s.isLt; dsimp [sLast]; omega
        unfold gapLen gapEnd gapStart; rw [dif_neg hs, hVL_outer, hs_eq]; dsimp only [p]; unfold gapStart; omega
      let ch_L : ∀ s : Fin V_L.card, RootedCactus (gapLen V_L s) := fun s =>
        if hs : s.val + 1 < V_L.card then (ch (s.cast hVL_card)).cast (hVL_gl_lt s hs).symm
        else RootedCactus.empty.cast (hVL_gl_last s hs).symm
      let T_R : RootedCactus (g + 1) := (ch sLast).cast hg
      let wL : Fin (p + 1) → WordFactor J₀ J := fun i => w ⟨i.val, by omega⟩
      let wR : Fin (g + 1) → WordFactor J₀ J := fun i => w ⟨p + 1 + i.val, by omega⟩
      -- RHS equals `core (node V_L hVL_0 ch_L) wL * condNCCactusValAux T_R wR (acc * .elem (w 0))`!
      have hRHS_eq : condNCCactusValAux J₀ n₀ nCell m (RootedCactus.node V h0 ch) w acc =
          condNCCactusCore J₀ n₀ nCell m (RootedCactus.node V_L hVL_0 ch_L) wL *
            condNCCactusValAux J₀ n₀ nCell m T_R wR (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))) := by
        have hnode_eq : RootedCactus.node V h0 ch = (graftLast V_L hVL_0 hVL_gl_last ch_L T_R).cast (by omega : p + (g + 1) + 1 = k + 1) := by
          have hcast_node : ∀ {a b : ℕ} (hab : a = b) (W₁ : Finset (Fin (a + 1))) (hw₁ : ⟨0, Nat.succ_pos a⟩ ∈ W₁)
              (c₁ : ∀ s : Fin W₁.card, RootedCactus (gapLen W₁ s))
              (W₂ : Finset (Fin (b + 1))) (hw₂ : ⟨0, Nat.succ_pos b⟩ ∈ W₂)
              (c₂ : ∀ s : Fin W₂.card, RootedCactus (gapLen W₂ s))
              (hW : ∀ x : Fin (a + 1), x ∈ W₁ ↔ x.cast (congrArg Nat.succ hab) ∈ W₂),
              (∀ s : Fin W₁.card, ∀ hlen : gapLen W₁ s = gapLen W₂ (s.cast (by
                  have : W₁.card = W₂.card := by
                    refine Finset.card_bij (fun x _ => x.cast (congrArg Nat.succ hab)) ?_ ?_ ?_
                    · intro x hx; exact (hW x).mp hx
                    · intro a₁ _ b₁ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro y hy; exact ⟨y.cast (congrArg Nat.succ hab.symm), (hW _).mpr (by simpa using hy), by ext; rfl⟩
                  exact this)),
                (c₁ s).cast hlen = c₂ _) →
              (RootedCactus.node W₁ hw₁ c₁).cast (congrArg Nat.succ hab) = RootedCactus.node W₂ hw₂ c₂ := by
            intro a b hab W₁ hw₁ c₁ W₂ hw₂ c₂ hW hc; subst hab
            have hWeq : W₁ = W₂ := by ext x; exact hW x
            subst hWeq; rw [RootedCactus.cast_rfl]; congr 1; funext s; exact hc s rfl
          symm
          refine hcast_node (by omega : p + (g + 1) = k) _ _ _ V h0 ch ?_ ?_
          · intro x; simp only [liftBlockM, V_L, Finset.mem_map, Finset.mem_attach, true_and,
              Subtype.exists, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; convert ha using 1
            · intro hx
              have hxl := hV_le (x.cast (congrArg Nat.succ (by omega : p + (g + 1) = k))) hx
              exact ⟨⟨x.val, by simp only [Fin.val_cast] at hxl; omega⟩, ⟨x.cast (by omega), hx, rfl⟩, by ext; simp⟩
          · intro s hlen
            have hcard_eq : (liftBlockM (g + 1) V_L).card = V.card := by rw [liftBlockM_card, hVL_card]
            have hcast_trans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (X : RootedCactus a),
                (X.cast h1).cast h2 = X.cast (h1.trans h2) := by
              intro a b c h1 h2 X; subst h1; subst h2; rfl
            have hsub_ch : ∀ (u v : Fin V.card) (huv : u = v) (h1 : gapLen V u = gapLen V v),
                (ch u).cast h1 = ch v := by intro u v huv _; subst huv; rfl
            by_cases hs : s.val + 1 < V_L.card
            · rw [dif_pos hs]
              dsimp only [ch_L]
              have hs' : (s.cast (liftBlockM_card (g + 1) V_L)).val + 1 < V_L.card := hs
              rw [dif_pos hs', hcast_trans, hcast_trans]
              exact hsub_ch _ _ (Fin.ext rfl) _
            · rw [dif_neg hs]
              dsimp only [T_R]
              rw [hcast_trans, hcast_trans]
              have hs_last : sLast = s.cast hcard_eq := by ext; have := s.isLt; dsimp [sLast]; omega
              exact hsub_ch _ _ hs_last _
        have haux_cast : ∀ {a b : ℕ} (hab : a = b) (X : RootedCactus a) (f : Fin b → WordFactor J₀ J) (ac : FactorProd J₀ J),
            condNCCactusValAux J₀ n₀ nCell m (X.cast hab) f ac =
              condNCCactusValAux J₀ n₀ nCell m X (fun i => f (i.cast hab)) ac := by
          intro a b hab X f ac; subst hab; rfl
        rw [hnode_eq, haux_cast (by omega : p + (g + 1) + 1 = k + 1) _ w acc, condNCCactusValAux_graftLast, if_pos (Nat.succ_pos g)]
        rfl
      -- Apply IH to `T_R` at `acc' = acc * .elem (w 0)`!
      have hTR_bd : g + 1 ≤ bound := hbd_child V h0 ch rfl g hg
      have hIH := condNCCactusValGap0_rotRight J₀ n₀ nCell m bound hcyc T_R
        (fun U _ _ _ => (Finset.card_le_univ U).trans (by simpa using hTR_bd))
        wR (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩)))
        (fun U h0U _ _ g' hg' => by
          have hlt := gapLen_lt U ⟨U.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0U⟩) Nat.one_pos⟩
          omega)
      -- Now match LHS = `core (node V_L hVL_0 ch_L) wL * condNCCactusValGap0 (rotRight T_R) (wR ∘ finCycPrev) (acc * .elem (w 0))`!
      rw [hRHS_eq, ← hIH]
      change condNCCactusValGap0 J₀ n₀ nCell m
        (match rotRight T_R with
        | RootedCactus.node W h0W chW =>
          RootedCactus.node (W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩)
            (Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos g⟩, h0W, by simp [shiftW]⟩) fun s =>
            if hs0 : s.val = 0 then
              (graftLast V_L hVL_0 hVL_gl_last ch_L (chW (s.cast (Finset.card_map _)))).cast
                (by have hsh := shiftW_gapLen_zero hpg W h0W s hs0; omega)
            else
              (chW (s.cast (Finset.card_map _))).cast
                (shiftW_gapLen_pos hpg W h0W s (Nat.pos_of_ne_zero hs0)).symm)
        w' acc = _
      generalize rotRight T_R = TR'
      cases TR' with | node W h0W chW =>
      let W' := W.map ⟨shiftW hpg, (shiftW_strictMono hpg).injective⟩
      have hW'c : W'.card = W.card := Finset.card_map _
      have h0W' : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈ W' :=
        Finset.mem_map.mpr ⟨⟨0, Nat.succ_pos g⟩, h0W, by simp [shiftW]⟩
      change condNCCactusValGap0 J₀ n₀ nCell m
          (RootedCactus.node W' h0W' fun s =>
            if hs0 : s.val = 0 then
              (graftLast V_L hVL_0 hVL_gl_last ch_L (chW (s.cast hW'c))).cast
                (by dsimp only [W']; have hsh := shiftW_gapLen_zero hpg W h0W s hs0; omega)
            else
              (chW (s.cast hW'c)).cast
                (shiftW_gapLen_pos hpg W h0W s (Nat.pos_of_ne_zero hs0)).symm)
          w' acc =
        condNCCactusCore J₀ n₀ nCell m (RootedCactus.node V_L hVL_0 ch_L) wL *
          condNCCactusValGap0 J₀ n₀ nCell m (RootedCactus.node W h0W chW) (fun i => wR (finCycPrev i))
            (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩)))
      have hgap0_eq : ∀ {m' : ℕ} (U : Finset (Fin (m' + 1))) (h0U : ⟨0, Nat.succ_pos m'⟩ ∈ U)
          (cU : (s : Fin U.card) → RootedCactus (gapLen U s)) (wf : Fin (m' + 1) → WordFactor J₀ J)
          (ac : FactorProd J₀ J),
          condNCCactusValGap0 J₀ n₀ nCell m (RootedCactus.node U h0U cU) wf ac =
            coarseCumulant J₀ m U.card (outerBlockLabels U (fun i => (wf i).oldLabel)) *
              ∏ s : Fin U.card,
                let fR0 : FactorProd J₀ J :=
                  if hs : s.val + 1 < U.card then .elem (wf (outerIdx U ⟨s.val + 1, hs⟩))
                  else .elem (wf ⟨0, Nat.succ_pos m'⟩)
                let fR : FactorProd J₀ J := if s.val = 0 then FactorProd.mul ac fR0 else fR0
                if _hpos : 0 < gapLen U s then
                  condNCCactusValAux J₀ n₀ nCell m (cU s) (gapWord U wf s) fR
                else FactorProd.weight n₀ nCell fR := fun _ _ _ _ _ => rfl
      rw [hgap0_eq, hgap0_eq]
      -- Check `w' (shiftW hpg i) = wR (finCycPrev i)` for ALL `i : Fin (g + 1)`!
      have hw'_shift : ∀ i : Fin (g + 1), w' (shiftW hpg i) = wR (finCycPrev i) := by
        intro i; dsimp only [w', wR, shiftW]
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]; congr 1; ext; simp [finCycPrev, hi0]; omega
        · rw [if_neg hi0]; congr 1; ext; simp [finCycPrev, hi0]; omega
      -- Root cumulant of `W'` equals root cumulant of `W`!
      have hcumW : coarseCumulant J₀ m W'.card (outerBlockLabels W' (fun i => (w' i).oldLabel)) =
          coarseCumulant J₀ m W.card (outerBlockLabels W (fun i => (wR (finCycPrev i)).oldLabel)) := by
        have h1 : ∀ (n : ℕ) (hn : n = W.card) (f : Fin n → Fin J₀),
            (∀ s : Fin n, f s = outerBlockLabels W (fun i => (wR (finCycPrev i)).oldLabel) (s.cast hn)) →
            coarseCumulant J₀ m n f = coarseCumulant J₀ m W.card (outerBlockLabels W (fun i => (wR (finCycPrev i)).oldLabel)) := by
          intro n hn f hf; subst hn; congr 1; funext s; exact hf s
        refine h1 W'.card hW'c _ fun s => ?_
        unfold outerBlockLabels; rw [shiftW_outerIdx]; dsimp only; rw [hw'_shift]
      rw [hcumW]
      -- Split off `s = 0` from BOTH products over `Fin W'.card` and `Fin W.card`!
      let z' : Fin W'.card := ⟨0, Finset.card_pos.mpr ⟨_, h0W'⟩⟩
      let zW : Fin W.card := ⟨0, Finset.card_pos.mpr ⟨_, h0W⟩⟩
      have hz'_cast : z'.cast hW'c = zW := Fin.ext rfl
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z'), ← Finset.mul_prod_erase _ _ (Finset.mem_univ zW)]
      -- Non-zero gaps `s > 0` match identically!
      have hprod_pos : (∏ s ∈ Finset.univ.erase z',
            let fR0 : FactorProd J₀ J :=
              if hs : s.val + 1 < W'.card then .elem (w' (outerIdx W' ⟨s.val + 1, hs⟩))
              else .elem (w' ⟨0, Nat.succ_pos k⟩)
            let fR : FactorProd J₀ J := if s.val = 0 then FactorProd.mul acc fR0 else fR0
            if _hpos : 0 < gapLen W' s then
              condNCCactusValAux J₀ n₀ nCell m
                (if hs0 : s.val = 0 then
                  (graftLast V_L hVL_0 hVL_gl_last ch_L (chW (s.cast hW'c))).cast
                    (by dsimp only [W']; have hsh := shiftW_gapLen_zero hpg W h0W s hs0; omega)
                else
                  (chW (s.cast hW'c)).cast (shiftW_gapLen_pos hpg W h0W s (Nat.pos_of_ne_zero hs0)).symm)
                (gapWord W' w' s) fR
            else FactorProd.weight n₀ nCell fR) =
          ∏ s ∈ Finset.univ.erase zW,
            let fR0 : FactorProd J₀ J :=
              if hs : s.val + 1 < W.card then .elem (wR (finCycPrev (outerIdx W ⟨s.val + 1, hs⟩)))
              else .elem (wR (finCycPrev ⟨0, Nat.succ_pos g⟩))
            let fR : FactorProd J₀ J := if s.val = 0 then FactorProd.mul (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))) fR0 else fR0
            if _hpos : 0 < gapLen W s then
              condNCCactusValAux J₀ n₀ nCell m (chW s) (gapWord W (fun i => wR (finCycPrev i)) s) fR
            else FactorProd.weight n₀ nCell fR := by
        refine Finset.prod_bij (fun s _ => s.cast hW'c) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_erase] at hs ⊢
          exact ⟨fun h => hs.1 (Fin.ext (by simpa [z', zW] using congrArg Fin.val h)), Finset.mem_univ _⟩
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro s hs; refine ⟨s.cast hW'c.symm, ?_, Fin.ext rfl⟩
          rw [Finset.mem_erase] at hs ⊢
          exact ⟨fun h => hs.1 (Fin.ext (by simpa [z', zW] using congrArg Fin.val h)), Finset.mem_univ _⟩
        · intro s hs
          have hsne0 : s.val ≠ 0 := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
          have hspos : 0 < s.val := Nat.pos_of_ne_zero hsne0
          have hgl := shiftW_gapLen_pos hpg W h0W s hspos
          dsimp only
          simp only [Fin.val_cast, if_neg hsne0]
          have hfR_eq : (if hs' : s.val + 1 < W'.card then FactorProd.elem (w' (outerIdx W' ⟨s.val + 1, hs'⟩)) else FactorProd.elem (w' ⟨0, Nat.succ_pos k⟩)) =
              if hs'' : (s.cast hW'c).val + 1 < W.card then FactorProd.elem (wR (finCycPrev (outerIdx W ⟨(s.cast hW'c).val + 1, hs''⟩)))
              else FactorProd.elem (wR (finCycPrev ⟨0, Nat.succ_pos g⟩)) := by
            by_cases h1 : s.val + 1 < W'.card
            · have h1' : (s.cast hW'c).val + 1 < W.card := by simpa [hW'c] using h1
              rw [dif_pos h1, dif_pos h1', shiftW_outerIdx, hw'_shift]; rfl
            · have h1' : ¬ (s.cast hW'c).val + 1 < W.card := by simpa [hW'c] using h1
              rw [dif_neg h1, dif_neg h1']
              have := hw'_shift ⟨0, Nat.succ_pos g⟩
              simpa [shiftW] using congrArg FactorProd.elem this
          rw [hfR_eq]
          by_cases hpos : 0 < gapLen W (s.cast hW'c)
          · have hpos' : 0 < gapLen W' s := by rw [hgl]; exact hpos
            rw [dif_pos hpos', dif_pos hpos, dif_neg hsne0]
            have haux : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
                (f2 : Fin a → WordFactor J₀ J) (ac : FactorProd J₀ J),
                (∀ j : Fin a, f1 (j.cast hab) = f2 j) →
                condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 ac =
                  condNCCactusValAux J₀ n₀ nCell m T0 f2 ac := by
              intro a b hab T0 f1 f2 ac hf; subst hab; congr 1; funext j; exact hf j
            have hgs' : gapStart W' s = p + 1 + gapStart W (s.cast hW'c) := by
              unfold gapStart; rw [shiftW_outerIdx]; unfold shiftW
              have hne : (outerIdx W (s.cast hW'c)).val ≠ 0 := by
                have hlt := outerIdx_strictMono W (show zW < s.cast hW'c from hspos)
                rw [outerIdx_zero_eq_zero W h0W] at hlt
                have : (0 : ℕ) < (outerIdx W (s.cast hW'c)).val := hlt; omega
              rw [if_neg hne]
            refine haux _ _ hgl.symm _ _ _ _ fun j => ?_
            unfold gapWord w' wR; congr 1; ext; simp [finCycPrev, hgs']; omega
          · have hpos' : ¬ 0 < gapLen W' s := by rw [hgl]; exact hpos
            rw [dif_neg hpos', dif_neg hpos]; rfl
      -- Zero gap `z'` matches `core (node V_L hVL_0 ch_L) wL * (zW factor)` via `condNCCactusValAux_graftLast`!
      have hgl0 := shiftW_gapLen_zero hpg W h0W z' rfl
      rw [hz'_cast] at hgl0
      have hpos0' : 0 < gapLen W' z' := by dsimp only [W']; omega
      have hgs0' : gapStart W' z' = 0 := by
        unfold gapStart; rw [outerIdx_zero_eq_zero W' h0W']
      have hgs0W : gapStart W zW = 0 := by
        unfold gapStart; rw [outerIdx_zero_eq_zero W h0W]
      have hfR0_eq : (if hs' : z'.val + 1 < W'.card then FactorProd.elem (w' (outerIdx W' ⟨z'.val + 1, hs'⟩)) else FactorProd.elem (w' ⟨0, Nat.succ_pos k⟩)) =
          if hs'' : zW.val + 1 < W.card then FactorProd.elem (wR (finCycPrev (outerIdx W ⟨zW.val + 1, hs''⟩)))
          else FactorProd.elem (wR (finCycPrev ⟨0, Nat.succ_pos g⟩)) := by
        by_cases h1 : z'.val + 1 < W'.card
        · have h1' : zW.val + 1 < W.card := by simpa [z', zW, hW'c] using h1
          rw [dif_pos h1, dif_pos h1', shiftW_outerIdx, hw'_shift]; rfl
        · have h1' : ¬ zW.val + 1 < W.card := by simpa [z', zW, hW'c] using h1
          rw [dif_neg h1, dif_neg h1']
          have := hw'_shift ⟨0, Nat.succ_pos g⟩
          simpa [shiftW] using congrArg FactorProd.elem this
      let fR0_L : FactorProd J₀ J :=
        if hs : z'.val + 1 < W'.card then .elem (w' (outerIdx W' ⟨z'.val + 1, hs⟩))
        else .elem (w' ⟨0, Nat.succ_pos k⟩)
      let fR_L : FactorProd J₀ J := if z'.val = 0 then FactorProd.mul acc fR0_L else fR0_L
      let fR0_R : FactorProd J₀ J :=
        if hs : zW.val + 1 < W.card then .elem (wR (finCycPrev (outerIdx W ⟨zW.val + 1, hs⟩)))
        else .elem (wR (finCycPrev ⟨0, Nat.succ_pos g⟩))
      let fR_R : FactorProd J₀ J :=
        if zW.val = 0 then FactorProd.mul (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))) fR0_R else fR0_R
      have hgap0_eq :
          (if _hpos : 0 < gapLen W' z' then
            condNCCactusValAux J₀ n₀ nCell m
              (if hs0 : z'.val = 0 then
                (graftLast V_L hVL_0 hVL_gl_last ch_L (chW (z'.cast hW'c))).cast
                  (by have := shiftW_gapLen_zero hpg W h0W z' hs0; omega)
              else
                (chW (z'.cast hW'c)).cast (shiftW_gapLen_pos hpg W h0W z' (Nat.pos_of_ne_zero hs0)).symm)
              (gapWord W' w' z') fR_L
          else FactorProd.weight n₀ nCell fR_L) =
          condNCCactusCore J₀ n₀ nCell m (RootedCactus.node V_L hVL_0 ch_L) wL *
            (if _hpos : 0 < gapLen W zW then
              condNCCactusValAux J₀ n₀ nCell m (chW zW) (gapWord W (fun i => wR (finCycPrev i)) zW) fR_R
            else FactorProd.weight n₀ nCell fR_R) := by
        dsimp only [fR_L, fR0_L, fR_R, fR0_R]
        rw [if_pos rfl, if_pos rfl, dif_pos hpos0', dif_pos rfl, hfR0_eq]
        have haux : ∀ (a b : ℕ) (hab : a = b) (T0 : RootedCactus a) (f1 : Fin b → WordFactor J₀ J)
            (f2 : Fin a → WordFactor J₀ J) (ac : FactorProd J₀ J),
            (∀ j : Fin a, f1 (j.cast hab) = f2 j) →
            condNCCactusValAux J₀ n₀ nCell m (T0.cast hab) f1 ac =
              condNCCactusValAux J₀ n₀ nCell m T0 f2 ac := by
          intro a b hab T0 f1 f2 ac hf; subst hab; congr 1; funext j; exact hf j
        rw [haux _ _ (by dsimp only [W']; have := shiftW_gapLen_zero hpg W h0W z' rfl; omega)
          (graftLast V_L hVL_0 hVL_gl_last ch_L (chW (z'.cast hW'c)))
          (gapWord W' w' z') (fun j => w ⟨j.val, by have := gapLen_lt W (z'.cast hW'c); omega⟩) _ (fun j => by
            unfold gapWord w'; congr 1; ext; simp [finCycPrev, hgs0'])]
        rw [condNCCactusValAux_graftLast]
        congr 1
        · have hsub_z : ∀ (u v : Fin W.card) (huv : u = v) (hu0 : gapStart W u = 0) (fR0 : FactorProd J₀ J),
              (if 0 < gapLen W u then
                condNCCactusValAux J₀ n₀ nCell m (chW u) (fun j => w ⟨p + 1 + j.val, by have := gapLen_lt W u; omega⟩)
                  (FactorProd.mul (FactorProd.mul acc fR0) (.elem (w ⟨0, Nat.succ_pos k⟩)))
              else
                FactorProd.weight n₀ nCell (FactorProd.mul (FactorProd.mul acc fR0) (.elem (w ⟨0, Nat.succ_pos k⟩)))) =
              (if 0 < gapLen W v then
                condNCCactusValAux J₀ n₀ nCell m (chW v) (gapWord W (fun i => wR (finCycPrev i)) v)
                  (FactorProd.mul (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))) fR0)
              else
                FactorProd.weight n₀ nCell (FactorProd.mul (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))) fR0)) := by
            intro u v huv hu0 fR0; subst huv
            have hcomm : FactorProd.mul (FactorProd.mul acc fR0) (.elem (w ⟨0, Nat.succ_pos k⟩)) =
                FactorProd.mul (FactorProd.mul acc (.elem (w ⟨0, Nat.succ_pos k⟩))) fR0 := by
              rw [FactorProd.mul_assoc, FactorProd.mul_comm fR0, ← FactorProd.mul_assoc]
            rw [hcomm]
            by_cases hpos : 0 < gapLen W u
            · rw [if_pos hpos, if_pos hpos]; congr 1; funext j
              unfold gapWord wR; congr 1; ext
              simp [finCycPrev, hu0]
            · rw [if_neg hpos, if_neg hpos]
          exact hsub_z (z'.cast hW'c) zW hz'_cast (by rw [hz'_cast]; exact hgs0W) _
      rw [hprod_pos, hgap0_eq]; ring
termination_by k _ _ _ _ _ => k

/-- **Cyclic Invariance of `coarseCumulant`:**
for any cyclically invariant moment table `m : List (Fin J₀) → ℂ`, `coarseCumulant J₀ m k` is
cyclically invariant for EVERY `k : ℕ`! -/
theorem coarseCumulant_cyclic {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a])) :
    ∀ (k : ℕ) (αs : Fin k → Fin J₀),
      coarseCumulant J₀ m k (fun i => αs (finCycPrev i)) = coarseCumulant J₀ m k αs := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => intro αs; simp [coarseCumulant]
    | succ k' =>
      intro αs
      -- `J₀^(k') * coarseCumulant (k' + 1) = normCumulantArray (k' + 1)`!
      have hJ₀ne : (J₀ : ℂ) ^ k' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hJ₀.ne')
      apply mul_left_cancel₀ hJ₀ne
      change normCumulantArray J₀ m (k' + 1) (fun i => αs (finCycPrev i)) =
        normCumulantArray J₀ m (k' + 1) αs
      -- 1. Total moment is cyclically invariant (`ofFn (αs ∘ finCycPrev) = last :: init`, rotate once)!
      have hmom_eq : normMomentArray J₀ m (k' + 1) (fun i => αs (finCycPrev i)) =
          normMomentArray J₀ m (k' + 1) αs := by
        unfold normMomentArray; congr 1
        have hlist : List.ofFn αs = List.ofFn (fun i : Fin k' => αs i.castSucc) ++ [αs ⟨k', Nat.lt_succ_self k'⟩] := by
          simpa [List.concat_eq_append, Fin.last] using List.ofFn_succ' αs
        have hlist' : List.ofFn (fun i : Fin (k' + 1) => αs (finCycPrev i)) =
            αs ⟨k', Nat.lt_succ_self k'⟩ :: List.ofFn (fun i : Fin k' => αs i.castSucc) := by
          rw [List.ofFn_succ]
          refine congrArg₂ List.cons (congrArg αs (Fin.ext (by simp [finCycPrev]))) ?_
          exact congrArg List.ofFn (funext fun i => congrArg αs (Fin.ext (by simp [finCycPrev])))
        rw [hlist', hlist]
        exact hm_cyc (αs ⟨k', Nat.lt_succ_self k'⟩) (List.ofFn fun i : Fin k' => αs i.castSucc)
      -- 2. Split `sum_cactusArrayVal_eq_normMomentArray` into `singleBlockCactus k'` + proper cacti!
      have hsum1 := sum_cactusArrayVal_eq_normMomentArray J₀ m (k' + 1) (Nat.succ_pos k') (fun i => αs (finCycPrev i))
      have hsum2 := sum_cactusArrayVal_eq_normMomentArray J₀ m (k' + 1) (Nat.succ_pos k') αs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (singleBlockCactus k')), cactusArrayVal_singleBlock] at hsum1 hsum2
      -- 3. `rotRight (singleBlockCactus k') = singleBlockCactus k'`, so `rotRight` bijects on `univ.erase (singleBlockCactus k')`!
      have hrot_single : rotRight (singleBlockCactus k') = singleBlockCactus k' := by
        rw [singleBlockCactus]
        have hgl0 : gapLen (Finset.univ : Finset (Fin (k' + 1)))
            ⟨(Finset.univ : Finset (Fin (k' + 1))).card - 1,
              Nat.sub_lt (Finset.card_pos.mpr ⟨⟨0, Nat.succ_pos k'⟩, Finset.mem_univ _⟩) Nat.one_pos⟩ = 0 :=
          gapLen_univ _
        rw [rotRight_eq_case0 _ _ _ hgl0]
        unfold rotRightCase0
        dsimp only
        have hU : (Finset.univ : Finset (Fin (k' + 1))).map ⟨finCycNext, finCycNext_injective⟩ = Finset.univ := by
          ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Function.Embedding.coeFn_mk]
          exact ⟨finCycPrev x, finCycNext_finCycPrev x⟩
        have haux : ∀ (U : Finset (Fin (k' + 1))) (hU' : U = Finset.univ)
            (hu : ⟨0, Nat.succ_pos k'⟩ ∈ U) (cu : ∀ s : Fin U.card, RootedCactus (gapLen U s)),
            RootedCactus.node U hu cu = RootedCactus.node Finset.univ (Finset.mem_univ _)
              (fun s => cast (by rw [gapLen_univ s]) RootedCactus.empty) := by
          intro U hU' hu cu; subst hU'; congr 1; funext s
          have h0 : gapLen Finset.univ s = 0 := gapLen_univ s
          have h1 : ∀ (n : ℕ) (hn : n = 0) (x y : RootedCactus n), x = y := by
            intro n hn x y; subst hn; cases x; cases y; rfl
          exact h1 (gapLen Finset.univ s) h0 _ _
        exact haux _ hU _ _
      -- 4. On every proper cactus `T ≠ singleBlockCactus k'`, `cactusArrayVal (rotRight T) (αs ∘ finCycPrev) = cactusArrayVal T αs`!
      have hproper : ∀ T ∈ Finset.univ.erase (singleBlockCactus k'),
          cactusArrayVal J₀ m (rotRight T) (fun i => αs (finCycPrev i)) = cactusArrayVal J₀ m T αs := by
        intro T hT
        have hTne : T ≠ singleBlockCactus k' := (Finset.mem_erase.mp hT).1
        have hV_lt : ∀ (V : Finset (Fin (k' + 1))) (h0) (ch), T = RootedCactus.node V h0 ch → V.card ≤ k' := by
          intro V h0 ch hTeq
          have hVne : V ≠ Finset.univ := by
            intro hVuniv; apply hTne; rw [hTeq]; subst hVuniv
            unfold singleBlockCactus; congr 1; funext s
            have h0' : gapLen Finset.univ s = 0 := gapLen_univ s
            have h1 : ∀ (n : ℕ) (hn : n = 0) (x y : RootedCactus n), x = y := by
              intro n hn x y; subst hn; cases x; cases y; rfl
            exact h1 (gapLen Finset.univ s) h0' _ _
          have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hVne)
          simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
        have hch_lt : ∀ (V : Finset (Fin (k' + 1))) (h0) (ch), T = RootedCactus.node V h0 ch →
            ∀ g, gapLen V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩ = g + 1 →
            g + 1 ≤ k' := by
          intro V h0 ch _ g hg
          have hlt := gapLen_lt V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩
          omega
        -- Apply `condNCCactusValGap0_rotRight` with `J = 1`, `n₀ = 1`, `nCell = 0`, `bound = k'`, `acc = .one`!
        have hrot_val := condNCCactusValGap0_rotRight J₀ (J := 1) 1 (fun _ => 0) m k'
          (fun r hr => ih r (by omega)) T hV_lt (fun i => WordFactor.old (αs i)) .one hch_lt
        rw [condNCCactusValGap0_one] at hrot_val
        have h1 := condNCCactusVal_allOld J₀ (J := 1) 1 (fun _ => 0) m (Nat.succ_pos k') (rotRight T) (fun i => αs (finCycPrev i))
        have h2 := condNCCactusVal_allOld J₀ (J := 1) 1 (fun _ => 0) m (Nat.succ_pos k') T αs
        rw [← h1, ← h2]
        exact congrArg ((J₀ : ℂ) ^ k' * ·) hrot_val
      have hproper_sum : (∑ T ∈ Finset.univ.erase (singleBlockCactus k'),
            cactusArrayVal J₀ m T (fun i => αs (finCycPrev i))) =
          ∑ T ∈ Finset.univ.erase (singleBlockCactus k'), cactusArrayVal J₀ m T αs := by
        symm
        refine Finset.sum_bij (fun T _ => rotRight T) ?_ ?_ ?_ (fun T hT => (hproper T hT).symm)
        · intro T hT
          rw [Finset.mem_erase] at hT ⊢
          exact ⟨fun h => hT.1 (rotRight_injective k' (h.trans hrot_single.symm)), Finset.mem_univ _⟩
        · intro a _ b _ h; exact rotRight_injective k' h
        · intro T' hT'
          obtain ⟨T, rfl⟩ := (rotRight_bijective k').2 T'
          refine ⟨T, ?_, rfl⟩
          rw [Finset.mem_erase] at hT' ⊢
          exact ⟨fun h => hT'.1 (by rw [h, hrot_single]), Finset.mem_univ _⟩
      -- Subtract the equal proper-cactus sums from the equal total moments!
      have hsub : normCumulantArray J₀ m (k' + 1) (fun i => αs (finCycPrev i)) +
            ∑ T ∈ Finset.univ.erase (singleBlockCactus k'), cactusArrayVal J₀ m T (fun i => αs (finCycPrev i)) =
          normCumulantArray J₀ m (k' + 1) αs +
            ∑ T ∈ Finset.univ.erase (singleBlockCactus k'), cactusArrayVal J₀ m T αs :=
        hsum1.trans (hmom_eq.trans hsum2.symm)
      rw [hproper_sum] at hsub
      exact add_right_cancel hsub

/-- **Cyclic Invariance of `condNCMoment`:**
for any cyclically invariant `m`, `condNCMoment (a :: l) = condNCMoment (l ++ [a])`! -/
theorem condNCMoment_cyclic_step {J₀ J : ℕ} (hJ₀ : 0 < J₀) (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (a : WordFactor J₀ J) (l : List (WordFactor J₀ J)) :
    condNCMoment J₀ n₀ nCell m (l ++ [a]) = condNCMoment J₀ n₀ nCell m (a :: l) := by
  let k := l.length
  let w : List (WordFactor J₀ J) := l ++ [a]
  let w' : List (WordFactor J₀ J) := a :: l
  have hw_len : w.length = k + 1 := by simp [w, k]
  have hw'_len : w'.length = k + 1 := rfl
  let wfn : Fin (k + 1) → WordFactor J₀ J := fun i => w.get (i.cast hw_len.symm)
  let w'fn : Fin (k + 1) → WordFactor J₀ J := fun i => w'.get (i.cast hw'_len.symm)
  have hw'_eq : w'fn = fun i => wfn (finCycPrev i) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [w'fn, w', wfn, w, finCycPrev, Fin.val_zero, ↓reduceIte, List.get_eq_getElem,
        Fin.val_cast, List.getElem_cons_zero]
      rw [List.getElem_append_right (by omega)]; simp [k]
    · simp only [w'fn, w', wfn, w, finCycPrev, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, List.get_eq_getElem, Fin.val_cast, List.getElem_cons_succ]
      rw [List.getElem_append_left i'.isLt]
  have hcast_sum : ∀ {n : ℕ} (hn : n = k + 1) (f : Fin n → WordFactor J₀ J) (g : Fin (k + 1) → WordFactor J₀ J),
      (∀ i : Fin n, f i = g (i.cast hn)) →
      (∑ T : RootedCactus n, condNCCactusVal J₀ n₀ nCell m T f) =
      ∑ T : RootedCactus (k + 1), condNCCactusVal J₀ n₀ nCell m T g := by
    intro n hn f g hfg; subst hn; congr 1; funext T; congr 1; funext i; exact hfg i
  unfold condNCMoment
  change (∑ T : RootedCactus w.length, condNCCactusVal J₀ n₀ nCell m T (fun i => w.get i)) =
    ∑ T : RootedCactus w'.length, condNCCactusVal J₀ n₀ nCell m T (fun i => w'.get i)
  rw [hcast_sum hw_len (fun i => w.get i) wfn (fun _ => rfl),
    hcast_sum hw'_len (fun i => w'.get i) w'fn (fun _ => rfl), hw'_eq]
  refine Finset.sum_bij (fun T _ => rotRight T) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => rotRight_injective k h)
    (fun T' _ => let ⟨T, hT⟩ := (rotRight_bijective k).2 T'; ⟨T, Finset.mem_univ _, hT⟩)
    (fun T _ => ?_)
  have hrot := condNCCactusValGap0_rotRight J₀ n₀ nCell m (k + 1)
    (fun r _ => coarseCumulant_cyclic hJ₀ m hm_cyc r) T
    (fun V _ _ _ => by simpa using Finset.card_le_univ V) wfn .one
    (fun V h0 _ _ g hg => by
      have hlt := gapLen_lt V ⟨V.card - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨_, h0⟩) Nat.one_pos⟩; omega)
  rw [condNCCactusValGap0_one] at hrot
  exact hrot.symm

theorem condNCMoment_cyclic_append {J₀ J : ℕ} (hJ₀ : 0 < J₀) (n₀ : ℕ) (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (l₁ l₂ : List (WordFactor J₀ J)) :
    condNCMoment J₀ n₀ nCell m (l₁ ++ l₂) = condNCMoment J₀ n₀ nCell m (l₂ ++ l₁) := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a rest ih =>
    calc condNCMoment J₀ n₀ nCell m ((a :: rest) ++ l₂)
        = condNCMoment J₀ n₀ nCell m (a :: (rest ++ l₂)) := rfl
      _ = condNCMoment J₀ n₀ nCell m ((rest ++ l₂) ++ [a]) := (condNCMoment_cyclic_step hJ₀ n₀ nCell m hm_cyc a _).symm
      _ = condNCMoment J₀ n₀ nCell m (rest ++ (l₂ ++ [a])) := by rw [List.append_assoc]
      _ = condNCMoment J₀ n₀ nCell m ((l₂ ++ [a]) ++ rest) := ih (l₂ ++ [a])
      _ = condNCMoment J₀ n₀ nCell m (l₂ ++ (a :: rest)) := by simp [List.append_assoc]

/-- **M4B.3 §5 Step A Main Theorem:**
For EVERY `J₀ > 0`, EVERY `n₀`, EVERY cell occupancy `nCell`, EVERY cyclically invariant coarse
moment table `m : List (Fin J₀) → ℂ`, and EVERY nonempty word `w : List (WordFactor J₀ J)` of ANY
length `k ≥ 1`, the M4B.2 rescaled geodesic mean equals the explicit conditional noncrossing lift
`condNCMoment`! -/
theorem rescaledGeodesicMean_eq_condNCMoment {J₀ J : ℕ} (hJ₀ : 0 < J₀) (n₀ : ℕ)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a])) :
    ∀ (k jc : ℕ) (w : List (WordFactor J₀ J)),
      w.length = k → jointCount w = jc → w ≠ [] →
      rescaledGeodesicMean n₀ nCell (coarseCondMoment J₀ m) w =
        condNCMoment J₀ n₀ nCell m w := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro jc
    induction jc using Nat.strong_induction_on with
    | h jc ihjc =>
      intro w hlen hjc hne
      cases hs : splitFirstJoint w with
      | none =>
        rw [rescaledGeodesicMean_of_none _ _ _ hs, condNCMoment_allOld hJ₀ n₀ nCell m hne hs]
      | some triple =>
        rcases triple with ⟨pre, u, post⟩
        let rest := post ++ pre.map WordFactor.old
        have hw_eq := splitFirstJoint_some hs
        have hlen_rest : (WordFactor.old u.1 :: rest).length = k := by
          rw [hw_eq] at hlen; simp [rest] at hlen ⊢; omega
        have hjc_rest : jointCount (WordFactor.old u.1 :: rest) < jc := by
          rw [hw_eq, jointCount_append, jointCount_map_old, zero_add] at hjc
          simp only [jointCount, rest, jointCount_append, jointCount_map_old, add_zero] at hjc ⊢
          omega
        -- Rotate `w = pre.map old ++ (joint u :: post)` to `joint u :: rest`!
        have hcyc_w : condNCMoment J₀ n₀ nCell m w =
            condNCMoment J₀ n₀ nCell m (WordFactor.joint u :: rest) := by
          rw [hw_eq, condNCMoment_cyclic_append hJ₀ n₀ nCell m hm_cyc]
          rfl
        rw [rescaledGeodesicMean_of_some _ _ _ hs, hcyc_w, condNCMoment_joint_cons]
        congr 1
        · congr 1
          exact ihjc (jointCount (WordFactor.old u.1 :: rest)) hjc_rest
            (WordFactor.old u.1 :: rest) hlen_rest rfl (List.cons_ne_nil _ _)
        · refine Finset.sum_congr rfl fun p _ => ?_
          cases hgp : rest.get p with
          | old _ => rfl
          | joint v =>
            dsimp only
            by_cases hv : v.1 = u.1
            · rw [if_pos hv, if_pos hv]
              have h1_lt : (WordFactor.joint u :: rest.take p.val).length < k := by
                have hp : p.val < rest.length := p.isLt
                simp only [List.length_cons, List.length_take] at hlen_rest ⊢; omega
              have h2_lt : (WordFactor.old u.1 :: rest.drop (p.val + 1)).length < k := by
                have hp : p.val < rest.length := p.isLt
                simp only [List.length_cons, List.length_drop] at hlen_rest ⊢; omega
              have h3_lt : (WordFactor.joint v :: rest.drop (p.val + 1)).length < k := by
                have hp : p.val < rest.length := p.isLt
                simp only [List.length_cons, List.length_drop] at hlen_rest ⊢; omega
              have hL := ihk _ h1_lt _ _ rfl rfl (List.cons_ne_nil _ _)
              have hRo := ihk _ h2_lt _ _ rfl rfl (List.cons_ne_nil _ _)
              have hRj := ihk _ h3_lt _ _ rfl rfl (List.cons_ne_nil _ _)
              rw [hL, hRo, hRj]
            · rw [if_neg hv, if_neg hv]

/-- Direct form for `geodesicWordMean`:
`(J₀ : ℂ) * geodesicWordMean n₀ nCell m w = condNCMoment J₀ n₀ nCell m w`! -/
theorem geodesicWordMean_mul_J0_eq_condNCMoment {J₀ J : ℕ} (hJ₀ : 0 < J₀) (n₀ : ℕ)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    {w : List (WordFactor J₀ J)} (hne : w ≠ []) :
    (J₀ : ℂ) * geodesicWordMean n₀ nCell m w = condNCMoment J₀ n₀ nCell m w := by
  rw [← rescaledGeodesicMean_eq n₀ nCell m w.length (jointCount w) w rfl rfl]
  exact rescaledGeodesicMean_eq_condNCMoment hJ₀ n₀ nCell m hm_cyc w.length (jointCount w) w rfl rfl hne

end GeodesicIdentity

/-! ### Section 3: Cyclic Invariance of `nativeCoarseMoment`, Exact `k ≤ 6` Native Cumulant Identity,
and `J₀`-Independent Projective Chebyshev Decomposition -/

section NativeCumulantExact

/-- Cyclic invariance of `nativeContinuousWordMean` via `cavg_recRef_continuous_limit` and `Matrix.trace_mul_comm`. -/
theorem nativeContinuousWordMean_cyclic {lam : ℝ} (hl : 0 < lam)
    (a : SingleTest lam) (fs : List (SingleTest lam)) :
    nativeContinuousWordMean hl (a :: fs) = nativeContinuousWordMean hl (fs ++ [a]) := by
  let L := cOriginal hl
  have h1 := cavg_recRef_continuous_limit hl L.cfrozen (a :: fs)
  have h2 := cavg_recRef_continuous_limit hl L.cfrozen (fs ++ [a])
  have heq : ∀ j, cavg (fieldWord hl (slot L.cfrozen.toFrozen j) (recRef lam (slot L.cfrozen.toFrozen j)) (a :: fs)) =
      cavg (fieldWord hl (slot L.cfrozen.toFrozen j) (recRef lam (slot L.cfrozen.toFrozen j)) (fs ++ [a])) := by
    intro j
    let R := slot L.cfrozen.toFrozen j
    have hfw_append : ∀ l₁ l₂ : List (SingleTest lam),
        fieldWord hl R (recRef lam R) (l₁ ++ l₂) =
          fieldWord hl R (recRef lam R) l₁ * fieldWord hl R (recRef lam R) l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [fieldWord]
      | cons x xs ih => simp [fieldWord, ih, Matrix.mul_assoc]
    have hcons : fieldWord hl R (recRef lam R) (a :: fs) =
        fieldWord hl R (recRef lam R) [a] * fieldWord hl R (recRef lam R) fs := by
      simpa using hfw_append [a] fs
    rw [hcons, hfw_append fs [a]]
    unfold cavg
    congr 1
    exact Matrix.trace_mul_comm _ _
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Cyclic invariance of `nativeCoarseMoment`: `nativeCoarseMoment (a :: l) = nativeCoarseMoment (l ++ [a])`. -/
theorem nativeCoarseMoment_cyclic {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (a : Fin J₀) (l : List (Fin J₀)) :
    nativeCoarseMoment hl hJ₀ (a :: l) = nativeCoarseMoment hl hJ₀ (l ++ [a]) := by
  have h1 := nativeContinuousWordMean_bump_tendsto hl hJ₀ (a :: l)
  have h2 := nativeContinuousWordMean_bump_tendsto hl hJ₀ (l ++ [a])
  have heq : ∀ n : ℕ,
      nativeContinuousWordMean hl ((a :: l).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) =
      nativeContinuousWordMean hl ((l ++ [a]).map fun α => coarseBump hl hJ₀ α (1 / ((n : ℝ) + 1))) := by
    intro n
    simp only [List.map_cons, List.map_append, List.map_singleton]
    exact nativeContinuousWordMean_cyclic hl _ _
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Every odd-size `RootedCactus` has identically zero `nativeCactusSmoothFn`. -/
theorem nativeCactusSmoothFn_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    ∀ {k : ℕ}, Odd k → ∀ (T : RootedCactus k) (αs : Fin k → Fin J₀) (x : ℝ),
      nativeCactusSmoothFn hl hJ₀ T αs x = 0
  | 0, hk, _, _, _ => absurd hk (by decide)
  | k + 1, hk, RootedCactus.node V h0 children, αs, x => by
    unfold nativeCactusSmoothFn
    by_cases hVodd : Odd V.card
    · -- `nativeQCumulantDensity hl` vanishes identically on `Fin V.card`!
      have h0fn : ∀ y, nativeQCumulantDensity hl y = 0 := fun y => nativeQCumulantDensity_odd_eq_zero hl hVodd y
      simp [h0fn]
    · -- `V.card` is even, and `V.card + ∑ s, gapLen V s = k + 1` is odd, so some `gapLen V s` is odd!
      have hVeven : Even V.card := Nat.not_odd_iff_even.mp hVodd
      have hsum_odd : Odd (∑ s : Fin V.card, gapLen V s) := by
        have htot := card_add_sum_gapLen V h0
        rcases hk with ⟨m, hm⟩
        rcases hVeven with ⟨r, hr⟩
        refine ⟨m - r, ?_⟩; omega
      have hex_odd : ∃ s : Fin V.card, Odd (gapLen V s) := by
        by_contra hall
        push_neg at hall
        have hall_even : ∀ s : Fin V.card, Even (gapLen V s) := fun s => Nat.not_odd_iff_even.mp (hall s)
        have hsum_even : Even (∑ s : Fin V.card, gapLen V s) := by
          have : ∀ (S : Finset (Fin V.card)), (∀ s ∈ S, Even (gapLen V s)) → Even (∑ s ∈ S, gapLen V s) := by
            intro S; induction S using Finset.induction with
            | empty => intro _; exact ⟨0, rfl⟩
            | @insert a S ha ih =>
              intro h
              rw [Finset.sum_insert ha]
              exact (h a (Finset.mem_insert_self _ _)).add (ih fun s hs => h s (Finset.mem_insert_of_mem hs))
          exact this Finset.univ fun s _ => hall_even s
        exact (Nat.not_odd_iff_even.mpr hsum_even) hsum_odd
      obtain ⟨s, hs_odd⟩ := hex_odd
      have hs_pos : 0 < gapLen V s := by rcases hs_odd with ⟨m, hm⟩; omega
      have hs_lt : gapLen V s < k + 1 := gapLen_lt V s
      have hch0 : ∀ y, nativeCactusSmoothFn hl hJ₀ (children s) (gapSubword V αs s) y = 0 :=
        nativeCactusSmoothFn_odd_eq_zero hl hJ₀ hs_odd (children s) (gapSubword V αs s)
      -- At `t = finCycNext s`, `finCycPrev t = s`, so the product over `Fin V.card` vanishes!
      have hprod0 : ∀ (ys : Fin (V.card - 1) → ℝ),
          (∏ t : Fin V.card,
            (if t.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (αs (outerIdx V t)) (if ht : t.val = 0 then x else ys ⟨t.val - 1, by have := t.isLt; omega⟩)) *
            (if 0 < gapLen V (finCycPrev t) then
              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev t)) (gapSubword V αs (finCycPrev t))
                (if ht : t.val = 0 then x else ys ⟨t.val - 1, by have := t.isLt; omega⟩)
            else 1)) = 0 := by
        intro ys
        refine Finset.prod_eq_zero (Finset.mem_univ (finCycNext s)) ?_
        rw [finCycPrev_finCycNext, if_pos hs_pos, hch0, mul_zero]
      simp_rw [hprod0, mul_zero, integral_zero, mul_zero]
termination_by k _ _ _ _ => k

/-- Odd-degree `nativeCactusCellArray` vanishes identically. -/
theorem nativeCactusCellArray_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : Odd k) (T : RootedCactus k) (αs : Fin k → Fin J₀) :
    nativeCactusCellArray hl hJ₀ T αs = 0 := by
  have hkpos : 0 < k := by rcases hk with ⟨m, hm⟩; omega
  rw [nativeCactusCellArray_eq_cellProbAvg hl hJ₀ hkpos T αs]
  have h0 : nativeCactusSmoothFn hl hJ₀ T αs = fun _ => 0 :=
    funext (nativeCactusSmoothFn_odd_eq_zero hl hJ₀ hk T αs)
  rw [h0, cellProbAvg_const, Complex.ofReal_zero]

/-- Odd-degree `nativeCumulantCellAvg` vanishes identically. -/
theorem nativeCumulantCellAvg_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : Odd k) (αs : Fin k → Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ k αs = 0 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k' =>
    rw [← nativeCactusCellArray_singleBlock hl hJ₀ k' αs]
    exact nativeCactusCellArray_odd_eq_zero hl hJ₀ hk (singleBlockCactus k') αs

/-- Odd-degree `normMomentArray` of `nativeCoarseMoment` vanishes identically. -/
theorem normMomentArray_native_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : Odd k) (αs : Fin k → Fin J₀) :
    normMomentArray J₀ (nativeCoarseMoment hl hJ₀) k αs = 0 := by
  rw [← sum_nativeCactusCellArray_eq_normMomentArray hl hJ₀ αs]
  exact Finset.sum_eq_zero fun T _ => nativeCactusCellArray_odd_eq_zero hl hJ₀ hk T αs

/-- Odd-degree `normCumulantArray` and `cactusArrayVal` of `nativeCoarseMoment` vanish identically! -/
theorem normCumulantArray_and_cactusArrayVal_native_odd {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    ∀ (k : ℕ) (hk : Odd k),
      (∀ (T : RootedCactus k) (αs : Fin k → Fin J₀),
        T ≠ (singleBlockCactus (k - 1)).cast (by rcases hk with ⟨m, hm⟩; omega) →
          cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs = 0) ∧
      (∀ (αs : Fin k → Fin J₀), normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact absurd hk (by decide)
    | succ k' =>
      have hproper : ∀ (T : RootedCactus (k' + 1)) (αs : Fin (k' + 1) → Fin J₀),
          T ≠ singleBlockCactus k' → cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs = 0 := by
        intro T αs hTne
        cases T with | node V h0 children =>
        have hVne : V ≠ Finset.univ := by
          intro hVu; apply hTne; subst hVu; unfold singleBlockCactus; congr 1; funext s
          have h0' := gapLen_univ s
          have h1 : ∀ (n : ℕ) (hn : n = 0) (x y : RootedCactus n), x = y := by
            intro n hn x y; subst hn; cases x; cases y; rfl
          exact h1 _ h0' _ _
        have hVlt : V.card < k' + 1 := by
          have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hVne); simpa using this
        rw [cactusArrayVal]
        by_cases hVodd : Odd V.card
        · rw [(ih V.card hVlt hVodd).2, zero_mul]
        · have hVeven : Even V.card := Nat.not_odd_iff_even.mp hVodd
          have hsum_odd : Odd (∑ s : Fin V.card, gapLen V s) := by
            have htot := card_add_sum_gapLen V h0
            rcases hk with ⟨m, hm⟩; rcases hVeven with ⟨r, hr⟩; exact ⟨m - r, by omega⟩
          have hex_odd : ∃ s : Fin V.card, Odd (gapLen V s) := by
            by_contra hall; push_neg at hall
            have hall_even : ∀ s : Fin V.card, Even (gapLen V s) := fun s => Nat.not_odd_iff_even.mp (hall s)
            have hsum_even : Even (∑ s : Fin V.card, gapLen V s) := by
              have : ∀ (S : Finset (Fin V.card)), (∀ s ∈ S, Even (gapLen V s)) → Even (∑ s ∈ S, gapLen V s) := by
                intro S; induction S using Finset.induction with
                | empty => intro _; exact ⟨0, rfl⟩
                | @insert a S ha ihS =>
                  intro h; rw [Finset.sum_insert ha]
                  exact (h a (Finset.mem_insert_self _ _)).add (ihS fun s hs => h s (Finset.mem_insert_of_mem hs))
              exact this Finset.univ fun s _ => hall_even s
            exact (Nat.not_odd_iff_even.mpr hsum_even) hsum_odd
          obtain ⟨s, hs_odd⟩ := hex_odd
          have hs_pos : 0 < gapLen V s := by rcases hs_odd with ⟨m, hm⟩; omega
          have hs_lt : gapLen V s < k' + 1 := gapLen_lt V s
          have hch_zero : cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s) (gapSubword V αs s) = 0 := by
            by_cases hsingle : children s = (singleBlockCactus (gapLen V s - 1)).cast (by omega)
            · have haux : ∀ {a : ℕ} (ha : 0 < a) (T0 : RootedCactus a) (β : Fin a → Fin J₀),
                  Odd a → a < k' + 1 → T0 = (singleBlockCactus (a - 1)).cast (by omega) →
                  cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T0 β = 0 := by
                intro a ha T0 β ha_odd ha_lt hT0
                cases a with
                | zero => omega
                | succ a' =>
                  rw [hT0]; simp only [RootedCactus.cast_rfl, cactusArrayVal_singleBlock]
                  exact (ih (a' + 1) ha_lt ha_odd).2 β
              exact haux hs_pos (children s) (gapSubword V αs s) hs_odd hs_lt hsingle
            · have haux : ∀ {a : ℕ} (ha : 0 < a) (T0 : RootedCactus a) (β : Fin a → Fin J₀),
                  Odd a → a < k' + 1 → T0 ≠ (singleBlockCactus (a - 1)).cast (by omega) →
                  cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T0 β = 0 := by
                intro a ha T0 β ha_odd ha_lt hT0
                cases a with
                | zero => omega
                | succ a' =>
                  exact (ih (a' + 1) ha_lt ha_odd).1 T0 β (by simpa [RootedCactus.cast] using hT0)
              exact haux hs_pos (children s) (gapSubword V αs s) hs_odd hs_lt hsingle
          have hprod0 : (∏ t : Fin V.card,
              if hpos : 0 < gapLen V t then
                normEqFactor J₀ αs (gapLeftIdx V t hpos) (gapRightIdx (Nat.succ_pos k') V t) *
                  cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children t) (gapSubword V αs t)
              else 1) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
            rw [dif_pos hs_pos, hch_zero, mul_zero]
          rw [hprod0, mul_zero]
      refine ⟨fun T αs hne => hproper T αs (by simpa [RootedCactus.cast] using hne), fun αs => ?_⟩
      have hsum := sum_cactusArrayVal_eq_normMomentArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) (Nat.succ_pos k') αs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (singleBlockCactus k')), cactusArrayVal_singleBlock,
        normMomentArray_native_odd_eq_zero hl hJ₀ hk αs] at hsum
      have hrest0 : (∑ T ∈ Finset.univ.erase (singleBlockCactus k'),
          cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs) = 0 :=
        Finset.sum_eq_zero fun T hT => hproper T αs (Finset.mem_erase.mp hT).1
      rw [hrest0, add_zero] at hsum
      exact hsum

theorem cactusArrayVal_native_odd_eq_zero {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : Odd k) (T : RootedCactus k) (αs : Fin k → Fin J₀) :
    cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs = 0 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k' =>
    by_cases h : T = singleBlockCactus k'
    · rw [h, cactusArrayVal_singleBlock]
      exact (normCumulantArray_and_cactusArrayVal_native_odd hl hJ₀ (k' + 1) hk).2 αs
    · exact (normCumulantArray_and_cactusArrayVal_native_odd hl hJ₀ (k' + 1) hk).1 T αs
        (by simpa [RootedCactus.cast] using h)

/-- Helper: `cellPiAvg hl hJ₀ β (fun _ => c) = c`. -/
theorem cellPiAvg_const {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {r : ℕ} (β : Fin r → Fin J₀) (c : ℝ) :
    cellPiAvg hl hJ₀ β (fun _ => c) = c := by
  unfold cellPiAvg
  rw [integral_mul_const, MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [integral_coarseCellInd hl hJ₀]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hne : ((J₀ : ℝ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_pos.mpr hJ₀).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Helper: `cellPiAvg` on a 1-coordinate function `fun xs => f (xs t₀)` equals `cellProbAvg (β t₀) f`. -/
theorem cellPiAvg_single_coord {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {r : ℕ} (β : Fin r → Fin J₀) (t₀ : Fin r) (f : ℝ → ℝ) :
    cellPiAvg hl hJ₀ β (fun xs => f (xs t₀)) = cellProbAvg hl hJ₀ (β t₀) f := by
  unfold cellPiAvg cellProbAvg
  have hrew : (fun xs : Fin r → ℝ => (∏ i : Fin r, coarseCellInd hl hJ₀ (β i) (xs i)) * f (xs t₀)) =
      fun xs : Fin r → ℝ => ∏ i : Fin r, (if i = t₀ then coarseCellInd hl hJ₀ (β i) (xs i) * f (xs i)
        else coarseCellInd hl hJ₀ (β i) (xs i)) := by
    funext xs
    rw [← Finset.mul_prod_erase _ (fun i => coarseCellInd hl hJ₀ (β i) (xs i)) (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase _ (fun i => if i = t₀ then coarseCellInd hl hJ₀ (β i) (xs i) * f (xs i)
        else coarseCellInd hl hJ₀ (β i) (xs i)) (Finset.mem_univ t₀),
      if_pos rfl]
    have hprod_eq : (∏ i ∈ Finset.univ.erase t₀,
        if i = t₀ then coarseCellInd hl hJ₀ (β i) (xs i) * f (xs i) else coarseCellInd hl hJ₀ (β i) (xs i)) =
        ∏ i ∈ Finset.univ.erase t₀, coarseCellInd hl hJ₀ (β i) (xs i) :=
      Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
    rw [hprod_eq]; ring
  rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (i : Fin r) (x : ℝ) => if i = t₀ then coarseCellInd hl hJ₀ (β i) x * f x else coarseCellInd hl hJ₀ (β i) x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
  simp only [↓reduceIte]
  have hprod_rest : (∏ i ∈ Finset.univ.erase t₀,
      ∫ x, (if i = t₀ then coarseCellInd hl hJ₀ (β i) x * f x else coarseCellInd hl hJ₀ (β i) x) ∂(qLaw hl : Measure ℝ)) =
      ((J₀ : ℝ)⁻¹) ^ (r - 1) := by
    have hcongr : (∏ i ∈ Finset.univ.erase t₀,
        ∫ x, (if i = t₀ then coarseCellInd hl hJ₀ (β i) x * f x else coarseCellInd hl hJ₀ (β i) x) ∂(qLaw hl : Measure ℝ)) =
        ∏ _i ∈ Finset.univ.erase t₀, (J₀ : ℝ)⁻¹ :=
      Finset.prod_congr rfl fun i hi => by
        simp only [if_neg (Finset.mem_erase.mp hi).1, integral_coarseCellInd hl hJ₀]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ, Fintype.card_fin]
  rw [hprod_rest]
  have hrpos : 0 < r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 t₀)
  have hpow : (J₀ : ℝ) ^ r = (J₀ : ℝ) * (J₀ : ℝ) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hrpos]
  have hne : ((J₀ : ℝ) ^ (r - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_pos.mpr hJ₀).ne'
  rw [hpow, inv_pow]
  calc (J₀ : ℝ) * (J₀ : ℝ) ^ (r - 1) * ((∫ x, coarseCellInd hl hJ₀ (β t₀) x * f x ∂(qLaw hl : Measure ℝ)) * ((J₀ : ℝ) ^ (r - 1))⁻¹)
      = ((J₀ : ℝ) ^ (r - 1) * ((J₀ : ℝ) ^ (r - 1))⁻¹) * ((J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ (β t₀) x * f x ∂(qLaw hl : Measure ℝ)) := by ring
    _ = (J₀ : ℝ) * ∫ x, coarseCellInd hl hJ₀ (β t₀) x * f x ∂(qLaw hl : Measure ℝ) := by rw [mul_inv_cancel₀ hne, one_mul]

/-- Exact pair normalization: `nativeCumulantCellAvg hl hJ₀ 2 αs = 1`! -/
theorem nativeCumulantCellAvg_two_eq_one {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (αs : Fin 2 → Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ 2 αs = 1 := by
  unfold nativeCumulantCellAvg
  rw [if_neg (by decide)]
  norm_cast
  have hae : ∀ᵐ xs : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 => (qLaw hl : Measure ℝ)),
      nativeQCumulantDensity hl xs * ∏ i : Fin 2, coarseCellInd hl hJ₀ (αs i) (xs i) =
      (∏ i : Fin 2, coarseCellInd hl hJ₀ (αs i) (xs i)) * 1 := by
    filter_upwards [qLaw_pi_ae_mem_Icc hl 2] with xs hxs
    have hxs_eq : xs = ![xs 0, xs 1] := by funext i; fin_cases i <;> rfl
    rw [hxs_eq, nativeQCumulantDensity_two_eq_one hl (hxs 0) (hxs 1), ← hxs_eq, one_mul, mul_one]
  rw [integral_congr_ae hae]
  simpa [cellPiAvg, Nat.cast_pow] using cellPiAvg_const hl hJ₀ αs 1

/-- Exact `nativeCactusSmoothFn` on `singleBlockCactus 1` (`k = 2`): identically `1` on `[-a, a]`! -/
theorem nativeCactusSmoothFn_singleBlock_two_eq_one {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (αs : Fin 2 → Fin J₀) {x : ℝ} (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    nativeCactusSmoothFn hl hJ₀ (singleBlockCactus 1) αs x = 1 := by
  rw [singleBlockCactus, nativeCactusSmoothFn]
  dsimp only
  have hpref1 : (∏ s : Fin (Finset.univ : Finset (Fin 2)).card,
      if hpos : 0 < gapLen (Finset.univ : Finset (Fin 2)) s then
        if αs (gapLeftIdx Finset.univ s hpos) = αs (gapRightIdx (Nat.succ_pos 1) Finset.univ s) then (J₀ : ℝ) else 0
      else 1) = 1 := Finset.prod_eq_one fun s _ => by simp [gapLen_univ]
  rw [hpref1, one_mul]
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  have haux : ∀ (n : ℕ) (hn : n = 2) (f : Fin n → Fin J₀),
      (∀ i : Fin n, f i = αs (i.cast hn)) →
      (J₀ : ℝ) ^ (n - 1) *
        ∫ ys : Fin (n - 1) → ℝ,
          nativeQCumulantDensity hl (fun s : Fin n => if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩) *
            ∏ s : Fin n,
              (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (f s) (if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩)) * 1
          ∂(Measure.pi fun _ : Fin (n - 1) => (qLaw hl : Measure ℝ)) = 1 := by
    intro n hn f hf; subst hn
    have hfeq : f 1 = αs 1 := hf 1
    have hae : ∀ᵐ ys : Fin 1 → ℝ ∂(Measure.pi fun _ : Fin 1 => (qLaw hl : Measure ℝ)),
        nativeQCumulantDensity hl (fun s : Fin 2 => if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩) *
          (∏ s : Fin 2, (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (f s) (if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩)) * 1) =
        (∏ i : Fin 1, coarseCellInd hl hJ₀ (αs 1) (ys i)) * 1 := by
      filter_upwards [qLaw_pi_ae_mem_Icc hl 1] with ys hys
      have hv : (fun s : Fin 2 => if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩) = ![x, ys 0] := by
        funext s; fin_cases s <;> rfl
      rw [hv, nativeQCumulantDensity_two_eq_one hl hx (hys 0), one_mul, Fin.prod_univ_two, Fin.prod_univ_one]
      simp [hfeq]
    rw [integral_congr_ae hae]
    exact cellPiAvg_const hl hJ₀ (fun _ : Fin 1 => αs 1) 1
  have hprod_simp : ∀ (ys : Fin ((Finset.univ : Finset (Fin 2)).card - 1) → ℝ),
      (∏ s : Fin (Finset.univ : Finset (Fin 2)).card,
        (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (αs (outerIdx Finset.univ s)) (if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩)) *
        (if 0 < gapLen (Finset.univ : Finset (Fin 2)) (finCycPrev s) then
          nativeCactusSmoothFn hl hJ₀ (cast (by rw [gapLen_univ _]) RootedCactus.empty)
            (gapSubword Finset.univ αs (finCycPrev s))
            (if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩)
        else 1)) =
      ∏ s : Fin (Finset.univ : Finset (Fin 2)).card,
        (if s.val = 0 then (1 : ℝ) else coarseCellInd hl hJ₀ (outerBlockLabels Finset.univ αs s) (if hs : s.val = 0 then x else ys ⟨s.val - 1, by have := s.isLt; omega⟩)) * 1 := by
    intro ys
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [gapLen_univ, outerBlockLabels]
  simp_rw [hprod_simp]
  exact haux _ hcard (outerBlockLabels Finset.univ αs) fun i => by
    unfold outerBlockLabels; congr 1; exact Fin.ext (outerIdx_univ i)

/-- **Exact `k ≤ 6` Native Cumulant Identity (Zero Coarsening Error Through Degree 6):**
for EVERY `k ≤ 6` and EVERY label tuple `αs : Fin k → Fin J₀`,
`normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs = nativeCumulantCellAvg hl hJ₀ k αs`! -/
theorem normCumulantArray_and_cactus_native_eq_le_six {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    ∀ k ≤ 6,
      (∀ (T : RootedCactus k) (αs : Fin k → Fin J₀),
        cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs = nativeCactusCellArray hl hJ₀ T αs) ∧
      (∀ (αs : Fin k → Fin J₀),
        normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs = nativeCumulantCellAvg hl hJ₀ k αs) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk6
    cases k with
    | zero =>
      refine ⟨fun T αs => ?_, fun αs => by simp [normCumulantArray, coarseCumulant, nativeCumulantCellAvg]⟩
      cases T
      simp [cactusArrayVal, nativeCactusCellArray, nativeCactusVal, nativeCactusCondFn]
    | succ k' =>
      by_cases hkodd : Odd (k' + 1)
      · refine ⟨fun T αs => ?_, fun αs => ?_⟩
        · rw [cactusArrayVal_native_odd_eq_zero hl hJ₀ hkodd T αs,
            nativeCactusCellArray_odd_eq_zero hl hJ₀ hkodd T αs]
        · rw [(normCumulantArray_and_cactusArrayVal_native_odd hl hJ₀ (k' + 1) hkodd).2 αs,
            nativeCumulantCellAvg_odd_eq_zero hl hJ₀ hkodd αs]
      · -- `k' + 1 ∈ {2, 4, 6}`! Prove `cactusArrayVal = nativeCactusCellArray` on every PROPER cactus `T ≠ singleBlockCactus k'`!
        have hkeven : Even (k' + 1) := Nat.not_odd_iff_even.mp hkodd
        have hproper : ∀ (T : RootedCactus (k' + 1)) (αs : Fin (k' + 1) → Fin J₀),
            T ≠ singleBlockCactus k' →
            cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs = nativeCactusCellArray hl hJ₀ T αs := by
          intro T αs hTne
          cases T with | node V h0 children =>
          have hVne : V ≠ Finset.univ := by
            intro hVu; apply hTne; subst hVu; unfold singleBlockCactus; congr 1; funext s
            have h0' := gapLen_univ s
            have h1 : ∀ (n : ℕ) (hn : n = 0) (x y : RootedCactus n), x = y := by
              intro n hn x y; subst hn; cases x; cases y; rfl
            exact h1 _ h0' _ _
          have hVlt : V.card < k' + 1 := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hVne); simpa using this
          by_cases hVodd : Odd V.card
          · -- Both sides vanish because `V.card` is odd!
            have hL : cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (.node V h0 children) αs = 0 := by
              rw [cactusArrayVal, (normCumulantArray_and_cactusArrayVal_native_odd hl hJ₀ V.card hVodd).2, zero_mul]
            have hR : nativeCactusCellArray hl hJ₀ (.node V h0 children) αs = 0 := by
              rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ V h0 children αs]
              have h0fn : ∀ xs : Fin V.card → ℝ, nativeQCumulantDensity hl xs = 0 :=
                nativeQCumulantDensity_odd_eq_zero hl hVodd
              simp [h0fn, cellPiAvg]
            rw [hL, hR]
          · by_cases hex_odd : ∃ s : Fin V.card, Odd (gapLen V s)
            · -- Both sides vanish because some child gap has odd length!
              obtain ⟨s, hs_odd⟩ := hex_odd
              have hs_pos : 0 < gapLen V s := by rcases hs_odd with ⟨m, hm⟩; omega
              have hL : cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (.node V h0 children) αs = 0 := by
                rw [cactusArrayVal]
                have hp0 : (∏ t : Fin V.card,
                    if hpos : 0 < gapLen V t then
                      normEqFactor J₀ αs (gapLeftIdx V t hpos) (gapRightIdx (Nat.succ_pos k') V t) *
                        cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children t) (gapSubword V αs t)
                    else 1) = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
                  rw [dif_pos hs_pos, cactusArrayVal_native_odd_eq_zero hl hJ₀ hs_odd, mul_zero]
                rw [hp0, mul_zero]
              have hR : nativeCactusCellArray hl hJ₀ (.node V h0 children) αs = 0 := by
                rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ V h0 children αs]
                have h0ch := nativeCactusSmoothFn_odd_eq_zero hl hJ₀ hs_odd (children s) (gapSubword V αs s)
                have h0fn : ∀ xs : Fin V.card → ℝ,
                    nativeQCumulantDensity hl xs *
                      (∏ t : Fin V.card,
                        if 0 < gapLen V (finCycPrev t) then
                          nativeCactusSmoothFn hl hJ₀ (children (finCycPrev t)) (gapSubword V αs (finCycPrev t)) (xs t)
                        else 1) = 0 := fun xs => by
                  have hp : (∏ t : Fin V.card,
                      if 0 < gapLen V (finCycPrev t) then
                        nativeCactusSmoothFn hl hJ₀ (children (finCycPrev t)) (gapSubword V αs (finCycPrev t)) (xs t)
                      else 1) = 0 := by
                    refine Finset.prod_eq_zero (Finset.mem_univ (finCycNext s)) ?_
                    rw [finCycPrev_finCycNext, if_pos hs_pos, h0ch]
                  rw [hp, mul_zero]
                simp [h0fn, cellPiAvg]
              rw [hL, hR]
            · -- `V.card` and EVERY `gapLen V s` are even!
              push_neg at hex_odd
              have hVeven : Even V.card := Nat.not_odd_iff_even.mp hVodd
              have hVpos : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
              have hgap_even : ∀ s : Fin V.card, Even (gapLen V s) := fun s => Nat.not_odd_iff_even.mp (hex_odd s)
              have hsum_tot := card_add_sum_gapLen V h0
              -- Helper: any even `gapLen V s = 2` has `children s` either `singleBlockCactus 1` (smoothFn ≡ 1) or odd-root (both 0)!
              -- Wait: check if ANY child has `gapLen V s = 2` and `children s ≠ singleBlockCactus 1`:
              -- if `T0 : RootedCactus 2` has `T0 ≠ singleBlockCactus 1`, its root block has size 1 (odd!), so BOTH `smoothFn` and `cactusArrayVal` vanish!
              have htwo_cases : ∀ (T0 : RootedCactus 2) (β : Fin 2 → Fin J₀),
                  (T0 = singleBlockCactus 1 ∧
                    (∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam), nativeCactusSmoothFn hl hJ₀ T0 β x = 1) ∧
                    cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T0 β = 1) ∨
                  ((∀ x, nativeCactusSmoothFn hl hJ₀ T0 β x = 0) ∧
                    cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T0 β = 0) := by
                intro T0 β
                by_cases hT0 : T0 = singleBlockCactus 1
                · left
                  refine ⟨hT0, fun x hx => hT0 ▸ nativeCactusSmoothFn_singleBlock_two_eq_one hl hJ₀ β hx, ?_⟩
                  rw [hT0, cactusArrayVal_singleBlock]
                  -- `normCumulantArray 2 = nativeCumulantCellAvg 2 = 1`!
                  have h2 : normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) 2 β = nativeCumulantCellAvg hl hJ₀ 2 β := by
                    by_cases hk2 : 2 < k' + 1
                    · exact (ih 2 hk2 (by omega)).2 β
                    · -- `k' + 1 = 2` is impossible here since `V.card ≥ 2` is even and `V.card < k' + 1`!
                      rcases hVeven with ⟨r, hr⟩; omega
                  rw [h2, nativeCumulantCellAvg_two_eq_one hl hJ₀ β]
                · right
                  cases T0 with | node U h0U chU =>
                  have hU1 : U.card = 1 := by
                    have hUne : U ≠ Finset.univ := by
                      intro hUu; apply hT0; subst hUu; unfold singleBlockCactus; congr 1; funext s
                      have h0' := gapLen_univ s
                      have h1 : ∀ (n : ℕ) (hn : n = 0) (x y : RootedCactus n), x = y := by
                        intro n hn x y; subst hn; cases x; cases y; rfl
                      exact h1 _ h0' _ _
                    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hUne)
                    have hposU := Finset.card_pos.mpr ⟨_, h0U⟩
                    simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega
                  have hUodd : Odd U.card := by rw [hU1]; exact odd_one
                  constructor
                  · intro x; unfold nativeCactusSmoothFn
                    have h0fn : ∀ y, nativeQCumulantDensity hl y = 0 := nativeQCumulantDensity_odd_eq_zero hl hUodd
                    simp [h0fn]
                  · rw [cactusArrayVal, (normCumulantArray_and_cactusArrayVal_native_odd hl hJ₀ U.card hUodd).2, zero_mul]
              -- Since `V.card` is even, `0 < V.card < k' + 1 ≤ 6`, we have ONLY two possibilities:
              -- Case A: every nonempty gap has `gapLen V s = 2` (covers `k = 4` AND `k = 6, V.card = 4` AND `k = 6, V.card = 2` with two 2-gaps)!
              -- Case B: `k' + 1 = 6`, `V.card = 2`, and there is ONE gap `s₀` of length `4` and the other gap has length `0`!
              by_cases hall2 : ∀ s : Fin V.card, gapLen V s = 0 ∨ gapLen V s = 2
              · -- Case A: Every nonempty gap has length 2!
                by_cases hbad : ∃ s : Fin V.card, ∃ h2 : gapLen V s = 2,
                    (∀ x, nativeCactusSmoothFn hl hJ₀ (children s) (gapSubword V αs s) x = 0) ∧
                    cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s) (gapSubword V αs s) = 0
                · obtain ⟨s, h2, hsm0, hca0⟩ := hbad
                  have hs_pos : 0 < gapLen V s := by omega
                  have hL : cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (.node V h0 children) αs = 0 := by
                    rw [cactusArrayVal]
                    have hp0 : (∏ t : Fin V.card,
                        if hpos : 0 < gapLen V t then
                          normEqFactor J₀ αs (gapLeftIdx V t hpos) (gapRightIdx (Nat.succ_pos k') V t) *
                            cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children t) (gapSubword V αs t)
                        else 1) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ s) (by rw [dif_pos hs_pos, hca0, mul_zero])
                    rw [hp0, mul_zero]
                  have hR : nativeCactusCellArray hl hJ₀ (.node V h0 children) αs = 0 := by
                    rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ V h0 children αs]
                    have h0fn : ∀ xs : Fin V.card → ℝ,
                        nativeQCumulantDensity hl xs *
                          (∏ t : Fin V.card,
                            if 0 < gapLen V (finCycPrev t) then
                              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev t)) (gapSubword V αs (finCycPrev t)) (xs t)
                            else 1) = 0 := fun xs => by
                      have hp : (∏ t : Fin V.card,
                          if 0 < gapLen V (finCycPrev t) then
                            nativeCactusSmoothFn hl hJ₀ (children (finCycPrev t)) (gapSubword V αs (finCycPrev t)) (xs t)
                          else 1) = 0 :=
                        Finset.prod_eq_zero (Finset.mem_univ (finCycNext s)) (by
                          rw [finCycPrev_finCycNext, if_pos hs_pos, hsm0])
                      rw [hp, mul_zero]
                    simp [h0fn, cellPiAvg]
                  rw [hL, hR]
                · -- Every nonempty gap `s` has `gapLen V s = 2`, `smoothFn ≡ 1` on `Icc`, and `cactusArrayVal = 1`!
                  push_neg at hbad
                  have hgood : ∀ s : Fin V.card, 0 < gapLen V s →
                      (∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
                        nativeCactusSmoothFn hl hJ₀ (children s) (gapSubword V αs s) x = 1) ∧
                      cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s) (gapSubword V αs s) = 1 := by
                    intro s hspos
                    have h2 : gapLen V s = 2 := (hall2 s).resolve_left (by omega)
                    have haux : ∀ (a : ℕ) (ha : a = 2) (T0 : RootedCactus a) (β : Fin a → Fin J₀),
                        ((∀ x, nativeCactusSmoothFn hl hJ₀ T0 β x = 0) →
                          cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T0 β ≠ 0) →
                        (∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
                          nativeCactusSmoothFn hl hJ₀ T0 β x = 1) ∧
                        cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T0 β = 1 := by
                      intro a ha T0 β hnb; subst ha
                      rcases htwo_cases T0 β with ⟨_, h1, h2'⟩ | ⟨h0a, h0b⟩
                      · exact ⟨h1, h2'⟩
                      · exact absurd h0b (hnb h0a)
                    exact haux (gapLen V s) h2 (children s) (gapSubword V αs s) (hbad s h2)
                  -- Compare `cactusArrayVal` and `nativeCactusCellArray`: both equal `eqProd * nativeCumulantCellAvg V.card (outerBlockLabels V αs)`!
                  rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ V h0 children αs]
                  rw [cactusArrayVal]
                  rw [(ih V.card hVlt (by omega)).2 (outerBlockLabels V αs)]
                  have hpi_eq : (cellPiAvg hl hJ₀ (outerBlockLabels V αs) (fun xs =>
                        nativeQCumulantDensity hl xs *
                          ∏ s : Fin V.card,
                            if 0 < gapLen V (finCycPrev s) then
                              nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
                            else 1) : ℂ) =
                      nativeCumulantCellAvg hl hJ₀ V.card (outerBlockLabels V αs) := by
                    unfold nativeCumulantCellAvg cellPiAvg
                    rw [if_neg hVpos.ne']
                    norm_cast; congr 1
                    refine integral_congr_ae ?_
                    filter_upwards [qLaw_pi_ae_mem_Icc hl V.card] with xs hxs
                    have hp1 : (∏ s : Fin V.card,
                        if 0 < gapLen V (finCycPrev s) then
                          nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
                        else 1) = 1 := Finset.prod_eq_one fun s _ => by
                      split_ifs with hp
                      · exact (hgood _ hp).1 (xs s) (hxs s)
                      · rfl
                    rw [hp1, mul_one, mul_comm]
                  have heq_prod : (∏ s : Fin V.card,
                        if hpos : 0 < gapLen V s then
                          normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
                            cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s) (gapSubword V αs s)
                        else 1) =
                      ((∏ s : Fin V.card,
                        if hpos : 0 < gapLen V s then
                          if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                        else 1) : ℂ) := by
                    push_cast
                    refine Finset.prod_congr rfl fun s _ => ?_
                    by_cases hp : 0 < gapLen V s
                    · rw [dif_pos hp, dif_pos hp, (hgood s hp).2, mul_one]; unfold normEqFactor; split_ifs <;> simp
                    · rw [dif_neg hp, dif_neg hp]
                  rw [heq_prod, hpi_eq, mul_comm]
                  congr 1; push_cast
                  refine Finset.prod_congr rfl fun x _ => by split_ifs <;> simp
              · -- Case B: some gap `s₀` has `gapLen V s₀ ≥ 4` (so `k' + 1 = 6`, `V.card = 2`, `gapLen V s₀ = 4`, other gap = 0)!
                push_neg at hall2
                obtain ⟨s₀, hs₀_ne0, hs₀_ne2⟩ := hall2
                have hs₀_ge4 : 4 ≤ gapLen V s₀ := by
                  rcases hgap_even s₀ with ⟨m, hm⟩; omega
                have hV2 : V.card = 2 := by
                  have hle : gapLen V s₀ ≤ ∑ s : Fin V.card, gapLen V s :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s₀)
                  rcases hVeven with ⟨r, hr⟩; omega
                have hs₀_4 : gapLen V s₀ = 4 := by
                  have hle : gapLen V s₀ ≤ ∑ s : Fin V.card, gapLen V s :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s₀)
                  omega
                have hother0 : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0 := by
                  intro s hs
                  have hle : gapLen V s₀ + gapLen V s ≤ ∑ t : Fin V.card, gapLen V t := by
                    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin V.card)) (gapLen V) (Finset.mem_univ s₀)
                    have h2 := Finset.single_le_sum (fun t _ => Nat.zero_le (gapLen V t))
                      (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
                    omega
                  omega
                have hs₀_pos : 0 < gapLen V s₀ := by omega
                have hs₀_lt : gapLen V s₀ < k' + 1 := gapLen_lt V s₀
                -- Now compare `cactusArrayVal` and `nativeCactusCellArray`!
                rw [nativeCactusCellArray_eq_cellPiAvg hl hJ₀ V h0 children αs]
                rw [cactusArrayVal]
                -- Factor `normCumulantArray V.card = 1` (since `V.card = 2`)!
                have hcumV : normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) V.card (outerBlockLabels V αs) = 1 := by
                  have haux : ∀ (n : ℕ) (hn : n = 2) (β : Fin n → Fin J₀),
                      normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) n β = 1 := by
                    intro n hn β; subst hn
                    rw [(ih 2 (by omega) (by omega)).2 β, nativeCumulantCellAvg_two_eq_one hl hJ₀ β]
                  exact haux V.card hV2 _
                rw [hcumV, one_mul]
                -- Both products reduce to the single factor `s₀`!
                have hprodL : (∏ s : Fin V.card,
                      if hpos : 0 < gapLen V s then
                        normEqFactor J₀ αs (gapLeftIdx V s hpos) (gapRightIdx (Nat.succ_pos k') V s) *
                          cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s) (gapSubword V αs s)
                      else 1) =
                    normEqFactor J₀ αs (gapLeftIdx V s₀ hs₀_pos) (gapRightIdx (Nat.succ_pos k') V s₀) *
                      cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) (children s₀) (gapSubword V αs s₀) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), dif_pos hs₀_pos,
                    Finset.prod_eq_one fun s hs => dif_neg (by rw [hother0 s (Finset.mem_erase.mp hs).1]; omega),
                    mul_one]
                have hprodR : (∏ s : Fin V.card,
                      if hpos : 0 < gapLen V s then
                        if αs (gapLeftIdx V s hpos) = αs (gapRightIdx (Nat.succ_pos k') V s) then (J₀ : ℝ) else 0
                      else 1) =
                    if αs (gapLeftIdx V s₀ hs₀_pos) = αs (gapRightIdx (Nat.succ_pos k') V s₀) then (J₀ : ℝ) else 0 := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s₀), dif_pos hs₀_pos,
                    Finset.prod_eq_one fun s hs => dif_neg (by rw [hother0 s (Finset.mem_erase.mp hs).1]; omega),
                    mul_one]
                rw [hprodL, hprodR]
                by_cases heq_lr : αs (gapLeftIdx V s₀ hs₀_pos) = αs (gapRightIdx (Nat.succ_pos k') V s₀)
                · rw [if_pos heq_lr]
                  unfold normEqFactor; rw [if_pos heq_lr]
                  push_cast
                  congr 1
                  -- Show `cactusArrayVal (children s₀) = cellPiAvg ...`!
                  rw [(ih (gapLen V s₀) hs₀_lt (by omega)).1 (children s₀) (gapSubword V αs s₀),
                    nativeCactusCellArray_eq_cellProbAvg hl hJ₀ hs₀_pos (children s₀) (gapSubword V αs s₀)]
                  norm_cast
                  let t₀ : Fin V.card := finCycNext s₀
                  have ht₀_label : outerBlockLabels V αs t₀ = gapSubword V αs s₀ ⟨0, hs₀_pos⟩ := by
                    unfold gapLeftIdx gapRightIdx at heq_lr
                    unfold outerBlockLabels gapSubword
                    simp only [Fin.val_zero, add_zero]
                    rw [heq_lr]
                    congr 1
                    dsimp only [t₀, finCycNext]
                    by_cases h1 : s₀.val + 1 < V.card
                    · rw [dif_pos h1]; congr 1; ext; exact Nat.mod_eq_of_lt h1
                    · rw [dif_neg h1]
                      have hmod : (s₀.val + 1) % V.card = 0 := by
                        have := s₀.isLt; rw [show s₀.val + 1 = V.card by omega, Nat.mod_self]
                      have ht0 : (⟨(s₀.val + 1) % V.card, Nat.mod_lt _ hVpos⟩ : Fin V.card) = ⟨0, hVpos⟩ :=
                        Fin.ext hmod
                      rw [ht0, outerIdx_zero_eq_zero V h0]
                  rw [← ht₀_label, ← cellPiAvg_single_coord hl hJ₀ (outerBlockLabels V αs) t₀]
                  unfold cellPiAvg; congr 1
                  refine integral_congr_ae ?_
                  filter_upwards [qLaw_pi_ae_mem_Icc hl V.card] with xs hxs
                  have hden1 : nativeQCumulantDensity hl xs = 1 := by
                    have haux : ∀ (n : ℕ) (hn : n = 2) (ys : Fin n → ℝ),
                        (∀ i, ys i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) →
                        nativeQCumulantDensity hl ys = 1 := by
                      intro n hn ys hys; subst hn
                      have hy_eq : ys = ![ys 0, ys 1] := by funext i; fin_cases i <;> rfl
                      rw [hy_eq]; exact nativeQCumulantDensity_two_eq_one hl (hys 0) (hys 1)
                    exact haux V.card hV2 xs hxs
                  have hp_t0 : (∏ s : Fin V.card,
                      if 0 < gapLen V (finCycPrev s) then
                        nativeCactusSmoothFn hl hJ₀ (children (finCycPrev s)) (gapSubword V αs (finCycPrev s)) (xs s)
                      else 1) =
                      nativeCactusSmoothFn hl hJ₀ (children s₀) (gapSubword V αs s₀) (xs t₀) := by
                    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
                      show finCycPrev t₀ = s₀ from finCycPrev_finCycNext s₀, if_pos hs₀_pos,
                      Finset.prod_eq_one fun s hs => by
                        have hne : finCycPrev s ≠ s₀ := fun h => (Finset.mem_erase.mp hs).1 (by
                          have := congrArg finCycNext h; simpa [finCycNext_finCycPrev] using this)
                        rw [if_neg (by rw [hother0 _ hne]; omega)],
                      mul_one]
                  rw [hden1, one_mul, hp_t0]
                · unfold normEqFactor; simp [if_neg heq_lr]
        -- Deduce `normCumulantArray (k' + 1) = nativeCumulantCellAvg (k' + 1)` by subtracting proper sums!
        have hcum_eq : ∀ αs : Fin (k' + 1) → Fin J₀,
            normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) αs =
              nativeCumulantCellAvg hl hJ₀ (k' + 1) αs := by
          intro αs
          have h1 := sum_cactusArrayVal_eq_normMomentArray J₀ (nativeCoarseMoment hl hJ₀) (k' + 1) (Nat.succ_pos k') αs
          have h2 := sum_nativeCactusCellArray_eq_normMomentArray hl hJ₀ αs
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (singleBlockCactus k')), cactusArrayVal_singleBlock] at h1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (singleBlockCactus k')), nativeCactusCellArray_singleBlock] at h2
          have hrest : (∑ T ∈ Finset.univ.erase (singleBlockCactus k'),
                cactusArrayVal J₀ (nativeCoarseMoment hl hJ₀) T αs) =
              ∑ T ∈ Finset.univ.erase (singleBlockCactus k'), nativeCactusCellArray hl hJ₀ T αs :=
            Finset.sum_congr rfl fun T hT => hproper T αs (Finset.mem_erase.mp hT).1
          have htot := h1.trans h2.symm
          rw [hrest] at htot
          exact add_right_cancel htot
        refine ⟨fun T αs => ?_, hcum_eq⟩
        by_cases hT : T = singleBlockCactus k'
        · rw [hT, cactusArrayVal_singleBlock, nativeCactusCellArray_singleBlock, hcum_eq]
        · exact hproper T αs hT

/-- Public statement: exact `k ≤ 6` native cumulant identity. -/
theorem normCumulantArray_native_eq_cellAvg_le_six {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : k ≤ 6) (αs : Fin k → Fin J₀) :
    normCumulantArray J₀ (nativeCoarseMoment hl hJ₀) k αs = nativeCumulantCellAvg hl hJ₀ k αs :=
  (normCumulantArray_and_cactus_native_eq_le_six hl hJ₀ k hk).2 αs

/-! #### `J₀`-Independent Projective Chebyshev Decomposition of `nativeCumulantCellAvg` -/

/-- Cell-averaged Chebyshev polynomial `cellCheb hl hJ₀ m α = E_{qLaw}[T_m(X / a) | X ∈ I_α]`. -/
def cellCheb {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : ℕ) (α : Fin J₀) : ℝ :=
  cellProbAvg hl hJ₀ α (fun x => (Polynomial.Chebyshev.T ℝ m).eval (x / bohrRawRadius lam))

theorem cellCheb_abs_le_one {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : ℕ) (α : Fin J₀) :
    |cellCheb hl hJ₀ m α| ≤ 1 := by
  unfold cellCheb
  refine cellProbAvg_abs_le hl hJ₀ α zero_le_one
    (((Polynomial.Chebyshev.T ℝ m).continuous.comp (continuous_id.div_const _)).aestronglyMeasurable) ?_
  intro x hx
  have hmem : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := coarseCellSet_subset_Icc hl hJ₀ α hx
  have ha : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
  have hdiv : |x / bohrRawRadius lam| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hmem
  exact abs_eval_T_real_le_one (m : ℤ) hdiv

/-- Exact `J₀`-independent projective Chebyshev series expansion of `nativeCumulantCellAvg`:
for every `k ≥ 1`, `nativeCumulantCellAvg hl hJ₀ k αs` is the `tsum` over `ns : Fin k → ℕ` of
`coeff ns * ∏ i, cellCheb hl hJ₀ (ns i) (αs i)`, with `∑' ns, |coeff ns| ≤ (nativeQCumulant_chebRep hl k).norm`! -/
theorem nativeCumulantCellAvg_eq_tsum_cheb {lam : ℝ} (hl : 0 < lam) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {k : ℕ} (hk : 0 < k) (αs : Fin k → Fin J₀) :
    nativeCumulantCellAvg hl hJ₀ k αs =
      ((∑' ns : Fin k → ℕ, (nativeQCumulant_chebRep hl k).coeff ns *
        ∏ i : Fin k, cellCheb hl hJ₀ (ns i) (αs i) : ℝ) : ℂ) := by
  let cQ := nativeQCumulant_chebRep hl k
  have hR1 : 1 < chebR lam := chebR_gt_one hl
  have hR_ge : (1 : ℝ) ≤ chebR lam := hR1.le
  have hsum_abs : Summable (fun ns : Fin k → ℕ => |cQ.coeff ns|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => ?_) cQ.summable_weighted
    have hpow : (1 : ℝ) ≤ (chebR lam) ^ (∑ i : Fin k, ns i) := one_le_pow₀ hR_ge
    nlinarith [abs_nonneg (cQ.coeff ns)]
  unfold nativeCumulantCellAvg
  rw [if_neg hk.ne']
  norm_cast
  -- Exchange `∫` and `∑'` by dominated convergence (`integral_tsum`)!
  let μk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => (qLaw hl : Measure ℝ)
  have hterm_eq : ∀ ns : Fin k → ℕ,
      (J₀ : ℝ) ^ k * ∫ xs : Fin k → ℝ,
        (cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
          ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i) ∂μk =
      cQ.coeff ns * ∏ i : Fin k, cellCheb hl hJ₀ (ns i) (αs i) := by
    intro ns
    have hrew : (fun xs : Fin k → ℝ =>
        (cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
          ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)) =
        fun xs => cQ.coeff ns * ∏ i : Fin k,
          (coarseCellInd hl hJ₀ (αs i) (xs i) * (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) := by
      funext xs; rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      refine Finset.prod_congr rfl fun i _ => mul_comm _ _
    rw [hrew, integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : Fin k) (x : ℝ) => coarseCellInd hl hJ₀ (αs i) x * (Polynomial.Chebyshev.T ℝ (ns i)).eval (x / bohrRawRadius lam))]
    unfold cellCheb cellProbAvg
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hae_eval : ∀ᵐ xs : Fin k → ℝ ∂μk,
      nativeQCumulantDensity hl xs * ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i) =
      ∑' ns : Fin k → ℕ,
        (cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
          ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i) := by
    filter_upwards [qLaw_pi_ae_mem_Icc hl k] with xs hxs
    rw [cQ.eq_eval xs hxs, ← tsum_mul_right]
  rw [integral_congr_ae hae_eval]
  -- Apply `integral_tsum_of_summable_integral_norm`!
  have hmeas_term : ∀ ns : Fin k → ℕ, AEStronglyMeasurable
      (fun xs : Fin k → ℝ =>
        (cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
          ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)) μk := by
    intro ns
    have h1 : Continuous (fun xs : Fin k → ℝ =>
        cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) :=
      continuous_const.mul (continuous_finset_prod _ fun i _ =>
        (Polynomial.Chebyshev.T ℝ (ns i)).continuous.comp ((continuous_apply i).div_const _))
    have h2 : Measurable (fun xs : Fin k → ℝ => ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)) :=
      Finset.measurable_prod _ fun i _ => (coarseCellInd_measurable hl hJ₀ (αs i)).comp (measurable_pi_apply i)
    exact (h1.measurable.mul h2).aestronglyMeasurable
  have hbound_ae : ∀ ns : Fin k → ℕ, ∀ᵐ xs : Fin k → ℝ ∂μk,
      ‖(cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
        ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)‖ ≤ |cQ.coeff ns| := by
    intro ns
    filter_upwards [qLaw_pi_ae_mem_Icc hl k] with xs hxs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have ha : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))))
    have hp1 : (∏ i : Fin k, |(Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)|) ≤ 1 := by
      refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
      have hdiv : |xs i / bohrRawRadius lam| ≤ 1 := by
        rw [abs_div, abs_of_pos ha, div_le_one ha, abs_le]; exact hxs i
      exact abs_eval_T_real_le_one (ns i : ℤ) hdiv
    have hp2 : (∏ i : Fin k, |coarseCellInd hl hJ₀ (αs i) (xs i)|) ≤ 1 := by
      refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => ?_
      unfold coarseCellInd
      rw [Set.indicator_apply]
      split_ifs <;> simp
    have hnn1 : 0 ≤ ∏ i : Fin k, |(Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ ∏ i : Fin k, |coarseCellInd hl hJ₀ (αs i) (xs i)| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    calc |cQ.coeff ns| * (∏ i, |(Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)|) *
          (∏ i, |coarseCellInd hl hJ₀ (αs i) (xs i)|)
        ≤ |cQ.coeff ns| * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)) hp2 hnn2 (by positivity)
      _ = |cQ.coeff ns| := by ring
  have hint_norm_le : ∀ ns : Fin k → ℕ,
      ∫⁻ xs : Fin k → ℝ, ‖(cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
        ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)‖ₑ ∂μk ≤ ENNReal.ofReal |cQ.coeff ns| := by
    intro ns
    calc ∫⁻ xs, ‖_‖ₑ ∂μk
        ≤ ∫⁻ _xs, ENNReal.ofReal |cQ.coeff ns| ∂μk := by
          refine lintegral_mono_ae ?_
          filter_upwards [hbound_ae ns] with xs hxs
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal hxs
      _ = ENNReal.ofReal |cQ.coeff ns| := by simp
  have htsum_ne_top : (∑' ns : Fin k → ℕ,
      ∫⁻ xs : Fin k → ℝ, ‖(cQ.coeff ns * ∏ i : Fin k, (Polynomial.Chebyshev.T ℝ (ns i)).eval (xs i / bohrRawRadius lam)) *
        ∏ i : Fin k, coarseCellInd hl hJ₀ (αs i) (xs i)‖ₑ ∂μk) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hint_norm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsum_abs]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas_term htsum_ne_top, ← tsum_mul_left]
  refine tsum_congr fun ns => ?_
  simpa [Nat.cast_pow, cQ] using hterm_eq ns

theorem nativeQCumulant_chebRep_tsum_abs_le_norm {lam : ℝ} (hl : 0 < lam) (k : ℕ) :
    (∑' ns : Fin k → ℕ, |(nativeQCumulant_chebRep hl k).coeff ns|) ≤ (nativeQCumulant_chebRep hl k).norm := by
  let cQ := nativeQCumulant_chebRep hl k
  have hR_ge : (1 : ℝ) ≤ chebR lam := (chebR_gt_one hl).le
  have hsum_abs : Summable (fun ns : Fin k → ℕ => |cQ.coeff ns|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun ns => ?_) cQ.summable_weighted
    have hpow : (1 : ℝ) ≤ (chebR lam) ^ (∑ i : Fin k, ns i) := one_le_pow₀ hR_ge
    nlinarith [abs_nonneg (cQ.coeff ns)]
  exact Summable.tsum_le_tsum (fun ns => by
    have hpow : (1 : ℝ) ≤ (chebR lam) ^ (∑ i : Fin k, ns i) := one_le_pow₀ hR_ge
    nlinarith [abs_nonneg (cQ.coeff ns)]) hsum_abs cQ.summable_weighted

end NativeCumulantExact

end SixBirdsBH.Replica.Gravitational.WallChart
