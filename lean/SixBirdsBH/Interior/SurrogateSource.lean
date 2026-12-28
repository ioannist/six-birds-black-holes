import SixBirdsBH.Interior.LowTransport

/-! The finite center targets and coarse fibers are tied to actual normalized
source densities, the fixed O, and the COMPLETE quantum channel. No center,
minimax radius, or reconstruction property is used in these bridges. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Interior.Surrogates
open SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation SixBirdsBH.Interior.NonIsometric

def pairSource (b : Bool) : Density (Fin 4) := if b then rhoV else rhoU
def pairReadout (b : Bool) : Rat := if b then 16/25 else 1/25

theorem pair_trace_return (b : Bool) :
    Matrix.trace ((pairSource b).matrix*O)=(pairReadout b : ℂ) := by
  cases b
  · simpa [pairSource,pairReadout] using actual_readout_distinguishes.1
  · simpa [pairSource,pairReadout] using actual_readout_distinguishes.2

def lowIndex (b : Bool) : Fin 4 := if b then 1 else 0
def lowSource (b : Bool) : Density (Fin 4) := basisState (lowIndex b)
def lowReadout (b : Bool) : Rat := if b then 0 else 1

theorem low_trace_return (b : Bool) :
    Matrix.trace ((lowSource b).matrix*O)=(lowReadout b : ℂ) := by
  cases b <;> norm_num [lowSource,lowIndex,lowReadout,basisState,Density.pure,
    O,Matrix.trace,Matrix.mul_apply,Matrix.vecMulVec,Matrix.diagonal_apply,Fin.sum_univ_succ,Matrix.cons_val]

def source (x : Fin 4) : Density (Fin 4) := ![lowSource false,lowSource true,rhoU,rhoV] x
def readout (x : Fin 4) : Rat := ![1,0,1/25,16/25] x

theorem source_trace_return (x : Fin 4) :
    Matrix.trace ((source x).matrix*O)=(readout x : ℂ) := by
  fin_cases x
  · simpa [source,readout,lowReadout] using low_trace_return false
  · simpa [source,readout,lowReadout] using low_trace_return true
  · simpa [source,readout] using actual_readout_distinguishes.1
  · simpa [source,readout] using actual_readout_distinguishes.2

/-- Exact rational expectations are real because the actual complex trace is
proved to be the cast of the rational table. -/
theorem source_real_trace_return (x : Fin 4) :
    (Matrix.trace ((source x).matrix*O)).re=(readout x : ℝ) := by
  rw [source_trace_return]
  norm_cast

def channelKey (x : Fin 4) : Fin 3 := ![0,1,2,2] x

def codeMatrix (c : Fin 3) : CMatrix (Fin 2) (Fin 2) :=
  ![(basisState (0 : Fin 2)).matrix,(basisState (1 : Fin 2)).matrix,collidedMatrix] c

theorem channel_low_source_return (b : Bool) :
    (collisionFamily.apply (lowSource b)).matrix=(basisState (if b then 1 else (0 : Fin 2))).matrix := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [lowSource,lowIndex,KrausFamily.apply,krausMap,collisionFamily,channelOp,
      basisState,Density.pure,Matrix.vecMulVec,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.sum_apply,Fintype.sum_bool,Fin.sum_univ_succ,map_ofNat]

theorem source_channel_return (x : Fin 4) :
    (collisionFamily.apply (source x)).matrix=codeMatrix (channelKey x) := by
  fin_cases x
  · simpa [source,channelKey,codeMatrix] using channel_low_source_return false
  · simpa [source,channelKey,codeMatrix] using channel_low_source_return true
  · simpa [source,channelKey,codeMatrix] using channel_u_actual_return
  · simpa [source,channelKey,codeMatrix] using channel_v_actual_return

theorem code_matrix_injective : Function.Injective codeMatrix := by
  intro a b he
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    have hh := congrArg (fun M : CMatrix (Fin 2) (Fin 2) => M 0 0) he
    norm_num [codeMatrix,collidedMatrix,basisState,Density.pure,Matrix.vecMulVec] at hh

/-- This iff earns the declared TDR coarse fibers from actual CPTP outputs. -/
theorem actual_channel_fiber_iff (x y : Fin 4) :
    channelKey x=channelKey y ↔ collisionFamily.apply (source x)=collisionFamily.apply (source y) := by
  constructor
  · intro he
    apply density_ext
    rw [source_channel_return,source_channel_return,he]
  · intro he
    apply code_matrix_injective
    rw [← source_channel_return,← source_channel_return]
    exact congrArg Density.matrix he

theorem actual_pair_one_fiber (b c : Bool) :
    collisionFamily.apply (pairSource b)=collisionFamily.apply (pairSource c) := by
  cases b <;> cases c <;> simp [pairSource,normalized_density_collision]

theorem actual_low_fiber_iff (b c : Bool) :
    b=c ↔ collisionFamily.apply (lowSource b)=collisionFamily.apply (lowSource c) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    cases b <;> cases c <;> try rfl
    all_goals
      have hh := congrArg (fun ρ : Density (Fin 2) => ρ.matrix 0 0) he
      dsimp only at hh
      rw [channel_low_source_return,channel_low_source_return] at hh
      norm_num [basisState,Density.pure,Matrix.vecMulVec] at hh

/-- The RAW linear view is used only for the separately typed raw-V fixture. -/
def sourceVector (x : Fin 4) : Fin 4 → ℂ :=
  ![![1,0,0,0],![0,1,0,0],u,v] x

def rawKey (x : Fin 4) : Bool := x==1

theorem raw_source_return (x : Fin 4) :
    V*ᵥsourceVector x=if rawKey x then ![0,1] else ![1,0] := by
  fin_cases x
  · ext i
    fin_cases i <;> norm_num [sourceVector,rawKey,V,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [sourceVector,rawKey,V,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · simpa [sourceVector,rawKey] using raw_source_collision.1
  · simpa [sourceVector,rawKey] using raw_source_collision.2

theorem actual_raw_fiber_iff (x y : Fin 4) :
    rawKey x=rawKey y ↔ V*ᵥsourceVector x=V*ᵥsourceVector y := by
  rw [raw_source_return,raw_source_return]
  cases hx : rawKey x <;> cases hy : rawKey y <;> simp

theorem low_return_is_phase_sensitive (ρ : Density (Fin 2)) :
    collisionFamily.apply (ρ.encode lowInclusion low_inclusion_isometry)=ρ := channel_low_all_densities ρ

end SixBirdsBH.Interior.Surrogates
