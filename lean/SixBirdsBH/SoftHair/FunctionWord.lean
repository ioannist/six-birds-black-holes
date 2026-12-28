import SixBirdsBH.SoftHair.FunctionChannel
import SixBirdsBH.Recovery.PhysicalChannels
import SixBirdsBH.Evaporation.ClassicalCommonPreparation
/-! A common THREE-PASS Clifford dilation on hole I plus NEW record E.
Columns, not only density-basis returns, are proved: no undetermined phases
remain on superpositions of one-hot logical labels. The actual off-code
extension is the CNOT circuit's runMoves, not the earlier fallback completion.
Old radiation is an untouched reference at the original fixed cut.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.SoftHair.FunctionWord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Horizon
open SixBirdsBH.SoftHair.FunctionChannel

variable {W : Type*} [Fintype W] [DecidableEq W]

structure Move (W : Type*) where
  control : W
  target : W
  distinct : control≠target

def Move.gate (m : Move W) : CliffordGate W := .cx m.control m.target m.distinct
def Move.act (m : Move W) (b : Basis W) : Basis W := cxAction m.control m.target b

def runMoves : List (Move W) → Basis W → Basis W
  | [],b => b
  | m::ms,b => runMoves ms (m.act b)

def moveWord (ms : List (Move W)) : List (CliffordGate W) := ms.map Move.gate

theorem move_word_column (ms : List (Move W)) (b a : Basis W) :
    cliffordCircuitMatrix (moveWord ms) a b=if a=runMoves ms b then 1 else 0 := by
  induction ms generalizing b with
  | nil => simp [moveWord,runMoves,cliffordCircuitMatrix,Matrix.one_apply]
  | cons m ms ih =>
    simp only [moveWord,List.map_cons,cliffordCircuitMatrix,Matrix.mul_apply,
      Move.gate,cx_basis_column,mul_ite,mul_one,mul_zero]
    simpa [runMoves,Move.act,moveWord] using ih (m.act b)

theorem run_moves_append (xs ys : List (Move W)) (b : Basis W) :
    runMoves (xs++ys) b=runMoves ys (runMoves xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons m ms ih => simpa only [List.cons_append,runMoves] using ih (m.act b)

variable {K : Type*} [Fintype K] [DecidableEq K]

def controlWire (reverse : Bool) (k : K) : K ⊕ K := if reverse then .inr k else .inl k
def targetWire (reverse : Bool) (k : K) : K ⊕ K := if reverse then .inl k else .inr k

def controlState (reverse : Bool) (h : K) (b : Basis K) : Basis (K ⊕ K) :=
  if reverse then Sum.elim b (oneHotBasis h) else Sum.elim (oneHotBasis h) b

def toggle (b : Basis K) (k : K) : Basis K :=
  Function.update b k (if b k=0 then 1 else 0)

def copyMove (reverse : Bool) (f : K → K) (k : K) : Move (K ⊕ K) where
  control := controlWire reverse k
  target := targetWire reverse (f k)
  distinct := by cases reverse <;> simp [controlWire,targetWire]

theorem copy_other (reverse : Bool) (f : K → K) (h k : K) (b : Basis K) (hk : k≠h) :
    (copyMove reverse f k).act (controlState reverse h b)=controlState reverse h b := by
  cases reverse <;> funext q <;>
    simp [Move.act,copyMove,cxAction,controlState,controlWire,targetWire,oneHotBasis,hk]

theorem copy_selected (reverse : Bool) (f : K → K) (h : K) (b : Basis K) :
    (copyMove reverse f h).act (controlState reverse h b)=
      controlState reverse h (toggle b (f h)) := by
  cases reverse <;> funext q <;> cases q <;>
    simp [Move.act,copyMove,cxAction,controlState,controlWire,targetWire,oneHotBasis,toggle]

theorem copy_list_fixed (reverse : Bool) (f : K → K) (h : K) (ks : List K)
    (hn : h∉ks) (b : Basis K) :
    runMoves (ks.map (copyMove reverse f)) (controlState reverse h b)=controlState reverse h b := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk : k≠h := by intro he; exact hn (by simp [he])
    have ht : h∉ks := by intro hm; exact hn (by simp [hm])
    rw [List.map_cons,runMoves,copy_other reverse f h k b hk]
    exact ih ht

theorem copy_list_selected (reverse : Bool) (f : K → K) (h : K) (ks : List K)
    (hn : ks.Nodup) (hh : h∈ks) (b : Basis K) :
    runMoves (ks.map (copyMove reverse f)) (controlState reverse h b)=
      controlState reverse h (toggle b (f h)) := by
  induction ks with
  | nil => simp at hh
  | cons k ks ih =>
    rw [List.map_cons,runMoves]
    by_cases hk : k=h
    · subst k
      rw [copy_selected]
      exact copy_list_fixed reverse f h ks (List.nodup_cons.mp hn).1 _
    · rw [copy_other reverse f h k b hk]
      exact ih (List.nodup_cons.mp hn).2 (by simpa [Ne.symm hk] using hh)

def copyPass (reverse : Bool) (f : K → K) : List (Move (K ⊕ K)) :=
  (Finset.univ.toList : List K).map (copyMove reverse f)

theorem copy_pass (reverse : Bool) (f : K → K) (h : K) (b : Basis K) :
    runMoves (copyPass reverse f) (controlState reverse h b)=
      controlState reverse h (toggle b (f h)) :=
  copy_list_selected reverse f h _ (Finset.nodup_toList _) (by simp) b

theorem toggle_zero (h : K) : toggle (zeroWord K) h=oneHotBasis h := by
  funext k
  by_cases hk : k=h
  · subst k; simp [toggle,zeroWord,oneHotBasis]
  · simp [toggle,zeroWord,oneHotBasis,hk]

theorem toggle_hot_self (h : K) : toggle (oneHotBasis h) h=zeroWord K := by
  funext k
  by_cases hk : k=h
  · subst k; simp [toggle,zeroWord,oneHotBasis]
  · simp [toggle,zeroWord,oneHotBasis,hk]

/-- First copy I→E; then clear I using E; then populate I_f(k) using E_k.
The word contains f, never the unknown source h. -/
def functionMoves (f : K → K) : List (Move (K ⊕ K)) :=
  copyPass false id ++ copyPass true id ++ copyPass true f

def functionWord (f : K → K) : List (CliffordGate (K ⊕ K)) := moveWord (functionMoves f)

theorem function_word_length (f : K → K) : (functionWord f).length=3*Fintype.card K := by
  simp [functionWord,moveWord,functionMoves,copyPass]
  omega

theorem function_run_one_hot (f : K → K) (h : K) :
    runMoves (functionMoves f) (sourceBit (S:=K) h)=
      controlState true h (oneHotBasis (f h)) := by
  change runMoves (functionMoves f) (controlState false h (zeroWord K))=_
  simp only [functionMoves,run_moves_append]
  rw [copy_pass false id h,toggle_zero]
  change runMoves (copyPass true f)
    (runMoves (copyPass true id) (controlState true h (oneHotBasis h)))=_
  rw [copy_pass true id h]
  simp only [id_eq]
  rw [toggle_hot_self,copy_pass true f h,toggle_zero]

/-- Exact unit-amplitude columns fix the action on every logical
superposition, rather than merely the density of each basis catalog state. -/
theorem function_word_column (f : K → K) (h : K) (a : Basis (K ⊕ K)) :
    cliffordCircuitMatrix (functionWord f) a (sourceBit (S:=K) h)=
      if a=controlState true h (oneHotBasis (f h)) then 1 else 0 := by
  rw [functionWord,move_word_column,function_run_one_hot]

/-- Complete physical input and output factorization, I first and fresh E second. -/
def productUnitary (f : K → K) : CMatrix (Basis K × Basis K) (Basis K × Basis K) :=
  relocate (sumBasisEquiv K K) (cliffordCircuitMatrix (functionWord f))

theorem product_unitary_isometry (f : K → K) : IsEncoding (productUnitary f) :=
  relocate_isometry _ _ (cliffordCircuit_isClifford _).1

def inputEncoding : CMatrix (Basis K × Basis K) K :=
  fun p h => if p.2=zeroWord K then oneHotEncoding p.1 h else 0

theorem input_encoding_isometry : IsEncoding (inputEncoding (K:=K)) := by
  ext h j
  have hj := congrArg (fun M : CMatrix K K => M h j) (one_hot_encoding_isometry (S:=K))
  simpa [inputEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    apply_ite,ite_mul,mul_ite] using hj

def outputEncoding (f : K → K) : CMatrix (Basis K × Basis K) K :=
  (oneHotEncoding ⊗ₖ oneHotEncoding)*functionGraph f

theorem rectangular_isometry_mul {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (U : CMatrix J I) (V : CMatrix O J) (hU : IsEncoding U) (hV : IsEncoding V) :
    IsEncoding (V*U) := by
  change (V*U)ᴴ*(V*U)=1
  rw [Matrix.conjTranspose_mul]
  calc
    Uᴴ*Vᴴ*(V*U)=Uᴴ*(Vᴴ*V)*U := by simp [Matrix.mul_assoc]
    _=1 := by rw [hV,Matrix.mul_one,hU]

theorem output_encoding_isometry (f : K → K) : IsEncoding (outputEncoding f) :=
  rectangular_isometry_mul _ _ (function_graph_isometry f)
    (local_product_isometry _ _ one_hot_encoding_isometry one_hot_encoding_isometry)

theorem product_unitary_source_column (f : K → K) (p : Basis K × Basis K) (h : K) :
    productUnitary f p (oneHotBasis h,zeroWord K)=
      if p=(oneHotBasis (f h),oneHotBasis h) then 1 else 0 := by
  change cliffordCircuitMatrix (functionWord f) ((sumBasisEquiv K K).symm p) (sourceBit (S:=K) h)=_
  rw [function_word_column]
  have he : (sumBasisEquiv K K).symm p=controlState true h (oneHotBasis (f h)) ↔
      p=(oneHotBasis (f h),oneHotBasis h) := by
    constructor
    · intro hh
      exact congrArg (sumBasisEquiv K K) hh
    · intro hh
      subst p
      rfl
  simp only [he]

theorem output_encoding_column (f : K → K) (p : Basis K × Basis K) (h : K) :
    outputEncoding f p h=if p=(oneHotBasis (f h),oneHotBasis h) then 1 else 0 := by
  rcases p with ⟨a,e⟩
  simp [outputEncoding,Matrix.mul_apply,function_graph_column,Matrix.kronecker_apply,
    oneHotEncoding,Prod.mk.injEq,ite_mul,mul_ite]
  split_ifs <;> simp_all

theorem word_encoding_exact (f : K → K) : productUnitary f*inputEncoding=outputEncoding f := by
  ext p h
  have hleft : ((productUnitary f*inputEncoding) : CMatrix (Basis K × Basis K) K) p h=
      productUnitary f p (oneHotBasis h,zeroWord K) := by
    simp [Matrix.mul_apply,inputEncoding,oneHotEncoding,Fintype.sum_prod_type,ite_mul,mul_ite]
  rw [hleft,product_unitary_source_column,output_encoding_column]

theorem rectangular_encode_comp {I J O : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (ρ : Density I) (U : CMatrix J I) (V : CMatrix O J)
    (hU : IsEncoding U) (hV : IsEncoding V) (hVU : IsEncoding (V*U)) :
    (ρ.encode U hU).encode V hV=ρ.encode (V*U) hVU := by
  apply density_ext
  simp only [Density.encode,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The register input is the logical one-hot encoding tensor a FRESH blank;
it is not a supplied arbitrary record state. -/
theorem input_density_fresh_blank (ρ : Density K) :
    ρ.encode inputEncoding input_encoding_isometry=
      (ρ.encode oneHotEncoding one_hot_encoding_isometry).tensor (basisState (zeroWord K)) := by
  apply density_ext
  ext ⟨a,e⟩ ⟨b,d⟩
  by_cases he : e=zeroWord K <;> by_cases hd : d=zeroWord K <;>
    simp [Density.encode,inputEncoding,Density.tensor,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Prod.mk.injEq,apply_ite,ite_mul,mul_ite,he,hd]

/-- Full arbitrary logical-density return with the record retained. All
relative phases are fixed by word_encoding_exact, not inferred from basis densities. -/
theorem word_density_graph_exact (f : K → K) (ρ : Density K) :
    (ρ.encode inputEncoding input_encoding_isometry).encode (productUnitary f) (product_unitary_isometry f)=
      (graphState f ρ).encode (oneHotEncoding ⊗ₖ oneHotEncoding)
        (local_product_isometry _ _ one_hot_encoding_isometry one_hot_encoding_isometry) := by
  have hp : IsEncoding (productUnitary f*inputEncoding) := by
    rw [word_encoding_exact]
    exact output_encoding_isometry f
  rw [rectangular_encode_comp ρ inputEncoding (productUnitary f) _ _ hp]
  have hprod := rectangular_encode_comp ρ (functionGraph f) (oneHotEncoding ⊗ₖ oneHotEncoding)
    (function_graph_isometry f)
    (local_product_isometry _ _ one_hot_encoding_isometry one_hot_encoding_isometry)
    (output_encoding_isometry f)
  apply density_ext
  change ((productUnitary f*inputEncoding)*ρ.matrix*(productUnitary f*inputEncoding)ᴴ)=_
  rw [word_encoding_exact]
  exact congrArg Density.matrix hprod.symm

/-- Total native CPTP implementation. Append the new blank, execute the
actual full-register CNOT unitary, and trace exactly the new record factor. -/
def compiledFamily (f : K → K) :=
  ((appendBasisFamily (Equiv.refl (Basis K × Basis K)) (zeroWord K)).comp
    (isometryFamily (productUnitary f) (product_unitary_isometry f))).comp
      (traceFamily (Equiv.refl (Basis K × Basis K)))

theorem append_blank_apply (ρ : Density (Basis K)) :
    (appendBasisFamily (Equiv.refl (Basis K × Basis K)) (zeroWord K)).apply ρ=
      ρ.tensor (basisState (zeroWord K)) := by
  apply density_ext
  ext ⟨a,e⟩ ⟨b,d⟩
  by_cases he : e=zeroWord K <;> by_cases hd : d=zeroWord K <;>
    simp [KrausFamily.apply,krausMap,appendBasisFamily,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.conjTranspose_apply,Density.tensor,basisState,Density.pure,Matrix.vecMulVec,
      Prod.mk.injEq,apply_ite,ite_mul,mul_ite,he,hd]

theorem trace_product_apply (ρ : Density (Basis K × Basis K)) :
    (traceFamily (Equiv.refl (Basis K × Basis K))).apply ρ=ρ.marginalRight := by
  apply density_ext
  ext a b
  simp [KrausFamily.apply,krausMap,traceFamily,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,Prod.mk.injEq,apply_ite,ite_mul,mul_ite,
    Density.marginalRight,partialTraceRight]

theorem compiled_apply (f : K → K) (ρ : Density (Basis K)) :
    (compiledFamily f).apply ρ=
      ((ρ.tensor (basisState (zeroWord K))).encode (productUnitary f) (product_unitary_isometry f)).marginalRight := by
  rw [compiledFamily,KrausFamily.comp_apply,KrausFamily.comp_apply,append_blank_apply,
    isometryFamily_apply,trace_product_apply]

/-- Actual word channel agrees with the logical reset on the entire one-hot
code subspace. It is not equated to the earlier completion outside that subspace. -/
theorem compiled_encoded_return (f : K → K) (ρ : Density K) :
    (compiledFamily f).apply (ρ.encode oneHotEncoding one_hot_encoding_isometry)=
      (functionChannel f ρ).encode oneHotEncoding one_hot_encoding_isometry := by
  rw [compiled_apply,← input_density_fresh_blank,word_density_graph_exact,← function_graph_trace f ρ]
  apply density_ext
  exact partialTraceRight_local_isometry _ _ one_hot_encoding_isometry (graphState f ρ).matrix

theorem compiled_basis_return (f : K → K) (h : K) :
    (compiledFamily f).apply (basisState (oneHotBasis h))=basisState (oneHotBasis (f h)) := by
  rw [← one_hot_encoded_basis h,compiled_encoded_return,function_channel_basis,one_hot_encoded_basis]

/- All-joint locality, including already correlated old radiation/references. -/
theorem kraus_old_reference {I O L R : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype L]
    [Fintype R] [DecidableEq R] (M : KrausFamily I O L) (ρ : Density (R × I)) :
    ((M.withReference R).apply ρ).marginalRight=ρ.marginalRight := by
  apply density_ext
  ext r s
  let block : CMatrix I I := ρ.matrix.submatrix (fun i => (r,i)) (fun j => (s,j))
  have hb (o p : O) : ((M.withReference R).apply ρ).matrix (r,o) (s,p)=
      krausMap M.op block o p := by
    rw [KrausFamily.withReference_entry]
    simp only [krausMap,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.submatrix_apply,block,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  change (∑ o,((M.withReference R).apply ρ).matrix (r,o) (s,o))=∑ i,ρ.matrix (r,i) (s,i)
  simp_rw [hb]
  exact trace_krausMap M.op M.complete block

theorem reference_product {I O L R : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype L]
    [Fintype R] [DecidableEq R] (M : KrausFamily I O L) (ρ : Density R) (σ : Density I) :
    (M.withReference R).apply (ρ.tensor σ)=ρ.tensor (M.apply σ) := by
  apply density_ext
  change (∑ k,((1 : CMatrix R R) ⊗ₖ M.op k)*(ρ.matrix ⊗ₖ σ.matrix)*
    (((1 : CMatrix R R) ⊗ₖ M.op k)ᴴ))=ρ.matrix ⊗ₖ krausMap M.op σ.matrix
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  ext ⟨r,a⟩ ⟨s,b⟩
  simp [krausMap,Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]

theorem compiled_reference_basis {R : Type*} [Fintype R] [DecidableEq R]
    (f : K → K) (r : R) (h : K) :
    ((compiledFamily f).withReference R).apply (basisState (r,oneHotBasis h))=
      basisState (r,oneHotBasis (f h)) := by
  rw [← basisState_tensor,reference_product,compiled_basis_return,basisState_tensor]

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def compiledOpenControl (f : K → K) (ρ : Density (Basis (K ⊕ S))) : Density (Basis (K ⊕ S)) :=
  (((compiledFamily f).withReference (Basis S)).apply (ρ.reindex nativeControlChart)).reindex nativeControlChart.symm

theorem compiled_old_radiation (f : K → K) (ρ : Density (Basis (K ⊕ S))) :
    SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) (compiledOpenControl f ρ)=
      SixBirdsBH.Architecture.radiationOfPhysical sectorEmissionOrder (Fintype.card S) ρ := by
  apply density_reindex_injective (wireBasisEquiv sectorRadiationWire)
  rw [native_actual_current_chart,native_actual_current_chart,compiledOpenControl,native_control_reindex_inverse]
  exact kraus_old_reference _ _

theorem compiled_native_catalog_return (q : K → S) (f : K → K)
    (hf : ∀ h,q (f h)=q h) (h : K) :
    compiledOpenControl f (basisState (preparedBit q h))=basisState (preparedBit q (f h)) := by
  apply density_reindex_injective nativeControlChart
  rw [compiledOpenControl,native_control_reindex_inverse,native_prepared_chart,native_prepared_chart,
    compiled_reference_basis,hf h]

theorem compiled_original_source_return (q : K → S) (f : K → K)
    (hf : ∀ h,q (f h)=q h) (h : K) :
    compiledOpenControl f (SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder
      (sectorSchedule q) (sectorInitial (S:=S) h) (Fintype.card S))=
      SixBirdsBH.Architecture.retainedPhysical sectorEmissionOrder
        (sectorSchedule q) (sectorInitial (S:=S) (f h)) (Fintype.card S) := by
  rw [sector_physical_return,sector_physical_return]
  exact compiled_native_catalog_return q f hf h

end SixBirdsBH.SoftHair.FunctionWord
