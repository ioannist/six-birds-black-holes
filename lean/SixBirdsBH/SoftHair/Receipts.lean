import SixBirdsBH.SoftHair.Acquisition
import InterfacePrice.Receipts.Holonomy
import BeforeBirds.Laundering

noncomputable section
namespace SixBirdsBH.SoftHair.Receipts
open BeforeBirds InterfacePrice
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Horizon SixBirdsBH.Recovery

/-- Public ID of the actual installed code, with an explicit semantic lookup. -/
def capabilityId : String := "native-sector-copy"
def implementationId : String := "CX(false,sector);CX(true,sector)"
def capabilityRealizer (id : String) : Option Program := if id=capabilityId then some registeredCode else none

def stateForRoute (external : Bool) : AcquisitionState := if external then externalState else internalState

theorem route_run_return (b : Bool) : acquire 6 initial (routeCommands b)=some (stateForRoute b) := by
  cases b
  · exact actual_acquisition_runs.2
  · exact actual_acquisition_runs.1

/-- Structural quote: one reached CURRENT sector class, one emission horizon,
and two serial native gates. Physical wire count is a different quantity. -/
def structuralCost : InterfaceCostProfile
  | .finalReachedWidth => Fintype.card Unit
  | .observationHorizon => 1
  | .protocolRounds => installedWord.length
  | _ => 0

theorem actual_current_reached_range :
    Set.range formationCurrent={
  basisState (oneHotBasis ())} := by
  ext rho
  constructor
  · rintro ⟨h,rfl⟩
    exact formation_current_return h
  · intro h
    exact ⟨false,(formation_current_return false).trans h.symm⟩

theorem structural_coordinates_are_distinct :
    structuralCost .finalReachedWidth=1 ∧ structuralCost .observationHorizon=1 ∧
    structuralCost .protocolRounds=2 ∧ Fintype.card Wires=3 := by
  exact ⟨rfl,rfl,rfl,installed_width⟩

def nativeGoal : GoalContract :=
  {
  goalId:="P38-NATIVE-PREP",name:="Native sector-copy formation and emission",
   kind:=.realizedRouteExact,scope:={
    scopeId:="three-wires-one-emission",carrierScope:="Bool one-hot + Unit sector",
     fixedCoordinates:=["actual code","source family","one sector-wire emission"],varyingCoordinates:=["acquisition procedure"],
     quantifierRegime:=.instanceRelative,metricOrAdapter:="exact density return for every source bit"},
   targetAudit:="Native.native_word_return",sourceOwner:="SixBirdsBH.SoftHair.Receipts",formalGrade:=.kernelVerified}

def nativeCandidate : InterfaceCandidate Program :=
  {
  candidateId:=implementationId,moveKind:=.operatorPackageRewrite,targetPackage:=registeredCode,
   cost:=structuralCost,sourceReceiptId:="Native.native_word_return"}

def nativeFamily : CandidateFamilyContract Program :=
  {
  familyId:="known-native-program",goalContract:=nativeGoal,
   goalPredicate:=fun p => ∀ h : Bool,
     (basisState (sourceBit (S:=Unit) h)).encode (cliffordCircuitMatrix (realize p))
       (cliffordCircuit_isClifford _).1=basisState (preparedBit sector h),
   admissible:=fun _ => True,candidates:=[nativeCandidate],costEquivalenceId:="exact-eight-axis-profile",
   completenessStatus:=.notClaimedComplete}

/-- The audited bad-source control is scientifically wrong for an actual
unknown source branch: omitting the second CX leaves its sector wire at zero. -/
theorem rejected_code_fails_native_goal : ¬ nativeFamily.goalPredicate [false] := by
  intro h
  have hs :
      (basisState (sourceBit (S:=Unit) true)).encode (cliffordCircuitMatrix (realize [false]))
        (cliffordCircuit_isClifford _).1=basisState (sourceBit (S:=Unit) true) :=
    copy_list_fixed_source sector true [false] (by decide)
  have he := h true
  change (basisState (sourceBit (S:=Unit) true)).encode (cliffordCircuitMatrix (realize [false]))
    (cliffordCircuit_isClifford _).1=basisState (preparedBit sector true) at he
  rw [hs] at he
  have hb := congrFun (basisState_injective he) (.inr ())
  norm_num [sourceBit,preparedBit,sector] at hb

/-- Literal code admission is sufficient for the installed capability but NOT
complete over semantically valid programs. The reversed commuting word is valid
on every source branch and nevertheless fails this declared literal audit. -/
theorem valid_reverse_code_rejected :
    nativeFamily.goalPredicate [true,false] ∧
    acquire 6 initial [.fetch [true,false],.rentApparatus,.observe,.install]=none := by
  constructor
  · intro h
    apply copy_list_selected sector h [true,false]
    · decide
    · cases h <;> simp
  · decide

theorem actual_candidate_is_pareto : ParetoMinimalCandidate nativeFamily nativeCandidate := by
  refine ⟨by simp [nativeFamily],?_,?_⟩
  · exact ⟨by simp [nativeFamily],trivial,native_word_return⟩
  · intro other hOther _ hStrict
    have he : other=nativeCandidate := by simpa [nativeFamily] using hOther
    subst other
    exact InterfaceCostProfile.strictlyDominates_irrefl structuralCost hStrict

def selectedNativeQuote : StructuralInterfaceQuote nativeFamily := ⟨nativeCandidate,actual_candidate_is_pareto⟩
def selectedNativeRoute : SelectedStructuralRoute nativeFamily :=
  {
  routeId:="native-formation",currentCapabilityId:=capabilityId,
   selection:={
    selectionPolicyId:="select-known-native-code",selected:=selectedNativeQuote,
     rejectedAlternativeIds:=[],completenessStatus:=nativeFamily.completenessStatus,completenessMatches:=rfl,
     policySourceReceiptId:="explicit-single-candidate-registry"}}

def sourceEntry (b : Bool) : SourceEntry :=
  {
  sourceId:=if b then 101 else 202,
   sourceKind:=(sourceKinds (stateForRoute b).history).headD .native,
   version:=if b then "registered-word-v1" else "request-compiler-v1",
   subject:="Native.native_word_return",disposition:=.accepted}

def attribution (b : Bool) : AttributionEntry :=
  {
  executor:=if b then "external-builder" else "internal-compiler",
   observer:=some (if b then "apparatus-observer" else "code-auditor"),
   observerCost:=(stateForRoute b).price.observerCost,hiddenExecutor:=false}

def bridgeEntry (b : Bool) : BridgeEntry :=
  {
  bridgeId:=if b then 301 else 302,sourcePackage:=1,targetPackage:=2,
   addedHypotheses:=[if b then "registered word and apparatus" else "finite compiler and code audit"],
   lostHypotheses:=[],disposition:=.accepted}

def auditEntry (b : Bool) : AuditEntry :=
  {
  auditId:=if b then 401 else 402,subject:="actual guarded acquisition and native density return",
   sourceLocation:="P38_RECEIPTS_STANDALONE/Acquisition.lean;Native.lean",disposition:=.accepted}

def localReceipt : LocalReceipt String String String String :=
  {
  lost:=[],added:=["installed native program"],freed:=[],residual:=["declared resource tariff only"]}

def paper2Receipt (b : Bool) : Paper2InterfaceReceipt :=
  {
  item:=capabilityId,«local»:=localReceipt,sources:=[sourceEntry b],price:=(stateForRoute b).price,
   bridges:=[bridgeEntry b],audits:=[auditEntry b],timing:=.prospective,disposition:=.accepted,
   attribution:=attribution b,historicalResiduals:=[],
   nonclaims:=[{
    nonclaimId:=601,statement:="No physical resource calibration or independent-origin assertion"}]}

/-- Prefix snapshots carry the actual cumulative price. These are historical
snapshots, not additional charges to be summed a second time. -/
def prefixReceipt (b : Bool) (n : Nat) : Paper2InterfaceReceipt :=
  {
  paper2Receipt b with
  price:=((acquire 6 initial ((routeCommands b).take n)).getD initial).price,
    disposition:=.proposed}

def paper2History (b : Bool) : Paper2InterfaceHistory :=
  {
  steps:=(List.range 4).map (prefixReceipt b)++[paper2Receipt b]}

theorem actual_purchase_occurs (b : Bool) : HistoricalReceipt.Occurs (paper2Receipt b) (paper2History b) := by
  simp [HistoricalReceipt.Occurs,paper2History]

theorem receipt_sources_come_from_commands (b : Bool) :
    ((paper2Receipt b).sources.map SourceEntry.sourceKind)=sourceKinds (stateForRoute b).history := by
  cases b <;> decide

def valuation (b : Bool) : AcquisitionValuation :=
  {
  valuationId:=if b then "external-build-tariff" else "internal-compile-tariff",
   book:=fun cost => {
    (stateForRoute b).price with
    interfaceCost:=cost .finalReachedWidth+cost .protocolRounds},
   bookingRule:="fold command tariffs; historical interface charge equals reached width plus serial native depth",
   sourceReceiptId:="Acquisition.actual_price_transition_traces"}

/-- Realizer inventory records the actual gate executor; inventory completeness
is not asserted. Its physical realization theorem is native_word_return. -/
def realizerRole (role : AuditSurvival.RealizerRole) : AuditSurvival.RealizerEntry :=
  {
  role:=role,subject:=capabilityId,actor:="native-gate-executor",witness:="Native.native_word_return",
   scope:="three-wires-one-emission",stage:="installed",disposition:="accepted",
   sourceRefs:=["Native.lean"],auditRefs:=["formation_physical_return"]}

def realizerRelation : AuditSurvival.Realizer.RealizerRelationWitness :=
  {
  data:={
    relationId:="actual-native-code",kind:=.realization,subject:=capabilityId,
    actor:="native-gate-executor",implementation:=implementationId,
    specification:="uniform one-hot preparation and complete sector emission",
    evidenceRef:="Native.native_word_return;formation_physical_return"},valid:=by decide}

def commandName : Command → String
  | .fetch _ => "fetch-registered-code"
  | .rentApparatus => "rent-apparatus"
  | .observe => "observe-code"
  | .compile _ => "compile-request"
  | .audit => "audit-code"
  | .maintain => "maintain-code"
  | .install => "install"

def actualOccurrence : AuditSurvival.Realizer.RealizerOccurrenceWitness :=
  {
  data:={
    occurrenceId:="actual-guarded-installation",subject:=capabilityId,actor:="native-gate-executor",
    implementation:=implementationId,scopeId:="three-wires-one-emission",stage:="installed",eventRef:="install",
    occurred:=true,inScope:=true,onKernel:=true},valid:=by decide}

def realizerGenealogy (b : Bool) : AuditSurvival.Provenance.Genealogy :=
  {
  sources:=[{
    sourceId:="actual-acquisition-command",version:=if b then "registered-word-v1" else "request-compiler-v1",
      root:="P38_RECEIPTS_STANDALONE",subject:=capabilityId,kind:=if b then .external else .generated,disposition:=.accepted}],
   price:={
    assumption:=0,source:=(stateForRoute b).price.sourceAccess,interface:=(stateForRoute b).price.interfaceCost,
      apparatus:=(stateForRoute b).price.apparatusCost,computation:=(stateForRoute b).price.computation,
      audit:=(stateForRoute b).price.auditCost,maintenance:=(stateForRoute b).price.maintenance,
      observer:=(stateForRoute b).price.observerCost,residual:=0},
   bridges:=[],audits:=[],attribution:={
    executor:="native-gate-executor",observer:="code-auditor",
     observerCost:=(stateForRoute b).price.observerCost,hiddenExecutor:=false},residuals:=[],
   nonclaims:=[{
    nonclaimId:="scope",statement:="Finite procedure and native code; no physical cost calibration"}],
   history:=((stateForRoute b).history.mapIdx fun i op =>
     {
    eventId:=commandName op,subject:=capabilityId,implementation:=implementationId,
      sourceRoot:="Acquisition.actual_acquisition_runs",sourceVersion:="v1",disposition:=.accepted,stage:=i+1})}

def realizerReceipt (b : Bool) : AuditSurvival.Realizer.RealizerReceipt :=
  {
  current:={
    behavior:={
      subject:=capabilityId,behaviorId:="sector-copy",inputSignature:="unknown one-hot Bool",
       outputSignature:="prepared three-wire density and emitted Unit sector"},packageId:="native-three-wire",
       scopeId:="three-wires-one-emission",currentRealizer:="native-gate-executor",currentImplementation:=implementationId,
       disposition:=.accepted},
   enrichment:={
    relation:=realizerRelation,roleEntries:=[realizerRole .realizes,realizerRole .executes],
     occurrence:=some actualOccurrence,realizationMap:="realize registeredCode",hostOrCarrier:="Bool + Unit qubit wires",
     instrument:={
      instrumentId:="actual-native-word",owner:="native-gate-executor",interfaceId:=capabilityId,hidden:=false},
     visibility:={
      visibilityId:="complete-sector-radiation",publicReadout:="formationCurrent",bridgeRef:="formation_current_return",visible:=true},
     sourceOfTruthPolicy:="actual acquisition computation and kernel density proof",sourceStanding:=if b then .externalAccepted else .nativeAccepted,
     supportDeclaration:=if b then .namedExternal else .internallyCarried,
     budgetPayment:={
      allocation:=(realizerGenealogy b).price,spend:=(realizerGenealogy b).price,mode:=.paid,paymentRef:="actual-six-token-budget"},
     genealogy:=realizerGenealogy b,
     auditRecord:={
      claimRef:="actual-native-realizer",evidenceRefs:=["native_word_return","actual_acquisition_runs"],
       checkRules:=["native semantic return","audited guarded installation"],checkResults:=["kernel proof"],
       sourceRefs:=["Native.lean","Acquisition.lean"],visibilityCheck:="complete moving-cut marginal",
       thresholdCheck:="exact",circularityCheck:="code defined before target proof",nonclaims:=["no external-world calibration"],
       provenance:=["P38"]},
     validityWindow:={
      startStage:=4,endStage:=none,condition:="fixed native preparation family"},
     transportHistory:=(stateForRoute b).history.map commandName,completeness:=.notClaimed}}

def verifiedRealizer (b : Bool) : AuditSurvival.Realizer.VerifiedRealizerReceipt :=
  {receipt:=realizerReceipt b,wellFormed:=by cases b <;> decide}

def purchase (b : Bool) : InterfacePurchaseReceipt nativeFamily :=
  {
  currentCapabilityId:=capabilityId,selectedRoute:=selectedNativeRoute,acquisitionValuation:=valuation b,
   bookedPrice:=(stateForRoute b).price,bookingMatches:=by cases b <;> decide,
   paper2Receipt:=paper2Receipt b,paper2PriceMatches:=rfl,paper2History:=paper2History b,
   purchaseOccurs:=actual_purchase_occurs b,realizerReceipt:=verifiedRealizer b,purchaseEventId:="actual-guarded-installation",
   futurePermissions:=["execute the same installed native program"],currentMarginalInterfacePrice:=3}

def verifiedPurchase (b : Bool) : VerifiedInterfacePurchaseReceipt nativeFamily :=
  {receipt:=purchase b,wellFormed:=by
    unfold InterfacePrice.InterfacePurchaseReceipt.WellFormed
    cases b <;> decide}

/-- The receipt names the code ACTUALLY installed by its procedure. -/
theorem purchase_realizer_binding (b : Bool) :
    capabilityRealizer (purchase b).currentCapabilityId=acquiredProgram b := by
  rw [actual_installed_program]
  rfl

theorem actual_interface_purchase_holonomy : InterfacePurchaseHolonomy (purchase true) (purchase false) := by
  apply IP_T11C_interface_purchase_holonomy
  · rfl
  · rfl
  · intro he
    have hp := congrArg InterfaceAcquisitionSignature.price he
    have hne : externalPrice ≠ internalPrice := by decide
    exact hne hp

/-- An arbitrary source-preserving receipt presentation cannot erase this
actual acquired-price difference. This uses the source transport operation,
whose price coordinate is protected independently of identifier spelling. -/
theorem no_receipt_presentation_laundering
    (itemEquiv : Bijection String String)
    (localRename : LocalReceiptRenaming String String String String String String String String)
    (rename : ReceiptRenaming) :
    transportEnrichedReceipt itemEquiv localRename rename (paper2Receipt true) ≠ paper2Receipt false := by
  intro he
  have hp := congrArg (fun r : Paper2InterfaceReceipt => r.price) he
  have hne : externalPrice ≠ internalPrice := by decide
  exact hne hp

/-- Compilation appends the compiled occurrence and preserves the actual booked
price; zero reuse price is the explicitly selected reuse policy. -/
theorem actual_capitalization (b : Bool) :
    sameCapabilityReuseMarginal (compileVerifiedInterfacePurchase (verifiedPurchase b))=0 ∧
    HistoricalReceipt.Occurs (purchase b).paper2Receipt (compileVerifiedInterfacePurchase (verifiedPurchase b)).history ∧
    (compiledInterfacePaper2Receipt (purchase b)).price=(purchase b).bookedPrice :=
  compiled_purchase_zero_reuse_marginal_and_preserves_receipt (verifiedPurchase b)

/-- Same installed executable and same FULL actual native radiation view,
different procedurally derived prices and protected acquisition signatures. -/
theorem actual_formation_acquisition_pair (h : Bool) :
    acquiredProgram true=acquiredProgram false ∧ acquiredCurrent true h=acquiredCurrent false h ∧
    (purchase true).capabilityView=(purchase false).capabilityView ∧
    (purchase true).selectedRoute.selection.selected.val.cost=(purchase false).selectedRoute.selection.selected.val.cost ∧
    PriceProfile.Incomparable (purchase true).bookedPrice (purchase false).bookedPrice ∧
    (purchase true).acquisitionSignature ≠ (purchase false).acquisitionSignature := by
  refine ⟨?_,?_,rfl,rfl,derived_price_collision.2.2.2,actual_interface_purchase_holonomy.genealogyDifferent⟩
  · rw [actual_installed_program,actual_installed_program]
  · rw [actual_acquired_current_return,actual_acquired_current_return]

end SixBirdsBH.SoftHair.Receipts
