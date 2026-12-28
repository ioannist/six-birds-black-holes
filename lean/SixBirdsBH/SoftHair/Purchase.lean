import SixBirdsBH.SoftHair.Receipts

noncomputable section
namespace SixBirdsBH.SoftHair.Receipts
open BeforeBirds

/-- Fixed-package closure is identity; availability changes by the actual
acquisition run, not by a new semantic theorem being granted for free. -/
def identityClosure : PredicateClosure String where
  apply := fun s x => s x
  extensive := by intro s x h; exact h
  monotone := by intro s t h x hx; exact h x hx
  idempotent := by intro s x; rfl

def installedIdentifier (st : AcquisitionState) : Option String :=
  if st.installed=some registeredCode then some capabilityId else none

def beforePackage : TheoryPackage String :=
  {
  packageId:=1,name:="before-native-installation",seed:=fun id => installedIdentifier initial=some id,
   closure:=identityClosure,internalStep:=fun _ _ => False}

def afterPackage : TheoryPackage String :=
  {
  packageId:=2,name:="installed-native-program",seed:=fun id => installedIdentifier externalState=some id,
   closure:=identityClosure,internalStep:=fun _ _ => False}

def actualExtension : PackageExtension beforePackage afterPackage :=
  {
  extensionId:=1,preservesFree:=by
    intro id h
    simp [Free,beforePackage,identityClosure,installedIdentifier,initial] at h}

/-- The gate's price is the actual executed ledger; provision and source kind
come from the actual command route, and no independent-origin assertion is made. -/
def actualGate (b : Bool) : PurchaseGate :=
  {
  kind:=.operationalEnablement,timing:=.prospective,prospective:=rfl,
   provisionEntry:={
    mode:=if b then .openExternalProvision else .reachableGenerator,
     description:="guarded finite native-code acquisition run",disposition:=.accepted},
   provisionWitness:={
    accepted:=rfl,descriptionNamed:=by cases b <;> decide},
   sourceEntry:=sourceEntry b,
   sourceWitness:={
    accepted:=rfl,versionNamed:=by cases b <;> decide,subjectNamed:=by cases b <;> decide},
   independenceEntry:={
    independenceSensitive:=false,independentRootsCertified:=false},
   independenceWitness:={
    valid:=Or.inl rfl},
   paymentEntry:={
    mode:=.paid,price:=(stateForRoute b).price,
     budget:={
      resourceId:=1,allocation:=6,spend:=(stateForRoute b).price.simpleTotal,disposition:=.accepted}},
   paymentWitness:={
    valid:=by cases b <;> decide},
   bridgeEntry:=bridgeEntry b,bridgeWitness:={
    accepted:=rfl},
   auditEntry:=auditEntry b,auditWitness:={
    accepted:=rfl,subjectNamed:=by cases b <;> decide,sourceLocated:=by cases b <;> decide},
   attributionEntry:=attribution b,
   attributionWitness:={
    executorNamed:=by cases b <;> decide,noHiddenExecutor:=rfl,
     observerAccounted:=Or.inr ⟨if b then "apparatus-observer" else "code-auditor",rfl⟩},
   residuals:=[],residualWitness:={
    allStatused:=by intro entry h; simp at h},
   nonclaims:=(paper2Receipt b).nonclaims,
   nonclaimWitness:={
    allExplicit:=by
     intro entry h
     simp only [paper2Receipt,List.mem_singleton] at h
     subst entry
     change ("No physical resource calibration or independent-origin assertion" : String) ≠ ""
     decide}}

/-- Actual before/after operational enablement, with the same source-independent
executable return for every unknown one-hot input. -/
def actualEnablement (b : Bool) : EnablementPurchaseWitness beforePackage afterPackage capabilityId :=
  {
  extension:=actualExtension,capabilityName:=capabilityId,capabilityNamed:=by decide,
   availableBefore:=initial.installed=some registeredCode,
   availableAfter:=∃ st, acquire 6 initial (routeCommands b)=some st ∧ st.installed=some registeredCode,
   notAvailableBefore:=by decide,
   availableAfterProof:=⟨stateForRoute b,route_run_return b,by cases b <;> rfl⟩,
   gate:=actualGate b,correctKind:=rfl}

def actualVerifiedReceipt (b : Bool) :
    VerifiedPurchaseReceipt beforePackage afterPackage capabilityId String String String String :=
  {
  purchase:=.enablement (actualEnablement b),receipt:=paper2Receipt b,itemMatches:=rfl,
   sourceRecorded:=by simp [actualEnablement,actualGate,paper2Receipt,BeforeBirds.VerifiedPurchase.gate],
   priceMatches:=rfl,
   bridgeRecorded:=by simp [actualEnablement,actualGate,paper2Receipt,BeforeBirds.VerifiedPurchase.gate],
   auditRecorded:=by simp [actualEnablement,actualGate,paper2Receipt,BeforeBirds.VerifiedPurchase.gate],
   timingMatches:=rfl,attributionMatches:=rfl,residualsMatch:=rfl,nonclaimsMatch:=rfl,acceptedDisposition:=rfl}

/-- The class of lawful presentations is inhabited; the protection statement
is not vacuous because of absent presentation maps. -/
def actual_identity_presentation :
    SourcePreservingPresentationEquiv beforePackage afterPackage beforePackage afterPackage
      String String String String String String String String where
  itemEquiv := Bijection.refl String
  sourceSeed_transport := by intro x; rfl
  sourceClosure_transport := by intro s x; rfl
  targetSeed_transport := by intro x; rfl
  targetClosure_transport := by intro s x; rfl
  «renaming» := ReceiptRenaming.identity
  localRenaming := LocalReceiptRenaming.identity String String String String
  sourcePackageId_transport := rfl
  targetPackageId_transport := rfl

/-- The generic full R7-style protection theorem instantiated with actual
paid/acquired/installed native-code purchases, not assumed verified records. -/
theorem actual_no_laundering_return (b : Bool)
    {β Lost₂ Added₂ Freed₂ Residual₂ : Type}
    {source₂ target₂ : TheoryPackage β}
    (equiv : SourcePreservingPresentationEquiv beforePackage afterPackage source₂ target₂
      String String String String Lost₂ Added₂ Freed₂ Residual₂) :
    NoPurchaseLaunderingConclusion equiv (actualVerifiedReceipt b) (paper2History b) :=
  BBR_T7_no_purchase_laundering equiv (actualVerifiedReceipt b) (paper2History b) (actual_purchase_occurs b)

/-- Full target-carrier quantifiers: both actual acquisitions remain distinct
under the SAME arbitrary lawful presentation into arbitrary target packages. -/
theorem actual_distinct_purchases_after_any_presentation
    {β Lost₂ Added₂ Freed₂ Residual₂ : Type}
    {source₂ target₂ : TheoryPackage β}
    (equiv : SourcePreservingPresentationEquiv beforePackage afterPackage source₂ target₂
      String String String String Lost₂ Added₂ Freed₂ Residual₂) :
    (transportVerifiedPurchaseReceipt equiv (actualVerifiedReceipt true)).receipt ≠
      (transportVerifiedPurchaseReceipt equiv (actualVerifiedReceipt false)).receipt := by
  intro he
  have keptFirst := (actual_no_laundering_return true equiv).pricePreserved
  have keptSecond := (actual_no_laundering_return false equiv).pricePreserved
  have changed := congrArg
    (fun r : BeforeBirds.EnrichedReceipt β Lost₂ Added₂ Freed₂ Residual₂ => r.price) he
  have hne : externalPrice ≠ internalPrice := by decide
  exact hne (keptFirst.symm.trans (changed.trans keptSecond))

/-- Even arbitrary lawful changes of item and receipt namespace cannot turn
one actual purchase into the differently priced acquisition of the same code. -/
theorem actual_no_lawful_acquisition_laundering
    (equiv : SourcePreservingPresentationEquiv beforePackage afterPackage beforePackage afterPackage
      String String String String String String String String) :
    (transportVerifiedPurchaseReceipt equiv (actualVerifiedReceipt true)).receipt ≠
      (actualVerifiedReceipt false).receipt := by
  intro he
  have preservedPrice := (actual_no_laundering_return true equiv).pricePreserved
  have changed := congrArg (fun r : BeforeBirds.EnrichedReceipt String String String String String => r.price) he
  have hne : externalPrice ≠ internalPrice := by decide
  apply hne
  exact preservedPrice.symm.trans changed

/-- Original lawful path data, preserving the actual purchase gate and receipt. -/
def actualRouteStep (b : Bool) : VerifiedRouteStep String String String String String :=
  {
  source:=beforePackage,target:=afterPackage,item:=capabilityId,certificate:=actualVerifiedReceipt b}

def actualPath (b : Bool) : PurchasePath String String String String String :=
  {
  route:=PurchaseRoute.single (if b then 1 else 2) 1 (actualRouteStep b),
   futurePermissions:=["execute the installed native program"]}

/-- Purchase holonomy on actual native-code acquisition paths. -/
theorem actual_purchase_path_holonomy : PurchaseHolonomy (actualPath true) (actualPath false) := by
  apply BBR_T10_purchase_holonomy
  · rfl
  · apply HolonomyDifference.price
    have hne : externalPrice ≠ internalPrice := by decide
    simpa [PurchasePath.genealogy,actualPath,PurchaseRoute.totalPrice,PurchaseRoute.single,
      PurchaseRoute.stepPriceSum,VerifiedRouteStep.price,actualRouteStep,actualVerifiedReceipt,paper2Receipt,
      stateForRoute,externalState,internalState,PriceProfile.add_zero] using hne

end SixBirdsBH.SoftHair.Receipts
