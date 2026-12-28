"""Install the private control shapes once for the 56 placements.

Clock-two positions and locations are physical indices. The ordinal
of a fine bank is a choice within an addressed menu. Every unselected
block has its same reserve at zero gain. Combine the two placements
only after expanding both to the same installed layout.

See RetimedInstalledMass.Installed and RetimedInstalledReturn.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q


def need(test, message):
    if not test:
        raise ValueError(message)


@dataclass(frozen=True)
class Site:
    position: str
    pad: str
    kind: str
    index: int
    width: Q

    def start(self):
        delay = Q(1,2) if self.kind=="wing" else Q(0)
        return delay + (2*self.index+1)*self.width


def locate(word, motor, row):
    p = motor.pulse
    w = p.window
    duration = p.bound[0]
    if ".fine." in w:
        pad, _, identifier = w.split(".")
        b = int(identifier)
        position = word.index(b)
        need(pad in ("a","b") and word[position]==b and
             duration==Q(1,812) and 0<=p.index<202,"undated wing")
        # A and B have their own proper intervals. The active bank
        # can move without moving the installed actuator intervals.
        return Site(f"2.{position}",pad,"wing",p.index,duration)
    if row.step.op=="local":
        pad = {"inner":"a","outer":"b"}[row.step.parameter]
        if w.startswith("2."):
            need(word[int(w[2:])] is None and (pad,p.index) in (("a",0),("b",1))
                 and duration==Q(1,12), "wrong local position")
        return Site(w,pad,"device",p.index,duration)
    # These windows identify a single guide, sending pad or
    # receiving site. The profile includes its motion and duration.
    if w.startswith(("early.","archive.")):
        region,arm,phase = w.split(".")
        need(phase in ("load","unload") and arm in ("a","b"),"unknown flight pad")
        holder = region+"."+arm if phase=="load" else region+".handler"
    else:
        need(w in ("1.admit","2.admit","3.release","4.release","5.transfer","6.transfer"),
             "unassigned body")
        holder = "b"
    return Site(w,holder,"private",p.index,duration)


@dataclass(frozen=True)
class MotorUse:
    motor: object
    law: str
    # The joint input and successor from Running, qualified by
    # placement, since term numbers are local to the emitter.
    reached: tuple


@dataclass(frozen=True)
class Cut:
    run: int
    joint: int
    domain: frozenset
    position: str
    kind: str

    def idle(self, site, successor):
        # The dormant Hamiltonian is zero on one actual material
        # register, tensored with identity on its entire complement.
        # Keep the location and state at which this law was used.
        need(site.position==self.position and site.kind==self.kind,
             "wrong idle cut")
        if site.kind=="device":
            side = {"a":"inner","b":"outer"}[site.pad]
            wire = f"raw.device.{site.position}.{side}"
        else:
            need(site.kind=="wing","unknown idle class")
            # This is ONLY identity. Even a bank that has already
            # been used is still present in the retained apparatus.
            wire = f"anc.0.{site.pad}z"
        need(wire in self.domain,"missing predeployed cell")
        need(successor==(self.run,self.joint),"idle action changed state")
        return wire


def reached_cuts(k, word, executed, t, stages, spaces):
    # The entire appointment is bounded by the previous return
    # and this position's send. Use the actual before/after keys
    # recovered from the emitted channels, not a clean path.
    stages = {s.row:s for s in stages}
    cuts = {}
    unused = set()
    for i,bank in enumerate(word):
        pos = f"2.{i}"
        left_name = "2."+("open" if i==0 else str(i-1))+".return"
        left = max(z for z,r in enumerate(t.rows) if r.step.window==left_name)
        right = next(z for z,r in enumerate(t.rows) if r.step.window==pos+".send")
        a = t.events[stages[left].channel].outgoing
        b = t.events[stages[right].channel].incoming
        cells = spaces[left+1]
        busy = tuple((s,q) for s,q in executed.items() if s.position==pos)
        count = 2 if bank is None else 404
        need(left+1+count==right and len(busy)==count,"changed appointment")
        current = a
        for z,(s,q) in enumerate(busy,left+1):
            ev = t.events[stages[z].channel]
            need(ev.incoming==current and q.reached==(k,current,ev.outgoing)
                 and ev.operation.motor==q.motor and spaces[z+1]==cells,
                 "unrelated reached drive")
            current = ev.outgoing
        need(current==b,"wrong post-appointment state")
        if bank is None:
            # Both ordinary slots have already run.
            cuts[pos] = Cut(k,b,cells,pos,"wing")
        else:
            # Both ordinary slots precede the first busy wing.
            cuts[pos] = Cut(k,a,cells,pos,"device")
            unused.update(f"raw.device.{pos}.{side}" for side in ("inner","outer"))
    need(unused==t.dormant,"wrong entrance selection")
    return cuts


@dataclass(frozen=True)
class Installed:
    site: Site
    options: frozenset

    def work(self):
        # Live.provision fixes the spare allowance to the sum over
        # these very commands of ||gain||_infty * ||generator||.
        return ("normSum",self.site,self.options)

    def reserve(self):
        # The symbol retains the whole operand of stockMass. This
        # includes every gain norm and matrix norm, not a row count.
        return ("stockMass",self.site,self.options,self.work())

    def serve(self, use, cut=None):
        p = self.reserve()
        if use is None:
            need(cut is not None,"unreached idle action")
            reached = (cut.run,cut.joint)
            wire = cut.idle(self.site,reached)
            return Filled(self,None,p,None,None,(wire,reached,reached),self.work())
        need((use.motor,use.law) in self.options,"foreign support")
        # Debit.check has equated these two pairings on the full
        # input. Stroke.on_row proves their cancellation at this q.
        loss = use.reached,use.motor,self.site
        return Filled(self,use,p,loss,loss,None,self.work())


@dataclass(frozen=True)
class Filled:
    panel: Installed
    motor: object
    fuel: tuple
    debit: object
    current: object

    identity: object
    allowance: object

    def read(self, expected, active, cut=None):
        need(self.allowance==expected.work(),"foreign work allowance")
        need(self.panel==expected and self.fuel==expected.reserve(),"different installed reserve")
        need(self.motor==active,"misplaced drive")
        if active is None:
            need(cut is not None and self.identity is not None,"unreached idle action")
            wire,prior,successor = self.identity
            need(cut.idle(expected.site,successor)==wire and prior==(cut.run,cut.joint),
                 "wrong idle stock")
            need(self.debit is None and self.current is None,"current in dormant branch")
        else:
            need(self.identity is None,"active drive replaced")
            need(self.debit==self.current==(active.reached,active.motor,expected.site),
                 "uncompensated drive")
        return expected.site,self.fuel


class Layout:
    def __init__(self):
        self.slots = {}
        self.plans = []
        self.cuts = []

    def add(self, word, charges, terms, stages, spaces):
        k = len(self.plans)
        placement = {}
        per_wing = {}
        for debit, row, incoming, outgoing, law in charges:
            m = debit.motor
            loc = locate(word,m,row)
            need(loc not in placement and debit.incoming==incoming,"multiple actuations")
            if loc.kind=="wing":
                wind = loc.position,loc.pad
                j = per_wing.get(wind,0)
                need(loc.index==j,"incomplete wing")
                per_wing[wind] = j+1
            self.slots.setdefault(loc,set()).add((m,law))
            placement[loc] = MotorUse(m,law,(k,incoming,outgoing))
        need(per_wing=={(f"2.{j}",a):202 for j,b in enumerate(word)
                        if b is not None for a in ("a","b")},"undated fine bank")
        if k==0:
            need(all(x is None for x in word),"start with fully local layout")
            self.base=tuple(placement)
        self.cuts.append(reached_cuts(k,word,placement,terms,stages,spaces))
        self.plans.append(placement)

    def programme(self):
        # The base list already includes the two local devices at
        # each clock-two address. Insert all 202 positions for
        # each wing at *each* eligible time. A logical fine bank
        # may be activated on at most one such pair of wings.
        layout = []
        last = {}
        for site in self.base:
            layout.append(site)
            if site.position.startswith("2.") and site.kind=="device" and site.pad=="b":
                for pad in ("a","b"):
                    for i in range(202):
                        layout.append(Site(site.position,pad,"wing",i,Q(1,812)))
        need(len(layout)==len(self.slots)==len(set(layout))
             and set(layout)==set(self.slots),"incomplete installation")
        for a in layout:
            q = a.position,a.pad
            need(last.get(q,0)<a.start() and 0<a.width and
                 a.start()+a.width<1,"overlap on the same body")
            last[q]=a.start()+a.width
        return tuple(Installed(x,frozenset(self.slots[x])) for x in layout)


    def complete(self,reject):
        hardware = self.programme()
        reference = tuple((item.site,item.reserve()) for item in hardware)
        used = absent = 0
        specific = Site("2.0","a","device",0,Q(1,12))
        first = Site("2.0","a","wing",0,Q(1,812))
        last = Site("2.9","a","wing",0,Q(1,812))
        local, wing = (next(x for x in hardware if x.site==site)
                       for site in (specific,first))
        for k,plan in enumerate(self.plans):
            cuts = self.cuts[k]
            entries = tuple(x.serve(plan.get(x.site),cuts.get(x.site.position))
                            for x in hardware)
            profile = tuple(z.read(x,plan.get(x.site),cuts.get(x.site.position))
                            for x,z in zip(hardware,entries,strict=True))
            need(profile==reference,"different support-indexed mass")
            selected = tuple((entry.panel.site,entry.motor) for entry in entries
                             if entry.motor is not None)
            need(selected==tuple(plan.items()),"changed active chronology")
            used += len(selected)
            absent += len(entries)-len(selected)
            if k==0:
                need(specific in plan and first not in plan,"missing local discriminator")
                active = local.serve(plan[specific])
                reject("uncompensated drive",lambda:replace(
                    active,current=None).read(local,plan[specific]))
            elif k==1:
                need(specific not in plan and first in plan,"no inactive discriminator")
                cut = cuts["2.0"]
                idle = local.serve(None,cut)
                cell,start,_ = idle.identity
                need(cell=="raw.device.2.0.inner","wrong 2.0 idle cell")
                reject("missing predeployed cell",lambda:local.serve(
                    None,replace(cut,domain=cut.domain-{cell})))
                reject("idle action changed state",lambda:replace(
                    idle,identity=(cell,start,(k,cut.joint+1))).read(local,None,cut))
                reject("wrong idle cut",lambda:local.serve(None,cuts["2.1"]))
                reject("foreign work allowance",lambda:replace(
                    idle,allowance=wing.work()).read(local,None,cut))
                need(idle.read(local,None,cut)==active.read(local,self.plans[0][specific]),
                     "lost reserve at 2.0")
                reject("different installed reserve",lambda:replace(
                    idle,fuel=wing.reserve()).read(local,None,cut))
                reject("current in dormant branch",lambda:replace(
                    idle,current=active.current).read(local,None,cut))
                reject("misplaced drive",lambda:active.read(local,None,cut))
        need(last in self.plans[-1] and first not in self.plans[-1]
             and self.plans[-1][last].motor.pulse.window=="a.fine.1","bank did not move")
        need(len(self.plans)==56 and used+absent==56*len(hardware),"omitted support")
        return len(hardware),used,absent
