"""Named finite operands for the actual retimed field and material actions.

A physical interpretation supplies ONE linear Cauchy preimage P on
tests for each dated pulse. In a finite chart the (u,v) coefficient
is ev_v(P(e_u)). Names are physical. Neither row numbers in a chosen
enumeration nor positions in a local setting list are arguments of P.
Compare restrictions as free linear expressions before substituting
any P. RetimedNamedSource and RetimedMountedReturn cover arbitrary
test families, both ordered slots and any actual intermediate time.

All private propagators use the uncut joint input at their own address.
The marginal and the full energy pairing are compared on a free matrix
unit. RetimedDatedCharge proves the equality through the running pulse.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q

if __package__:
    from . import retimed_cutoff_action as ca
else:
    import retimed_cutoff_action as ca


need = ca.need
INITIAL = ("m+.F", "m+.D")
COMPLEMENT = frozenset(("warm", "a.held", "b.held", "acoustic"))
# The first coordinate includes the mean. Every other retained wave
# family can be refined freely (the Lean test universe is unrestricted).
BASIS = (("I",0), ("spectator",0), ("spectator",1)) + tuple(
    (w,i) for w in ("old.compact","old.noncompact","warm","a.held","b.held","acoustic")
    for i in range(2))
KINDS = ("full field","execute","fair tensor","prepare")


def bank(w):
    # Number = 1,0 plus 3,2 in this order on the four slots.
    return tuple((w,i) for i in range(4))


def basis(rails, extra):
    return extra + tuple(x for w in rails for x in bank(w))


def order(xs, permutation):
    # Exercise genuinely different enumerations, including different
    # antecedent and image orders. Use the same physical names.
    n = len(xs)
    if n < 2:
        return xs
    r = permutation % n
    xs = xs[r:] + xs[:r]
    return xs[::-1] if permutation % 2 else xs


@dataclass(frozen=True)
class Field:
    place: tuple
    # The ordered family at the current stage, before and after the
    # call. The actual held output is appended before its restriction.
    before: tuple
    after: tuple
    added: tuple
    held: tuple

    def restrict(self, preimage):
        # Linear restriction by input coordinate evaluation. Compute
        # the physical test once, then project its old and new parts.
        tests = tuple(preimage(self.place, y) for y in self.after+self.held)
        old = tuple(tuple(p(x) for x in self.before) for p in tests)
        fresh = tuple(tuple(p(x) for x in self.added) for p in tests)
        return ca.Preimage(old, fresh)

    def verify(self, site, prior, extra, rails, permutation):
        # Derive the target by eliminating the active chart of the
        # actual physical row, independently of restrict().
        r, _, seed = site
        op = r.step.op
        need(self.place == site and self.before == prior, "wrong reached chart")
        need(len(set(prior)) == len(prior) and set(prior) == set(basis(rails,extra)),
             "basis loss")
        fresh = held = ()
        if op == "write":
            fresh = bank(seed[0])
            need(seed[0] == r.wires[1] and seed[0] not in rails, "wrong write column")
            rails = rails + (seed[0],)
        elif op in ("take","detach"):
            raw = r.wires[int(op=="take")]
            need(raw in rails, "wrong released bank")
            held = bank(raw)
            rails = tuple(w for w in rails if w != raw)
        output = basis(rails,extra)
        need(self.added == fresh and self.held == held, "wrong ladder orientation")
        need(self.after == order(output,permutation), "wrong output chart")
        # Give every coordinate of every test an independent variable.
        # In particular the compact and noncompact partners are never
        # identified. Compare after undoing the particular enumeration.
        actual = self.restrict(lambda a,y: lambda x: (a,y,x))
        formal = CoordinateCall(site,tuple(sorted(prior)),tuple(sorted(output)),fresh,held)
        formal.agrees(self,actual,lambda a,y: lambda x: (a,y,x))
        return rails,formal


@dataclass(frozen=True)
class CoordinateCall:
    """Normal form in physical names of the whole rectangular call."""
    place: tuple
    before: tuple
    after: tuple
    fresh: tuple
    held: tuple

    def agrees(self, chart, matrix, physical):
        output = chart.after+chart.held
        old = {x:i for i,x in enumerate(chart.before)}
        image = {y:j for j,y in enumerate(output)}
        need((self.place,self.fresh,self.held)==(chart.place,chart.added,chart.held)
             and self.before==tuple(sorted(old)) and self.after==tuple(sorted(chart.after))
             and len(image)==len(output) and len(old)==len(chart.before),
             "wrong physical domain")
        matrix.check(len(old),len(self.fresh))
        need(len(matrix.old)==len(output), "lost observation")
        for y in self.after+self.held:
            i = image[y]
            # Dual evaluation of P on a single named output. Both
            # arguments of the ordered pairing use this assignment.
            pull = physical(self.place,y)
            need(all(matrix.old[i][old[x]] == pull(x) for x in self.before),
                 "wrong old preimage")
            need(all(matrix.fresh[i][j] == pull(x) for j,x in enumerate(self.fresh)),
                 "wrong fresh preimage")


@dataclass(frozen=True)
class Motor:
    pulse: object
    wires: tuple
    generator: object
    sector: str

    def proper(self):
        # The serial number indexes a particular syntax expansion.
        # The shape includes the actual support and width.
        p = self.pulse
        return p.window,p.index,p.bound

    def validate(self, row, serial):
        w, g = row.wires,row.generator
        p = self.pulse
        need(p.nominal == (serial,row.area) and p.window==row.step.window and
             p.bound[0]>0 and p.bound[1:]==(0,0), "wrong physical clock")
        need(self.wires==w and self.generator==g and self.sector==row.sector,
             "wrong physical motor")
        need(len(set(w))==len(w)>0, "aliased actuator")
        # Dispatch to RetimedPrivateGenerators. I-W interchanges
        # the addressed orbital with the center. All embeddings
        # include the unused blocks and are zero off support.
        if row.step.op=="local":
            need((g.window,g.side,g.operands+(g.pointer,))==
                 (row.step.window,row.step.parameter,w),"detached mirror")
            return "on_programme"
        if g=="A4":
            need(w in (("occupied.F","F"),("occupied.D","D")),"wrong native supports")
        elif g=="P*X":
            need(row.step.op=="link" and w==row.step.wires,"wrong overlap")
        elif g[0]=="I-W":
            need(len(w)==1 and g[1] in (-1,1),"wrong orbital")
            return "on_orbit"
        elif g[0]=="I-tap":
            need(row.step.op=="tap" and w==row.step.wires, "wrong latch")
            return "on_pointer"
        elif g[0]=="P*P/ζ":
            need(g[1:]==w and row.area==("ζ",1),"wrong projector")
        else:
            need(g in (("central","I-H"),("central","-P")) and len(w)==1,
                 "unrecognized current")
        return "on_control"


@dataclass(frozen=True)
class Debit:
    """Tr_R and Tr_(R,J) on the very input of this running command.
    'outside' is the complement of motor.wires in domain. A label
    has a full matrix index, not just a successful flag.
    """
    incoming: int
    domain: frozenset
    motor: Motor

    def marginal(self, r, i, s, j):
        # Tr_R |r,i><s,j| = [r=s] |i><j|. Its pairing with A
        # reads A[j,i]. Keep the full input key in the expression.
        if r != s:
            return 0
        return self.incoming,self.motor,j,i

    def check(self, terms, row, before, after):
        # Extract the real unitary from the actual joint successor,
        # independently of the debit. Preserve the density argument
        # even if a different slot has the same generator.
        call, channel, k = terms.terms[after]
        kind, serial, emitted, (pulse,), left, right = terms.terms[channel]
        need(call=="apply" and kind=="execute" and left==right==self.domain
             and emitted==row and k==before==self.incoming, "wrong actuator input")
        need(set(row.wires)<=left and (
             pulse,row.wires,row.generator,row.sector)==(
             self.motor.pulse,self.motor.wires,self.motor.generator,self.motor.sector),
             "wrong actuator chart")
        code = self.motor.validate(emitted,serial)
        # Equality and inequality exhaust the spectator index cases.
        # i and j are *free indices*. The full energy charge uses
        # U†(1⊗A)U = 1⊗A by Stroke.on_row. Both occurrences of g
        # and both time arguments come from this same pulse.
        live = Motor(pulse,emitted.wires,emitted.generator,emitted.sector)
        for t in ("r","s"):
            full = (k,live,"j","i") if t=="r" else 0
            need(self.marginal(t,"i","r","j")==full, "wrong energy pairing")
        return code


@dataclass(frozen=True)
class Event:
    incoming: int
    outgoing: int
    operation: object


# Both local pointers exist at every eligible position. A fine
# choice replaces the commanded operation, never the device stock.
ORDINARY = frozenset(f"raw.device.2.{i}.{side}" for i in range(10)
                     for side in ("inner", "outer"))


def predeploy(g, base):
    class Predeployed(g.issuer.Supply):
        def verify(self, terms, spaces, producers, stages):
            # In the original check these two sets agree. Split them
            # here and verify every unselected device at every cut.
            devices = {w for w, kind in self.cells if kind == "Outcome x Unit"}
            need(ORDINARY <= devices and devices == set(producers) | ORDINARY,
                 "missing predeployed cell")
            unused = devices - producers.keys()
            need(all(unused.isdisjoint(row.wires) for row in terms.rows),
                 "unused pointer addressed")
            # Supply.verify checks the whole installation, including
            # injectCell and retention in every intermediate chart.
            super().verify(terms, spaces, devices, stages)
            terms.dormant = unused

    class Fixed(base):
        def __init__(self, packets, rows, slots, spaces):
            super().__init__(packets, rows, slots, spaces)
            self.input_chart = g.issuer.Supply.split(spaces[0])

        def node(self, *args):
            key = super().node(*args)
            if args[0]=="initial":
                need(self.supply==self.input_chart,"foreign common entrance")
                self.supply = Predeployed(self.supply.cells,self.supply.rest)
            return key
    return Fixed


def instrument(c, placement, extra=BASIS):
    """Emit the real joint action, in parallel with the comparison.
    The latter's Stage.src is the clean comparison input and must
    never be used for the actuator.
    """
    class Running(predeploy(c.g,c.PhysicalTerms)):
        def __init__(self, packets, rows, slots, spaces):
            super().__init__(packets, rows, slots, spaces)
            self.opening = len(self.before)
            self.warm = self.entrance = self.now = None
            self.preparation = {}
            self.events = {}
            self.n = 0
            self.rails = INITIAL
            self.chart = order(basis(self.rails,extra),placement)
            self.initial_chart = self.chart

        def node(self, *args):
            key = super().node(*args)
            # Specialize the physical state at 0.open. Compose the actual
            # joint preparation from the same mixture used in Supply.compare,
            # including both forgotten coins. The comparison's clean src
            # at a later stage is never an argument to this calculation.
            if args[0] == "initial":
                need(self.warm is None, "two inlet states")
                block = super().node("injectCell",self.supply.rest,self.supply.cells,"j")
                self.warm = super().node("Console.loaded",self.supply.cells,block)
                self.entrance = self.now = self.warm
            if (args[0] in KINDS + ("trace private coin and remember",)
                    and args[1] < self.opening and key not in self.preparation):
                need(self.now is not None and not self.events, "mistimed preparation")
                need(args[2:4] == self.before[args[1]], "foreign physical inlet")
                value = self.act(key,self.now)
                self.preparation[key] = (self.now,value)
                self.entrance = self.now = value
            if args[0] in KINDS and args[1]>=self.opening and key not in self.events:
                kind,i,r,ps,left,right = args
                if kind=="full field":
                    site,_ = self.actions[key]
                    op = r.step.op
                    new = old = ()
                    if op=="write":
                        raw = r.wires[-1]
                        new = bank(raw)
                        self.rails += (raw,)
                    elif op in ("take","detach"):
                        raw = r.wires[-1] if op=="take" else r.wires[0]
                        old = bank(raw)
                        self.rails = tuple(w for w in self.rails if w!=raw)
                    self.n += 1
                    keep = order(basis(self.rails,extra),placement+self.n)
                    operator = Field(site,self.chart,keep,new,old)
                    self.chart = keep
                elif kind=="execute":
                    pulse, = ps
                    a = Motor(pulse,r.wires,r.generator,r.sector)
                    operator = Debit(self.now,left,a)
                else:
                    operator = (kind,r.wires,r.generator)
                value = self.act(key,self.now)
                self.events[key] = Event(self.now,value,operator)
                self.now = value
            return key
    return Running


def check_chart(t, stages, pushed, placement, book, extra=BASIS):
    """No later-state input. Check every predecessor in physical order.
    book is the union of the installed private menus. Its absent
    entries are the zero-drive blocks with the same stockMass.
    """
    prior, clock = t.entrance, t.initial_chart
    calls, charges, supplies = [], [], 0
    rails = INITIAL
    seen = set()
    for stage in stages:
        i = stage.row
        if i < t.opening:
            continue
        ch = stage.channel
        need(stage.links[0].real==ch, "charged the clean comparison")
        event = t.events[ch]
        need(prior==event.incoming and t.terms[event.outgoing]==("apply",ch,prior),
             "wrong reached state")
        kind,serial,r,ps,left,right = t.terms[ch]
        need(i==serial and r==t.rows[i] and set(rails) | COMPLEMENT <= left,
             "wrong source frame")
        m = event.operation
        if isinstance(m,Field):
            p = pushed[len(calls)]
            need(kind=="full field" and p.prior==len(calls)-1 and
                 t.actions[ch]==(p.address,p.action), "wrong emitted pullback")
            rails,canonical = m.verify(p.address,clock,extra,rails,placement+len(calls)+1)
            need(set(rails) | COMPLEMENT <= right, "missing outgoing cell")
            clock = m.after
            calls.append((canonical,p.action))
        else:
            need(not (set(r.wires) & (set(rails) | COMPLEMENT)), "private live test")
            if isinstance(m,Debit):
                law = m.check(t,r,prior,event.outgoing)
                support = m.motor.proper()
                need(support not in seen, "overlapping clock")
                seen.add(support)
                # Retain this actual installed motor. If another
                # setting uses the same profile the reserve contains
                # BOTH choices. No branch or input selects the reserve.
                book.setdefault(support,set()).add((m.motor,law))
                charges.append((m,r,prior,event.outgoing,law))
            else:
                need((kind,r.wires,r.generator)==m and
                     (kind,r.generator) in (("prepare","thermal"),("fair tensor","uniform"))
                     and not set(r.wires) & left and
                     right==left.union(r.wires),"unmatched private supply")
                supplies += 1
        prior = event.outgoing
    need(prior==t.now and len(t.events)==len(charges)+supplies+len(calls)
         and len(calls)==len(pushed)==487 and len(rails)==6, "incomplete real word")
    return tuple(calls),charges,supplies


def witness(a, u):
    """One exact test of the free law. Activate a real 3-4-5
    rotation at the first return, in physical names only."""
    row = a[0]
    if row.step.window=="1.open.return":
        mate = row.wires[1]
        w,j = u
        if w in ("spectator",mate) and j in (0,1):
            v = ("spectator" if w==mate else mate,j)
            off = Q(4 if w==mate else -4,5)
            return lambda x: Q(3,5) if u==x else off if x==v else 0
    return lambda x: int(x==u)


def fault(a,u):
    if a[0].step.window=="1.open.send" and u[0]=="spectator":
        return lambda x: (Q(5,4) if x==u else Q(3,4) if x[0]==u[0] else 0)
    return witness(a,u)


def exercise(t, pushed, canonical, charges, reject):
    # Evaluate from the single physical oracle. No caller-supplied
    # list of matrices is passed to the actual propagation check.
    first,second = (v.operation for v in t.events.values() if isinstance(v.operation,Field)
                    and v.operation.place[0].step.window in ("1.open.send","1.open.return"))

    def read(physical):
        names = first.before
        def start(i,j):
            x,u = names[i]
            y,v = names[j]
            if x=="I" or y=="I":
                return int(i==j)
            if x!=y or u^1!=v:
                return 0
            return (Q(1,2) if x in INITIAL else 0) + (u%2==0)
        state = ca.View(tuple(int(w=="I") for w,_ in names),
                        ca.matrix(len(names),start))
        ((middle,_),(end,price)) = ca.run(state,pushed[:2],(
            ca.At(p.place,p.restrict(physical)) for p in (first,second)))
        def xx(frame, v):
            ij = [frame.after.index(("spectator",i)) for i in (0,1)]
            return sum(v.second[i][j] for i in ij for j in ij)
        return xx(first,middle),xx(second,end),price

    need(read(witness)==(1,Q(121,25),Q(127,25)) and
         read(fault)==(4,Q(148,25),Q(136,25)), "inert squeeze")
    # At FIXED P the changed row must now fail, before readout.
    f = first.restrict(witness)
    canonical[0][0].agrees(first,f,witness)
    reject("wrong old preimage",
           lambda:canonical[0][0].agrees(first,first.restrict(fault),witness))
    wrong = replace(f,fresh=tuple(row[::-1] for row in f.fresh))
    reject("wrong fresh preimage",lambda:canonical[0][0].agrees(first,wrong,witness))
    reject("wrong physical domain",lambda:canonical[1][0].agrees(
        replace(second,held=second.held[::-1]),second.restrict(witness),witness))
    debit,row,before,after,_ = charges[0]
    other = charges[1][0]
    reject("wrong actuator input",lambda:replace(debit,incoming=other.incoming).check(
        t,row,before,after))
    reject("wrong actuator chart",lambda:replace(debit,motor=other.motor).check(
        t,row,before,after))
    return read(witness)


def evolve(t, pushed, canonical, preimage, means, pair):
    """Apply the occupied programme in this placement. 'preimage'
    is a map on named Cauchy tests. The only other inputs are the
    two forms at the shared entrance. The issued channel supplies
    both operands, their order, and any price before restricting.
    """
    basis_in = t.initial_chart
    state = ca.View(tuple(means(x) for x in basis_in),
                    tuple(tuple(pair(x,y) for y in basis_in) for x in basis_in))
    calls = (v.operation for v in t.events.values() if isinstance(v.operation,Field))
    for j,(step,mounted,frame) in enumerate(zip(pushed,canonical,calls,strict=True)):
        source,act = mounted
        need(step.prior==j-1 and frame.before==basis_in and
             step.address==source.place and step.action==act,"detached live input")
        matrix = frame.restrict(preimage)
        source.agrees(frame,matrix,preimage)
        state,price = act(state,matrix)
        basis_in = frame.after
        # The reached state stays in its own chart. Reindex only
        # the observations offered for cross-placement comparison.
        q = tuple(basis_in.index(x) for x in source.after)
        yield (tuple(state.first[i] for i in q),
               tuple(tuple(state.second[i][h] for h in q) for i in q),price)


def full_control(t, pushed, canonical):
    def pair(a,b):
        x,u = a
        y,v = b
        if x=="I" or y=="I":
            return int(a==b)
        if x!=y or u^1!=v:
            return 0
        return (Q(1,2) if x in INITIAL else 0) + (u%2==0)
    trace = tuple(evolve(t,pushed,canonical,witness,lambda a:int(a[0]=="I"),pair))
    bills = [v for _,_,v in trace if v is not None]
    need(len(bills)==211 and bills[0]==Q(127,25) and
         bills.count(2)==2 and bills.count(7)==208, "nominal reached bill")
    i = canonical[-1][0].after.index(("spectator",1))
    j = canonical[-1][0].after.index(("spectator",0))
    need(trace[-1][1][i][j]==Q(48,25), "lost spectator")
    return trace
