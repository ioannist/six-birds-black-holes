#!/usr/bin/env python3
"""Specialize the emitted six-wire programme to the long narrowed receiver.

The joint station is the full two-way map of NarrowStation.literal. Its
two inputs are transported before any late service. Never reset a second
rail at D release. Price the literal joint preparation once. The service
bounds in RetimedCalendar use the largest complete contact, and include
the actual reciprocal visits. Real varying supports, density propagation
and the action on the represented complement are spacetime/QFT inputs.
"""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from types import SimpleNamespace

if __package__:
    from . import check_protected_context_execution as g
    from . import retimed_cutoff_action as cutoff
    from . import retimed_mounted as mounted
else:
    import check_protected_context_execution as g
    import retimed_cutoff_action as cutoff
    import retimed_mounted as mounted

m, require = g.m, g.require


# Each positive coefficient is the square root of the indicated
# rational. This is precisely WholeRadiationChart.signal for every
# cutoff, using the untruncated ordered ladder forms before restriction.
SIX = ((((6,0), Q(1,2)), ((0,6), Q(1,2))), (((3,3), Q(1)),))
SINGLE = ((((1,0), Q(1)),), (((0,1), Q(1)),))
LADDER = tuple(product((0,1), (-1,1)))


def ordered(code, word):
    result = []
    for left,right in product(code, repeat=2):
        value = Q()
        for (u,s),(v,t) in product(left,right):
            y = list(v)
            p = s*t
            for i,k in reversed(word):
                p *= y[i]+(k == 1)
                y[i] += k
                if not p:
                    break
            if tuple(y) == u:
                root = Q(isqrt(p.numerator), isqrt(p.denominator))
                require(root**2 == p, "irrational coefficient cannot be discarded")
                value += root
        result.append(value)
    return tuple(result)


def compression():
    zero = (0,0,0,0)
    identity = (1,0,0,1)
    for code in (SIX,SINGLE):
        require(ordered(code, ()) == identity, "isometry")
        for a in LADDER:
            require(ordered(code, (a,)) == zero, "mixed row sees old or other bank")
        for k,l in product((-1,1), repeat=2):
            sums = [0]*4
            for i,j in product((0,1), repeat=2):
                block = ordered(code, ((i,k),(j,l)))
                if code == SIX:
                    x = (3+(k == -1)) if i == j and k != l else 0
                    require(block == (x,0,0,x), "visible fresh-bank tensor")
                if i == j:
                    sums = [u+v for u,v in zip(sums,block)]
            x = ((6 if code == SIX else 1)+2*(k == -1)) if k != l else 0
            require(sums == [x,0,0,x], "different rail sums")
    # An unpaired number read on a literal station rail would see
    # the actual logical input. Independent equal profiles are essential.
    require(ordered(SINGLE, ((0,1),(0,-1))) == (1,0,0,0), "negative control")
    return 2*(1+4+16)*4


PAIR = ("m+.F", "m+.D")
JOINT = "prepared joint literal F,D and exact narrowed return"
HOLD = "disconnected D hold, exact phase"


def service(window):
    """Ordinal, reserved stage. The end hold can occupy the tail of 10."""
    parts = window.split(".")
    if parts[0] not in ("3","4","5","6"):
        return None
    t = int(parts[0])
    x = parts[1]
    if x in ("release","owner","transfer"):
        k = 0
    elif x == "open":
        k = 1
    elif x.isdecimal():
        require(int(x) < 8, "overbooked local position")
        k = 2+int(x)
    elif x == "end":
        k = 10
    else:
        require(x == "pad" and 10 <= int(parts[2]) < 16, window)
        k = int(parts[2])
    return t,k


def installed(word):
    rows, marks, extra, packets = g.calendar(word)
    # Combine the old precontact rows at one earlier appointment.
    # Preserve the second date as a genuine occupied hold, and keep
    # all original raw cells. The first F handoff and every intervening
    # F/bank operation must avoid the entire still-held D.
    release = []
    for i,r in enumerate(rows):
        if r.step.window in ("3.release","4.release") and r.rule == "field":
            require(r.wires == (PAIR[len(release)],), r)
            release.append(i)
    a,b = release
    require(all(PAIR[1] not in r.wires for r in rows[a+1:b]), "D used prematurely")
    require(rows[a+1].step.op == rows[b+1].step.op == "detach", "missing harvest")
    for i,key,wires in ((a,JOINT,PAIR),(b,HOLD,PAIR[1:])):
        s = replace(rows[i].step, wires=wires, parameter=key)
        if i == a:
            s = replace(s, window="narrowed")
        rows[i], = g.translated(s)
        require(m.decode(s,(rows[i],)) == s, "inconsistent joint action")
    require(all(PAIR[0] not in r.wires and PAIR[1] not in r.wires for r in rows[:a]),
            "moved inlet before station")
    require(rows[a-1].step.window == "late-join", "missing owner guides")
    clock = [service(r.step.window) for r in rows[a+1:]]
    active = [x for x in clock if x is not None]
    require(active == sorted(active) and clock[:len(active)] == active, "late schedule")
    require(all(r.step.window.startswith("archive.") for r in rows[a+1+len(active):]),
            "nonmaterial aftercare")
    times = {s.window: i for i,s in marks}
    require(times["receipt"] < a < times["3.open"] < b < times["4.open"], "cut dates")
    for j in range(3,7):
        for k in range(11):
            slots = [r for h,r in zip(clock,rows[a+1:],strict=True) if h == (j,k)]
            require(slots, "unissued stage")
            if k == 0:
                require(not any(r.step.op in ("local","write","take") for r in slots),
                        "overlap with release")
                continue
            key = str(j)+"."+("open" if k == 1 else "end" if k == 10 else str(k-2))
            require(sum(r.step.op == "write" for r in slots) == j, "partial aperture")
            expected = 0 if (j,k) == (6,10) else j
            require(sum(r.step.op == "take" for r in slots) == expected, "changed return")
            require(sum(r.step.op == "local" for r in slots) == int(2 <= k < 10),
                    "wrong instruction")
            index = times[key]
            require(rows[index-1].step.op == "write" and
                    (not expected or rows[index].step.op == "take"), "wrong observation")
        require(all(p in range(16) for t,p in active if t == j), "missing proper interval")
    return rows,marks,extra,packets,a,b


def source_word(rows, slots, spaces):
    """The actual order of field-facing drives. Retain the whole old
    operand even when a preceding pickup yielded only its fallback.
    The input of a writer adds just (support 2, true) to that operand.
    Compare physical positions as well as operator and tag addresses.
    """
    live, spent, result = {}, set(), []
    for i, (r, ps) in enumerate(zip(rows, slots, strict=True)):
        if not r.field:
            continue
        op, w = r.step.op, r.wires
        appointments = []
        for p in ps:
            nominal = p.nominal
            if r.rule not in ("labs", "receive"):
                require(nominal == (i, r.area), "wrong area slot")
                # i is only the serial number inside this particular
                # elaboration of the local operations. The proper date
                # is fixed by window, index, width and rate.
                nominal = r.area
            appointments.append(replace(p, nominal=nominal))
        prepared = None
        if op in ("take", "write"):
            q, raw = w
            tag = "tag."+r.step.window+"."+raw
            require(r.rule == "spin" and r.generator == "tagged exchange"
                    and r.area == m.HALF and len(ps) == 1
                    and ps[0].guard == "open_area", "exchange not at center")
            if op == "write":
                require(raw not in live and raw not in spent and q in spaces[i]
                        and spaces[i+1]-spaces[i] == {raw, tag}, "writer not fresh")
                # Source.center and Source.writer. No condition on q.
                prepared = (raw, (3, 3), tag, True)
                live[raw] = tag
            else:
                require(raw in live and live[raw] != tag and live[raw] in spaces[i]
                        and spaces[i+1]-spaces[i] == {q, tag}, "take lost a sector")
                # Source.detach. Newly held q may be fallback. The full
                # earlier raw and both tags are retained in the complement.
                spent.add(raw)
                live.pop(raw)
                prepared = (q, 0, tag, False)
        result.append((r, tuple(appointments), prepared))
    require(len(live) == 6 and len(spent) == 209 and spent <= spaces[-1],
            "stock not accounted for")
    return tuple(result)


class PhysicalTerms(g.ReadTerms):
    """Compile the full field operands when the physical channel is emitted.

    A single common entrance contains all acquisition and transduction.
    After it, each instruction is a function of its own old preimage
    and the reached input. There is no independent readout program.
    """
    def __init__(self, packets, rows, slots, spaces):
        super().__init__(packets)
        self.addresses = source_word(rows,slots,spaces)
        self.fixed = {}
        self.actions = {}
        self.wired = {}
        start = next(i for i,r in enumerate(rows) if r.step.op == "local")
        self.before = tuple((rows[i],slots[i]) for i in range(start))
        bank = tuple(tuple(ordered(SIX,(u,v))[0] for v in LADDER) for u in LADDER)
        fields = tuple(i for i,r in enumerate(rows) if r.field)
        for i,where in zip(fields,self.addresses,strict=True):
            self.wired[i] = (where,slots[i],spaces[i],spaces[i+1],i < start,
                             bank if rows[i].step.op == "write" else ())

    def node(self, *args):
        tag = super().node(*args)
        if args[0]=="full field":
            _,i,r,ps,left,right = args
            where,dates,a,b,early,kernel = self.wired[i]
            require((r,ps,left,right)==(where[0],dates,a,b),"not emitted on this slot")
            if early:
                require(r.step.op in ("field","receive","select"),"early write")
                self.fixed[tag] = where
            else:
                require(r.step.op not in ("receive","select"),"later preparation")
                self.actions[tag] = (where,cutoff.gate(r,kernel))
        return tag

    def occupied_word(self, stages):
        seen, steps = [], []
        for s in stages:
            if s.channel in self.fixed:
                require(not steps,"preparation after setting")
                seen.append(self.fixed[s.channel])
            elif s.channel in self.actions:
                steps.append(self.actions[s.channel])
        require(len(seen)==16 and len(steps)==487 and
                tuple(seen)+tuple(w for w,_ in steps)==self.addresses,
                "missing occupied operation")
        return tuple(steps)


def actual_states(terms, stages, rows, capture, hold):
    """Recover every actual input backwards from the last insertion.

    The expressions are free in each calibrated full matrix action.
    No cancellation is permitted here, even on a nominally idle input.
    Only comparison-only rows have no physical action. The prepared
    prefix includes the original warm mixture and both private traces.
    """
    current = terms.now
    reached = {len(rows): current}
    keyed = {s.row:s for s in stages}
    require(len(keyed)==len(stages), "duplicate dated action")
    for i in reversed(range(len(rows))):
        if i in keyed and keyed[i].channel is not None:
            s = keyed[i]
            ch = s.channel
            require(terms.terms[ch][1:3] == (i,rows[i]) and s.links[0].real == ch,
                    "undated operation")
            if i < terms.opening:
                before,after = terms.preparation[ch]
            else:
                event = terms.events[ch]
                before,after = event.incoming,event.outgoing
            require(current==after and terms.terms[current]==("apply",ch,before),
                    "foreign actual predecessor")
            current = before
        else:
            require(rows[i].rule in ("free","choose"), "missing real operation")
        reached[i] = current
    require(terms.entrance==reached[terms.opening] and terms.warm==current,
            "changed pre-setting state")
    for i,key,wires in ((capture,JOINT,PAIR),(hold,HOLD,PAIR[1:])):
        stage = keyed[i]
        event = terms.events[stage.channel]
        require(isinstance(event.operation,mounted.Field) and
                rows[i].generator==key and rows[i].wires==wires and
                (event.incoming,event.outgoing)==(reached[i],reached[i+1]),
                "wrong station input or continuation")
        # Replacing the reached reference by the clean comparison
        # would give a different free expression at this very address.
        require(event.incoming != stage.src, "clean hybrid used as source")
    return reached


def stopped_state(terms, reached, end):
    """Evaluate the warm measured suffix from the opposite end.

    Supply.compare verified its last selector against the occupied
    operand fold. Compare the input to this selector before tracing or
    grouping any record. Include the same unselected cells on both legs.
    """
    _,suffix,_ = terms.terms[terms.first]
    _,selector,_ = terms.terms[terms.last]
    require(("deliver",suffix,terms.warm) in terms.ids, "not the paid warm input")
    state = terms.warm
    tail = suffix
    while tail != selector:
        kind,channel,tail = terms.terms[tail]
        require(kind in ("via","prepend"), "changed measurement")
        state = terms.ids["apply",channel,state]
    require(state==reached[end], "different reached insertion and measurement")
    return terms.call(selector,state)


def checked(word, all_cuts):
    rows, marks, extra, packets, a, b = installed(word)
    slots, spaces = m.date(rows), g.charts(rows,extra | mounted.ORDINARY)
    issuer = SimpleNamespace(g=g,PhysicalTerms=PhysicalTerms)
    terms = mounted.instrument(issuer,0)(packets,rows,slots,spaces)
    stages = m.emit(terms,rows,slots,spaces)
    terms.bind(rows,slots,spaces,stages,marks)
    reached = actual_states(terms,stages,rows,a,b)
    largest = Counter()
    for stop in marks:
        end, mark = stop
        t = service(mark.window)
        if mark.window not in packets:
            endpoint = m.terminal(terms,rows,end,mark,spaces[end],False)
            kind, _, _, projection = terms.terms[endpoint]
            require(kind == "diagonal and group" and isinstance(projection,g.LocalProjection),
                    "ordinary stop left raw")
            g.exercise_local(projection,mark.window,terms.paired)
        if not all_cuts and mark.window not in ("receipt","6.7","6.end","field-off") and not (
                t and t[1] == 1):
            continue
        finite, prices = terms.supply.compare(terms,rows,slots,spaces,stages,stop)
        stopped_state(terms,reached,end)
        require(prices[JOINT] == int(a < end) and prices[HOLD] == int(b < end),
                "wrong beginning or duplicate preparation")
        require(prices["precontact occupied quadratures"] == 0, "earlier station retained")
        if mark.window in packets:
            g.route_prices(rows,slots,stages,end,prices,finite)
        else:
            require(terms.ordinary[mark.window] == 2, "missing local grouping in comparison")
        largest |= Counter(finite=finite, normal=sum(prices.values()))
    require(len(terms.ordinary) == 73, "missing ordinary mark")
    require(terms.used == Counter(receipt=1, **{"field-off":1}), "generic delivery")
    require(largest["finite"] <= 12000 and largest["normal"] <= 1400, largest)
    return largest, ((terms.input_chart,terms.before),terms.addresses,terms.occupied_word(stages))


def check():
    units = compression()
    largest = Counter()
    cases = list(g.placements())
    require(len(cases) == 56, "missing early placement")
    physical = None
    for word in cases:
        charges, drives = checked(word, all_cuts=True)
        largest |= charges
        if physical is None:
            physical = drives
        require(drives == physical, "source depends on local setting")
    return dict(ordered_entries=units, common_drives=len(physical[1]), placements=len(cases), local_reads=73*len(cases), services=4, stages=16, **largest)


if __name__ == "__main__":
    print(check())
