#!/usr/bin/env python3
"""Check the charged insertion sites in the original emitted-reader programme.

Use the same free-expression inference checker and actual tagged exchange
as the matched histories. Keep both quantum references and the entire
output devices before the final instrument projection. A local command
is parametrized by Console.local_action, including its idle block. The
two-site fine primitive has separate local columns and two prepared
pairs per call. Only this operation depends on nonlocal preparation.
No parameter represents arbitrary access across the two sites.
"""
from collections import Counter
from itertools import combinations
from dataclasses import dataclass, replace
from fractions import Fraction as Q

if __package__:
    from . import check_normal_context_execution as context
    from . import issued_context_rows as issuer
else:
    import check_normal_context_execution as context
    import issued_context_rows as issuer

m, nf, require = context.m, context.nf, context.require
Step = m.Step
ORDER = ("b", "b.flag", "F", "D", "a", "a.flag")
REF = ("Ref", "E_F")
EXTRA = frozenset(("raw.Ref", "raw.E_F", "pool"))


def bank(index, before):
    # The eight warm cells of this call use the actual diagonal law.
    # Their whole pattern is accounted for by Console.supply rather
    # than charging their replacement a second time in emit.
    for s in context.fine():
        if s.op == "new" or (s.window == "preflight") != before:
            continue
        def name(w):
            if w in nf.BANK:
                return f"anc.{index}.{w}"
            if w in context.RECORD:
                return f"raw.report.{index}.{w}"
            return w
        yield replace(s, window=f"{s.window}.{index}", wires=tuple(map(name, s.wires)))


def placements():
    # The local programs at the two stations can be disjoint subsequences.
    # Use a full paired slot for each early instruction. Deleting idles
    # then gives the original order at each site. Bank names follow the
    # invocation number, independently of absolute placement.
    for count in range(3):
        for sites in combinations(range(10), count):
            word = tuple(sites.index(i) if i in sites else None for i in range(10))
            live = tuple(i for i in word if i is not None)
            require(live == tuple(range(count)), "lost fine bank")
            seen = set()
            for a in live:
                halves = set()
                for s in bank(a, True):
                    halves.update(s.wires)
                require(len(halves) == 4 and not halves & seen, "overlapping halves")
                seen |= halves
                for s in bank(a, False):
                    site = s.window[0]
                    for w in s.wires:
                        if w in halves or w.startswith("raw.report."):
                            require(w.split(".")[-2 if w.endswith(".seen") else -1][0] == site,
                                    "fine crossing")
                        else:
                            require(w == site, "wrong local data")
            yield word


def ports(word):
    # This is the resource envelope. At each address use only the
    # intended original action, padded by identity on all other blocks.
    yield Step("front", "field", ("warm", "acoustic"), "spent warm with Gibbs purifier")
    for a in range(2):
        yield from bank(a, True)
        yield Step(f"deploy.{a}", "field", tuple(f"anc.{a}.{q}" for q in nf.BANK),
                   "bank transport and storage")
    yield Step("joint", "field", ("a.held", "b.held"), "ordered state and acquisition")
    for site in ("a", "b"):
        yield from m.producer(site)
    for j in range(7):
        active = tuple("late."+q if q in ORDER[4:] else q for q in ORDER[:j])
        if j in (1, 2):
            q = active[-1]
            yield from m.load(f"{j}.admit", nf.IN[q], q)
        elif j in (3, 4):
            q = active[-1]
            label = f"{j}.release"
            yield Step(label, "field", ("m+."+q,), "precontact occupied quadratures")
            yield Step(label, "detach", ("m+."+q, "occupied."+q, "tag."+q))
            yield Step(label, "handoff", ("occupied."+q, q))
        elif j in (5, 6):
            # Identical logical label in the new holder chart.
            q = ORDER[j-1]
            yield Step(f"{j}.owner", "field", (q,), "arrived owner and storage")
            yield from m.load(f"{j}.transfer", q, "late."+q)
        yield from m.free_face(f"{j}.open", active)
        for k in range(10 if j <= 2 else 8):
            label = f"{j}.{k}"
            if j == 2 and word[k] is not None:
                yield from bank(word[k], False)
            else:
                if j <= 2:
                    yield Step(label, "local", ("a", "a.flag"), "inner")
                yield Step(label, "local", active+("pool",), "outer")
            yield from m.free_face(label, active)
        if j == 2:
            yield from m.free_face("receipt", active)
            yield Step("late-join", "field", active+("pool",), "reciprocal return and guide")
        elif j > 2:
            # One additional whole face after the list.
            if j < 6:
                yield from m.free_face(f"{j}.end", active)
                for k in range(10, 16):
                    yield Step(f"{j}.pad.{k}", "idle", active)
            else:
                for q in active:
                    yield Step("6.end.send", "write", (q, "raw."+q))
                yield Step("6.end", "mark", active)


def translated(s):
    if s.op == "tap":
        yield m.spin(s, s.wires, ("I-tap", s.parameter), m.HALF, "visible digit only")
        return
    if s.op != "local":
        yield from m.lower(s)
        return
    yield issuer.lower(s)


class Appointments:
    """Assign the physical stock of each contact, retaining its complement."""
    def __init__(self):
        self.inside = {}
        self.outside = {}

    def visit(self, s):
        if s.op == "mark":
            require(tuple(self.outside) == s.wires, "partial aperture")
            return replace(s, wires=tuple(x.removeprefix("raw.") for x in self.outside.values()))
        if s.op in ("write", "take"):
            x, y = s.wires
            require(y == "raw."+x, s)
            if s.op == "write":
                require(x not in self.outside, "unrecovered bank")
                raw = "raw."+s.window+"."+x
                self.outside[x] = raw
                return replace(s, wires=(self.inside.get(x, x), raw))
            require(x in self.outside, "unwritten bank")
            raw = self.outside.pop(x)
            require(raw == "raw."+s.window.removesuffix(".return")+".send."+x, "wrong cell")
            self.inside[x] = "receiver."+s.window+"."+x
            return replace(s, wires=(self.inside[x], raw))
        require(not self.outside, "use before recovery")
        return replace(s, wires=tuple(self.inside.get(q, q) for q in s.wires))


def layout(late, rounds, inside, old):
    """Digit selectors at each pad. None denotes a private idle.

    rounds contains the released wire count + the selected pool
    at each native measurement. inside contains a pair of local
    widths for each infaller call, in (inside,outside) order.
    """
    w = 7 if late else 3
    require(len(rounds) <= 2 and len(inside) <= 2, "record resources")
    a, b = [None]*4, [None]*(2*w+5)
    for k, size in enumerate(rounds):
        require(0 <= size <= w, "unreleased position")
        for i in range(size):
            b[w*k+i] = ("native", k, i)
    for j, (inner, outer) in enumerate(inside):
        require(0 <= inner <= 2 and outer in (0, 2), "local width")
        for i in range(inner):
            a[2*j+i] = ("inside", j, i)
        for i in range(outer):
            b[2*w+2*j+i] = ("outside", j, i)
    if old:
        b[-1] = ("exposed", 0, 0)
    return tuple(a), tuple(b)


def widths():
    # The value of each actual axis is Mail.digit. Test every
    # address and every slot count, including no exposure at all.
    from itertools import product
    count = 0
    for late, old in product((False, True), repeat=2):
        w = 7 if late else 3
        kinds = ((0, 0), (1, 0), (2, 0), (2, 2))
        for r, k in product(range(3), repeat=2):
            for rounds in product(range(w+1), repeat=r):
                for inside in product(kinds, repeat=k):
                    a, b = layout(late, rounds, inside, old)
                    active = [x for x in a+b if x is not None]
                    require(len(active) == len(set(active)) ==
                            sum(rounds)+sum(sum(z) for z in inside)+old, "overlap")
                    require(len(a) == 4 and len(b) == (19 if late else 11), "capacity")
                    require(all(x is None or x[0] == "inside" for x in a) and
                            all(x is None or x[0] != "inside" for x in b), "crossed")
                    count += 1
    return count


@dataclass(frozen=True)
class LocalDigit:
    binding: object
    site: str
    index: int
    matrix: issuer.matrix.Digits = issuer.matrix.Digits()

    def __call__(self, plan, state):
        q = plan[self.site,self.index]
        if q is None:
            return 0
        ptr, i = q
        require(ptr in self.binding.pointers(self.site), "cross-site control")
        z = state[ptr]
        value = self.matrix.evaluate(q,z)
        require(value in (0,1), "pointer")
        return value


@dataclass(frozen=True)
class Projection:
    binding: object
    inputs: tuple
    actions: tuple = ()

    def __call__(self, instructions, records):
        steps, plan = self.binding.positions(*instructions)
        return self.binding.project(steps, plan, {q: records[w] for q,w in self.inputs})


@dataclass(frozen=True)
class Binding:
    """The actual stopped word in the padded calendar, before a choice of gates.

    One choice per paired position is an instruction on the indicated
    side or a private idle. A fine position has no such alternatives.
    Ticks are implicit in the ordinal changes. The device names here
    come from the physical controls through this mark only.
    """
    t: int
    # (ordinal, slot, kind, inside pointers, outside pointers)
    entries: tuple

    @staticmethod
    def from_pads(t, pads, upto=None):
        actual = {site: tuple("raw."+q for q in pads[site]) for site in "ab"}
        # Recover which paired positions are occupied by the bilateral
        # operation. Check both local controls, including Z before X.
        first = actual["a"]
        entries = []
        bank_id = 0
        for j in range(t+1):
            width = 10 if j <= 2 else 8
            for k in range(upto if j == t and upto is not None else width):
                prefix = "raw.device."+str(j)+"."+str(k)+"."
                if j == 2 and prefix+"inner" not in first:
                    bank = "raw.report."+str(bank_id)+"."
                    aa, bb = ((bank+site+"z.seen", bank+site+"x.seen") for site in "ab")
                    entries.append((j, k, "fine", aa, bb))
                    bank_id += 1
                else:
                    aa = (prefix+"inner",) if j <= 2 else ()
                    entries.append((j, k, "local", aa, (prefix+"outer",)))
        require(bank_id <= 2, "extra fine call")
        binding = Binding(t, tuple(entries))
        for site in "ab":
            require(binding.pointers(site) == actual[site], "unbound "+site+" source")
        return binding

    def pointers(self, site):
        return tuple(w for entry in self.entries for w in entry[3 if site == "a" else 4])

    def size(self, site):
        return 4 if site == "a" else (11 if self.t == 2 else 19)

    def digits(self):
        return tuple((site, j) for site in "ab" for j in range(self.size(site)))

    def selector(self, site, j):
        # A local executable evaluation of Mail.transmit at this
        # position. Only public choices are shared across stations.
        return LocalDigit(self, site, j)

    def positions(self, pool, commands, exposed):
        """Instantiate the command list by the legal instruction choices.

        Key (t,k) is a local choice ("a" or "b", mask of Z/X/-,
        or an actual nonempty placed Layer). Empty positions are idles.
        Each gate occupies one unit label. Every measurement
        position uses the full local wire order of Mail.single.
        """
        require(pool in (0, 1), pool)
        left, right, steps = [], [], []
        old = None
        rounds, inside, chosen = 0, 0, set()
        for t, k, kind, aa, bb in self.entries:
            if k == 0 and t:
                steps.append(("unit",))
            if kind == "fine":
                inside += 1
                steps.append(("fine", tuple((q, None) for q in aa+bb)))
                left.extend((q, None) for q in aa)
                right.extend((q, None) for q in bb)
                continue
            if (t,k) not in commands:
                continue
            chosen.add((t,k))
            site, mask = commands[t,k]
            require(site in ("a", "b"), "wrong station")
            private = site == "a"
            inside += private
            ptr, = aa if private else bb
            width = 2 if private else t+pool
            if type(mask) is issuer.matrix.placed.Layer:
                mask.valid(width)
                steps.append(("unit",))
                continue
            require(len(mask) == width and set(mask) <= set("-ZX") and set(mask)-{"-"},
                    "wrong wire mask")
            rounds += not private
            if exposed == (t,k):
                require(t == 2 and not private and mask[1] == "Z" and
                        not any(i == 2 and z < k and commands[i,z][0] == "b"
                                for i,z in chosen), "no old visible flag")
                old = len(right)+1
            digits = tuple((ptr, i) if op != "-" else None for i,op in enumerate(mask))
            steps.append(("read", digits))
            (left if private else right).extend(digits)
        # A mark just after a tick has no following slot yet.
        if self.t and self.entries[-1][0] < self.t:
            steps.append(("unit",))
        require(chosen == set(commands) and rounds <= 2 and inside <= 2, "undeclared choice")
        require(exposed is None or old is not None, "unpaid exposure")
        require(len(left) <= 4 and len(right) < self.size("b"), "width")
        left.extend([None]*(4-len(left)))
        right.extend([None]*(self.size("b")-len(right)))
        if old is not None:
            right[-1], right[old] = right[old], None
        addresses = dict(zip(self.digits(), left+right, strict=True))
        uses = [q for q in addresses.values() if q is not None]
        require(len(uses) == len(set(uses)), "reused latch")
        return steps, addresses

    @staticmethod
    def project(steps, addresses, arrivals):
        require(set(arrivals) == set(addresses), "incomplete arrival")
        recovered = {q: arrivals[k] for k,q in addresses.items() if q is not None}
        # PUnit for each tick, each gate and the empty suffix.
        history = ()
        for step in reversed(steps):
            value = ()
            if step[0] == "read":
                value = tuple(() if q is None else recovered[q] for q in step[1])
            if step[0] == "fine":
                za, xa, zb, xb = (recovered[q] for q in step[1])
                value = ((xa ^ xb, za ^ zb), (za, xa))
            history = (value, history)
        return (((), history), ())


@dataclass(frozen=True)
class Delivery:
    binding: Binding
    # For every real output cell the source function propagated
    # across its two actual link columns, with the original address.
    sources: tuple
    paths: tuple

    def instrument(self, outputs):
        require(outputs == tuple(w for w,_ in self.sources), "changed receiving chart")
        order = self.binding.digits()
        for (_, value), (site, j) in zip(self.sources, order, strict=True):
            require(value == self.binding.selector(site, j), "changed terminal digit")
        return Projection(self.binding, tuple(zip(order, outputs, strict=True)))


@dataclass(frozen=True)
class LocalProjection:
    """Mail.capWord on the real device tape at a stopped prefix.

    The physical order is chronological. A pad may hold two local
    devices but only the chosen side contributes a letter. Both unused
    devices and private indices go to the hidden chart of rawTape.
    """
    binding: Binding
    inputs: tuple
    actions: tuple = ()

    @staticmethod
    def stopped(window, outputs):
        t, slot = window.split(".")
        t = int(t)
        count = 10 if t <= 2 else 8
        upto = 0 if slot == "open" else count if slot == "end" else int(slot)+1
        require(0 <= t <= 6 and 0 <= upto <= count, "illegal stop")
        pads = {"a": [], "b": []}
        for q in outputs:
            name = q.removeprefix("raw.")
            side = name.split(".")[-2][0] if name.startswith("report.") else (
                "a" if name.endswith(".inner") else "b")
            pads[side].append(name)
        binding = Binding.from_pads(t, pads, upto)
        expected = tuple(q for _,_,_,aa,bb in binding.entries for q in aa+bb)
        require(outputs == expected, "changed local tape order")
        return LocalProjection(binding, outputs)

    def __call__(self, instructions, records):
        require(set(records) == set(self.inputs), "missing or future device")
        # slots is a declaration of the instruction word only. No
        # physical transport or copy is inserted at an ordinary mark.
        slots, plan = self.binding.positions(*instructions)
        history = ()
        for entry in reversed(slots):
            value = ()
            if entry[0] == "read":
                ptr = next(q[0] for q in entry[1] if q is not None)
                tag = records[ptr]
                # Console.tag on the whole layer. The off-support row
                # is a genuine outcome with the all-zero visible label.
                default = tuple(() if q is None else 0 for q in entry[1])
                value = default if tag is None else tag[0]
                require(len(value) == len(default) and
                        all(x == () if q is None else x in (0,1)
                            for q,x in zip(entry[1], value, strict=True)), "local label type")
            if entry[0] == "fine":
                za, xa, zb, xb = (records[q] for q,_ in entry[1])
                value = m.old.register((za,zb,xa,xb,0,0))[0]
            history = (value, history)
        result = (((),history),())
        # Independent check against Mail.collected on this prefix,
        # including a readdressed exposed bit if selected.
        arrivals = {k: self.binding.selector(*k)(plan,records) for k in plan}
        require(result == Binding.project(slots,plan,arrivals), "capWord mismatch")
        return result


def exercise_local(selector, window, paired):
    """Test each stop on the exact completed fine records, empty steps,
    ticks, the current round, the unused branch and every wire position.
    """
    binding = selector.binding
    state = dict.fromkeys(selector.inputs)
    steps = []
    for t, k, kind, aa, bb in binding.entries:
        if k == 0 and t:
            steps.append(())
        if kind == "fine":
            state.update(paired[aa+bb])
            steps.append(((1,1),(1,0)))
    if window.endswith(".open") and binding.t:
        steps.append(())
    def expect(values):
        h = ()
        for value in reversed(values):
            h = (value,h)
        return (((),h),())
    require(selector((0,{},None),state) == expect(steps), "wrong tick or fine record")
    if window == "0.open":
        require(not selector.inputs, "nonempty empty word")
    if window.endswith(".open") or not binding.entries or binding.entries[-1][2] == "fine":
        return
    t, k, _, aa, bb = binding.entries[-1]
    direct = selector.actions[-1]
    layer = issuer.matrix.placed.Layer((("h",0),))
    require(direct.pointer == bb[0] and direct.ready(1, layer, ()) == ((), ()), "wrong gate")
    require(selector((1,{(t,k):("b",layer)},None),state) == expect(steps+[()]),
            "missing quiet gate")
    if t >= 1:
        ptr, = bb
        cmd = (1,{(t,k):("b","X"*(t+1))},None)
        require(selector(cmd,state) == expect(steps+[(0,)*(t+1)]), "lost fallback")
        for i in range(t+1):
            v = tuple(int(i==j) for j in range(t+1))
            record = direct.ready(1, "X"*(t+1), v)
            require(selector(cmd,{**state,ptr:record}) == expect(steps+[v]),
                    "incorrect wire order")
    if window == "6.7":
        issuer.late_test(selector, direct, state, lambda v: expect(steps+[v]))


class ReadTerms(m.Expressions):
    def __init__(self, packets):
        super().__init__()
        self.packets = packets
        self.used = Counter()
        self.ordinary = Counter()
        self.observe = False
        self.networks = {}

    def call(self, operation, other):
        value = super().call(operation, other)
        if self.observe:
            if self.first is None:
                self.first = value
            self.last = value
        return value

    def bind(self, rows, slots, spaces, stages, marks):
        self.rows, self.stages = rows, stages
        self.until = {s.window: i for i, s in marks}
        for row in rows:
            issuer.matrix.sector(row)
        self.paths = issuer.matrix.lines(rows)
        self.producers = issuer.issued(self, rows, slots, spaces, stages)
        self.supply.verify(self, spaces, self.producers, stages)
        self.paired = issuer.paired_rows(rows, stages, self, self.packets["field-off"].binding)
        self.matrices = issuer.matrix.reached(self,rows,slots,spaces,stages,marks)
        i, _ = self.producers["raw.device.6.7.outer"]
        issuer.reject_mutation(rows[i])
        issuer.faults(rows,self.producers,self.paths)

    def node(self, *args):
        if args[0] == "initial":
            self.supply = issuer.Supply.split(args[1])
            return super().node("injectCell", self.supply.rest, self.supply.cells, None)
        raw = super().node(*args)
        if args[0] == "partial trace":
            window, keep = args[1:3]
            i = keep.index("raw.E_F")+1
            require(keep[i-2:i] == ("raw.Ref", "raw.E_F"), "lost reference")
            if window in self.packets:
                selector = self.packets[window].instrument(keep[i:])
                for w,sel in self.packets[window].sources:
                    line = self.paths[w]
                    require(line.source == sel and line.receipt == w
                            and line.steps[-1] < self.until[window], "wrong delivered matrix")
                self.used[window] += 1
            else:
                selector = LocalProjection.stopped(window, keep[i:])
                self.ordinary[window] += 1
            end = self.until[window]
            selector = replace(selector, actions=issuer.acting(selector.binding, self.producers, end))
            issuer.check_positions(self, self.rows, self.stages, end, selector)
            network = self.matrices[end].trace(selector,keep[:i],self.paths,self.fine_ops)
            paths = network.paths
            if end in self.networks:
                require(network==self.networks[end], "different forward matrix")
            else:
                self.networks[end] = network
            require(not paths or paths==self.packets[window].paths,"detached transfer")
            if paths and self.used[window]==1:
                exercise(self.packets[window],selector)
            # This node is the suffix endpoint passed through every
            # hybrid by comparison, including real non-ready rows.
            return super().node("diagonal and group", raw, keep[:i], selector)
        return raw


def exercise(packet, terminal):
    """Run actual taps through actual source columns into the terminal.
    Lean supplies all words, all faults and all reference matrix entries.
    Here challenge the application with both sides of each visible key.
    """
    binding = packet.binding
    require(terminal.binding == binding, "substituted word")
    fine = sum(kind == "fine" for _,_,kind,_,_ in binding.entries)
    available = [k for t,k,kind,_,_ in binding.entries if t == 2 and kind == "local"]
    first = (2,available[0])
    last = (6,7) if binding.t == 6 else (2,available[-1])
    for pool in (0,1):
        for old in (None,first):
            commands = {first: ("b","ZZ"+"-"*pool),
                        last: ("b","X"*(last[0]+pool))}
            for k in range(2-fine):
                commands[2,available[k+1]] = ("a", "Z-" if k else "XZ")
            instructions = (pool, commands, old)
            steps, plan = binding.positions(*instructions)
            active = [q for q in plan.values() if q is not None]
            ptr = "raw.device.2."+str(first[1])+".outer"
            require((plan["b",binding.size("b")-1] == (ptr,1)) == (old is not None),
                    "wrong exposed bit")
            for toggle in [None,"unused","both"]+active:
                state, branch = {}, []
                for item in steps:
                    value = ()
                    if item[0] == "read":
                        q = next(q[0] for q in item[1] if q is not None)
                        z = tuple(() if key is None else int(key == toggle or toggle == "both")
                                  for key in item[1])
                        state[q] = None if toggle == "unused" else (z,())
                        value = z
                    elif item[0] == "fine":
                        for key in item[1]:
                            state[key[0]] = int(key == toggle)
                        za, xa, zb, xb = [state[key[0]] for key in item[1]]
                        value = m.old.register((za,zb,xa,xb,0,0))[0]
                    branch.append(value)
                expected = ()
                for x in reversed(branch):
                    expected = (x,expected)
                cells = {line.receipt: line.apply(plan,state) for line in packet.paths}
                require(cells=={w: sel(plan,state) for w,sel in packet.sources},
                        "tap evaluator disagrees with matrix")
                wanted = (((),expected),())
                require(terminal(instructions, cells) == wanted, "wrong received branch")
                if toggle == (ptr,0):
                    # An admitted Z_B,Z_flagB round. Neither total
                    # weight nor population of the two bits suffices.
                    read = {plan[k]: w for k,w in terminal.inputs if plan[k] is not None}
                    x,y = read[ptr,0],read[ptr,1]
                    require((cells[x],cells[y]) == (1,0), "wrong local selector")
                    cells[x],cells[y] = cells[y],cells[x]
                    require(terminal(instructions,cells) != wanted, "invisible Z swap")
                if toggle is None:
                    dummies = {w: int(plan[k] is None) for k,w in terminal.inputs}
                    require(terminal(instructions,dummies) == wanted, "read a dummy")


def swap_test(terms, rows, end, mark, spaces):
    # Mutate the terminal's slots, keeping the set of available wires
    # and the count. Exercise the real call made inside comparison.
    i = mark.wires.index("got.early.b.digit.0")
    ws = list(mark.wires)
    ws[i], ws[i+1] = ws[i+1], ws[i]
    try:
        m.terminal(terms, rows, end, replace(mark,wires=tuple(ws)), spaces[end], False)
    except ValueError as exc:
        require(exc.args == ("changed receiving chart",), exc)
    else:
        raise ValueError("unrejected output swap")


def route_prices(rows, slots, stages, end, prices, finite):
    """Match both true contacts, positive slots and every free guide.

    The proper width of each selected physical pad is W>0. Fractions
    here multiply that very W, in order, as in GuardedTravel.slot.
    The degenerate guide is a separate full normal operation. It
    acts only on its motion sector and has zero internal loss.
    """
    require(prices == Counter(x for r in rows[:end] for x in r.field), "lost normal price")
    require(finite == sum(r.rule not in ("field", "move", "history", "labs")
                          for r in rows[:end]), "lost pulse price")
    index = {x.row: x for x in stages}
    taps = 0
    for name in ("early.a", "early.b", "archive.a", "archive.b"):
        part = [(i,r) for i,r in enumerate(rows[:end]) if r.step.window.startswith(name+".")]
        if not part:
            continue
        addresses = [r.wires[-1] for _,r in part if r.step.op == "tap"]
        size = {"early.a": 4, "early.b": 11, "archive.a": 4, "archive.b": 19}[name]
        require(addresses == [name+".digit."+str(i) for i in range(size)], name)
        taps += size
        # The two contacts, 14 routing phases, 99 twirl rotations and
        # one local selector per position, plus three diagonal supplies.
        require(Counter(r.rule for _,r in part) ==
                Counter(spin=116*size, blank=3*size, move=3*size, field=size), name)
        used = Counter()
        for phase, per in (("load",79),("flight",1),("unload",43)):
            block = [(i,r) for i,r in part if r.step.window == name+"."+phase]
            n = per*size
            require(len(block) == n, "contact or flight missing")
            d = Q(1, 4*(n+1))
            previous = 0
            for j,(i,r) in enumerate(block):
                pulse, = slots[i]
                lo = (2*j+1)*d
                require(pulse.window == r.step.window and pulse.index == j and
                        pulse.bound == (d,0,0) and previous < lo < lo+d < Q(1,2), "proper gap")
                previous = lo+d
                change, = index[i].links
                if phase == "flight":
                    x = addresses[j]
                    require(r.wires == (x+".wire",) and change.method == "field" and
                            change.price == ("degenerate guide "+x,) and
                            prices[change.price[0]] == 1, "wrong guided body")
                if r.rule == "spin":
                    require(change.method == "gate" and pulse.nominal == (i,r.area), "area")
                if r.rule == "blank":
                    require(change.method == "blank", "unpriced supply")
                if r.generator == "P*X":
                    x, y = r.wires
                    require(rows[i-1].rule == "blank" and rows[i-1].wires == (y,)
                            and r.area == m.HALF and
                            (y == x+".wire" if phase == "load" else
                             x.endswith(".wire") and y == "raw.got."+x[:-5]), "overlap")
                    used[phase, x if phase == "load" else x[:-5]] += 1
        require(used == Counter((phase,x) for phase in ("load","unload") for x in addresses),
                "bad contact count")
    require(taps in (15, 38) and 119*taps <= finite <= 12000, "charged suffix")
    return 119*taps


def digits(name, binding, site):
    # The control list for one pad is the local completed archive.
    # Only the indicated digit of the visible tags is a control.
    # A dormant position uses the constant-zero predicate and its
    # targets remain private. All normalized targets are retained.
    controls = binding.pointers(site)
    for j in range(binding.size(site)):
        work = name+".digit."+str(j)
        yield Step(name+".load", "new", (work,))
        yield Step(name+".load", "tap", tuple(controls)+(work,), binding.selector(site, j))
        yield Step(name+".load", "twirl", ("coin."+work, work))
        via = work+".wire"
        yield Step(name+".load", "new", (via,))
        yield Step(name+".load", "link", (work, via))
        yield Step(name+".load", "twirl", ("coin."+via, via))


def deliver(late, local, rows, packets):
    """Output all receiving factors. No replacement by the source bits."""
    name = "archive" if late else "early"
    binding = Binding.from_pads(6 if late else 2, local)
    pads = {}
    ready = []
    for pad, width in (("a", 4), ("b", 19 if late else 11)):
        station = name+"."+pad
        controls = tuple("raw."+q for q in local[pad])
        for q in controls:
            require(q.startswith(("raw.device.", "raw.report.")), "invalid pointer")
        pads[station] = tuple(station+".digit."+str(j) for j in range(width))
        require(binding.pointers(pad) == controls, "unrelated pointers")
        ready.extend(digits(station, binding, pad))
    # Independent pads. Every load precedes its own positive flight.
    for station, xs in pads.items():
        ready.extend(Step(station+".flight", "field", (x+".wire",),
                          "degenerate guide "+x) for x in xs)
    arrivals = []
    for station, xs in pads.items():
        for x in xs:
            arrival = "raw.got."+x
            w = station+".unload"
            ready.extend((Step(w, "new", (arrival,)), Step(w, "link", (x+".wire", arrival)),
                          Step(w, "twirl", ("coin."+arrival, arrival))))
            arrivals.append(arrival[4:])
    # Check the emitted operations and nominal labels on all columns.
    source, dephased, launched = {}, set(), set()
    for s in ready:
        block = tuple(translated(s))
        if s.op == "tap":
            ctl, out = s.wires[:-1], s.wires[-1]
            pad = s.window.split(".")[1]
            require(ctl == tuple("raw."+q for q in local[pad]) and source[out] is None and
                    out == pads[name+"."+pad][s.parameter.index] and
                    s.parameter == binding.selector(pad,s.parameter.index), s)
            source[out] = s.parameter
            require(len(block) == 1 and block[0].wires == s.wires and
                    block[0].generator == ("I-tap", s.parameter) and block[0].area == m.HALF, s)
        else:
            require(m.decode(s, block) == s, "copy command")
            if s.op == "new":
                require(s.wires[0] not in source, s)
                source[s.wires[0]] = None
            if s.op == "twirl":
                q = s.wires[1]
                require(source[q] is not None, s)
                dephased.add(q)
            if s.op == "field":
                wire, = s.wires
                require(wire in dephased and wire not in launched, s)
                launched.add(wire)
            if s.op == "link":
                q, r = s.wires
                require(q in dephased and source[r] is None and
                        (q in launched if r.startswith("raw.got.") else r == q+".wire"), s)
                source[r] = source[q]
        rows.extend(block)
    require(all("raw."+r in dephased for r in arrivals), "unread receiving column")
    actual = issuer.matrix.lines(rows)
    ordered = tuple(actual["raw."+r] for r in arrivals)
    packet = Delivery(binding,tuple((f.receipt, f.source) for f in ordered),ordered)
    for w,sel in packet.sources:
        require(source[w] == sel and actual[w].image == (0,1), "different arrival action")
    packet.instrument(tuple("raw."+r for r in arrivals))
    packets["field-off" if late else "receipt"] = packet
    return tuple(arrivals)


def calendar(word):
    active, seen, marks = [], set(), []
    extra = set(EXTRA)
    packets = {}
    rows, blocks = [], {}
    made = set()
    station = {"a": [], "b": []}
    local = []
    cells = Appointments()
    for a in range(2):
        for q in nf.BANK:
            extra.update((f"anc.{a}.{q}", f"raw.report.{a}.{q}.seen"))
    for s in ports(word):
        wires = s.wires
        if s.window == "receipt.send" and s.window not in seen:
            require(not cells.outside, "dispatch precedes recovery")
            received = deliver(False, station, rows, packets)
            seen.add(s.window)
        if s.op == "mark":
            require(tuple(active) == wires, "not a full emission")
            read = cells.visit(s)
            view = received if s.window == "receipt" else tuple(local)
            marks.append((len(rows), replace(read, wires=read.wires+REF+view)))
            if s.window == "6.end":
                # All actual later archive actions are material only.
                arriving = deliver(True, station, rows, packets)
                marks.append((len(rows), Step("field-off", "mark", read.wires+REF+arriving)))
            continue
        if s.window.endswith(".admit") and s.window not in seen:
            active.append(ORDER[len(active)])
            seen.add(s.window)
        if s.op == "handoff":
            require(wires[1] == ORDER[len(active)], "ordinal")
            active.append(wires[1])
        if s.window.endswith(".owner"):
            q, = wires
            require(q == ORDER[len(active)], "late owner")
            extra.add("late."+q)
            active.append("late."+q)
        actual = cells.visit(s)
        block = tuple(translated(actual))
        if s.op == "local":
            if s.parameter == "inner":
                require(wires == ORDER[4:] and len(active) <= 2, "inside access")
            else:
                require(wires == tuple(active)+("pool",), "outside access")
            extra.add(block[0].wires[-1])
            local.append(block[0].wires[-1][4:])
            station["a" if s.parameter == "inner" else "b"].append(local[-1])
        else:
            require(m.decode(actual, block) == actual, "incorrect logical operation")
            if s.op == "CX" and wires[-1].startswith("raw.report."):
                require(wires[-1] not in made, "overwritten pointer")
                made.add(wires[-1])
                local.append(wires[-1][4:])
                station[wires[-1].split(".")[-2][0]].append(local[-1])
        blocks.setdefault(s.window, []).append(s)
        rows.extend(block)
    for site in ("a", "b"):
        m.producer_columns(blocks[site+".producer"], site)
    for j, q in enumerate(ORDER[:2], 1):
        m.transfer(blocks[f"{j}.admit"], nf.IN[q], q)
    m.transfer(blocks["a.transfer"][:3], "a.out", "a")
    m.transfer(blocks["a.transfer"][3:], "a.spin", "a.flag")
    for j, q in enumerate(ORDER[2:4], 3):
        m.admission(blocks[f"{j}.release"], q)
    for j, q in enumerate(ORDER[4:], 5):
        m.transfer(blocks[f"{j}.transfer"], q, "late."+q)
    require(tuple(active) == ORDER[:4]+("late.a", "late.a.flag") and
            tuple(cells.outside) == tuple(active), "missing outgoing terminal")
    return rows, marks, extra, packets


def charts(rows, extra):
    # Allocate the two tag values at distinct locations, with a
    # fresh material recipient. Keep both spent stocks, never the
    # detached continuation alone. Free launch uses its actual tag.
    space = m.initial() | extra
    spaces = [space]
    retired = set()
    free = set()
    for i, row in enumerate(rows):
        require(not retired.intersection(row.wires), "retired stock addressed")
        if row.rule in ("blank", "move"):
            w, = row.wires
            require(w not in space, "reused launch cell")
            space = space | {w}
        elif row.rule == "history":
            coin, flag, branch = row.wires
            require({coin, flag} <= space and branch not in space and
                    rows[i-1].step.op == "twirl", "unearned flag")
            space = (space - {coin}) | {branch}
        elif row.step.op in ("write", "take"):
            q, raw = row.wires
            tag = "tag."+row.step.window+"."+raw
            require(tag not in space and raw.startswith("raw."), "reused tag")
            if row.step.op == "write":
                require(q in space and raw not in space, "writer stock")
                free.add(raw)
                space = space | {raw, tag}
                retired.update((q, tag))
            else:
                require(raw in free and q not in space, "receiver stock")
                free.discard(raw)
                space = space | {q, tag}
                retired.update((raw, tag))
        else:
            require(not free.intersection(row.wires), "operation on free bank")
        require(row.rule == "history" or set(row.wires) <= space, "chart")
        require(set(row.wires).isdisjoint({"raw."+r for r in REF}), "acted on reference")
        spaces.append(space)
    require(retired <= spaces[-1] and free.isdisjoint(retired), "lost remainder")
    return spaces


def run(word, all_cuts=False):
    rows, marks, extra, packets = calendar(word)
    slots = m.date(rows)
    spaces = charts(rows, extra)
    terms = ReadTerms(packets)
    stages = m.emit(terms, rows, slots, spaces)
    terms.bind(rows, slots, spaces, stages, marks)
    counts = Counter(r.step.op for r in rows)
    require(counts["write"] == 11+12*2+10*18 <= 218 and
            counts["take"] == counts["write"]-6, "aperture count")
    require(len(marks) == 75, "missing cut")
    # Completed loads, flights and unloading at their own addresses.
    cuts = {s.window: i for i, s in marks}
    for path, before, after in (("early", "2.9", "receipt"), ("archive", "6.end", "field-off")):
        for site in ("a", "b"):
            slots_by_step = [[i for i, r in enumerate(rows)
                              if r.step.window == path+"."+site+"."+phase]
                             for phase in ("load", "flight", "unload")]
            require(cuts[before] <= min(slots_by_step[0]) <= max(slots_by_step[0]) <
                    min(slots_by_step[1]) <= max(slots_by_step[1]) <
                    min(slots_by_step[2]) <= max(slots_by_step[2]) < cuts[after], path)
    require(all(r.step.window.startswith("archive.") for r in rows[cuts["6.end"]:]),
            "terminal contact")
    peaks = Counter()
    seen = set()
    for end, mark in marks:
        j = mark.wires.index("Ref")
        require(mark.wires[j+1] == "E_F", "lost second reference")
        expected = ORDER[:4]+("late.a", "late.a.flag")
        w = "6.end" if mark.window == "field-off" else mark.window
        require(mark.wires[:j] == tuple(w+".send."+q for q in expected[:j]), "changed code")
        view = mark.wires[j+2:]
        if mark.window in ("receipt", "field-off"):
            path, size = ("early", 15) if mark.window == "receipt" else ("archive", 23)
            require(len(view) == size and all(q.startswith("got."+path+".") for q in view),
                    "undelivered record")
        else:
            require(seen <= set(view), "lost historical record")
            seen.update(view)
        visible = {"raw."+a for a in mark.wires}
        require(visible <= spaces[end] and len(visible) == len(mark.wires), "incomplete read")
        for r in rows[end:]:
            joint = visible.intersection(r.wires)
            if joint:
                require((r.step.op == "take" and joint == {r.wires[-1]}) or
                        (r.step.op == "tap" and r.wires[-1] not in joint and
                         joint <= {"raw."+x for x in view}), "changed report")
        endpoint = m.terminal(terms, rows, end, mark, spaces[end], False)
        if mark.window in packets:
            kind, _, _, projection = terms.terms[endpoint]
            require(kind == "diagonal and group", "raw registers without read")
            exercise(packets[mark.window], projection)
            if mark.window == "receipt" and all(x is None for x in word):
                swap_test(terms, rows, end, mark, spaces)
        else:
            kind, _, _, projection = terms.terms[endpoint]
            require(kind == "diagonal and group" and isinstance(projection, LocalProjection),
                    "ordinary stop left raw")
            exercise_local(projection, mark.window, terms.paired)
        if not all_cuts and mark.window not in ("receipt", "6.7", "6.end", "field-off"):
            continue
        finite, fields = terms.supply.compare(terms, rows, slots, spaces, stages, (end, mark))
        if mark.window in packets:
            require(terms.used[mark.window] == 2, "comparison missed delivered selector")
            charge = route_prices(rows, slots, stages, end, fields, finite)
            require(charge == (1785 if mark.window == "receipt" else 4522), "copy bill")
        peaks |= Counter(finite=finite, fields=sum(fields.values()))
        if mark.window not in packets:
            require(terms.ordinary[mark.window] == 2, "comparison missed local selector")
    require(len(terms.ordinary) == 73, "missing local read")
    require(terms.used == Counter(receipt=2, **{"field-off": 2}), "missing terminal")
    require(peaks["finite"] <= 9000 and peaks["fields"] <= 1400, peaks)
    return peaks


def paired():
    """Designated completed handler with raw B, flagB and both references."""
    program = []
    for s in m.agenda(True):
        program.append(s)
        if s.window == "receipt" and s.op == "mark":
            break
    # Verify the original chronological columns including flags,
    # copies, routing and handler. Delay the six *loads* until after
    # the last local hold. Their wires are untouched in between.
    m.nominal(program, True)
    loads, seq = [], []
    for s in program:
        if s.window.endswith(".parity") and any(w.endswith(".wire") for w in s.wires):
            loads.append(replace(s, window=s.window[0]+".load"))
            continue
        if s.window == "a.flight" and loads:
            seq.extend(loads)
            loads = []
        if loads:
            require(not set(s.wires).intersection(w for d in loads for w in d.wires),
                    "load does not commute")
        seq.append(s)
    require(not loads and sum(s.window.endswith(".load") for s in seq) == 18,
            "incomplete delayed loads")
    # Uniformly rename only the read registers before lowering.
    labels = m.ARRIVALS+("read",)
    def name(w):
        return "raw."+w if w in labels or w in m.SOURCE or w.endswith(".record") else w
    cells, rows, marks = Appointments(), [], []
    for s in seq:
        v = cells.visit(replace(s, wires=tuple(map(name, s.wires))))
        if v.op == "mark":
            if v.window == "receipt":
                suffix = m.SOURCE+labels
            elif v.window in tuple(f"2.{i}" for i in range(10)):
                suffix = tuple(q+".record" for q in m.RECEIVERS)
            else:
                suffix = ()
            marks.append((len(rows), replace(v, wires=v.wires+REF+suffix)))
        else:
            block = tuple(m.lower(v))
            require(m.decode(v, block) == v, v)
            rows.extend(block)
    slots, spaces = m.date(rows), charts(rows, EXTRA)
    end, read = marks[-1]
    require(end == len(rows) and read.wires ==
            ("receipt.send.b", "receipt.send.b.flag")+REF+m.SOURCE+labels, read)
    window = {s.window: i for i, s in marks}
    require(window["2.9"] < min(i for i, r in enumerate(rows) if r.step.window.endswith(".load"))
            and max(i for i, r in enumerate(rows) if r.step.window.endswith(".load")) <
            min(i for i, r in enumerate(rows) if r.step.window.endswith(".flight"))
            and max(i for i, r in enumerate(rows) if r.step.window == "handler") <
            min(i for i, r in enumerate(rows) if r.step.window == "receipt.send"), "receipt order")
    for x in m.SOURCE:
        seal, = (i for i, r in enumerate(rows) if r.rule == "history" and r.wires[-1] == name(x))
        require(all(name(x) not in r.wires for r in rows[seal+1:]), "source as control")
    for q in m.ARRIVALS:
        require(all(m.fixes_bit(r, name(q)) for r in rows if r.step.window == "handler"),
                "overwritten delivered bit")
    terms = m.Expressions()
    stages = m.emit(terms, rows, slots, spaces)
    peaks = Counter()
    for stop in marks:
        finite, fields = m.comparison(terms, stages, rows, slots, spaces, stop, False)
        peaks |= Counter(finite=finite, fields=sum(fields.values()))
    # Keep both the raw receipt and each true source-failure event,
    # with no requirement that the received bits or predicate agree.
    observed = Counter()
    for flags in m.bits(2):
        for r in m.bits(6):
            for y in range(2):
                observed[m.old.register(r), y] += 1
                if r[4:] == flags and y == m.old.handler(r):
                    require(int(y and flags == (0, 0)) == y, "changed nominal branch")
    require(len(observed) == 128 and set(observed.values()) == {4}, "lost history")
    require(peaks["finite"] <= 12000 and peaks["fields"] <= 1400, peaks)
    return peaks


def check():
    require(context.checked_fine() == 520, "wrong local fine dilation")
    cases = list(placements())
    require(len(cases) == 56 and len(set(cases)) == 56, "missing placement")
    peaks = Counter()
    for word in cases:
        peaks |= run(word, all_cuts=True)
    peaks |= paired()
    return dict(placements=len(cases), layouts=widths(), cuts=75, local_reads=73*len(cases), emissions=215,
                recaptures=209, **peaks)


if __name__ == "__main__":
    print(check())
