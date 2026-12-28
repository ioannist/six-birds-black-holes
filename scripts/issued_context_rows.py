"""Execution of the local device rows of the two six-wire schedules.

Mirror is the local generator I - mirror(stack M) at area pi/2.
At a ready input the emitted matrix element is V, with zero unused
corner.  V is the stack of the selected MultiInstruction.  The
arbitrary matrix case, tensor extensions, and the complete unobserved
sum are in Console.local_action, Console.every and Mail.issuedRow.
No testing of representative quantum states is used as a norm bound.
"""
from bisect import bisect_left
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product

if __package__:
    from . import check_matched_readout_execution as m
    from . import readout_columns as matrix
else:
    import check_matched_readout_execution as m
    import readout_columns as matrix

require = m.require


def effect(axis, bit, out, inp):
    if axis == "-":
        require(bit == (), "idle outcome")
        return Q(out == inp)
    require(bit in (0, 1), "axis outcome")
    if axis == "Z":
        return Q(out == inp == bit)
    require(axis == "X", "undeclared axis")
    return Q((-1)**(bit*(out ^ inp)), 2)


@dataclass(frozen=True)
class Mirror:
    # Each entry gives the tapped operand index for that output digit.
    # An optional pool, when present, occupies the last position.
    window: str
    side: str
    operands: tuple
    pointer: str
    indices: tuple
    columns: tuple
    bank: matrix.placed.Bank = matrix.placed.BANK

    def occupied(self, pool):
        if self.side == "inner":
            return self.operands
        require(pool in (0, 1) and self.operands[-1] == "pool", "pool")
        return self.operands if pool else self.operands[:-1]

    def ready(self, pool, mask, outcome):
        """Row address of the stack, before either grouping."""
        if type(mask) is matrix.placed.Layer:
            mask.valid(len(self.occupied(pool)))
            require(outcome == (), "gate label")
            return (), ()
        n = len(self.occupied(pool))
        require(len(mask) == n == len(outcome) and set(mask) <= set("-XZ")
                and set(mask)-{"-"}, "wrong layer")
        require(all(b == () if axis == "-" else b in (0, 1)
                    for axis, b in zip(mask, outcome, strict=True)), "wrong bit type")
        return tuple(outcome[j] for j in self.indices[:n]), ()

    def column(self, pool, mask, inputs, outputs):
        """All nonzero ready blocks at one data matrix entry.
        The input and output basis states keep the actual owner names.
        """
        wires = self.occupied(pool)
        require(len(mask) == len(wires) and set(inputs) == set(outputs) == set(wires),
                "measurement chart")
        for outcome in product(*(((),) if a == "-" else (0, 1) for a in mask)):
            entry = Q(1)
            for q, a, b in zip(wires, mask, outcome, strict=True):
                entry *= matrix.element(self.columns, a, b, outputs[q], inputs[q])
            if entry:
                yield self.ready(pool, mask, outcome), entry


def lower(s):
    ptr = "raw.device."+s.window+"."+s.parameter
    generator = Mirror(s.window, s.parameter, s.wires, ptr, tuple(range(len(s.wires))),
                       matrix.pack_columns(effect))
    return m.spin(s, s.wires+(ptr,), generator, m.HALF,
                  "local active support and fresh device")


def supported(row):
    """Independently recover the chart required by issuedRow.
    It cannot be obtained from the generator's own operand list.
    """
    s = row.step
    inner = s.parameter == "inner"
    t, k = map(int, s.window.split("."))
    require(0 <= t <= 6 and 0 <= k < (10 if t <= 2 else 8), "illegal position")
    if inner:
        require(t <= 2, "inside too late")
        labels = ("a", "a.flag")
    else:
        require(s.parameter == "outer", "unknown side")
        prefix = f"receiver.{t}."+(str(k-1) if k else "open")+".return."
        names = ("b", "b.flag", "F", "D", "late.a", "late.a.flag")
        labels = tuple(prefix+q for q in names[:t])+("pool",)
    ptr = f"raw.device.{t}.{k}."+s.parameter
    require(s.wires == labels and row.wires == labels+(ptr,), "wrong source matrix")
    require(row.rule == "spin" and row.area == m.HALF and not row.field,
            "wrong mirror contact")
    u = row.generator
    require(type(u) is Mirror and (u.window, u.side, u.operands, u.pointer) ==
            (s.window, s.parameter, labels, ptr), "wrong local generator")
    # This equality of functions on the finite wire index is universal
    # in the chosen layer and matrix. It binds the actual row to the
    # product order even on off-diagonal entries and unused positions.
    require(u.indices == tuple(range(len(labels))), "permuted producer")
    matrix.single(u.columns)
    matrix.placed.audit_bank(u.bank)
    matrix.sector(row)
    return u


def issued(terms, rows, slots, spaces, stages):
    """Check the very channel consumed by the hybrid, and its right
    boundary. At a local call both use this dated mirror. No extra
    device or preparation is inserted in the comparison.
    """
    at = {}
    for stage in stages:
        i = stage.row
        r = rows[i]
        if r.step.op != "local":
            continue
        u = supported(r)
        require(u.pointer not in at and u.pointer in spaces[i], "reused device")
        ps = slots[i]
        link, = stage.links
        require(stage.row == i and link.seed == stage.src and link.method == "gate"
                and stage.channel == link.real and len(ps) == 1
                and ps[0].window == u.window and ps[0].nominal == (i, m.HALF)
                and ps[0].guard == "open_area", "undated device")
        require(terms.terms[link.real] == ("execute", i, r, ps, spaces[i], spaces[i+1])
                and terms.terms[link.clean] == ("aim", i, r, ps)
                and terms.terms[stage.dst] == ("apply", link.clean, stage.src),
                "different producer in comparison")
        at[u.pointer] = (i, u)
    return at

def late_test(selector, current, state, wanted):
    """The producer, before its pointer is observed. In the Ref sector
    d, F=0 and D=d. Produce both columns and take the CQ half-distance.
    """
    cmd = (0, {(6, 7): ("b", "--ZZ--")}, None)
    wires = current.occupied(0)
    require(wires[2].endswith(".return.F") and wires[3].endswith(".return.D"),
            "wrong late data")
    swapped = replace(current, indices=(0, 1, 3, 2, 4, 5, 6))
    def distribution(gate):
        result = {}
        for d in (0, 1):
            ket = dict.fromkeys(wires, 0)
            ket[wires[3]] = d
            (ptr, amplitude), = gate.column(0, "--ZZ--", ket, ket)
            label = selector(cmd, {**state, gate.pointer: ptr})
            result[label, d] = amplitude**2/2
        return result
    good, bad = distribution(current), distribution(swapped)
    require(good == {(wanted(((), (), 0, d, (), ())), d): Q(1, 2)
                     for d in (0, 1)}, "wrong actual producer")
    require(sum(abs(good.get(k, 0)-bad.get(k, 0)) for k in good.keys()|bad.keys())/2
            == Q(1, 2), "undetected producer permutation")


def reject_mutation(r):
    # All other row fields, including physical operands and dates, stay fixed.
    changed = replace(r.generator, indices=(0, 1, 3, 2, 4, 5, 6))
    try:
        supported(replace(r, generator=changed))
    except ValueError as exc:
        require(exc.args == ("permuted producer",), exc)
    else:
        raise ValueError("permuted mirror survived")


def acting(binding, at, end):
    selected, earlier = [], {ptr for ptr, (i, _) in at.items() if i < end}
    for t, k, kind, aa, bb in binding.entries:
        if kind != "local":
            continue
        for ptr in aa+bb:
            i, u = at[ptr]
            require(i < end and u.window == f"{t}.{k}" and
                    (ptr in aa) == (u.side == "inner"), "wrong dated mirror")
            earlier.remove(ptr)
            selected.append(u)
    require(not earlier, "missing local producer")
    return tuple(selected)


def check_positions(terms, rows, stages, end, terminal):
    """Trace the nominal product back from this cut. Every nominal
    local matrix is the right boundary of that same hybrid. Preserve
    order, including both record producers in a paired pad.
    """
    result = []
    count = bisect_left(stages, end, key=lambda x: x.row)
    node = stages[count-1].dst if count else stages[0].src
    for k in reversed(range(count)):
        s = stages[k]
        i = s.row
        require(s.dst == node, "cut from another programme")
        if rows[i].step.op == "local":
            op, action, src = terms.terms[node]
            kind, j, row, appointments = terms.terms[action]
            require((op, kind, j, src) == ("apply", "aim", i, s.src)
                    and row == rows[i] and appointments, "changed nominal matrix")
            result.append(row.generator)
        node = s.src
    require(node == stages[0].src and tuple(reversed(result)) == terminal.actions,
            "different nominal producer prefix")

def paired_rows(rows, stages, terms, binding):
    """Match the four raw bits of a fine instruction with its particular
    predeployment and visits. Run the exact restored Kraus columns on
    that recovered order. Include the copies in the hidden-index test.
    """
    from itertools import groupby

    blocks = {}
    ix = {s.row:s for s in stages}
    offset = 0
    for s, group in groupby(rows, key=lambda x: x.step):
        g = tuple(group)
        if s.window.startswith(("preflight.", "a.fine.", "b.fine.")):
            require(m.decode(s, g) == s, "changed fine operation")
            for j, r in enumerate(g, offset):
                link, = ix[j].links
                require(link.method == "gate" and terms.terms[link.clean][:3] ==
                        ("aim", j, r), "wrong fine matrix")
            blocks.setdefault(s.window, []).append((offset, s))
        offset += len(g)
    functions = {}
    terms.fine_ops = {}
    for bank, (_, k, _, aa, bb) in enumerate(x for x in binding.entries if x[2] == "fine"):
        names = tuple(f"anc.{bank}."+q for q in ("az", "bz", "ax", "bx"))
        read = aa[0], bb[0], aa[1], bb[1]
        previous = "2."+("open" if not k else str(k-1))+".return"
        left = max(i for i, r in enumerate(rows) if r.step.window == previous)
        right = next(i for i, r in enumerate(rows) if r.step.window == f"2.{k}.send")
        wires = ("a", "receiver."+previous+".b")+names+read
        operations = []
        for w in (f"preflight.{bank}", f"a.fine.{bank}", f"b.fine.{bank}"):
            for i, s in blocks[w]:
                require(i < left if w.startswith("preflight.") else left < i < right,
                        "premature or late bank")
                ops = tuple(map(wires.index, s.wires))
                operations.append((s.op, ops[0], ops[1] if len(ops) == 2 else None))
        prep = m.old.PREPARE
        copy = tuple(("CX", j, j+4) for j in range(2, 6))
        require(tuple(operations) == prep+m.old.wing(0)+copy[::2]+m.old.wing(1)+copy[1::2],
                "fine output not produced")
        # Six Hadamards, denominator 8. No other operation touches the
        # records until their read. The data are retained in the output.
        columns = {}
        for ab in m.bits(2):
            col = {ab+(0,)*8: 1}
            for op in operations:
                col = m.old.apply_gate(col, op)
            columns[ab] = col
            for cd, xi in product(m.bits(2), m.bits(4)):
                za, zb, xa, xb = xi
                good = ab[0]^ab[1] == za^zb == cd[0]^cd[1]
                target = 2*(-1)**((xa^xb)*(ab[0]^cd[0])) if good else 0
                require(col.get(cd+xi+xi, 0) == target, "different fine Kraus row")
            require(all(x[2:6] == x[6:] for x in col), "unread hidden phase")
        # Concrete nonzero row for the all-stops command test.
        issued, = (x[6:] for x in columns[0, 1] if x[:2] == (0, 1)
                   and x[6] == 1 and x[8] == 0 and x[9] == 1)
        functions[aa+bb] = dict(zip(read, issued, strict=True))
        terms.fine_ops[aa+bb] = matrix.placed.fine_motor(columns)
    require(len(functions) == sum(w.startswith("a.fine.") for w in blocks),
            "unmatched fine bank")
    return functions


@dataclass(frozen=True)
class Supply:
    """Fin h enumerates the independent entrance cells. Option E
    indexes all levels of one cell. The cardinality of E for a mirror
    is the cardinality of Outcome times Unit for the chosen layer.
    """
    cells: tuple
    rest: frozenset

    @staticmethod
    def split(space):
        # Both fine banks are deployed before the chosen marks. Idle
        # positions may also have an unused device, at the same price.
        qubits = {"pool"}
        for k in range(2):
            for x in ("az", "ax", "bz", "bx"):
                qubits.update((f"anc.{k}.{x}", f"raw.report.{k}.{x}.seen"))
        devices = {w for w in space if w.startswith("raw.device.")}
        require(qubits <= space and not devices & qubits, "incomplete supply")
        cells = tuple((w, "unit") for w in sorted(qubits)) + tuple(
            (w, "Outcome x Unit") for w in sorted(devices))
        rest = frozenset(space-devices-qubits)
        require({"raw.Ref", "raw.E_F"} <= rest and len(cells) <= 12000,
                "reference or preparation count")
        return Supply(cells, rest)

    def verify(self, terms, spaces, producers, stages):
        require(frozenset(w for w, _ in self.cells) == spaces[0]-self.rest and
                self.rest <= spaces[0] and len(self.cells) == len(spaces[0]-self.rest),
                "split lost stock")
        require(dict(self.cells).keys() >= set(producers) and
                {w for w, k in self.cells if k == "Outcome x Unit"} == set(producers),
                "unpriced console")
        require(all(all(w in s for w, k in self.cells) for s in spaces),
                "traced a cell before the mark")
        require(terms.terms[stages[0].src] == ("injectCell", self.rest, self.cells, None),
                "second entrance")

    def compare(self, terms, rows, slots, spaces, stages, stop):
        """Use the actual suffix M recovered from the delivered expression,
        including every failure operation, with two inputs as in whole_price.
        The matrix comparison starts at injectCell and terminates with the
        actual ordered selector. Check the entire M from the opposite end.
        """
        end, mark = stop
        terms.first = terms.last = None
        terms.observe = True
        finite, prices = m.comparison(terms, stages, rows, slots, spaces, stop, False)
        terms.observe = False
        _, suffix, ready = terms.terms[terms.first]
        _, projection, reached = terms.terms[terms.last]
        require(ready == stages[0].src and
                terms.terms[ready] == ("injectCell", self.rest, self.cells, None),
                "different ready input")
        require(reached == stages[bisect_left(stages, end, key=lambda x:x.row)-1].dst,
                "unexecuted terminal state")
        tail = suffix
        for step in stages:
            i = step.row
            if i >= end:
                break
            if step.channel is None:
                continue
            kind, action, tail = terms.terms[tail]
            require(kind in ("via", "prepend") and action == step.channel,
                    "changed warm channel")
        require(tail == projection and terms.terms[tail][0] == "diagonal and group",
                "unprojected output")
        require(terms.terms[terms.terms[tail][1]][1] == mark.window,
                "different observation point")
        # A basis pattern is inserted BEFORE all terms of M. No response
        # on a bad input is prescribed. Console.wrong is valid on this M,
        # since it includes every outcome and retains the private factors.
        block = terms.node("injectCell", self.rest, self.cells, "j")
        mixture = terms.node("Console.loaded", self.cells, block)
        warm = terms.call(suffix, mixture)
        require(terms.terms[warm][1] == terms.terms[terms.first][1] and
                terms.terms[block][1:3] == terms.terms[ready][1:3],
                "different thermal programme")
        matrix_mark = terms.matrices[end]
        require(matrix_mark.count==finite and matrix_mark.fields==tuple(sorted(prices.items())),
                "different delivered budget")
        kind, _, aperture, selector = terms.terms[projection]
        network = terms.networks[end]
        require(network.keep==aperture and network.selector==selector and
                selector.binding.entries==matrix_mark.output and
                all(tuple(a.pad for a in word)==tuple(e[:2] for e in matrix_mark.output)
                    for word in network.arms), "matrix detached from measured stroke")
        matrix.placed.entry_test(network)
        matrix.placed.challenge(network,mark.window)
        require(len(self.cells) <= 12000 and finite <= 12000, "whole_price budget")
        return finite, prices


def faults(rows, producers, paths):
    """Negative controls at fixed sectors, wires, dates, and addresses."""
    def rejected(f, message):
        try:
            f()
        except ValueError as exc:
            require(exc.args == (message,),exc)
        else:
            raise ValueError("matrix error accepted: "+message)

    i,u = producers["raw.device.6.7.outer"]
    r = rows[i]
    rejected(lambda: supported(replace(r,sector="D=0 only")),"different active sector")
    x = matrix.pack_columns(lambda axis,b,a,d: effect(axis,1-b if axis=="X" else b,a,d))
    bad = replace(r,generator=replace(u,columns=x))
    rejected(lambda: supported(bad),"wrong local projector")
    h_to_s = matrix.placed.Bank(tuple((g,u.bank.matrix("s") if g=="h" else op)
                                      for g,op in u.bank.tables))
    bad = replace(r,generator=replace(u,bank=h_to_s))
    rejected(lambda: supported(bad),"wrong gate coefficient")
    # D paired with Ref. Sum over the outgoing diary index on each
    # side. The two reference supports for a fixed label are orthogonal,
    # each with trace 1/2. Hence swapping them costs one in CQ.
    for b in (0,1):
        def ref(columns):
            return {(j,k):sum(matrix.element(columns,"X",b,t,j)*
                              matrix.element(columns,"X",b,t,k) for t in (0,1))/2
                    for j,k in product((0,1),repeat=2)}
        good,opposite = ref(u.columns),ref(x)
        for block in (good,opposite):
            require(block[0,0]+block[1,1]==Q(1,2),"missing half")
        require(all(sum(good[a,j]*opposite[j,c] for j in (0,1))==0
                    for a,c in product((0,1),repeat=2)),"missing Bell obstruction")
    for route in ("early","archive"):
        line = paths["raw.got."+route+".b.digit.0"]
        f = line.source
        q = next(x for t,k,kind,_,bb in f.binding.entries if t==2 and kind=="local"
                 for x in bb)
        plan = {("b",0):(q,0)}
        tags = {q:((1,1),())}
        require(line.apply(plan,tags)==f(plan,tags)==1,"11 changed")
        hidden = replace(f,matrix=matrix.Digits((0,0,0,1,0,0)))
        rejected(lambda: matrix.all_inputs(hidden.matrix),"incomplete tap")
        changed = replace(line,source=hidden)
        require(changed.apply(plan,tags)==0,"tap error did not change failure branch")
        t = rows[line.steps[0]]
        rejected(lambda: matrix.sector(replace(t,area=0)),"wrong preparation")
        rejected(lambda: matrix.sector(replace(rows[line.steps[1]],sector="empty")),
                 "different active sector")
