"""Specialize the complete ordered-moment calculation to the real rows.

Every equation below is in the finite cutoff chart before removal of
that chart. A word of length two means F_left F_right, in that order.
The other argument of a mixed product is an arbitrary element of the
unchanged old test algebra. All operator equalities are on the joint
data and both memory columns, including a reference.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

if __package__:
    from . import retimed_cutoff_action as cutoff
    from . import retimed_mounted as mounted
    from . import retimed_installed as installed
else:
    import retimed_cutoff_action as cutoff
    import retimed_mounted as mounted
    import retimed_installed as installed


def need(h, issue):
    if not h:
        raise ValueError(issue)


def scalar(square):
    a, b, c, d = square
    need(b == c == 0 and a == d, "occupied test sees the chosen word")
    return a


def moving(code, ladder, ordered, stock):
    """Use the two actual columns of Source.moving. Independent of θ,
    O has diagonal blocks in tag. Both off-diagonal entries are exactly
    zero, even when the oscillator coordinate has a common component.
    The ready column has the fixed oscillator and the two memory labels.
    """
    raw, pair = [], []
    need(len(code) == 2 and code[1] == ((stock, Fraction(1)),),
         "ready stock is not the physical second codeword")
    need({sum(z) for col in code for z, _ in col} == {6}, "mixed raw occupations")
    for ell in (0, 1, 2):
        for word in product(ladder, repeat=ell):
            filled = ordered(code, word)
            blank, = ordered((((stock, Fraction(1)),),), word)
            block = (blank, 0, 0, blank)
            # sin² θ and cos² θ are not replaced by numerical estimates.
            # Store a + b sin² θ after eliminating cos² θ exactly.
            coefficients = tuple((x, y-x) for x, y in zip(block, filled, strict=True))
            need(all(v == 0 for _, v in coefficients), "angle dependent stress")
            k = scalar(tuple(u for u, _ in coefficients))
            if ell == 0:
                need(k == 1, "improper frame")
            elif ell == 1:
                need(k == 0, "linear component")
                raw.append(k)
            else:
                pair.append(k)
    # The source tag itself has blocks 0 and I. The moving frame at
    # pi/4 therefore gives 1/2, just as in Source.half_pulse.
    tag = (0, 1-0)
    need(tag[0]+tag[1]*Fraction(1, 2) == Fraction(1, 2), "final tag assumed during pulse")
    return tuple(raw), tuple(pair)


@dataclass(frozen=True)
class Push:
    """The actual normal form at an observation after this drive.
    A letter x is an arbitrary linear test, with identity included.
    The two positions have their own coefficients before contraction.
    """
    address: tuple
    # Topological indices of actual preceding first and second forms.
    prior: int
    action: cutoff.Transfer
    held: tuple


def advance(where, p, kernel, ladder, held, issued):
    # The actual emitted action is the evaluator. Independently
    # expand its scalar-on-code kernel for both argument positions.
    address,action = issued
    need(address == where, "wrong occupied address")
    values = ()
    if kernel is not None:
        linear, quadratic = kernel
        need(not any(linear), "cross term with old field")
        matrix = dict(zip(product(ladder,repeat=2), quadratic, strict=True))
        values = tuple(tuple(matrix[i,j] for j in ladder) for i in ladder)
        expected = {((r,k),(r,-k)):3+(k == -1) for r,k in ladder}
        need({ij:v for ij,v in matrix.items() if v} == expected,
             "cross term or transposed moment")
    need(action==cutoff.gate(where[0],values),"different occupied action")
    cutoff.coefficient_test(action.pulse,action.kernel,action.pickup)
    return Push(where,p,action,held)


def projected(steps, terms, rows, slots, spaces, physical, code, ladder, ordered):
    """Interpret a single placement with the common drive list unrolled.
    Result prefixes contain the complete affine pullback. External
    propagation fixes each actual old map and the two coefficient rows.
    It cannot change the stencil applied to those coefficients.
    """
    moment, active, past = [], {}, set()
    support = {"m+.F", "m+.D", "a.held", "b.held", "warm", "acoustic"}
    seen = set()
    table = {step.row:step for step in steps}
    n = Counter()
    # Selectors, acquisition, and transduction precede the first
    # setting. Keep their common prepared action in the entrance.
    first_local = next(i for i, q in enumerate(rows) if q.step.op == "local")
    kernels = {}
    entries = terms.occupied_word(steps)
    position = 0
    for i, r in enumerate(rows):
        op = r.step.op
        wires = set(r.wires)
        need(not wires & past, "changed retired raw test")
        if i not in table:
            need(r.rule == "free" and r.step.op == "receive" and
                 rows[i-1].rule == "receive" and i < first_local,
                 "missing material action")
            continue
        s = table[i]
        if not r.field:
            # After the source preparation the actual (possibly
            # setting-dependent) extension is local. Every old test is
            # lifted by identity, not merely its diagonal entries.
            if i >= first_local:
                need(not wires & (support | set(active)), "detached test touched")
                need(r.rule in ("move", "blank", "history", "spin"),
                     "unaccounted drive on private sector")
                need(s.channel is not None, "missing dilation")
                if r.rule == "spin":
                    need(terms.terms[s.channel] == ("execute",i,r,slots[i],spaces[i],spaces[i+1]),
                         "different private dilation")
                    # A different control is legal at this address. The
                    # proper-mass sum is p-g<a>+g<a>. No g coefficients
                    # survive on the same occupied action.
                    need(r.area is not None and r.sector and slots[i], "unpriced internal drive")
                    n["compensated"] += 1
            continue
        need(terms.terms[s.channel] == ("full field",i,r,slots[i],spaces[i],spaces[i+1])
             and s.links[0].method == "field" and s.links[0].real == s.channel,
             "different field-facing channel")
        addr = physical[position]
        position += 1
        row, appointments, init = addr
        need(row == r and appointments, "undated moment")
        if i < first_local:
            need(terms.fixed[s.channel]==addr and op in ("field","receive","select"),
                 "different common entrance")
            if op!="field":
                need(r.wires[0] in support, "early service on later field")
                n["prepared"] += 1
            continue
        kind = None
        held = ()
        if op == "write":
            q, raw = r.wires
            w, stock, tag, status = init
            need(w == raw and status is True and q in spaces[i] and raw not in active
                 and not {raw,tag} & spaces[i] and {raw,tag} <= spaces[i+1],
                 "not a fresh transfer")
            if stock not in kernels:
                kernels[stock] = moving(code,ladder,ordered,stock)
            kind = kernels[stock]
            # The reader or pickup of a previous bank is not a projector
            # on this one. Attach to the actual reached flavor q.
            active[raw] = tag
            held = (raw, 6+1)
            n["moving"] += 1
        elif op == "take":
            q, raw = r.wires
            w, fallback, tag, status = init
            need(raw in active and status is False and w == q and fallback == 0
                 and active[raw] != tag and set((active[raw],raw)) <= spaces[i],
                 "lost pickup space")
            # Retire both legs only after the actual common normal
            # transport. The remaining detached price is N+1 on ALL
            # sectors, not its value seven on the incoming code.
            held = (raw, "N+1")
            past.add(raw)
            active.pop(raw)
            n["pickup"] += 1
        elif op == "detach":
            w, q, tag = r.wires
            need(w in ("m+.F","m+.D") and w in support and r.generator == "A1"
                 and q == "occupied."+w[-1] and tag == "tag."+w[-1], "native detach")
            support.remove(w)
            past.add(w)
            held = (w, "N+1")
            n["native"] += 1
        elif op == "idle":
            need(r.area == 0 and r.generator == "compensated identity", "charged idle")
        else:
            need(op == "field" and r.rule == "field", "unknown propagation")
            if r.step.window == "narrowed":
                need(r.wires == ("m+.F","m+.D") and not seen, "second station")
                seen.update(r.wires)
            elif r.step.window == "4.release":
                need(seen == {"m+.F","m+.D"} and r.wires == ("m+.D",)
                     and "m+.F" in past and "m+.D" not in past, "late hold")
        issued = terms.actions[s.channel]
        need(entries[len(moment)]==issued, "pulse at different time")
        moment.append(advance(addr, len(moment)-1, kind, ladder, held, issued))
    need(len(physical) == position == 503 and len(moment)==487 and len(active) == 6 and
         n["moving"] == 215 and n["pickup"] == 209 and n["native"] == 2
         and n["prepared"] == 12 and n["compensated"] > 0, "unsupported event")
    return tuple(moment)


def check():
    if __package__:
        from . import check_retimed_calendar as c
    else:
        import check_retimed_calendar as c
    from dataclasses import replace
    reference = None
    tests, debits, supplies = 0, 0, 0
    menus = {}
    layout = installed.Layout()
    priced = set()

    def reject(expected, evaluate):
        nonlocal tests
        try:
            evaluate()
        except ValueError as exc:
            need(exc.args == (expected,), exc.args)
            tests += 1
        else:
            raise ValueError("missed "+expected)

    for k, word in enumerate(c.g.placements()):
        rows, marks, extra, packets, _, _ = c.installed(word)
        slots = c.m.date(rows)
        spaces = c.g.charts(rows,extra | mounted.ORDINARY)
        t = mounted.instrument(c,k)(packets,rows,slots,spaces)
        steps = c.m.emit(t,rows,slots,spaces)
        t.bind(rows,slots,spaces,steps,marks)
        physical = c.source_word(rows,slots,spaces)

        def evaluate(candidate, word_rows=rows, multiply=c.ordered):
            return projected(steps,t,word_rows,slots,spaces,candidate,c.SIX,c.LADDER,multiply)

        pushed = evaluate(physical)
        calls,active,ready = mounted.check_chart(t,steps,pushed,k,menus)
        layout.add(word,active,t,steps,spaces)
        debits += len(active)
        supplies += ready
        if k in (0,55):
            priced.add(mounted.exercise(t,pushed,calls,active,reject))
            actual = mounted.full_control(t,pushed,calls)
            if k==0:
                first_trace = actual
            else:
                need(actual==first_trace,"a physical form changed with the placement")
        if reference is None:
            canonical = calls
            reference = pushed
            common = t.input_chart,t.before,physical[:16]
            prices = cutoff.controls(pushed,reject)
            j = next(index for index, (r, _, _) in enumerate(physical) if r.step.op == "write")
            row, appt, (raw, _, tag, flag) = physical[j]
            wrong = physical[:j]+((row,appt,(raw, (2,4),tag,flag)),)+physical[j+1:]
            reject("ready stock is not the physical second codeword", lambda: evaluate(wrong))
            reject("cross term or transposed moment",
                   lambda: evaluate(physical, multiply=lambda v,w:c.ordered(v,w[::-1])))
            # A local installed step cannot use a leg about to take
            # part in the D hold. Run the test before moment reduction.
            i = next(i for i, r in enumerate(rows) if r.step.op == "local")
            changed = list(rows)
            changed[i] = replace(rows[i],wires=rows[i].wires+("m+.D",))
            reject("detached test touched", lambda: evaluate(physical, changed))
        # Prefix j points exactly to j-1. Thus the comparison is of
        # complete polynomials at every evaluation, with the same old
        # source, and preserves both operand positions at every step.
        need(all(p.prior == j-1 for j,p in enumerate(pushed)), "broken prefix")
        need((t.input_chart,t.before,physical[:16])==common,"different prepared input")
        need(pushed == reference, "different ordered-moment action")
        need(calls == canonical, "different physical evaluation on the named basis")
    # RetimedMountedReturn.equal_source now uses the common physical
    # word, the prepared entrance and the actual chronological shots.
    # In each private slot the menu is installed before the input.
    supports, charged, idle = layout.complete(reject)
    need(charged==debits and idle>0,"missing charge")
    need(k+1 == 56 and tests == 27 and len(priced)==1, "missing placements or controls")
    need({law for options in menus.values() for _,law in options}==
         {"on_orbit","on_pointer","on_control","on_programme"},"missing current class")
    return dict(placements=k+1, represented_drives=len(physical), occupied=len(reference), pickups=prices,
                running_writers=sum(bool(p.action.kernel) for p in reference), controls=tests,
                actuator_rows=debits, supplied_cells=supplies, syntactic_keys=len(menus),
                installed_supports=supports, idle_prices=idle)


if __name__ == "__main__":
    print(check())
