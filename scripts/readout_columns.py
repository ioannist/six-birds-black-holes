"""Finite matrix action at the stopped local and transported cuts.

The physical data used here are numeric one-axis matrices, exact basis
permutations, and one address for each controlled digit. The placed
one- and two-body primitives are carried by the activated generator.
The instruction selects their actual matrix entries. Tensor factors in the
complement are identities. A word of these factors acts on both indices
of a joint matrix, including all references.

The nominal link computation below uses powers of i and integer signs.
No floating-point evaluation of an angle is needed.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import groupby, product

if __package__:
    from . import check_matched_readout_execution as m, placed_readout as placed
else:
    import check_matched_readout_execution as m
    import placed_readout as placed

need = m.require
BITS = (0, 1)


def pack_columns(entry):
    """Raw coordinates in the actual stack. The measured result is the
    first (Kraus) index, the matrix row second and input column last.
    """
    return tuple(tuple(entry(axis, b, i, j) for b in labels for i in BITS for j in BITS)
                 for axis, labels in (("-", ((),)), ("Z", BITS), ("X", BITS)))


def element(columns, axis, b, i, j):
    a = "-ZX".index(axis)
    if a == 0:
        need(b == (), "unmeasured coordinate")
        b = 0
    return columns[a][4*b+2*i+j]


@lru_cache(maxsize=32)
def single(columns):
    # Independent spectral formula (I + (-1)^b P)/2 on both qubit axes.
    # Check every coefficient of the induced branch superoperator too.
    for a in "-ZX":
        labels = BITS if a != "-" else ((),)
        ref = {}
        for b in labels:
            for i, j in product(BITS, repeat=2):
                v = int(i == j)
                if a != "-":
                    pauli = (-1)**i*v if a == "Z" else int(i != j)
                    v = Q(v+(-1)**b*pauli, 2)
                ref[b,i,j] = v
                need(element(columns,a,b,i,j) == v, "wrong local projector")
        for j, k in product(BITS, repeat=2):
            trace = 0
            for b in labels:
                for i, u in product(BITS, repeat=2):
                    y = element(columns,a,b,i,j) * element(columns,a,b,u,k)
                    need(y == ref[b,i,j]*ref[b,u,k], "wrong paired projector")
                    if u == i:
                        trace += y
            need(trace == (j == k), "incomplete local stack")
    return columns


@dataclass(frozen=True)
class Digits:
    # I-tap is built from these truth values. There is no operator
    # taking a second, unpriced control or a function of the full word.
    # Table positions are idle, not-ready, raw 0, raw 1, bit 0, bit 1.
    table: tuple = (0, 0, 0, 1, 0, 1)

    def evaluate(self, key, z):
        if key is None:
            return self.table[0]
        if z is None:
            return self.table[1]
        if key[1] is None:
            need(z in BITS, "raw pointer")
            return self.table[2+z]
        bit = z[0][key[1]]
        need(bit in BITS, "pointing at an idle component")
        return self.table[4+bit]


@lru_cache(maxsize=16)
def all_inputs(data):
    """Compute each local controlled permutation on its whole domain.
    Coordinates other than the selected one can have any label. Fine
    banks have binary cells. A device has up to seven optional bits,
    a unit private factor and one nonfiring input.
    """
    need(type(data) is Digits, "unknown tap matrix")
    need(data.evaluate(None,None) == 0, "private idle")
    for bit in BITS:
        need(data.evaluate(("raw",None),bit) == bit, "fine tap")
    entries = 0
    for n in range(1,8):
        for j in range(n):
            key = "device",j
            need(data.evaluate(key,None) == 0, "missed tag")
            for z in product(((),0,1), repeat=n):
                if z[j] == ():
                    continue
                value = data.evaluate(key,(z,()))
                need(value == z[j], "incomplete tap")
                entries += 1
    return entries


def sector(row):
    """Check all operative domain fields before applying a matrix rule.
    This does not call lower or infer the active sector from the area.
    """
    s,w,g,a = row.step,row.wires,row.generator,row.area
    op = s.op
    if op == "local":
        law = "spin","local active support and fresh device",()
    elif op == "tap":
        law = "spin","visible digit only",()
    elif op == "field":
        law = "field","full normal",(s.parameter,)
    elif op == "new":
        need(a == "b/4" and g == "thermal" and w == s.wires,"wrong preparation")
        law = "blank","independent diagonal",()
    elif op == "seal":
        law = "history","diagonal source flag",()
    elif op in ("take","write"):
        law = "spin","two tagged frames and complement",("calibrated row","propagation and crossing")
    elif op == "detach":
        law = "spin","occupied fallback with idle tag and raw rest",("matched held input",)
    elif op == "handoff":
        law = "spin","occupied flavor and vacant destination",()
    elif op == "idle":
        law = "spin","idle block",("storage",)
    elif g == "P*X":
        law = "spin","occupied diagonal target",()
    elif g == "uniform":
        law = "move","fresh",()
    elif g == "flags":
        law = "choose","central n<K on clean input",()
    elif g == "controlled exchange":
        law = "receive","central vacuum and excitation 1 on success, failure idle",("full receive",)
    elif g == ("H0","H1"):
        law = ("labs","central n<K on input, through K+10 in laboratory",
               ("full selector 0","full selector 1"))
    else:
        need(isinstance(g,tuple), "unknown physical domain")
        if g[0] == "inactive":
            label = "inactive or failed n<K and receiver" if op=="receive" else "inactive n<K and flag"
            law = "free",label,()
        elif g[0] == "level-X":
            law = "sound","vacuum and doublets 1..16",("compact held contact",)
        elif g[0] == "P*P/ζ":
            law = "spin","charge one pair",()
        elif g[0] == "central" and op == "select":
            law = "spin","flag spin",()
        else:
            need(g[0] in ("I-W","central"), "unsupported matrix")
            law = "spin","charge one",()
    need((row.rule,row.sector,row.field) == law, "different active sector")
    return law

def reduce_line(s, rows):
    """Use every occupied orbital. The representative response is
    required to be identical on each orbital and on its return."""
    if s.op == "tap":
        r, = rows
        need(r.wires == s.wires and r.area == m.HALF and
             r.generator == ("I-tap",s.parameter), "different selector contact")
        data = s.parameter.matrix
        all_inputs(data)
        return (("tap",s.parameter),)
    got = tuple(m.orbital_lines(rows))
    want = {"new": (("thermal",*s.wires),),
            "twirl": (("uniform",s.wires[0]),("CZ",*s.wires)),
            "link": (("P*X",*s.wires),("S",s.wires[0])),
            "field": ((s.parameter,*s.wires),)}
    need(got == want[s.op], "unpriced link word")
    return got


def bases(gate):
    work = gate.wires[-1]
    wire = work+".wire"
    receipt = "raw.got."+work
    return (work,wire,receipt)


@lru_cache(maxsize=32)
def multiply(program):
    """Compute each ket of the three contacts and all three private
    coins. Simultaneously compute the bra by the adjoint. A coin index
    is summed with mass 1/2. Keep the final receiving bit and trace
    both earlier carriers. Units of phase are i, not radians.
    """
    def column(bit, supply, coins):
        state, born, used, phase = [None]*3, 0, 0, 0
        for op, i, j in program:
            if op == "new":
                need(state[i] is None, "lost previous body")
                state[i] = supply[born]
                born += 1
            elif op == "tap":
                state[i] ^= bit
            elif op == "draw":
                used += 1
            elif op == "CZ":
                phase += 2*coins[used-1]*state[i]
            elif op == "P*X":
                # exp(-i*pi/2 P*X) = I off P, -iX on P.
                phase -= state[i]
                state[j] ^= state[i]
            elif op == "S":
                phase += state[i]
            else:
                need(op == "guide" and i == 1 and born == used == 2,
                     "flight outside the reached label")
                # The actual independent guide unitary disappears on
                # all joint entries by Mail.withFlight.
        need(born == used == 3, "missing auxiliary")
        return tuple(state),phase%4
    bits = tuple(product(BITS,repeat=3))
    # For each coin the entire reversible action on auxiliary inputs,
    # including *all* failed patterns, is a permutation with phases.
    columns = {}
    for value, coin in product(BITS,bits):
        actions = tuple(column(value,y,coin) for y in bits)
        need({z for z,_ in actions} == set(bits), "defective action")
        columns[value,coin] = actions
    for b, c in product(BITS,repeat=2):
        result = {}
        for coin in bits:
            (x,p),(y,q) = columns[b,coin][0],columns[c,coin][0]
            need(x == (b,b,b) and y == (c,c,c) and
                 p == 2*(sum(coin)*b%2) and q == 2*(sum(coin)*c%2),
                 "uncompensated occupied transfer")
            # Matrix unit |x><y| under partial trace of work and wire.
            if x[:2] == y[:2]:
                ij = (x[2],y[2])
                need((p-q)%4 == 0, "relative phase on surviving row")
                result[ij] = result.get(ij,0) + 1
        need(result == ({(b,b):8} if b == c else {}), "wrong doubled contact")
    return (0,1)


@dataclass(frozen=True)
class Line:
    source: object
    receipt: str
    steps: tuple
    image: tuple

    def apply(self, plan, tags):
        # The control is compiled as a SINGLE tensor coordinate. Code
        # on this path cannot inspect other records even on a fault.
        key = plan[self.source.site,self.source.index]
        v = None if key is None else tags[key[0]]
        if key is not None:
            need(key[0] in self.source.binding.pointers(self.source.site), "unwired tap")
        return self.image[self.source.matrix.evaluate(key,v)]


def lines(rows):
    # Recover paths from actual taps, not expected delivered values.
    taps = [r.step for r in rows if r.step.op == "tap"]
    owner, programs = {}, {}
    for s in taps:
        ws = bases(s)
        programs[ws[0]] = [s, [], []]
        for j,w in enumerate(ws):
            need(w not in owner, "line collision")
            owner[w] = ws[0],j
    need(len(owner) == 3*len(taps), "missing line")
    for s,block in groupby(enumerate(rows),key=lambda q:q[1].step):
        batch = tuple(block)
        if not s.window.startswith(("archive.","early.")):
            continue
        r = tuple(a for _,a in batch)
        w = s.wires[-1] if s.op != "link" else s.wires[0]
        work,i = owner[w]
        tap,ops,positions = programs[work]
        positions.extend(j for j,_ in batch)
        for q in reduce_line(s,r):
            if q[0] == "tap":
                need(i==0 and s==tap and s.wires[:-1] ==
                     tap.parameter.binding.pointers(tap.parameter.site), "misrouted control")
                ops.append(("tap",i,None))
            elif q[0] == "thermal":
                ops.append(("new",i,None))
            elif q[0] in ("uniform","CZ"):
                need(q[1] == "coin."+w and (len(q)==2 or q[2]==w), "private coin")
                ops.append(("draw" if q[0]=="uniform" else "CZ",i,None))
            elif q[0] == "P*X":
                need(q[1]==w and owner[q[2]]==(work,i+1), "different contact factors")
                ops.append(("P*X",i,i+1))
            elif q[0] == "S":
                need(q[1]==w, "lost compensation")
                ops.append(("S",i,None))
            else:
                need(q == ("degenerate guide "+work,w), "different guide sector")
                ops.append(("guide",i,None))
    compiled = {}
    for tap,program,indices in programs.values():
        dest = bases(tap)[-1]
        need(len(indices)==123 and indices==sorted(set(indices)), "line bookkeeping")
        compiled[dest] = Line(tap.parameter,dest,tuple(indices),multiply(tuple(program)))
    return compiled


# The clean comparison is contracted in factored form. A letter contributes
# M(z,k)[a,i] * conj(M(z',k)[b,j]); the reference and the untouched legs
# are deltas. k is shared, both pointer legs are retained. The certified
# alternatives at a physical pad are identity, a layer selected from the
# matrix bank, and a product of the independently checked one-axis factors.
PORTS = ("b", "b.flag", "F", "D", "a", "a.flag")


@dataclass(frozen=True)
class Local:
    producer: object
    support: tuple
    # Number of non-pool occupied legs. Pool choice is an actual index.
    prefix: int

    def factors(self, pool, mask):
        c = self.producer
        n = self.prefix + (pool if c.side == "outer" else 0)
        wires = self.support[:n]
        if type(mask) is placed.Layer:
            return placed.fire(c.bank, tuple(wires[j] for j in c.indices[:n]), mask)
        need(len(mask) == n and set(mask) <= set("-XZ") and set(mask)-{"-"},
             "illegal factor list")
        return tuple((w, a, c.columns["-ZX".index(a)]) for w,a in zip(wires,mask,strict=True))


@lru_cache(maxsize=256)
def check_factors(local):
    # Every name in this reached chart is taken from the physical gate.
    # This calculation shares only exact elementary matrix tables between
    # dates. The orbital permutation and support have already been applied.
    u = local.producer
    single(u.columns)
    count = 0
    for a in range(1+int(u.side=="outer")):
        n = local.prefix+a
        for seq in product("-XZ",repeat=n):
            if all(x=="-" for x in seq):
                continue
            mask = "".join(seq)
            forms = local.factors(a,mask)
            need(tuple(w for w,_,_ in forms)==local.support[:n] and
                 tuple(x for _,x,_ in forms)==seq,"wrong matrix slot")
            for j,(_,axis,table) in enumerate(forms):
                need(table==u.columns["-ZX".index(axis)] and u.indices[j]==j,
                     "wrong stack leg")
            # Matrix unit i,j with output rows r,s has coefficient
            # product_t P_t(z_t,r_t,i_t)*P_t(z'_t,s_t,j_t). Check the
            # column for every legal tag against the same physical
            # pointer, independent of the incoming data or reference.
            for z in product(*(((),) if x=="-" else BITS for x in seq)):
                need(u.ready(a,mask,z)==(z,()),"exchanged label")
                count += 1
        for choice,op in placed.placements(u.bank,local.support[:n]):
            need(u.ready(a,choice,())==((),()) and local.factors(a,choice)==(op,),
                 "wrong occupied gate")
    return count


@lru_cache(maxsize=32)
def clean_exchange(generator, area):
    # In either orientation and with either fallback, the active
    # transition interchanges the two frame vectors with phase -i.
    # Matrix units see opposite signs on the two legs. The trigonometric
    # law on the actual frames is proved in the rotation/drive modules.
    need((generator,area)==("tagged exchange",m.HALF),"wrong emitter")
    for start,i,j,fallback in product(BITS,repeat=4):
        def run(x):
            return 1-start,x,fallback,-1
        l,r = run(i),run(j)
        need(l[0]==r[0]==1-start and l[2:]==r[2:] and (l[1],r[1])==(i,j),
             "incoherent tagged transport")
    return (0,1)


@dataclass(frozen=True)
class Mark:
    incoming: tuple
    written: tuple
    output: tuple
    delivered: tuple
    actions: tuple
    count: int
    fields: tuple

    def trace(self, selector, keep, paths, paired):
        # Trace the complement. The first six (or earlier prefix of)
        # logical legs are the actual mode encodings, in order. Never
        # replace a receipt projection with a projection at the source.
        bind = selector.binding
        need(self.incoming == PORTS[:bind.t] and
             self.written == keep[:bind.t] and keep[bind.t:]==("raw.Ref","raw.E_F"),
             "different nominal aperture")
        need(self.output == bind.entries, "reached a different letter sequence")
        need(tuple(a.producer for a in self.actions)==selector.actions,"unattached matrix")
        if not self.delivered:
            need(selector.inputs == tuple(q for e in self.output for q in e[3]+e[4]),
                 "different tape axis")
            return placed.network(self,selector,keep,(),paired)
        digits = tuple((s,j) for s,n in (("a",4),("b",11 if bind.t==2 else 19))
                       for j in range(n))
        need(selector.inputs == tuple(zip(digits,self.delivered,strict=True)),
             "changed raw read order")
        factors = tuple(paths[w] for w in self.delivered)
        for (s,j), f in zip(digits,factors,strict=True):
            need(f.source == bind.selector(s,j) and f.image==(0,1),"delivery column")
        return placed.network(self,selector,keep,factors,paired)


def operators(terms, rows, slots, spaces, stages):
    """Check that the actual stroke instructions price and act on the
    very rows factored below. No separate clean action can be supplied.
    Each lab change has the generator of the adjacent full field term.
    """
    running = stages[0].src
    wanted = [(i,r) for i,r in enumerate(rows)
              if not (r.rule=="free" and r.step.op=="receive")]
    kinds = {"field":("field",), "move":("move",), "history":("move",),
             "blank":("blank",), "labs":("field","expand"), "free":("vary",),
             "choose":("associate",),"receive":("field","expand","vary","vary")}
    for (i,r), step in zip(wanted,stages,strict=True):
        need((step.row,step.src)==(i,running),"interrupted stroke")
        running = step.dst
        methods = tuple(e.method for e in step.links)
        need(methods == kinds.get(r.rule,("field","vary") if r.field else ("gate",)),
             "wrong physical instruction")
        if r.rule in ("free","choose"):
            need(step.channel is None,"spurious channel")
        else:
            tag = {"move":"fair tensor","history":"trace private coin and remember",
                   "blank":"prepare"}.get(r.rule,"full field" if r.field else "execute")
            need(terms.terms[step.channel]==(tag,i,r,slots[i],spaces[i],spaces[i+1]),
                 "wrong operator domain")
            need(step.channel==step.links[0].real,"detached real action")
        for link in step.links:
            a = terms.terms[link.real]
            b = None if link.clean is None else terms.terms[link.clean]
            if link.method == "field":
                need(link.price==r.field and r.field,"uncharged field")
                if r.rule=="field":
                    need(b==("normal reference",i,r),"foreign comparison")
                elif r.rule in ("labs","receive"):
                    need(b[0:2]==("drive product",i) and b[3]==slots[i] and
                         terms.terms[b[2]]==("L1 L0" if r.rule=="labs" else "lab",i,r,slots[i]),
                         "foreign drive")
                else:
                    need(b==("lab",i,r,slots[i]),"wrong laboratory")
            elif link.method=="move":
                need(a==b,"inexact move")
            elif link.method=="blank":
                need(b==("basis zero",r.wires),"nonzero nominal blank")
            elif link.method=="gate":
                need(b==("aim",i,r,slots[i]),"foreign spin")
            elif link.method=="vary":
                if b is None:
                    d = r if r.rule=="free" else rows[i+1]
                    j = d.generator[1]
                    origin = i-1-j if r.rule=="free" else i
                    need(a==("lab",("passive",origin,j),d,(slots[origin][j if j<2 else 0],)),
                         "unpaired passive")
                else:
                    need(a==("lab",i,r,slots[i]) and b==("aim",i,r,slots[i]),
                         "unpaired active")
            elif link.method=="associate":
                kind, (key, flip, lab), gate, ps = a
                need((kind,key,gate,ps)==("lab","X L1 L0",r,slots[i-4]) and
                     terms.terms[flip]==("aim",i-1,rows[i-1],slots[i-1]) and
                     terms.terms[lab]==("L1 L0",i-4,rows[i-4],slots[i-4]) and
                     b==("aim",a[1],gate,ps),"selector not built from X L1 L0")
            else:
                need(link.method=="expand" and a[0:2]==("drive product",i) and b is None,
                     "unknown change")


def reached(terms, rows, slots, spaces, stages, marks):
    """Contract the nominal word from the actual physical stages.

    Hold one paired wire per logical factor. Every change of holder is a
    matrix-unit identity (or the occupied inlet map). A trajectory alone
    cannot prove that. The exchange, SWAP, and compensated columns are
    checked here before a label can move. A free packet at a stopping
    index remains the actual two-mode image, never a recovered qubit.
    """
    from collections import Counter
    operators(terms,rows,slots,spaces,stages)
    who = {}  # address -> the two indices of this logical port
    outside = {}
    endpoints = {end:mark for end,mark in marks}
    need(len(endpoints)==len(marks),"ambiguous mark")
    record, priced = {}, Counter()
    actions, output = [], []
    fore, follow, delivered = {}, {}, {}
    operations = {}
    active = ("a","a.flag")
    joint = set()
    count = 0
    inner = None
    ids = {x.row:x for x in stages}
    paths = terms.paths
    by_end = {path.steps[-1]+1:path for path in paths.values()}
    for s, group in groupby(enumerate(rows),key=lambda p:p[1].step):
        group = tuple(group)
        i = group[0][0]
        end = group[-1][0]+1
        rs = tuple(row for _,row in group)
        for k,r in group:
            priced.update(r.field)
            if k in ids:
                count += sum(x.method in ("gate","vary","associate","blank")
                             for x in ids[k].links)
        op,w,name = s.op,s.wires,s.window
        if op not in ("tap","local"):
            need(m.decode(s,rs)==s,"unknown issued operator")
        if name.startswith(("archive.","early.")):
            # Disjoint three-body lines, never an action on the
            # original data. The selectors can only read raw tags.
            if end in by_end:
                line = by_end[end]
                delivered.setdefault(name.split(".")[0],[]).append(line.receipt)
        elif name.endswith(".producer"):
            xs = operations.setdefault(name,[])
            xs.append(s)
            site = name[0]
            if ((site=="a" and op=="seal") or (site=="b" and op=="CX")):
                m.producer_columns(xs,site)
                for q,v in ((".out",site),(".spin",site+".flag")):
                    need(site+q not in who,"repeated producer")
                    who[site+q]=v
        elif name.endswith((".admit",".transfer")):
            xs = operations.setdefault(name,[])
            xs.append(s)
            need(op=="CX","wrong holder change")
            if len(xs)==3:
                u,v = xs[0].wires
                m.transfer(xs,u,v)
                need(u in who and v not in who and v.removeprefix("late.")==who[u],
                     "wrong material transfer")
                who[v] = who.pop(u)
                xs.clear()
        elif name=="narrowed" or name.endswith(".release"):
            if op=="field":
                if name=="narrowed":
                    need(w==("m+.F","m+.D"),"station product")
                    joint.update(w)
                elif name=="4.release" and "m+.D" in joint:
                    need(w==("m+.D",),"changed hold")
                else:
                    need(w==("m+."+PORTS[int(name[0])-1],),"wrong precontact")
                    joint.update(w)
            else:
                q = PORTS[int(name[0])-1]
                raw = "m+."+q
                need(raw in joint,"not prepared")
                xs = operations.setdefault(name,[])
                xs.append(s)
                if op=="handoff":
                    # The occupied law uses the restriction of the
                    # common field at this date. No new preparation.
                    m.admission([m.Step(name,"field",(raw,)),*xs],q)
                    need(q not in who,"occupied twice")
                    who[q]=q
                    joint.remove(raw)
        elif op in ("take","write"):
            q,raw = w
            row, = rs
            clean_exchange(row.generator,row.area)
            if op=="write":
                need(q in who and raw not in outside,"lost wire")
                outside[raw]=who.pop(q)
            else:
                need(raw in outside and q not in who,"wrong receiver")
                who[q]=outside.pop(raw)
        elif op=="local":
            r, = rs
            u = r.generator
            names = tuple(who.get(q,q) for q in w)
            t,k = map(int,name.split("."))
            a = u.side=="inner"
            expected = active if a else PORTS[:t]+("pool",)
            need(not outside and names==expected,"wire order in acting chart")
            q = Local(u,names,len(names)-int(not a))
            check_factors(q)
            for pool in BITS:
                support = tuple(who.get(x,x) for x in u.occupied(pool))
                need(q.support[:q.prefix+int(not a)*pool]==support,"foreign gate")
            actions.append(q)
            if a:
                need(inner is None,"two inward commands")
                inner = (t,k,u.pointer)
            else:
                need(inner[:2]==(t,k) if t<=2 else inner is None,"unpaired command")
                output.append((t,k,"local",(inner[2],) if inner else (),(u.pointer,)))
                inner = None
        elif ".fine." in name or name.startswith("preflight."):
            # paired_rows has multiplied all emitted columns of this
            # bank including all four private bits. Verify that its
            # two remaining wires are the present data factors.
            a = int(name[-1])
            target = fore if name.startswith("preflight.") else follow
            items = target.setdefault(a,[])
            items.append(s)
            if target is follow:
                need(not outside and a in fore,"not predeployed")
                for q in w:
                    if q in who:
                        need(who[q]==name[0],"wrong half of the Bell pair")
                if w[-1]==f"raw.report.{a}.bx.seen":
                    aw,bw = (tuple(f"raw.report.{a}.{side}{x}.seen" for x in "zx")
                             for side in "ab")
                    need(aw+bw in terms.paired and len(items)==12,"incomplete fine map")
                    k = sum(e[0]==2 for e in output)
                    output.append((2,k,"fine",aw,bw))
        else:
            need(op=="idle" or (op=="field" and
                 (name in ("front","joint","late-join","deploy.0","deploy.1")
                  or name.endswith(".owner"))),"uninterpreted primitive")
        if end in endpoints:
            mark = endpoints[end]
            key = mark.window
            path = {"field-off":"archive","receipt":"early"}.get(key)
            aperture = tuple(outside)
            need(tuple(outside.values())==PORTS[:len(aperture)] and
                 {"raw.Ref","raw.E_F"} <= spaces[end],"unmatched reference")
            need(inner is None and not any(x.startswith("raw.") for x in who),
                 "partial command")
            record[end] = Mark(tuple(outside.values()),aperture,tuple(output),
                               tuple(delivered[path]) if path else (),
                               tuple(actions),count,tuple(sorted(priced.items())))
    need(record.keys()==endpoints.keys() and not joint and
         all(not x for name,x in operations.items() if name.endswith((".admit",".transfer"))),
         "incomplete contraction")
    return record
