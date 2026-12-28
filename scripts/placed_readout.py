"""Operand-resolved occupied matrices for the protected and narrowed schedules.

The finite calculation uses a factored tensor on *both* input indices.
A tensor with open legs accepts an arbitrary joint input. Multiplication,
common-index contraction and the final addresses are all explicit below.
Motor.induction_rows proves the product law for every dependent word,
Motor.before_read identifies both tape legs and Motor.measured_mark
specializes to a diagonal only at the terminal read.

Scalar coordinates in Q(i,1/sqrt(2)) are (a,b,c,d) = a+ib+(c+id)/sqrt(2).
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def real(q):
    return Q(q), 0, 0, 0


ZERO, ONE, MINUS = real(0), real(1), real(-1)
B = (0, 1)


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def adj(x):
    a,b,c,d = x
    return a,-b,c,-d


@lru_cache(maxsize=16384)
def times(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f+Q(c*g-d*h,2), a*f+b*e+Q(c*h+d*g,2),
            a*g-b*h+c*e-d*f, a*h+b*g+c*f+d*e)


def add(d, k, v):
    d[k] = plus(d.get(k,ZERO),v)


def codes(n):
    return tuple(product(B, repeat=n))


# Matrix entries in row-major order. The first CX coordinate is the control.
# This bank is part of the dated Mirror appearing in both execute and aim.
@dataclass(frozen=True)
class Bank:
    tables: tuple

    def __hash__(self):
        # Rows occur many times in the exact syntax dag. Equality compares
        # every entry even for two different tables with the same keys.
        return hash(tuple(t[0] for t in self.tables))

    def matrix(self, name):
        return dict(self.tables)[name]


TAU = (0,0,1,0)
BANK = Bank((
    ("h", (TAU,TAU,TAU,(0,0,-1,0))),
    ("s", (ONE,ZERO,ZERO,(0,1,0,0))),
    ("sdg", (ONE,ZERO,ZERO,(0,-1,0,0))),
    ("x", (ZERO,ONE,ONE,ZERO)),
    ("z", (ONE,ZERO,ZERO,MINUS)),
    ("t", (ONE,ZERO,ZERO,(0,0,1,1))),
    ("tdg", (ONE,ZERO,ZERO,(0,0,1,-1))),
    ("cx", tuple(map(real, (1,0,0,0, 0,1,0,0, 0,0,0,1, 0,0,1,0)))),
))


def ideal(g, r, j):
    if g == "cx":
        return real(r[0] == j[0] and r[1] == (j[0]^j[1]))
    a, = r
    b, = j
    if g == "h":
        return (0,0,(-1)**(a*b),0)
    if g == "x":
        return real(a != b)
    if a != b:
        return ZERO
    if a == 0:
        return ONE
    if g == "z":
        return MINUS
    if g in ("s","sdg"):
        return (0,(-1)**(g=="sdg"),0,0)
    need(g in ("t","tdg"), "unknown one gate")
    return (0,0,1,(-1)**(g=="tdg"))


def num(bits):
    return sum(b<<i for i,b in enumerate(reversed(bits)))


@lru_cache(maxsize=32)
def audit_bank(bank):
    expected = ("h","s","sdg","x","z","t","tdg","cx")
    need(type(bank) is Bank and tuple(g for g,_ in bank.tables)==expected,
         "different occupied gate alphabet")
    for g,mat in bank.tables:
        labels = codes(1+int(g=="cx"))
        dim = len(labels)
        need(len(mat)==dim*dim, "wrong local dimension")
        for r,j in product(labels,repeat=2):
            v = mat[dim*num(r)+num(j)]
            need(v == ideal(g,r,j), "wrong gate coefficient")
            s = ZERO
            for u in range(dim):
                s = plus(s,times(adj(mat[u*dim+num(r)]),mat[u*dim+num(j)]))
            need(s == real(r==j), "gate not isometric")
    return bank


@dataclass(frozen=True)
class Layer:
    # The serialization is supplied in the order of gateLayerWord.
    gates: tuple

    def valid(self, width):
        occupied = set()
        need(self.gates, "empty gate layer")
        for g,*indices in self.gates:
            need(g in dict(BANK.tables) and len(indices)==1+int(g=="cx"), "gate arity")
            for j in indices:
                need(type(j) is int and 0<=j<width and j not in occupied,
                     "overlap or foreign operand")
                occupied.add(j)
        return self


@dataclass(frozen=True)
class Op:
    # Cols is a tuple of columns. A cell is (emitted tag, data row,
    # exact amplitude). A missing cell has amplitude zero.
    legs: tuple
    cols: tuple

    def column(self, bits):
        return self.cols[num(tuple(bits[i] for i in self.legs))]


@lru_cache(maxsize=2048)
def turned(legs, mat):
    rows = codes(len(legs))
    return Op(legs,tuple(tuple(((),r,mat[len(rows)*i+j]) for i,r in enumerate(rows)
                               if mat[len(rows)*i+j] != ZERO)
                         for j in range(len(rows))))


# The six material factors are ordered by release. The optional prepared
# pool is last. The two spectator indices never enter this permutation.
PORTS = ("b", "b.flag", "F", "D", "a", "a.flag", "pool")


def fire(bank, wires, layer):
    layer.valid(len(wires))
    return tuple(turned(tuple(PORTS.index(wires[j]) for j in js),bank.matrix(g))
                 for g,*js in layer.gates)


@lru_cache(maxsize=128)
def placements(bank, wires):
    # A finite atlas for every permitted serialization, including the
    # empty-width pad. Check each single placement and ordered pair
    # independently of the generator's wiring. Motor.gates handles
    # multiplication of any admissible disjoint list in this alphabet.
    audit_bank(bank)
    choice = []
    for g,_ in bank.tables:
        for js in product(range(len(wires)),repeat=1+int(g=="cx")):
            if len(set(js)) != len(js):
                continue
            l = Layer(((g,*js),))
            op, = fire(bank,wires,l)
            actual = tuple(PORTS[i] for i in op.legs)
            need(actual==tuple(wires[j] for j in js),"different placed operand")
            choice.append((l,op))
    return tuple(choice)

def fine_motor(columns):
    # Physical ten-wire columns. The restored record order is
    # (zA,xA,zB,xB), while the emitted bank is (zA,zB,xA,xB).
    def run(ab):
        result = []
        for x,c in columns[ab].items():
            need(x[2:6]==x[6:], "fine bank not diagonal")
            if c:
                za,zb,xa,xb = x[6:]
                result.append(((za,xa,zb,xb),x[:2],real(Q(c,8))))
        return tuple(sorted(result))
    return Op((4,0),tuple(run(ab) for ab in codes(2)))


def fine_reference():
    def run(a,b):
        for za,xa,zb,xb in codes(4):
            if a^b == za^zb:
                for r in B:
                    yield (za,xa,zb,xb),(r,r^za^zb),real(Q((-1)**((xa^xb)*(a^r)),4))
    return Op((4,0),tuple(tuple(run(*ab)) for ab in codes(2)))


def projectors(i,axis,mat):
    labels = ((),) if axis=="-" else B
    return Op((i,),tuple(tuple((label,(r,),real(mat[m*4+2*r+j]))
                               for m,label in enumerate(labels) for r in B if mat[m*4+2*r+j])
                          for j in B))


def spectral(i,axis):
    def column(j):
        if axis=="-":
            yield (),(j,),ONE
        elif axis=="Z":
            yield j,(j,),ONE
        else:
            for z,r in codes(2):
                yield z,(r,),real(Q((-1)**(z*(r^j)),2))
    return Op((i,),tuple(tuple(column(j)) for j in B))


@dataclass(frozen=True)
class Socket:
    # Indexed by the ordered wire of each one-axis test and by the
    # complete placed primitive, NOT by a generic "unitary" tag.
    tests: tuple
    gates: tuple

    def __hash__(self):
        return hash((len(self.tests),len(self.gates)))

    def choose(self, cmd):
        if type(cmd) is Layer:
            cmd.valid(len(self.tests))
            choices = dict(self.gates)
            return tuple(choices[g] for g in cmd.gates)
        need(len(cmd)==len(self.tests) and set(cmd)<=set("-ZX") and set(cmd)-{"-"},
             "illegal projector")
        return tuple(test["-ZX".index(a)] for a,test in zip(cmd,self.tests,strict=True))


@lru_cache(maxsize=256)
def physical_socket(local, pool):
    u = local.producer
    width = local.prefix + pool*(u.side=="outer")
    wires = local.support[:width]
    # The arm selects the occupied operator on the reached chart,
    # including the pool. Reconstruct the switch from the actual calls.
    tests = tuple(tuple(projectors(PORTS.index(wires[j]),a,u.columns[d])
                        for d,a in enumerate("-ZX")) for j in u.indices[:width])
    layers = placements(u.bank,wires)
    gates = tuple((layer.gates[0],local.factors(pool,layer)[0]) for layer,_ in layers)
    return Socket(tests,gates)


@lru_cache(maxsize=32)
def native_socket(indices):
    tests = tuple(tuple(spectral(i,a) for a in "-ZX") for i in indices)
    gates = []
    for g in ("h","s","sdg","x","z","t","tdg","cx"):
        arity = 2 if g=="cx" else 1
        for js in product(range(len(indices)),repeat=arity):
            if arity==2 and js[0]==js[1]:
                continue
            d = tuple(ideal(g,r,j) for r in codes(arity) for j in codes(arity))
            gates.append(((g,*js),turned(tuple(indices[i] for i in js),d)))
    return Socket(tests,tuple(gates))


@dataclass(frozen=True)
class Arm:
    # A true choice of a full instrument or private idle. Each
    # physical control is at the pad named by the command variable.
    pad: tuple
    left: tuple
    right: tuple
    sockets: tuple
    fine: object

    def select(self, commands):
        if self.fine is not None:
            need(self.pad not in commands, "substituted fine operation")
            return self.left+self.right,(self.fine,),"fine"
        if self.pad not in commands:
            return (),(),"idle"
        site,cmd = commands[self.pad]
        ptr, = self.left if site=="a" else self.right
        ops = self.sockets[int(site=="b")].choose(cmd)
        return (ptr,),ops,"gate" if type(cmd) is Layer else "read"


def assemble(entries, actions, paired, pool):
    # Numerical factorization of the physical operator with one free
    # command at every local pad. The arm sockets are not supplied.
    it = iter(actions)
    for t,k,side,aa,bb in entries:
        if side=="fine":
            yield Arm((t,k),aa,bb,(),paired[aa+bb])
        else:
            def active(names):
                if not names:
                    return None
                u = next(it)
                need(names==(u.producer.pointer,), "missed physical site")
                return physical_socket(u,pool)
            yield Arm((t,k),aa,bb,(active(aa),active(bb)),None)
    need(next(it,None) is None,"unused current")


@lru_cache(maxsize=2048)
def logical(entry,pool):
    t,k,side,aa,bb = entry
    if side=="fine":
        return Arm((t,k),aa,bb,(),fine_reference())
    inside = native_socket((4,5)) if t<=2 else None
    outer = native_socket(tuple(range(t))+(6,)*pool)
    return Arm((t,k),aa,bb,(inside,outer),None)


@lru_cache(maxsize=2048)
def certified(physical, entry, pool):
    # This equality includes all matrices, the order of the inputs
    # and outputs, and every coefficient of each spare or used wire.
    # A physical matrix is never recovered from the expected answer.
    need(physical==logical(entry,pool),"wrong occupied matrix at mark")
    return physical


def act(op,bits):
    for tag,row,x in op.column(bits):
        out = list(bits)
        for i,b in zip(op.legs,row,strict=True):
            out[i] = b
        yield tag,tuple(out),x


def multiply(ops,bits):
    states = {((),bits):ONE}
    for op in ops:
        result = {}
        for (z,current),a in states.items():
            for v,out,b in act(op,current):
                add(result,(z+(v,),out),times(b,a))
        states = result
    return states


def columns(arm,commands,bits):
    ptrs,ops,kind = arm.select(commands)
    for (tags,out),alpha in multiply(ops,bits).items():
        if kind=="read":
            values = ((tags,()),)
        elif kind=="idle":
            values = ()
        elif kind=="gate":
            values = (((),()),)
        else:
            values, = tags
        yield tuple(zip(ptrs,values,strict=True)),out,alpha


def push(density,arm,commands):
    # Preserve device coherences z,v until the last read. A common
    # hidden index is forced in the fine bank where the four spent
    # ancillas are traced. Every other selected operation here has
    # just one private index.
    out = {}
    work = {}
    def local(q):
        if q not in work:
            work[q] = tuple(columns(arm,commands,q))
        return work[q]
    for (i,j),val in density.items():
        (ref,ef,a,z),(ref1,ef1,b,v) = i,j
        for (x,r,u),(y,s,w) in product(local(a),local(b)):
            if arm.fine is not None and x!=y:
                continue
            key = (ref,ef,r,z+x),(ref1,ef1,s,v+y)
            add(out,key,times(times(u,val),adj(w)))
    return {k:x for k,x in out.items() if x!=ZERO}

@dataclass(frozen=True)
class Endpoint:
    # A matrix with open input legs. The two sets of arms are the
    # zero-pool and one-pool alternatives. A terminal display keeps
    # the complete local tape z even at a distant destination y.
    arms: tuple
    keep: tuple
    paths: tuple
    selector: object

    def chart(self, plan, z, physical):
        if not self.paths:
            return z
        tags = dict(z)
        if physical:
            return tuple(f.apply(plan,tags) for f in self.paths)
        # Native digit map, including the moved original flag. No
        # invocation of the actual delivery operator in this arm.
        def bit(addr):
            if addr is None:
                return 0
            name,i = addr
            y = tags[name]
            return y if i is None else y[0][i]
        return tuple(bit(plan[key]) for key in self.selector.binding.digits())

    def apply(self, instructions, inlet, physical=True):
        """Clean nominal input -> ungrouped joint output.

        The outer chart prior to the isometric writer keeps exactly
        the released letters and both references. The writer columns
        and output addresses are fixed by Mark.trace. Its isometry
        transports these matrix entries to the number-code frame.
        """
        pool,cmd,_ = instructions
        bind = self.selector.binding
        _,plan = bind.positions(*instructions)
        arms = self.arms[pool] if physical else (logical(e,pool) for e in bind.entries)

        def prepare(x):
            ref,ef,a = x
            need(len(a)==6 and set(a)<=set(B),"wrong joint inlet")
            return ref,ef,a+(0,)*pool,()
        state = {(prepare(i),prepare(j)):v for (i,j),v in inlet.items()}
        for arm in arms:
            if arm.fine is not None or arm.pad in cmd:
                state = push(state,arm,cmd)
        result = {}
        t = len(self.keep)-2
        for ((ref,ef,a,z),(ref1,ef1,b,v)),value in state.items():
            # Equal indices on discarded material factors and pool.
            # The sealed tape is read only after this contraction.
            if z!=v or a[t:]!=b[t:]:
                continue
            y = self.chart(plan,z,physical)
            i = ref,ef,a[:t]
            j = ref1,ef1,b[:t]
            add(result,(z,y,i,j),value)
        return {k:x for k,x in result.items() if x!=ZERO}

    def measured(self, instructions, inlet):
        out = self.apply(instructions,inlet)
        need(out==self.apply(instructions,inlet,False),"unequal terminal diagonal")
        # Only now group the actual measured cells. The spare input
        # tags belong to unselected pads and are never substituted
        # for the measured receiving cells.
        grouped = {}
        for (z,y,i,j),x in out.items():
            if self.paths:
                arg = dict(zip((f.receipt for f in self.paths),y,strict=True))
            else:
                arg = {**dict.fromkeys(self.selector.inputs),**dict(y)}
            tag = self.selector(instructions,arg)
            add(grouped,(tag,i,j),x)
        return out,grouped


def network(mark,selector,keep,paths,paired):
    # Compile a pair of finite sums of products of entries, retaining
    # every command variable, data leg and both tape addresses. Free
    # input coefficients are formal X[i,j]. Matrix product is bilinear
    # on the legs (Engine: Motor.path / contract). Equality of each
    # full switch, trace pairing and aperture proves equality for every
    # assignment of those free variables, with no sampling of X.
    bind = selector.binding
    arms = tuple(tuple(certified(actual,entry,pool)
                       for actual,entry in zip(assemble(mark.output,mark.actions,paired,pool),
                                                bind.entries,strict=True)) for pool in B)
    if paths:
        for i,line in enumerate(paths):
            need((line.source.site,line.source.index)==bind.digits()[i]
                 and line.source.matrix.table==(0,0,0,1,0,1) and line.image==B,
                 "unpaid delivery coefficient")
    need(mark.incoming==PORTS[:bind.t] and len(keep)==bind.t+2,"lost open leg")
    return Endpoint(arms,keep,paths,selector)


def source():
    # FilteredPortSource.source_entry with the release permutation.
    # Joint input of both references with F and D. The two Bell pairs
    # test off-diagonal entries before and after the late arrivals.
    success0 = (0,0,0,0)
    success1 = (1,0,1,0)
    failure = (1,1,0,1)
    def basis(pair,port):
        r,e = pair
        return r,e,port[:2]+(e,r)+port[2:]
    out = {}
    for i,j in product(codes(2),repeat=2):
        for a,b,n in ((success0,success0,72),(success0,success1,24),
                      (success1,success0,24),(success1,success1,8),(failure,failure,1)):
            out[basis(i,a),basis(j,b)] = real(Q(n,4*81))
    return out


def marginal(result):
    h = [[ZERO,ZERO],[ZERO,ZERO]]
    for (z,y,i,j),x in result.items():
        ref,ef,a = i
        ref1,ef1,b = j
        if dict(z)["raw.device.2.0.outer"]!=((1,1),()):
            continue
        if (ref,ef,a[1:])!=(ref1,ef1,b[1:]):
            continue
        h[a[0]][b[0]] = plus(h[a[0]][b[0]],x)
    return tuple(tuple(r) for r in h)


def challenge(net,window):
    targets = ("2.1","receipt","6.7","6.end","field-off")
    bind = net.selector.binding
    if window not in targets or any(e[2]=="fine" for e in bind.entries):
        return
    need(bool(net.paths)==(window in ("receipt","field-off")), "wrong challenge")
    def command(g):
        return (0,{(2,0):("b","ZZ"),(2,1):("b",Layer((g,)))},(2,0))
    x = source()
    hcmd,scmd = command(("h",0)),command(("s",0))
    h,gh = net.measured(hcmd,x)
    s,gs = net.measured(scmd,x)
    unit = real(Q(1,162))
    negative = real(Q(-1,162))
    need(marginal(h)==((unit,negative),(negative,unit))
         and marginal(s)==((ZERO,ZERO),(ZERO,real(Q(1,81)))) and gh!=gs,
         "lost occupied failure branch")
    # Keep the command H fixed and change the actuated matrix only.
    zero,one = net.arms
    j, = (i for i,a in enumerate(zero) if a.pad==(2,1))
    u = zero[j]
    q = u.sockets[1]
    bank = dict(q.gates)
    bank["h",0] = bank["s",0]
    wrong = replace(q,gates=tuple(bank.items()))
    trial = replace(u,sockets=(u.sockets[0],wrong))
    broken = replace(net,arms=(zero[:j]+(trial,)+zero[j+1:],one))
    need(broken.apply(hcmd,x)==s and broken.apply(hcmd,x,False)==h,
         "detached operand")
    try:
        certified(trial,bind.entries[j],0)
    except ValueError as exc:
        need(exc.args==("wrong occupied matrix at mark",),"wrong failure")
    else:
        raise ValueError("matrix switch accepted H as S")
    fwd,bwd = (net.measured(command(("cx",a,b)),x)[0] for a,b in ((0,1),(1,0)))
    need(fwd!=bwd,"undetected control reversal")
    if bind.t==6:
        need(any(i[0]!=j[0] and i[1]!=j[1] for z,y,i,j in h),
             "lost two-reference coherence")
        cmd = (1,{(2,0):("b","XZ-"),(2,1):("b",Layer((("t",0),("cx",1,2)))),
                  (6,7):("b",Layer((("cx",6,3),("sdg",2),("tdg",0))))},(2,0))
        need(net.measured(cmd,x)[0],"empty multi-gate chart")

def entry_test(net):
    # At every stop propagate a matrix unit between *different* values
    # of each reference, with common material input. Trace preservation
    # forces the 00-to-11 reference entry to have total coefficient 1,
    # even with the two used Bell banks. This tests the final contraction
    # independently of the equality of arm matrices.
    t = len(net.keep)-2
    bits = (1,1,1,0,0,1)
    x = {((0,0,bits),(1,1,bits)):ONE}
    last = next((e[:2] for e in reversed(net.selector.binding.entries)
                 if e[2]=="local"),None)
    cmd = {last:("b",Layer((("tdg",0),)))} if last is not None else {}
    result = net.apply((1,cmd,None),x)
    mass = ZERO
    for (z,y,i,j),value in result.items():
        need(i[:2]==(0,0) and j[:2]==(1,1) and len(i[2])==len(j[2])==t,
             "dropped open reference leg")
        if i[2]==j[2]:
            mass = plus(mass,value)
    need(mass==ONE,"off-diagonal reference loss")
