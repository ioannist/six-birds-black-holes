"""The occupied preimage calculation for the retimed source.

The continuum input is the actual linear preimage in the Cauchy
algebra of this member (including its constant coordinate). A finite
set of probes needs only their antecedents and the two used rails.
Neither a propagated covariance nor a price is an input.

Moments always have two *ordered* arguments. The right coefficient
is not conjugated. A creator and its annihilator have separate indices.
Use the full matrix product before restricting either factor. The Lean
counterparts are Source.Live.evaluate, driven, hold_after and Circuit.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def need(h, issue):
    if not h:
        raise ValueError(issue)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True) if x and y)


def transpose(a):
    return tuple(zip(*a,strict=True))


def mul(a,b):
    cols = transpose(b)
    return tuple(tuple(dot(row,col) for col in cols) for row in a)


def matrix(n,f):
    return tuple(tuple(f(i,j) for j in range(n)) for i in range(n))


def identity(n):
    return matrix(n,lambda i,j:int(i==j))


def cross(left, op, right):
    return mul(mul(left,op),transpose(right))


@dataclass(frozen=True)
class View:
    first: tuple
    second: tuple

    def restrict(self, columns):
        return View(tuple(dot(row,self.first) for row in columns),
                    cross(columns,self.second,columns))


@dataclass(frozen=True)
class Preimage:
    # Rows of the actual pulled-back tests in the old frame. A final
    # pair of columns per rail (annihilation, creation) is present
    # precisely on the writer. At a pickup the four *output rows*
    # of the detached pair are read before discarding them.
    old: tuple
    fresh: tuple

    def check(self, n, added):
        need(len(self.old)==len(self.fresh)>0, "missing pulled row")
        for a,b in zip(self.old,self.fresh,strict=True):
            need(len(a)==n and len(b)==added,"incompatible old and fresh domains")

    def scale(self, gain):
        if not gain:
            return self
        def scaled(m):
            return tuple(tuple(c*x for x in row) for c,row in zip(gain,m,strict=True))
        return Preimage(scaled(self.old),scaled(self.fresh))


@dataclass(frozen=True)
class Pulse:
    # An empty gain is identity, NOT a missing matrix. The old
    # coefficients themselves are the supplied physical preimage.
    left: tuple = ()
    right: tuple = ()
    order: tuple = (0,1,2,3)

    def cut(self, state, physical, added, retire):
        n = len(state.first)
        physical.check(n,len(added))
        left = physical.scale(self.left)
        right = physical.scale(self.right)
        # Exact two-sided propagation of the old covariance. The old
        # means include coherent displacements and the known identity.
        linear = tuple(dot(v,state.first) for v in left.old)
        second = cross(left.old,state.second,right.old)
        if added:
            l = tuple(tuple(a[i] for i in self.order) for a in left.fresh)
            r = tuple(tuple(a[i] for i in self.order) for a in right.fresh)
            extra = cross(l,added,r)
            second = matrix(len(linear),lambda i,j:second[i][j]+extra[i][j])
        if not retire:
            return View(linear,second),None
        # Product order is a†a, not aa†. The final four rows are the
        # two actual rails before the tagged unitary. No truncation of
        # their price to a fixed nominal occupation.
        d = len(linear)-4
        need(d>=1, "empty complement")
        cost = 1+second[d+1][d]+second[d+3][d+2]
        return View(linear[:d],tuple(x[:d] for x in second[:d])),cost


@dataclass(frozen=True)
class Poly:
    # Sparse polynomials are only needed at a single step. Each
    # symbol of the input covariance denotes a different matrix
    # element, so transpose, omitted entries and cross terms survive.
    terms: tuple

    def __add__(self, other):
        if type(other) is not Poly:
            other = Poly((((),other),))
        result = dict(self.terms)
        for key,x in other.terms:
            result[key] = result.get(key,0)+x
        return Poly(tuple(sorted((k,x) for k,x in result.items() if x)))

    __radd__ = __add__

    def __mul__(self, other):
        if type(other) is not Poly:
            return Poly(tuple((k,x*other) for k,x in self.terms if x*other))
        d = {}
        for (u,a),(v,b) in product(self.terms,other.terms):
            key = tuple(sorted(u+v))
            d[key] = d.get(key,0)+a*b
        return Poly(tuple(sorted((k,x) for k,x in d.items() if x)))

    __rmul__ = __mul__


def variable(*key):
    return Poly((((key,),1),))


def independent(state, row, added, retire):
    # Direct expansion of each input matrix unit. Unlike Pulse.cut
    # this has no matrix multiplication, gain, or order parameters.
    d = len(row.old)
    def value(r,s):
        old = sum(a*b*state.second[i][j] for i,a in enumerate(row.old[r])
                  for j,b in enumerate(row.old[s]))
        new = 0
        if added:
            for i in (0,2):
                new += 4*row.fresh[r][i]*row.fresh[s][i+1]
                new += 3*row.fresh[r][i+1]*row.fresh[s][i]
        return old+new
    count = d-4 if retire else d
    first = tuple(sum(a*state.first[i] for i,a in enumerate(v)) for v in row.old[:count])
    price = 1+value(d-3,d-4)+value(d-1,d-2) if retire else None
    return View(first,matrix(count,value)),price


@lru_cache(maxsize=32)
def coefficient_test(action,added,retire):
    # Two distinct old indices suffice for the coefficient check:
    # i=j or i!=j, with both orders independent. Two unrelated output
    # rows and all four held modes. Live.evaluate proves the formula
    # for arbitrary dimensions, including any number of spectators.
    n = 2
    d = n+4*retire
    state = View(tuple(variable("linear",i) for i in range(n)),
                 matrix(n,lambda i,j:variable("old",i,j)))
    row = Preimage(tuple(tuple(variable("L",a,i) for i in range(n)) for a in range(d)),
                   tuple(tuple(variable("F",a,i) for i in range(len(added))) for a in range(d)))
    actual = action.cut(state,row,added,retire)
    need(actual==independent(state,row,added,retire), "wrong physical preimage")
    need(not action.left and not action.right and action.order==(0,1,2,3),
         "additional preimage operation")
    return actual


@dataclass(frozen=True)
class Transfer:
    pulse: Pulse
    kernel: tuple
    pickup: bool

    def __post_init__(self):
        coefficient_test(self.pulse,self.kernel,self.pickup)

    def __call__(self,state,preimage):
        return self.pulse.cut(state,preimage,self.kernel,self.pickup)


def gate(row, kernel):
    # There is no independent choice of pulse at a later observation.
    # All finite columns/groups come from the physical operator that
    # was emitted with the full field node.
    op = row.step.op
    issued = op=="write"
    need(issued==bool(kernel), "charged the wrong bank")
    if op in ("take","write"):
        need(row.generator=="tagged exchange", "different exchange operator")
    if op=="detach":
        need(row.generator=="A1", "different native exchange")
    return Transfer(Pulse(), kernel, op in ("take","detach"))


@dataclass(frozen=True)
class At:
    address: tuple
    pull: Preimage


def run(start,steps,preimages):
    """Evaluate every prefix at the one set of actual preimages.

    A pickup returns the whole a†a price before the common pulse
    and the retained state after it. An address fixes the slot as
    well as the raw register and support. There is no later-state
    argument.
    """
    state = start
    traces = []
    for i,(step,frame) in enumerate(zip(steps,preimages,strict=True)):
        need(step.prior==i-1, "different incoming density")
        need(step.address==frame.address, "preimage for different occupied slot")
        state,price = step.action(state,frame.pull)
        traces.append((state,price))
    return traces


def compare(start,left,right,preimages):
    """Both alternatives use the identical entrance and occupied charts."""
    need(left==right,"different ordered-moment action")
    charts = tuple(preimages)
    traces = run(start,left,charts)
    need(traces==run(start,right,charts),"different reached source")
    return traces


def crossed_chart(steps):
    """A discriminating exact control for the general coefficient law.

    Label each annihilator and creator separately. Start with one
    vacuum spectator, the identity and the two pairs in one-particle
    mixtures. At the first pickup rotate the first returning rail
    against that spectator by the real orthogonal 3-4-5 matrix.
    One rail now has occupation 27/25 instead of 3. Carry the
    changed spectator to the last row. This is a control chart, not
    a replacement for the physical Cauchy preimages.
    """
    numbers = {"spectator":0, "m+.F":Q(1,2), "m+.D":Q(1,2)}
    def bank(name):
        return tuple((name,k) for k in range(2 if name=="spectator" else 4))
    labels = (("I",0),)+sum((bank(w) for w in numbers),())
    def start(i,j):
        a,b = labels[i],labels[j]
        if a[0]=="I" or b[0]=="I":
            return int(i==j)
        if a[0]!=b[0] or a[1]^1 != b[1]:
            return 0
        return numbers[a[0]]+(a[1]%2==0)
    n = len(labels)
    seed = View((1,)+(0,)*(n-1),matrix(n,start))
    frames = []
    mixed = False
    for step in steps:
        n = len(labels)
        extra = ()
        if step.action.kernel:
            extra = bank(step.held[0])
        if step.action.pickup:
            out = bank(step.held[0])
            keep = tuple(t for t in labels if t not in out)
            after = keep+out
        else:
            keep = after = labels+extra
        old = [list(int(a==b) for b in labels) for a in after]
        fresh = tuple(tuple(int(a==b) for b in extra) for a in after)
        if step.action.pickup and not mixed:
            need(step.address[0].step.op=="take","wrong first pickup")
            for k in (0,1):
                u,v = ("spectator",k),out[k]
                i,j = after.index(u),after.index(v)
                r,s = labels.index(u),labels.index(v)
                old[i][r],old[i][s] = Q(3,5),-Q(4,5)
                old[j][r],old[j][s] = Q(4,5),Q(3,5)
            mixed = True
        pull = Preimage(tuple(map(tuple,old)),fresh)
        frames.append(At(step.address,pull))
        labels = keep
    return seed,tuple(frames)


def controls(steps,reject):
    writer = steps[0].action
    need(writer.kernel and not writer.pickup, "wrong first pulse")
    # These are X=a+a† and iP=a−a† in the vacuum. Use all rationals.
    canonical = View((0,0),((1,-1),(1,-1)))
    old = Preimage(identity(2),((0,)*4,)*2)
    gain = (2,Q(1,2))
    squeeze = Pulse(gain,gain)
    result,_ = squeeze.cut(canonical,old,writer.kernel,False)
    need(result.second==((4,-1),(1,-Q(1,4))), "squeeze not observed")
    need(writer(canonical,old)==(canonical,None), "identity not preserved")
    reject("wrong physical preimage",lambda: replace(writer,pulse=squeeze))
    reject("wrong physical preimage",lambda: replace(writer,pulse=Pulse(gain,())))
    reject("wrong physical preimage",lambda: replace(writer,pulse=Pulse((),gain)))
    swap = Pulse(order=(1,0,2,3))
    reject("wrong physical preimage",lambda: replace(writer,pulse=swap))
    # Same emitted address, but two distinct choices of its actual
    # preimage. This must change the answer, not the bracket.
    one = (steps[0],)
    a = At(one[0].address,old)
    b = replace(a,pull=old.scale(gain))
    need(run(canonical,one,(a,))==[(canonical,None)] and
         run(canonical,one,(b,))==[(result,None)],"old transform was ignored")
    reject("different incoming density",
           lambda:run(canonical,(replace(one[0],prior=0),),(a,)))
    reject("preimage for different occupied slot",
           lambda:run(canonical,one,(replace(a,address=steps[1].address),)))
    seed,frames = crossed_chart(steps)
    reached = compare(seed,steps,tuple(steps),frames)
    costs = [v for _,v in reached if v is not None]
    need(costs[0]==Q(127,25) and costs.count(7)==208 and costs.count(2)==2 and
         len(costs)==211 and reached[-1][0].second[2][1]==Q(48,25),
         "nominal or transposed price")
    return len(costs)
