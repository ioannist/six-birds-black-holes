"""Exact finite controls for the declared fixed-d EOW/Gaussian source.

This evaluates replica contractions and specified boundary preparations. It
does not sample a gravitational ensemble, a continuum saddle, or an evaporation
Hamiltonian. The all-dimension law is proved in the accompanying derivation.
"""
from fractions import Fraction as F
from itertools import permutations


def enc(x):
    q = F(x)
    return [q.numerator, q.denominator]


def cycles(p):
    seen = set()
    count = 0
    for start in range(len(p)):
        if start not in seen:
            count += 1
            j = start
            while j not in seen:
                seen.add(j)
                j = p[j]
    return count


def insertions(traces):
    n = sum(order for _, order in traces)
    ga, gb = list(range(n)), list(range(n))
    offset = 0
    for cut, order in traces:
        if cut not in ('A', 'AB') or order < 1:
            raise ValueError('positive trace order and declared nested cut required')
        for j in range(order):
            ga[offset+j] = offset+(j+1) % order
            if cut == 'AB':
                gb[offset+j] = offset+(j+1) % order
        offset += order
    return ga, gb


def mixed_moment(d, a, b, traces):
    if min(d, a, b) < 1:
        raise ValueError('positive dimensions required; d=0 has no normalized state')
    ga, gb = insertions(traces)
    n = len(ga)
    total = 0
    for p in permutations(range(n)):
        total += (d ** cycles(p) * a ** cycles(tuple(ga[p[j]] for j in range(n)))
                  * b ** cycles(tuple(gb[p[j]] for j in range(n))))
    radial = 1
    for j in range(n):
        radial *= d*a*b+j
    return total, radial, F(total, radial)


def boundary_state(columns):
    """Real integer representatives X_(h,uv), with d=2 and a=b=2."""
    if len(columns) != 2 or any(len(row) != 4 for row in columns):
        raise ValueError('declared 2x4 brane block required')
    norm = sum(F(c)**2 for row in columns for c in row)
    if not norm:
        raise ValueError('zero block cannot be normalized')
    ab = [[sum(F(columns[h][i])*columns[h][j] for h in range(2))/norm
           for j in range(4)] for i in range(4)]
    aa = [[sum(ab[2*i+v][2*j+v] for v in range(2)) for j in range(2)]
          for i in range(2)]
    def purity(rho):
        return sum(rho[i][j]*rho[j][i] for i in range(len(rho)) for j in range(len(rho)))
    pa, pab = purity(aa), purity(ab)
    def bit(p):
        if p not in (F(1), F(1, 2)):
            raise ValueError('only declared flat rank1/rank2 control spectra')
        return int(p == F(1, 2))
    # The checker proves rho^2=p*rho and tr rho=1, which earns this entropy bit.
    return dict(norm=enc(norm), A=[[enc(z) for z in row] for row in aa],
                AB=[[enc(z) for z in row] for row in ab],
                purity=[enc(pa), enc(pab)], entropy_bits=[bit(pa), bit(pab)])


def catalog(paths):
    n = len(paths)
    if not n:
        raise ValueError('nonempty catalog required')
    joint = [[F(sum(tuple(p) == (i,j) for p in paths), n) for j in range(2)]
             for i in range(2)]
    current = [sum(row) for row in joint]
    future = [sum(joint[i][j] for i in range(2)) for j in range(2)]
    rows = [[q/current[i] if current[i] else future[j] for j,q in enumerate(row)]
            for i,row in enumerate(joint)]
    return dict(joint=[[enc(q) for q in row] for row in joint],
                current=[enc(q) for q in current], future=[enc(q) for q in future],
                rows=[[enc(q) for q in row] for row in rows])


def build():
    configurations = [('A',2)], [('AB',2)], [('A',3)], [('AB',3)], [
        ('A',2),('AB',2)], [('A',2),('A',2)], [('AB',2),('AB',2)], [('A',1),('AB',1)]
    moments = []
    for d,a,b in ((1,2,2),(2,1,2),(2,2,1),(2,2,2),(3,2,2)):
        for traces in configurations:
            numerator, radial, value = mixed_moment(d,a,b,traces)
            moments.append(dict(d=d,a=a,b=b,traces=traces,wick=numerator,
                                radial=radial,normalized=enc(value)))
    # Four preparations inside one full fixed-d alpha, K=16 >= d.
    blocks = {
        'product': [[1,0,0,0],[0,0,0,0]],
        'ghz': [[1,0,0,0],[0,0,0,1]],
        'bell_AB': [[1,0,0,1],[0,0,0,0]],
        'bell_BH': [[1,0,0,0],[0,1,0,0]],
    }
    states = {name:dict(columns=c,**boundary_state(c)) for name,c in blocks.items()}
    paths = {name:s['entropy_bits'] for name,s in states.items()}
    positive = catalog([paths['product'], paths['ghz']])
    negative = catalog([paths['bell_AB'], paths['bell_BH']])
    all_blocks = catalog(list(paths.values()))
    resampled = [[F(x[0],x[1])*F(y[0],y[1]) for y in positive['future']]
                 for x in positive['current']]
    return dict(schema='replica-gravity-exact-control-v1',
        scope='fixed positive d topological EOW source; exact finite contractions and boundary block catalogs',
        dimensions=dict(d=2,a=2,b=2,blocks=4,total_species=16),
        normalization='per preparation T=tr(X*X); sphere divisor rising factorial (D)_n',
        replica_cases=moments,states=states,
        catalogs=dict(diagonal=positive,antidiagonal=negative,all_blocks=all_blocks,
                      singleton=catalog([paths['product']])),
        resampled_diagonal_joint=[[enc(q) for q in row] for row in resampled],
        full_continuum_JT_saddle_claim=False,physical_evaporation_clock_claim=False,
        island_or_original_finite_row_agreement_claim=False,
        ensemble_sampling_or_asymptotic_certificate=False)
