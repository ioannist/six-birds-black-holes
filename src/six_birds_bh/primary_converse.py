"""Signed complementary stabilizer witnesses for the primary coherent converse.

The producer uses signed tableaux; the checker replays dense amplitudes. Ref and
the formation purification are separate wires, never available to a decoder.
"""
from itertools import combinations
import sympy as sp
from .circuits import initial_state
from .stabilizer import StabilizerState
from .coherent import specs, encoded_operator, logical_pauli
from .adequacy import hs_coordinates
from .recovery import matrix


def pack(bits, wires):
    return sum(((bits >> q) & 1) << j for j, q in enumerate(wires))


def pauli(size, x, z, phase):
    d = 1 << size
    return sp.Matrix([[sp.I**phase * (-1)**((z & j).bit_count())
                       if i == j ^ x else 0 for j in range(d)] for i in range(d)])


def marginal(group, wires, total):
    outside = ((1 << total)-1) ^ sum(1 << q for q in wires)
    return sum((pauli(len(wires), pack(p.x, wires), pack(p.z, wires), p.phase)
                for p in group if not (p.x | p.z) & outside),
               sp.zeros(1 << len(wires))) / (1 << len(wires))


def build_fixture(spec):
    n, m, k = spec['n'], spec['m'], spec['k']
    total = n + m + k
    ref = list(range(n, n+m)); ef = list(range(n+m, total))
    d = 1 << m; g = d*d-1
    state = initial_state(StabilizerState, n=n, m=m, k=k,
                          quantum_diary=True, purify_formation=True)
    logical = [logical_pauli(m, x, z)/sp.sqrt(d)
               for x in range(d) for z in range(d) if x or z]
    active = list(range(n)); radiation = []; clocks = []
    for t in range(n+1):
        group = state.group(); cuts = []
        for size in range(len(active)+1):
            for interior in combinations(active, size):
                access = sorted(set(radiation) | set(interior))
                comp = [q for q in range(n) if q not in access] + ef
                mask = sum(1 << q for q in access)
                supported = [i for i, p in enumerate(group) if not (p.x | p.z) & mask]
                factors = [[pack(group[i].x, ref), pack(group[i].z, ref), group[i].phase]
                           for i in supported]
                bad = [i for i in supported if pack(group[i].x | group[i].z, ref)]
                ra = marginal(group, access+ref, total)
                L = sp.Matrix.hstack(*[hs_coordinates(encoded_operator(ra, P, d, 1 << len(access)))
                                       for P in logical])
                null = L.nullspace()
                if null:
                    H = sp.Matrix.hstack(*null)
                    Xi = ((1 << k)*H*(H.T*H).inv()*H.T).applyfunc(sp.simplify)
                else:
                    Xi = sp.zeros(g)
                cell = dict(interior=list(interior), access=access, reference=ref,
                            formation_environment=ef, complement=comp, rc_indices=supported,
                            reference_factors=factors, response_rank=L.rank(),
                            physical_residual=matrix(Xi), decoupled=not bad)
                if bad:
                    index = bad[0]; p = group[index]
                    x, z = pack(p.x, ref), pack(p.z, ref)
                    q = ((x or z) & -(x or z)).bit_length()-1
                    px, pz = (0, 1 << q) if x else (1 << q, 0)
                    P = logical_pauli(m, px, pz)
                    U = pauli(m, x, z, p.phase)
                    cell['obstruction'] = dict(group_index=index, logical_x=px, logical_z=pz,
                        logical=matrix(P), transposed_conjugate=matrix(U.T*P*U.T.conjugate().T),
                        selected_response=matrix(encoded_operator(ra, P, d, 1 << len(access))))
                cuts.append(cell)
        clocks.append(dict(time=t, active=list(active), radiation=list(radiation),
                           signed_group=[[p.x, p.z, p.phase] for p in group], cuts=cuts))
        if t < n:
            step = spec['schedule'][t]
            for gate in step['gates']:
                if not set(gate['wires']) <= set(active):
                    raise ValueError('gate outside active physical source')
                state.gate(gate['name'], *gate['wires'])
            active.remove(step['emitted']); radiation.append(step['emitted'])
    return dict(spec=spec, clocks=clocks)


def transpose_control():
    # This nonsymmetric complex unitary separates U^T P conjugate(U) from
    # U P U^dagger. Pauli-only conjugations cannot detect that substitution.
    U = sp.Matrix([[1, 1], [sp.I, -sp.I]])/sp.sqrt(2)
    P = sp.Matrix([[1, 2+sp.I], [2-sp.I, 3]])
    ket = sp.Matrix([1, 0, 0, 1])/sp.sqrt(2)
    rho = ket*ket.conjugate().T
    local = sp.kronecker_product(U, sp.eye(2))
    encoded = local*rho*local.conjugate().T
    expected = U.T*P*U.T.conjugate().T
    return dict(unitary=matrix(U), operator=matrix(P), source=matrix(rho),
                reference_encoded=matrix(encoded), transposed_input=matrix(expected),
                returned=matrix(encoded_operator(encoded, P, 2, 2)),
                wrong_untransposed=matrix(U*P*U.conjugate().T))


def build_models():
    return dict(schema_version=1,
        scope='Original Clifford source: complementary signed symmetries, whole E_F, full coherent physical residual; no generic CPTP converse.',
        fixtures=[build_fixture(spec) for spec in specs()], transpose_control=transpose_control())
