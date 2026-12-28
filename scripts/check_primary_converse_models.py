#!/usr/bin/env python3
"""Dense original-source verification of the complementary-symmetry converse.

This checker does not call the producer's tableau, marginal, packing or witness
functions. Every exported signed Pauli must fix the original dense ket with +1.
"""
import hashlib
import json
import sys
from itertools import combinations
from pathlib import Path
import sympy as sp
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src')); sys.path.insert(0, str(ROOT/'scripts'))
from six_birds_bh.circuits import DenseState
from check_adequacy_models import expected_specs, read_matrix, require, choi_response, coordinates, positive_definite
from check_coherent_models import pauli_tensor, bell_target


def restricted(value, wires):
    return sum((bool(value & (1 << q))) * (1 << j) for j, q in enumerate(wires))


def signed_matrix(size, x, z, phase):
    return sp.I**((phase-(x & z).bit_count()) % 4) * pauli_tensor(size, x, z)


def dense_source(spec):
    n, m, k = spec['n'], spec['m'], spec['k']
    s = DenseState(n+m+k)
    for q in range(m):
        s.gate('h', q); s.gate('cx', q, n+q)
    for q in range(k):
        s.gate('h', m+q); s.gate('cx', m+q, n+m+q)
    return s


def check_group(raw, state):
    total = state.n; dim = 1 << total
    require(type(raw) is list and len(raw) == dim, 'complete pure signed stabilizer group')
    labels = set(); expansion = sp.zeros(dim)
    for entry in raw:
        require(type(entry) is list and len(entry) == 3 and all(type(v) is int for v in entry), 'signed Pauli syntax')
        x, z, phase = entry
        require(0 <= x < dim and 0 <= z < dim and 0 <= phase < 4, 'signed Pauli register')
        require((x, z) not in labels, 'distinct full stabilizer labels')
        labels.add((x, z))
        require(phase % 2 == (x & z).bit_count() % 2, 'Hermitian signed stabilizer')
        for j, amplitude in enumerate(state.vector):
            coefficient = sp.I**phase * (-1)**((z & j).bit_count())
            require(sp.simplify(coefficient*amplitude-state.vector[j ^ x]) == 0,
                    'actual signed stabilizer must fix original ket, not only density')
            expansion[j ^ x, j] += coefficient/dim
    ket = sp.Matrix(state.vector)
    require(expansion == (ket*ket.conjugate().T).applyfunc(sp.simplify), 'complete original signed density expansion')


def check_fixture(data, spec):
    require(data['spec'] == spec, 'fixed original primary source')
    n, m, k = spec['n'], spec['m'], spec['k']; d = 1 << m; g = d*d-1
    ref = list(range(n, n+m)); ef = list(range(n+m, n+m+k))
    state = dense_source(spec); active = list(range(n)); radiation = []
    basis = [pauli_tensor(m, x, z)/sp.sqrt(d)
             for x in range(d) for z in range(d) if x or z]
    counts = dict(cells=0, decoupled=0, obstructions=0, supported_terms=0,
                  nontrivial_reference_terms=0, y_reference_terms=0, ef_ablation_failures=0)
    require(len(data['clocks']) == n+1, 'complete source clocks')
    for t, row in enumerate(data['clocks']):
        require(row['time'] == t and row['active'] == active and row['radiation'] == radiation,
                'source clock and physical emission binding')
        group = row['signed_group']; check_group(group, state)
        full = state.density(list(range(n))+ref)
        physical = [choi_response(full, P) for P in basis]
        C = sp.Matrix(g, g, lambda i, j:sp.simplify(sp.trace(physical[i]*physical[j])))
        require(positive_definite(C) and C == sp.eye(g)/(1 << k), 'actual inherited physical HS Gram')
        subsets = [list(I) for size in range(len(active)+1) for I in combinations(active, size)]
        require(len(row['cuts']) == len(subsets), 'complete legal subset coverage')
        for cell, interior in zip(row['cuts'], subsets, strict=True):
            counts['cells'] += 1
            access = sorted(set(radiation) | set(interior))
            comp = [q for q in range(n) if q not in access] + ef
            a = 1 << len(access); c = 1 << len(comp)
            require(cell['interior'] == interior and cell['access'] == access, 'actual selected access')
            require(cell['reference'] == ref and cell['formation_environment'] == ef and cell['complement'] == comp,
                    'whole inaccessible complement including E_F; Ref never accessible')
            mask = sum(1 << q for q in access)
            supported = [i for i, (x, z, _) in enumerate(group) if not (x | z) & mask]
            require(cell['rc_indices'] == supported, 'complete RC-supported filter, no omitted symmetry')
            factors = [[restricted(group[i][0], ref), restricted(group[i][1], ref), group[i][2]] for i in supported]
            require(cell['reference_factors'] == factors, 'actual reference factors with original global phase')
            RA = state.density(access+ref); RC = state.density(comp+ref); CD = state.density(comp)
            expansion = sp.zeros(d*c); bad = []
            for i, (x, z, phase) in zip(supported, factors, strict=True):
                counts['supported_terms'] += 1
                U = signed_matrix(m, x, z, phase)
                V = signed_matrix(len(comp), restricted(group[i][0], comp), restricted(group[i][1], comp), 0)
                expansion += sp.kronecker_product(U, V)/(d*c)
                T = sp.kronecker_product(U, sp.eye(a))
                require((T*RA*T.conjugate().T).applyfunc(sp.simplify) == RA,
                        'actual reference-only symmetry after tracing whole complement')
                if x or z:
                    bad.append(i); counts['nontrivial_reference_terms'] += 1
                    if x & z: counts['y_reference_terms'] += 1
            require(expansion == RC, 'actual RC signed expansion and phase placement')
            success = RC == sp.kronecker_product(sp.eye(d)/d, CD)
            require(success == (not bad), 'complementary reference-symmetry criterion')
            require(type(cell['decoupled']) is bool and cell['decoupled'] == success, 'original operational decoupling')
            L = sp.Matrix.hstack(*[coordinates(choi_response(RA, P)) for P in basis])
            require(type(cell['response_rank']) is int and cell['response_rank'] == L.rank(), 'full traceless physical response rank')
            null = L.nullspace()
            if null:
                H = sp.Matrix.hstack(*null)
                Xi = (H*(H.T*C*H).inv()*H.T).applyfunc(sp.simplify)
            else: Xi = sp.zeros(g)
            require(read_matrix(cell['physical_residual'], g, g) == Xi, 'independent physical kernel-Gram residual')
            require((Xi == sp.zeros(g)) == success, 'primary coherent physical converse')
            images = [choi_response(RA, sp.Matrix(d, d, lambda i, j:int(i == r and j == s)))
                      for r in range(d) for s in range(d)]
            operator_rank = sp.Matrix.hstack(*[P.reshape(a*a, 1) for P in images]).rank()
            require((operator_rank == d*d) == success and operator_rank == L.rank()+1,
                    'trace preservation extends traceless injection to all complex operators')
            hole = [q for q in range(n) if q not in access]
            wrong = state.density(hole+ref) == sp.kronecker_product(sp.eye(d)/d, state.density(hole))
            if wrong and not success: counts['ef_ablation_failures'] += 1
            if success:
                counts['decoupled'] += 1
                require('obstruction' not in cell, 'no false null witness on recovery source')
            else:
                counts['obstructions'] += 1
                proof = cell['obstruction']; i = proof['group_index']
                require(type(i) is int and i in bad, 'actual supported nontrivial-reference witness')
                x, z, phase = [restricted(group[i][0], ref), restricted(group[i][1], ref), group[i][2]]
                U = signed_matrix(m, x, z, phase)
                px, pz = proof['logical_x'], proof['logical_z']
                require(type(px) is int and type(pz) is int and 0 <= px < d and 0 <= pz < d and (px or pz), 'legal nonzero logical Pauli')
                P = pauli_tensor(m, px, pz)
                require(read_matrix(proof['logical'], d, d) == P and sp.trace(P) == 0 and P != sp.zeros(d), 'actual nonzero logical Hermitian operator')
                Q = (U.T*P*U.T.conjugate().T).applyfunc(sp.simplify)
                require(read_matrix(proof['transposed_conjugate'], d, d) == Q == -P, 'actual anticommuting transposed input')
                response = choi_response(RA, P)
                require(read_matrix(proof['selected_response'], a, a) == response == sp.zeros(a), 'actual original source loses the logical operator')
                require(choi_response(RA, Q) == response, 'reference symmetry induces equal logical responses')
        if t < n:
            step = spec['schedule'][t]
            for gate in step['gates']:
                require(set(gate['wires']) <= set(active), 'lawful physical-only evolution')
                state.gate(gate['name'], *gate['wires'])
            require(step['emitted'] in active, 'unique legal emission')
            active.remove(step['emitted']); radiation.append(step['emitted'])
    return counts


def check_transpose(data):
    U = read_matrix(data['unitary'], 2, 2); P = read_matrix(data['operator'], 2, 2)
    require(U == sp.Matrix([[1, 1], [sp.I, -sp.I]])/sp.sqrt(2), 'fixed complex nonsymmetric unitary')
    require(P == sp.Matrix([[1, 2+sp.I], [2-sp.I, 3]]) and U.conjugate().T*U == sp.eye(2), 'genuine Hermitian test and lawful unitary')
    rho = read_matrix(data['source'], 4, 4); require(rho == bell_target(2), 'actual Bell source')
    local = sp.kronecker_product(U, sp.eye(2)); transformed = (local*rho*local.conjugate().T).applyfunc(sp.simplify)
    require(read_matrix(data['reference_encoded'], 4, 4) == transformed, 'actual reference encoding')
    expected = (U.T*P*U.T.conjugate().T).applyfunc(sp.expand)
    wrong = (U*P*U.conjugate().T).applyfunc(sp.expand)
    require(read_matrix(data['transposed_input'], 2, 2) == expected, 'correct transposed logical action')
    require(read_matrix(data['returned'], 2, 2) == choi_response(transformed, P) == choi_response(rho, expected), 'actual Choi transpose identity')
    require(read_matrix(data['wrong_untransposed'], 2, 2) == wrong and expected != wrong, 'untransposed substitution really changes the result')


def check_payload(data):
    require(data['schema_version'] == 1, 'primary converse schema')
    specs = expected_specs(); require(len(data['fixtures']) == len(specs), 'complete primary fixture set')
    totals = dict(fixtures=len(specs), cells=0, decoupled=0, obstructions=0, supported_terms=0,
                  nontrivial_reference_terms=0, y_reference_terms=0, ef_ablation_failures=0)
    for fixture, spec in zip(data['fixtures'], specs, strict=True):
        for key, value in check_fixture(fixture, spec).items(): totals[key] += value
    check_transpose(data['transpose_control'])
    return totals


def main():
    base = ROOT/'certificates/primary_converse_v1'
    manifest = json.loads((base/'manifest.json').read_text())
    for group in ['sources', 'artifacts']:
        for name, digest in manifest[group].items():
            require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest, 'primary converse provenance')
    print('PASS dense original complementary-symmetry/physical-converse check:',
          json.dumps(check_payload(json.loads((base/'models.json').read_text())), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
