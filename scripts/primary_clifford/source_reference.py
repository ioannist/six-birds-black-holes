"""Fresh independent source reference built from owned Gaussian primitives."""
from pathlib import Path
from itertools import product
from . import gaussian as g
from . import group_reference as group
from . import sources as e

ROOT = Path(__file__).resolve().parents[2]

def class_matrices(n):
    native, _, _ = g.enumerate_matrices(n)
    paulis = {g.pauli(n, x, z, p): (x, z, p)
              for x, z, p in product(range(1 << n), range(1 << n), range(4))}
    rows = []
    for a in native:
        norm = g.normalization(a)
        frame = tuple(paulis[g.image(a, x, z, norm)] for w in range(n)
                      for x, z in [(1 << w, 0), (0, 1 << w)])
        rows.append((frame, a, norm))
    rows.sort(key=lambda r: r[0])
    assert len({r[0] for r in rows}) == len(rows)
    return rows


def preparations(n, k):
    def entry(kind, diary, formation, quantum, purified):
        word = []
        if quantum:
            word += [dict(name='h', wires=[0]), dict(name='cx', wires=[0, n])]
        elif diary:
            word.append(dict(name='x', wires=[0]))
        for f in range(k):
            if purified:
                word += [dict(name='h', wires=[1+f]),
                         dict(name='cx', wires=[1+f, n+int(quantum)+f])]
            elif (formation >> f) & 1:
                word.append(dict(name='x', wires=[1+f]))
        return dict(kind=kind, diary=diary, formation=formation,
                    physical_wires=list(range(n)), reference_wires=[n] if quantum else [],
                    formation_purifier_wires=list(range(n+int(quantum), n+int(quantum)+k)) if purified else [],
                    total_wires=n+int(quantum)+(k if purified else 0), word=word)
    return ([entry('classical_conditioned', d, f, False, False)
             for d, f in product(range(2), range(1 << k))]
            +[entry('classical_purified_formation', d, None, False, True) for d in range(2)]
            +[entry('quantum_conditioned', None, f, True, False) for f in range(1 << k)]
            +[entry('quantum_purified_formation', None, None, True, True)])



def construct_sources():
    """Derive all declared original sources/accesses; no candidate/cache input."""
    pools = e.Pools()
    native = {n: class_matrices(n) for n in range(3)}
    fixtures = []
    for n, k in [(1, 0), (2, 0), (2, 1)]:
        profiles = []
        for index, (_, matrix, norm) in enumerate(native[n]):
            ids = [pools.access(n, k, matrix, norm, mask) for mask in range(1 << n)]
            profiles.append(dict(class_index=index, access_ids=ids))
        fixtures.append(dict(n=n, m=1, k=k, source_profiles=profiles))
    return dict(matrix_pool=pools.matrices, access_pool=pools.accesses, fixtures=fixtures), native
