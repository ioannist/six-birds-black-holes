"""One exact quantum-source two-time ambiguity fixture (P6.TWO_TIME).

Big-endian bits: full index = 16*Ref+8*diary+4*formation+2*blank2+blank3.
Ref is inaccessible and Bell-entangled with the ORIGINAL diary. Formation is
conditioned to zero, never averaged. At clock0 no gate runs; root then left
run before emission0, and right is identity. Prefix clocks1..4 retain the
same encoded state and emit literal physical wires0,1,2,3 in that order.
Words are chronological (leftmost listed primitive acts first).

The producer contracts local root/left bond indices, with two blank insertions;
it never propagates a four-wire gate word. Only P51 exact scalar/matrix helpers
and native_grid's real order are reused. No existing model entrypoint runs.
"""
from fractions import Fraction
from importlib import util
from pathlib import Path
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[2]
SCHEMA = 'quantum-source-two-time-exact-v1'


@lru_cache(maxsize=1)
def arithmetic():
    spec = util.spec_from_file_location('_two_time_p51_arithmetic', ROOT/'scripts/check_status_core.py')
    if spec is None or spec.loader is None:
        raise ImportError('P51 arithmetic unavailable')
    module = util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def words():
    swap02 = [['cx', 0, 2], ['cx', 2, 0], ['cx', 0, 2]]
    swap01 = [['cx', 0, 1], ['cx', 1, 0], ['cx', 0, 1]]
    return dict(qA=dict(root=swap02, left=[], right=[]),
                qB=dict(root=[], left=[], right=[]),
                qC=dict(root=[], left=swap01, right=[]),
                qD=dict(root=swap02, left=[['h', 0], ['cx', 0, 1]], right=[]))


def physical_scope():
    return dict(N=4, diary=0, formation=1, conditioned_formation=0, blanks=[2, 3],
                inaccessible_Ref=True, Ref_bit_weight=16,
                basis_order='Ref,physical0,physical1,physical2,physical3 big endian',
                original_input_column_order=['d0f0', 'd0f1', 'd1f0', 'd1f1'],
                graph_edges=dict(root=[0, 2], left=[0, 1], right=[2, 3]),
                chronology='clock0 identity; root then left before emission0; right identity',
                word_chronology='listed primitives act first to last',
                literal_emission_order=[0, 1, 2, 3])


def scope():
    return dict(finite_fixture_only=True, schedule_sampled_once_and_retained=True,
                initial_diary_is_coherent_Bell_with_external_Ref=True,
                formation_averaged=False, equal_density_laws_claim=False,
                single_process_nonMarkovity_claim=False, recovery_cost_claim=False,
                gravity_claim=False, asymptotic_or_random_sampling=False,
                old_model_or_fixture_entrypoints_called=False)


def local_operator(tokens, edge):
    """Own local matrix construction; CX entries are literal bit permutations."""
    e = arithmetic()
    result = e.eye(4)
    for token in tokens:
        gate = e.zeros(4)
        if token[0] == 'cx':
            control, target = edge.index(token[1]), edge.index(token[2])
            for j in range(4):
                i = j ^ ((1 << (1-target)) if (j >> (1-control)) & 1 else 0)
                gate[i][j] = e.O
        elif token == ['h', edge[0]]:
            for i in range(4):
                for j in range(4):
                    if i % 2 == j % 2:
                        gate[i][j] = e.q(0, Fraction(-1 if i//2 == j//2 == 1 else 1, 2))
        else:
            raise ValueError('local fixture supports only edge CX and first-wire H')
        result = e.mm(gate, result)
    return result


def contracted_kernel(schedule, clock):
    """Earn K[u,v,c,z;d,f] = sum_a R[a,c;d,0] L[u,v;a,f] delta[z,0]."""
    e = arithmetic()
    root = local_operator(schedule['root'] if clock else [], [0, 2])
    left = local_operator(schedule['left'] if clock else [], [0, 1])
    kernel = e.zeros(16, 4)
    for d in range(2):
        for f in range(2):
            for u in range(2):
                for v in range(2):
                    for c in range(2):
                        kernel[8*u+4*v+2*c][2*d+f] = e.total(
                            e.mul(root[2*a+c][2*d], left[2*u+v][2*a+f]) for a in range(2))
    if e.mm(e.dag(kernel), kernel) != e.eye(4):
        raise ValueError('contracted local kernel not an isometry')
    return root, left, kernel


def initial_bell():
    e = arithmetic()
    ket = e.zeros(32, 1)
    for r in range(2):
        ket[16*r+8*r][0] = e.q(0, Fraction(1, 2))
    return ket


def partial_trace(density, clock):
    """Own partial trace: Ref and un-emitted physical coordinates are discarded."""
    e = arithmetic()
    out = e.zeros(1 << clock)
    # Slice the emitted prefix from the physical part; Ref is always lost.
    for i in range(32):
        for j in range(32):
            lost_i = (i//16, (i % 16) % (1 << (4-clock)))
            lost_j = (j//16, (j % 16) % (1 << (4-clock)))
            if lost_i == lost_j:
                a, b = (i % 16) >> (4-clock), (j % 16) >> (4-clock)
                out[a][b] = e.add(out[a][b], density[i][j])
    return out


def entropy(purity):
    from six_birds_bh.native_grid import compare_real
    e = arithmetic()
    matches = [s for s in range(5) if compare_real(purity, e.q(Fraction(1, 1 << s))) == 0]
    if len(matches) != 1:
        raise ValueError('purity is not an earned integer Renyi2 entropy')
    return matches[0]


def clock_record(schedule, clock):
    e = arithmetic()
    root, left, kernel = contracted_kernel(schedule, clock)
    ket = e.zeros(32, 1)
    for r in range(2):
        for p in range(16):
            ket[16*r+p][0] = e.mul(e.q(0, Fraction(1, 2)), kernel[p][2*r])
    density = e.pure(ket)
    radiation = partial_trace(density, clock)
    purity = e.tr(e.mm(radiation, radiation))
    if e.tr(radiation) != e.O:
        raise ValueError('actual cut not normalized')
    return dict(clock=clock, emitted=list(range(clock)), root_local=e.enc(root), left_local=e.enc(left),
                kernel=e.enc(kernel), kernel_gram=e.enc(e.mm(e.dag(kernel), kernel)),
                all_input_columns=[e.enc(e.col(kernel, c)) for c in range(4)],
                full_Ref_physical_ket=e.enc(ket), full_Ref_physical_density=e.enc(density),
                radiation_density=e.enc(radiation), purity=e.es(purity), renyi2=entropy(purity))


def law_record(curves, weights):
    """Actual finite pushforwards from retained schedule, not entropy forecasts."""
    one = []
    for t in range(5):
        one.append([str(sum((w for n, w in weights.items() if curves[n][t] == s), Fraction())) for s in (0, 1)])
    joint = [[sum((w for n, w in weights.items() if curves[n][1] == a and curves[n][2] == b), Fraction())
              for b in (0, 1)] for a in (0, 1)]
    # FiniteLaw.posterior uses the original prior on an unsupported row.
    # Its conditional next law is therefore the unconditional next marginal.
    rows = [[str(joint[a][b]/sum(joint[a])) if sum(joint[a]) else one[2][b]
             for b in (0, 1)] for a in (0, 1)]
    return dict(weights={n: str(w) for n, w in weights.items()}, one_time=one,
                joint_1_2=[[str(x) for x in row] for row in joint],
                current_support=[str(sum(row)) for row in joint], conditional_next=rows)


def statistics(curves):
    half = Fraction(1, 2)
    left = law_record(curves, dict(qA=half, qB=half))
    right = law_record(curves, dict(qC=half, qD=half))
    resampled = [[Fraction(left['one_time'][1][a])*Fraction(left['one_time'][2][b]) for b in (0, 1)] for a in (0, 1)]
    def tv(a, b):
        return str(sum((abs(Fraction(x)-Fraction(y)) for ar, br in zip(a, b) for x, y in zip(ar, br)), Fraction())/2)
    resampled_s = [[str(x) for x in row] for row in resampled]
    # Actual operation deletion: qA root CX,CX,CX is removed, giving already-derived qB.
    ablated = dict(curves, qA=curves['qB'])
    return dict(muL=left, muR=right, one_time_equal=left['one_time'] == right['one_time'],
                joint_TV=tv(left['joint_1_2'], right['joint_1_2']),
                row_TV=[tv([a], [b]) for a, b in zip(left['conditional_next'], right['conditional_next'])],
                resampled=dict(independent_source_at_each_clock=True, one_time=left['one_time'],
                               joint_1_2=resampled_s, TV_to_muL=tv(resampled_s, left['joint_1_2']),
                               TV_to_muR=tv(resampled_s, right['joint_1_2'])),
                singleton_qA=dict(weights={'qA': '1'}, joint_1_2=[[str(int(curves['qA'][1] == a and curves['qA'][2] == b)) for b in (0, 1)] for a in (0, 1)]),
                ablation=dict(operation='delete qA root CX(0,2),CX(2,0),CX(0,2)',
                              replacement_source='qB', ablated_muL=law_record(ablated, dict(qA=half, qB=half)),
                              one_time_equal_after=law_record(ablated, dict(qA=half, qB=half))['one_time'] == right['one_time']))


def build_fixture():
    e = arithmetic()
    sources = {n: dict(schedule=s, clocks=[clock_record(s, t) for t in range(5)]) for n, s in words().items()}
    curves = {n: [row['renyi2'] for row in s['clocks']] for n, s in sources.items()}
    forecasts = dict(qA=[0, 0, 0, 1, 1], qB=[0, 1, 1, 1, 1], qC=[0, 0, 1, 1, 1], qD=[0, 1, 0, 1, 1])
    if curves != forecasts:
        raise ValueError('derived entropy paths disagree with forecast')
    initial = initial_bell()
    return dict(schema=SCHEMA, physical=physical_scope(), initial_Ref_physical_ket=e.enc(initial),
                initial_Ref_physical_density=e.enc(e.pure(initial)), sources=sources,
                derived_entropy_paths=curves, statistics=statistics(curves), scope=scope())
