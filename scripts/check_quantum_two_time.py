#!/usr/bin/env python3
"""Independent gate-propagation audit of one NEW quantum two-time fixture.

No old fixture/model/checker entrypoint runs. P51 ordinary exact helpers alone
supply scalar/matrix arithmetic, amplitude propagation and actual partial trace.
Producer uses local bond contraction; this auditor propagates literal physical
words on all four original input columns and the original coherent Bell source.
Root owns first execution and certificate generation.
"""
import argparse
import copy
from fractions import Fraction
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'src'))
from six_birds_bh import quantum_two_time as producer
from six_birds_bh import native_grid as grid
import check_status_core as e

SCHEMA = 'quantum-source-two-time-exact-v1'
SOURCES = ('src/six_birds_bh/quantum_two_time.py', 'scripts/check_quantum_two_time.py',
           'src/six_birds_bh/native_grid.py', 'scripts/check_status_core.py')


def need(condition, message):
    if not condition:
        raise ValueError(message)


def same(got, expected, label):
    need(type(got) is type(expected), label+': exact type')
    if isinstance(expected, dict):
        need(set(got) == set(expected), label+': closed keys')
        for key in expected:
            same(got[key], expected[key], label+'.'+key)
    elif isinstance(expected, list):
        need(len(got) == len(expected), label+': length')
        for j, (a, b) in enumerate(zip(got, expected)):
            same(a, b, label+'['+str(j)+']')
    else:
        need(got == expected, label+': value')


def literal_schedules():
    # Independently specified original physical primitive words, chronological.
    return {
        'qA': {'root': [['cx', 0, 2], ['cx', 2, 0], ['cx', 0, 2]], 'left': [], 'right': []},
        'qB': {'root': [], 'left': [], 'right': []},
        'qC': {'root': [], 'left': [['cx', 0, 1], ['cx', 1, 0], ['cx', 0, 1]], 'right': []},
        'qD': {'root': [['cx', 0, 2], ['cx', 2, 0], ['cx', 0, 2]],
               'left': [['h', 0], ['cx', 0, 1]], 'right': []}}


def local_word(word, edge):
    return [[token[0], *(edge.index(w) for w in token[1:])] for token in word]


def integer_entropy(p):
    need(grid.compare_real(p, 0) > 0 and grid.compare_real(p, 1) <= 0, 'physical exact purity')
    # No forecast table participates: recognize the actual computed dyadic purity.
    for s in range(5):
        if p == e.q(Fraction(1, 2**s)):
            return s
    raise ValueError('actual purity not an integer Renyi2 value')


def bell_source():
    vector = e.zeros(32, 1)
    vector[0][0] = e.q(0, Fraction(1, 2))
    vector[24][0] = e.q(0, Fraction(1, 2))
    density = e.pure(vector)
    need(density[0][24] == density[24][0] == e.q(Fraction(1, 2)), 'original Ref coherence retained')
    return vector, density


def gate_record(schedule, t):
    root_word = schedule['root'] if t else []
    left_word = schedule['left'] if t else []
    word = root_word+left_word
    physical = e.propagate(4, word)
    # Four ORIGINAL d,f inputs; blanks2,3 remain initialized zero.
    kernel = [[physical[r][4*c] for c in range(4)] for r in range(16)]
    gram = e.mm(e.dag(kernel), kernel)
    need(gram == e.eye(4), 'independently propagated all-input isometry')
    initial, _ = bell_source()
    lifted = [[token[0], *(w+1 for w in token[1:])] for token in word]
    ket = e.mm(e.propagate(5, lifted), initial)
    # Check actual Ref ket against all-column embedding, independently of producer.
    for ref in range(2):
        for p in range(16):
            need(ket[16*ref+p][0] == e.mul(e.q(0, Fraction(1, 2)), kernel[p][2*ref]),
                 'original conditioned Bell input feeds the all-column operator')
    density = e.pure(ket)
    radiation = e.partial(density, 5, tuple(range(1, t+1)))
    purity = e.tr(e.mm(radiation, radiation))
    need(e.tr(radiation) == e.O and radiation == e.dag(radiation), 'actual normalized Hermitian cut')
    need(e.partial(density, 5, (0,)) == [[e.q(Fraction(1, 2)), e.Z], [e.Z, e.q(Fraction(1, 2))]],
         'inaccessible Ref remains maximally mixed')
    return dict(clock=t, emitted=list(range(t)),
                root_local=e.enc(e.propagate(2, local_word(root_word, [0, 2]))),
                left_local=e.enc(e.propagate(2, local_word(left_word, [0, 1]))),
                kernel=e.enc(kernel), kernel_gram=e.enc(gram),
                all_input_columns=[e.enc(e.col(kernel, j)) for j in range(4)],
                full_Ref_physical_ket=e.enc(ket), full_Ref_physical_density=e.enc(density),
                radiation_density=e.enc(radiation), purity=e.es(purity), renyi2=integer_entropy(purity))


def retained_law(paths, weighted_names):
    """Independent accumulator, retaining source identity between both clocks."""
    marginal = [[Fraction(0), Fraction(0)] for _ in range(5)]
    joint = [[Fraction(0), Fraction(0)] for _ in range(2)]
    weights = {}
    for name, weight in weighted_names:
        need(weight > 0, 'positive finite source weight')
        weights[name] = str(weight)
        for t, value in enumerate(paths[name]):
            marginal[t][value] += weight
        joint[paths[name][1]][paths[name][2]] += weight
    need(sum((w for _, w in weighted_names), Fraction()) == 1, 'normalized source law')
    current = [sum(row) for row in joint]
    return dict(weights=weights, one_time=[[str(p) for p in row] for row in marginal],
                joint_1_2=[[str(p) for p in row] for row in joint], current_support=[str(p) for p in current],
                # Original-prior fallback for unsupported observations, as
                # in the actual FiniteLaw.posterior/conditional definitions.
                conditional_next=[[str(p/current[a] if current[a] else marginal[2][b])
                                   for b, p in enumerate(row)] for a, row in enumerate(joint)])


def distance(a, b):
    return sum((abs(Fraction(a[i][j])-Fraction(b[i][j])) for i in range(len(a)) for j in range(len(a[i]))), Fraction())/2


def independent_statistics(paths):
    half = Fraction(1, 2)
    left = retained_law(paths, [('qA', half), ('qB', half)])
    right = retained_law(paths, [('qC', half), ('qD', half)])
    need(left['one_time'] == right['one_time'], 'all five one-time entropy laws agree')
    need(left['joint_1_2'] == [['1/2', '0'], ['0', '1/2']], 'retained diagonal joint')
    need(right['joint_1_2'] == [['0', '1/2'], ['1/2', '0']], 'retained antidiagonal joint')
    need(left['current_support'] == right['current_support'] == ['1/2', '1/2'], 'both positive current atoms')
    row_tv = [str(distance([a], [b])) for a, b in zip(left['conditional_next'], right['conditional_next'])]
    need(row_tv == ['1', '1'], 'actual next rows stay versus flip')
    joint_tv = str(distance(left['joint_1_2'], right['joint_1_2']))
    need(joint_tv == '1', 'actual joint TV one')
    # Independently resample the source at the two clocks: product of marginals.
    product = [[str(Fraction(left['one_time'][1][a])*Fraction(left['one_time'][2][b])) for b in range(2)] for a in range(2)]
    need(product == [['1/4', '1/4'], ['1/4', '1/4']], 'resampled joint is uniform')
    need(distance(product, left['joint_1_2']) == distance(product, right['joint_1_2']) == half,
         'resampling changes each retained law by TV one half')
    point = [['0', '0'], ['0', '0']]
    point[paths['qA'][1]][paths['qA'][2]] = '1'
    # Removing qA's entire root primitive word leaves qB's actual schedule.
    schedules = literal_schedules()
    ablated_word = schedules['qA']['left']+schedules['qA']['right']
    need(ablated_word == schedules['qB']['root']+schedules['qB']['left']+schedules['qB']['right'],
         'actual-operation ablation is qB; no new physical run')
    altered = dict(paths)
    altered['qA'] = paths['qB']
    ablated = retained_law(altered, [('qA', half), ('qB', half)])
    need(ablated['one_time'] != right['one_time'], 'root SWAP ablation destroys equality')
    return dict(muL=left, muR=right, one_time_equal=True, joint_TV=joint_tv, row_TV=row_tv,
                resampled=dict(independent_source_at_each_clock=True, one_time=left['one_time'], joint_1_2=product,
                               TV_to_muL=str(distance(product, left['joint_1_2'])), TV_to_muR=str(distance(product, right['joint_1_2']))),
                singleton_qA=dict(weights={'qA': '1'}, joint_1_2=point),
                ablation=dict(operation='delete qA root CX(0,2),CX(2,0),CX(0,2)', replacement_source='qB',
                              ablated_muL=ablated, one_time_equal_after=False))


@lru_cache(maxsize=1)
def independently_derived():
    """Cache only this auditor's exact derivation; corruptions compare every field."""
    initial, initial_density = bell_source()
    sources = {}
    for name, schedule in literal_schedules().items():
        sources[name] = dict(schedule=schedule, clocks=[gate_record(schedule, t) for t in range(5)])
    paths = {n: [c['renyi2'] for c in s['clocks']] for n, s in sources.items()}
    # Forecasts become assertions only after full state/trace/purity derivation.
    need(paths == dict(qA=[0, 0, 0, 1, 1], qB=[0, 1, 1, 1, 1], qC=[0, 0, 1, 1, 1], qD=[0, 1, 0, 1, 1]),
         'earned entropy paths')
    return dict(schema=SCHEMA, physical=dict(N=4, diary=0, formation=1, conditioned_formation=0, blanks=[2, 3],
                inaccessible_Ref=True, Ref_bit_weight=16,
                basis_order='Ref,physical0,physical1,physical2,physical3 big endian',
                original_input_column_order=['d0f0', 'd0f1', 'd1f0', 'd1f1'],
                graph_edges=dict(root=[0, 2], left=[0, 1], right=[2, 3]),
                chronology='clock0 identity; root then left before emission0; right identity',
                word_chronology='listed primitives act first to last', literal_emission_order=[0, 1, 2, 3]),
                initial_Ref_physical_ket=e.enc(initial), initial_Ref_physical_density=e.enc(initial_density),
                sources=sources, derived_entropy_paths=paths, statistics=independent_statistics(paths),
                scope=dict(finite_fixture_only=True, schedule_sampled_once_and_retained=True,
                    initial_diary_is_coherent_Bell_with_external_Ref=True, formation_averaged=False,
                    equal_density_laws_claim=False, single_process_nonMarkovity_claim=False,
                    recovery_cost_claim=False, gravity_claim=False, asymptotic_or_random_sampling=False,
                    old_model_or_fixture_entrypoints_called=False))


def audit_model(model):
    same(model, independently_derived(), 'fresh quantum two-time fixture')
    return dict(sources=4, clocks_per_source=5, original_operator_columns_per_clock=4,
                full_Ref_density_dimension=32, all_five_one_time_entropy_laws_equal=True,
                supported_current_rows=['1/2', '1/2'], next_row_TV=['1', '1'], joint_TV='1',
                resampling_TV_to_each='1/2', singleton_joint_determined=True,
                actual_root_SWAP_deletion_destroys_equality=True)


def rejection_checks(model):
    # Bounded field corruptions cover operator phases/unused formation columns,
    # coherent Ref, actual cut state/purity/entropy and retained/resampled laws.
    mutations = [
        ('operator_phase', lambda x: x['sources']['qD']['clocks'][1]['kernel'][12].__setitem__(0, e.es(e.q(-1)))),
        ('unused_input_column', lambda x: x['sources']['qB']['clocks'][0]['all_input_columns'][1][4].__setitem__(0, e.es(e.Z))),
        ('Ref_dephasing', lambda x: x['initial_Ref_physical_density'][0].__setitem__(24, e.es(e.Z))),
        ('evolved_Ref_dephasing', lambda x: x['sources']['qB']['clocks'][1]['full_Ref_physical_density'][0].__setitem__(24, e.es(e.Z))),
        ('cut_marginal', lambda x: x['sources']['qB']['clocks'][1]['radiation_density'][0].__setitem__(0, e.es(e.O))),
        ('cut_purity', lambda x: x['sources']['qB']['clocks'][1].__setitem__('purity', e.es(e.O))),
        ('cut_entropy', lambda x: x['sources']['qB']['clocks'][1].__setitem__('renyi2', 0)),
        ('source_weight', lambda x: x['statistics']['muL']['weights'].__setitem__('qA', '1/3')),
        ('retained_joint', lambda x: x['statistics']['muL']['joint_1_2'][0].__setitem__(0, '1/4')),
        ('conditional_next_row', lambda x: x['statistics']['muR']['conditional_next'][0].__setitem__(0, '1')),
        ('resampling_substitution', lambda x: x['statistics']['resampled'].__setitem__('joint_1_2', x['statistics']['muL']['joint_1_2'])),
        ('source_word_substitution', lambda x: x['sources']['qA']['schedule'].__setitem__('root', [])),
        ('ablation_false_equality', lambda x: x['statistics']['ablation'].__setitem__('one_time_equal_after', True)),
    ]
    rejected = []
    for name, mutate in mutations:
        bad = copy.deepcopy(model)
        mutate(bad)
        try:
            audit_model(bad)
        except (ValueError, TypeError, KeyError, IndexError):
            rejected.append(name)
        else:
            raise ValueError('corrupt fresh fixture accepted: '+name)
    return rejected


def run_checks(model=None):
    if model is None:
        model = producer.build_fixture()
    audit = audit_model(model)
    rejections = rejection_checks(model)
    return dict(schema=SCHEMA+'-audit', status='PASS',
                sources={name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES},
                fixture=model, independent_audit=audit, rejected_corruptions=rejections,
                scope=dict(fresh_fixtures=1, exact_scalar_arithmetic='P51 Fraction Q(sqrt(2),i)',
                    producer='independent local root/left bond contraction with blank insertion',
                    auditor='literal physical gate propagation, all original input columns, Bell source, partial trace',
                    initial_Ref_coherence_retained=True, entropy_computed_from_actual_purity=True,
                    forecast_arrays_used_only_as_post_derivation_assertions=True,
                    old_model_fixture_checker_entrypoints_called=False, random_sampling=False,
                    asymptotic_recovery_cost_or_gravity_claim=False, Lean_or_compiler_execution=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--model', type=Path, help='audit a supplied NEW raw producer fixture')
    args = parser.parse_args()
    model = None if args.model is None else json.loads(args.model.read_text())
    text = json.dumps(run_checks(model), sort_keys=True, indent=2)+'\n'
    if args.check is not None:
        need(args.check.read_text() == text, 'quantum two-time certificate/source bindings differ')
    if args.output is None:
        print(text, end='')
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)


if __name__ == '__main__':
    main()
