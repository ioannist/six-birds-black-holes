#!/usr/bin/env python3
"""Independent exact finite P50 source, code, count and control auditor.

Arithmetic uses stdlib Fraction matrices, with no producer or SymPy imports.
The physical chart is diary-major: index = 2*diary + formation. The catalogue
is the Lean Fin4 chart (11,10,01,00), not physical index order. Matrix helpers
and source reconstruction below are independently extended from the review's
P50_COUNT_DIAGNOSTIC.py; this file does not import that diagnostic.
"""
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import copy
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ((1, 1), (1, 0), (0, 1), (0, 0))
PRODUCER = ROOT/'src/six_birds_bh/counting.py'
PROOF_NAMES = ('CORE','PERMUTATIONS','ADMISSIBLE','FIDELITY','FORMATION','RUN_BRIDGE',
               'NATIVE_ZERO','NATIVE_SOURCE','NATIVE_COUNT','REFERENCE','NATIVE_REDUCTION','NATIVE_CNOT',
               'NATIVE_READOUT','PROJECTED_CLASSICAL')


def matrix(rows, cols, entry=lambda i, j: Q(0)):
    return [[Q(entry(i, j)) for j in range(cols)] for i in range(rows)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def product(a, b):
    assert a and b and len(a[0]) == len(b)
    bt = transpose(b)
    return [[sum((x*y for x, y in zip(row, col)), Q(0)) for col in bt] for row in a]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def add(a, b):
    assert len(a) == len(b) and all(len(x) == len(y) for x, y in zip(a, b))
    return [[x+y for x, y in zip(row, col)] for row, col in zip(a, b)]


def identity(n):
    return matrix(n, n, lambda i, j: i == j)


def tr(a):
    return sum((a[i][i] for i in range(len(a))), Q(0))


def outer(v, w=None):
    return [[x*y for y in (v if w is None else w)] for x in v]


def physical(bits):
    return 2*bits[0]+bits[1]


def encoder(p):
    inverse = [p.index(z) for z in range(4)]
    columns = [None]*4
    for z, bits in enumerate(CATALOG):
        columns[physical(bits)] = physical(CATALOG[inverse[z]])
    u = matrix(4, 4, lambda i, j: int(i == columns[j]))
    assert product(transpose(u), u) == identity(4)
    assert product(u, transpose(u)) == identity(4)
    return columns, u


def source_isometry(p, f):
    columns, _ = encoder(p)
    return matrix(4, 2, lambda i, d: int(i == columns[2*d+f]))


def source_choi(p, f):
    v = source_isometry(p, f)
    # Choi coefficients avoid sqrt(2): rho[(r,i),(s,j)] = V[i,r]V[j,s]/2.
    rho = matrix(8, 8, lambda i, j: v[i % 4][i // 4]*v[j % 4][j // 4]/2)
    assert tr(rho) == 1 and product(rho, rho) == rho
    return rho


def wire_channel(a, wire):
    """Partial trace one physical data wire, preserving operator entries."""
    result = matrix(2, 2)
    for i in range(4):
        for j in range(4):
            bits_i, bits_j = divmod(i, 2), divmod(j, 2)
            if bits_i[1-wire] == bits_j[1-wire]:
                result[bits_i[wire]][bits_j[wire]] += a[i][j]
    return result


def ref_wire_channel(a, wire):
    result = matrix(4, 4)
    for r in range(2):
        for s in range(2):
            block = [[a[4*r+i][4*s+j] for j in range(4)] for i in range(4)]
            output = wire_channel(block, wire)
            for i in range(2):
                for j in range(2):
                    result[2*r+i][2*s+j] = output[i][j]
    return result


def logical_response(p, f, wire, r, s):
    v = source_isometry(p, f)
    return wire_channel(outer([row[r] for row in v], [row[s] for row in v]), wire)


def wire_kraus(wire):
    """Two environment-indexed Kraus rows of physical wire selection."""
    rows = []
    for environment in range(2):
        rows.append(matrix(2, 4, lambda output, physical_index:
            int(divmod(physical_index, 2)[wire] == output and
                divmod(physical_index, 2)[1-wire] == environment)))
    completeness = matrix(4, 4)
    for k in rows:
        completeness = add(completeness, product(transpose(k), k))
    assert completeness == identity(4)
    return rows


def apply_kraus(kraus, a):
    result = matrix(len(kraus[0]), len(kraus[0]))
    for k in kraus:
        result = add(result, product(product(k, a), transpose(k)))
    return result


def actual_z_records(p, original):
    """Actual computational instrument outcomes before a free handler."""
    columns, u = encoder(p)
    input_index = physical(CATALOG[original])
    rho = outer([row[input_index] for row in u])
    laws = [rho[outcome][outcome] for outcome in range(4)]
    assert sum(laws) == 1 and laws[columns[input_index]] == 1
    return laws


def actual_z_handler(p, output_index):
    # Recover the reached catalogue point from the actual physical record.
    x = CATALOG.index(divmod(output_index, 2))
    return CATALOG[p[x]][0]


def independently_check_channels():
    """Internal cross-checks do not compare against claimed certificate fields."""
    hits, coherent_hits = 0, 0
    for p in permutations(range(4)):
        basis, coherent = [], []
        for wire in range(2):
            k = wire_kraus(wire)
            responses = []
            for f in range(2):
                v = source_isometry(p, f)
                for r in range(2):
                    for s in range(2):
                        unit = matrix(2, 2, lambda i, j: int(i == r and j == s))
                        actual = apply_kraus(k, product(product(v, unit), transpose(v)))
                        assert actual == logical_response(p, f, wire, r, s)
                        responses.append((f, r, s, actual, unit))
            basis.append(all(actual == unit for _, r, s, actual, unit in responses if r == s))
            coherent.append(all(actual == unit for _, _, _, actual, unit in responses))
            out = scale(Q(1, 2), add(*(ref_wire_channel(source_choi(p, f), wire) for f in range(2))))
            assert (bell_fidelity(out) == 1) == coherent[-1]
        hits += any(basis)
        coherent_hits += any(coherent)
        for original in range(4):
            law = actual_z_records(p, original)
            handler = [sum((law[z] for z in range(4) if actual_z_handler(p, z) == value), Q(0))
                       for value in range(2)]
            assert handler == [Q(int(CATALOG[original][0] == value)) for value in range(2)]
    assert (hits, coherent_hits) == (8, 4)


def bell_fidelity(a):
    return sum((a[i][j] for i in (0, 3) for j in (0, 3)), Q(0))/2


def require_keys(obj, keys, where):
    if type(obj) is not dict or set(obj) != set(keys):
        raise ValueError(f'{where}: exact keys required')


def exact_integer(value, where):
    if type(value) is not int:
        raise ValueError(f'{where}: integer required')
    return value


def exact_rational(value, where):
    if type(value) is not str:
        raise ValueError(f'{where}: canonical rational string required')
    try:
        answer = Q(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(f'{where}: rational required') from error
    if str(answer) != value:
        raise ValueError(f'{where}: noncanonical rational')
    return answer


def same_typed(actual, expected, where='payload'):
    """Closed recursive comparison; bool is never accepted as an integer."""
    if type(actual) is not type(expected):
        raise ValueError(f'{where}: exact type {type(expected).__name__} required')
    if type(expected) is dict:
        require_keys(actual, expected, where)
        for key, value in expected.items():
            same_typed(actual[key], value, f'{where}.{key}')
    elif type(expected) is list:
        if len(actual) != len(expected):
            raise ValueError(f'{where}: length mismatch')
        for index, (left, right) in enumerate(zip(actual, expected)):
            same_typed(left, right, f'{where}[{index}]')
    elif actual != expected:
        raise ValueError(f'{where}: independently reconstructed value mismatch')


def reject_duplicate_keys(pairs):
    answer = {}
    for key, value in pairs:
        if key in answer:
            raise ValueError(f'duplicate JSON key: {key}')
        answer[key] = value
    return answer


def read_json(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=reject_duplicate_keys)


def serialized(value):
    if type(value) is Q:
        return str(value)
    if type(value) is dict:
        return {key: serialized(item) for key, item in value.items()}
    if type(value) in (list, tuple):
        return [serialized(item) for item in value]
    return value


def cm(a, imaginary=False):
    """Canonical complex pairs; all real and iE01 rows are checked exactly."""
    return [[['0', str(x)] if imaginary else [str(x), '0'] for x in row] for row in a]


def projector(n, i):
    return matrix(n, n, lambda r, s: int(r == i and s == i))


def target(p):
    return tuple(bool(CATALOG[p[x]][0]) for x in range(4))


def lift(u):
    return matrix(2*len(u), 2*len(u[0]), lambda i, j:
        u[i % len(u)][j % len(u[0])] if i//len(u) == j//len(u[0]) else 0)


def kraus_gram(rows):
    result = matrix(len(rows[0][0]), len(rows[0][0]))
    for row in rows:
        result = add(result, product(transpose(row), row))
    return result


def expected_case(p):
    inverse = [p.index(z) for z in range(4)]
    _, u = encoder(p)
    refs = [source_choi(p, f) for f in range(2)]
    average = scale(Q(1, 2), add(*refs))
    formations = []
    for f in range(2):
        n = source_isometry(p, f)
        formations.append(dict(bit=bool(f), isometry=cm(n), gram=cm(product(transpose(n), n)),
            reference_density=cm(refs[f]), basis_outputs=[cm(outer([row[d] for row in n])) for d in range(2)]))
    codes = []
    for wire in range(2):
        ops = wire_kraus(wire)
        outs = [ref_wire_channel(rho, wire) for rho in refs]
        out = ref_wire_channel(average, wire)
        responses = [[logical_response(p, f, wire, i, j) for i in range(2) for j in range(2)]
                     for f in range(2)]
        all_id = all(responses[f][2*i+j] == matrix(2, 2, lambda r, s: int(r == i and s == j))
                     for f in range(2) for i in range(2) for j in range(2))
        values = []
        for original in range(4):
            input_column = [row[physical(CATALOG[original])] for row in u]
            actual = wire_channel(outer(input_column), wire)
            outputs = [i for i in range(2) if actual == projector(2, i)]
            assert len(outputs) == 1
            values.append(outputs[0])
        codes.append(dict(wire=wire, kraus=[cm(k) for k in ops], gram=cm(kraus_gram(ops)),
            conditioned_outputs=[cm(rho) for rho in outs], average_output=cm(out),
            conditioned_fidelities=[str(bell_fidelity(rho)) for rho in outs],
            average_fidelity=str(bell_fidelity(out)),
            logical_matrix_unit_responses=[[cm(a) for a in row] for row in responses],
            logical_i_E01_responses=[cm(logical_response(p, f, wire, 0, 1), True) for f in range(2)],
            catalogue_output_bits=values,
            basis_success=all(values[z] == CATALOG[z][0] for z in range(4)),
            coherent_success=bell_fidelity(out) == 1, all_logical_operators_identity=all_id))
    return dict(permutation=list(p), inverse=inverse, target=list(target(p)), source_unitary=cm(u),
        source_gram=cm(product(transpose(u), u)),
        source_columns=[dict(input_catalogue=z, output_catalogue=inverse[z],
            original_diary=bool(CATALOG[z][0]), formation=bool(CATALOG[z][1])) for z in range(4)],
        formation=formations, averaged_reference_density=cm(average), wire_codes=codes)


def expected_controls(cases):
    table = {tuple(row['permutation']): row for row in cases}
    ps = list(permutations(range(4)))
    targets = sorted({target(p) for p in ps})
    p = (2, 1, 0, 3)
    _, u = encoder(p)
    # The actual physical CX(formation -> diary), independently of p's chart.
    physical_cx = matrix(4, 4, lambda i, j: int(i == 2*((j//2) ^ (j % 2))+(j % 2)))
    assert u == physical_cx and product(u, u) == identity(4)
    ops = [product(k, physical_cx) for k in wire_kraus(0)]
    returns = [apply_kraus([lift(k) for k in ops], source_choi(p, f)) for f in range(2)]
    average = scale(Q(1, 2), add(*returns))
    assert all(rho == matrix(4, 4, lambda i, j: Q(int(i in (0, 3) and j in (0, 3)), 2)) for rho in returns)
    parity = dict(permutation=list(p), target=list(target(p)), decoder_matrix=cm(physical_cx),
        source_inverse_matrix=cm(u), inverse_product=cm(product(physical_cx, u)),
        compiled_kraus=[cm(k) for k in ops], gram=cm(kraus_gram(ops)),
        conditioned_reference_outputs=[cm(rho) for rho in returns], average_output=cm(average),
        average_fidelity=str(bell_fidelity(average)),
        zero_wire_basis_success=[row['basis_success'] for row in table[p]['wire_codes']],
        zero_wire_literal_fidelities=[row['average_fidelity'] for row in table[p]['wire_codes']],
        resources=dict(ancillas=0,gate_depth=1,instruction_depth=1,gates=1,measurements=0,
                       T_count=0,T_depth=0,selected_wire=0),
        basis_witness_is_used_as_coherent_converse=False, all_label_inverse_compilation_claim=False)
    records = []
    for p in ps:
        rows = []
        for z in range(4):
            law = actual_z_records(p, z)
            saved = next(i for i, mass in enumerate(law) if mass == 1)
            x = CATALOG.index(divmod(saved, 2))
            rows.append(dict(input_catalogue=z, record_law=[str(mass) for mass in law],
                saved_physical_record=saved, saved_catalogue_record=x,
                handler_output=bool(actual_z_handler(p, saved))))
        records.append(dict(permutation=list(p), handler=[bool(actual_z_handler(p, z)) for z in range(4)], rows=rows))
    lens = [i % 2 for i in range(4)]
    admitted = [p for p in ps if all(target(p)[i] == target(p)[j] for i in range(4) for j in range(4)
                                   if lens[i] == lens[j])]
    admitted_targets = sorted({target(p) for p in admitted})
    names = [p for p in ps if target(p) == targets[0]][:3] + [next(p for p in ps if target(p) == targets[1])]
    fiber_sizes = [sum(target(p) == target(q) for q in names) for p in names]
    inverse_fiber_weights = [Q(1, len({target(p) for p in names})*n) for n in fiber_sizes]
    success_weight = sum(w for p, w in zip(names, inverse_fiber_weights) if target(p) == targets[0])
    identity_code = table[(0, 1, 2, 3)]['wire_codes'][0]
    leaking_code = table[(1, 0, 2, 3)]['wire_codes'][0]
    programs = []
    for wire in range(2):
        source_responses = []
        for p in ps:
            outputs = []
            for original in range(4):
                law = actual_z_records(p, original)
                # Feed the actual saved physical record to the coordinate
                # expression, rather than using a declared target response.
                output_law = [sum((mass for record, mass in enumerate(law)
                    if divmod(record, 2)[wire] == bit), Q(0)) for bit in range(2)]
                assert sorted(output_law) == [0, 1]
                outputs.append(bool(output_law.index(1)))
            source_responses.append(dict(permutation=list(p),original_diary_outputs=outputs,
                correct=all(outputs[z] == bool(CATALOG[z][0]) for z in range(4))))
        programs.append(dict(input_wire=wire,prefix=[],postprocessor=['input',wire],
            target=[bool(bits[wire]) for bits in CATALOG],
            handler=[bool(divmod(record,2)[wire]) for record in range(4)],source_responses=source_responses))
    successful = {tuple(row['permutation']) for program in programs
                  for row in program['source_responses'] if row['correct']}
    successful_targets = {target(p) for p in successful}
    budgeted = dict(grammar='input|literal|neg|conj|disj',
        primitive_costs=dict(input=0,literal=1,neg=1,conj=1,disj=1),ancillas=0,
        gate_prefix_budget=0,postprocessor_budget=0,zero_budget_code_count=len(programs),
        actual_denotation_count=len({tuple(program['target']) for program in programs}),
        gate_depth=0,measurement_rounds=1,instruction_depth=1,quantum_source_instruction_depth=0,
        paid_readout_delta=1,programs=programs,successful_labels=len(successful),
        successful_targets=len(successful_targets),label_fraction=str(Q(len(successful),len(ps))),
        target_fraction=str(Q(len(successful_targets),len(targets))),arbitrary_free_handlers_in_this_class=False)
    return dict(
        classical_target_does_not_fix_coherence=dict(identity=[0,1,2,3],leaking_encoder=[1,0,2,3],
            same_target=list(target((0,1,2,3))),wire=0,
            both_basis_success=identity_code['basis_success'] and leaking_code['basis_success'],
            fidelities=[identity_code['average_fidelity'],leaking_code['average_fidelity']],
            identity_output=identity_code['average_output'],leaking_output=leaking_code['average_output']),
        parity_positive=parity,
        budgeted_classical_processing=budgeted,
        free_classical_processing=dict(z_instrument_kraus=[cm(projector(4, z)) for z in range(4)],
            gram=cm(kraus_gram([projector(4, z) for z in range(4)])),actual_saved_record_returns=records,
            all_target_handlers_succeed=all(row['handler_output'] == bool(CATALOG[row['input_catalogue']][0])
                for record in records for row in record['rows']),truth_table_count=2**4,
            distinct_targets=len(targets),counting_bound_vacuous=2**4 >= len(targets),
            gate_depth=0,measurement_rounds=1,instruction_depth=1,
            one_common_handler_for_unknown_labeling_claim=False,coherent_recovery_claim=False),
        fiber_admissibility=dict(lens=lens,admitted_permutations=[list(p) for p in admitted],
            admitted_targets=[list(t) for t in admitted_targets],
            multiplicities=[sum(target(p) == t for p in admitted) for t in admitted_targets],
            generic_fiber_control_only=True,native_partial_cut_claim=False),
        skew_name_measure=dict(permutations=[list(p) for p in names],targets=[list(target(p)) for p in names],
            accepted_target=list(targets[0]),uniform_label_fraction=str(Q(sum(target(p) == targets[0] for p in names),len(names))),
            uniform_distinct_target_fraction=str(Q(1,len({target(p) for p in names}))),
            inverse_fiber_label_weights=[str(w) for w in inverse_fiber_weights],weighted_success=str(success_weight),
            generic_measure_countercontrol_only=True),
        zero_weight_row=dict(target=cm(projector(2,0)),rows=[cm(projector(2,i)) for i in range(2)],
            weights=['1','0'],average=cm(projector(2,0)),fidelities=['1','0'],
            supported_rows=[True,False],all_rows_equal_target=False),
        approximate_mixture=dict(weights=['3/4','1/4'],rows=[cm(projector(2,i)) for i in range(2)],
            average=cm(add(scale(Q(3,4),projector(2,0)),scale(Q(1,4),projector(2,1)))),
            target_fidelity='3/4',all_rows_have_unit_fidelity=False,exact_extremality_hypothesis=False))


def expected_payload():
    independently_check_channels()
    ps = list(permutations(range(4)))
    cases = [expected_case(p) for p in ps]
    targets = sorted({target(p) for p in ps})
    basis_labels = sum(any(code['basis_success'] for code in row['wire_codes']) for row in cases)
    coherent_labels = sum(any(code['coherent_success'] for code in row['wire_codes']) for row in cases)
    basis_targets = {target(tuple(row['permutation'])) for row in cases
                     if any(code['basis_success'] for code in row['wire_codes'])}
    return dict(schema='p50-common-carrier-counting-v1',
        producer_sha256=hashlib.sha256(PRODUCER.read_bytes()).hexdigest(),
        proof_source_sha256={f'review/exploration/P50_COUNT_{name}.lean':
            hashlib.sha256((ROOT/f'review/exploration/P50_COUNT_{name}.lean').read_bytes()).hexdigest() for name in PROOF_NAMES},
        catalogue=[dict(index=i,bit0=bool(bits[0]),bit1=bool(bits[1]),physical_index=physical(bits))
                   for i,bits in enumerate(CATALOG)],cases=cases,
        counts=dict(labels=len(ps),distinct_targets=len(targets),
            target_multiplicities=[dict(target=list(t),count=sum(target(p)==t for p in ps)) for t in targets],
            wire_targets=[[bool(bits[q]) for bits in CATALOG] for q in range(2)],basis_labels=basis_labels,
            basis_targets=len(basis_targets),
            basis_label_fraction=str(Q(basis_labels,len(ps))),basis_target_fraction=str(Q(len(basis_targets),len(targets))),
            coherent_labels_diagnostic=coherent_labels,coherent_label_fraction_diagnostic=str(Q(coherent_labels,len(ps))),
            coherent_fraction_Lean_exact_claim=False),controls=expected_controls(cases),
        scope=dict(one_fixed_reached_carrier=True,source_encoder_before_fixed_idle_schedule=True,
            source_uses_inverse_permutation=True,same_decoder_for_all_unknown_formation=True,
            physical_formation_weights_distinct_from_label_measure=True,coherent_success_implies_basis_only=True,
            all_label_native_compilation=False,all_label_over_budget_claim=False,asymptotic_complexity_claim=False,
            finite_audit_is_general_proof=False,complete_P3_COUNT=False,full_goal_complete=False,
            exact_coherent_family_fraction_is_finite_diagnostic=True,approximate_counting_theorem=False,
            free_classical_processing_is_charged_as_quantum_gates=False,hardware_optimality_claim=False))


def audit(payload):
    same_typed(payload, expected_payload())
    return dict(source_encoders=24,conditional_isometries=48,literal_wire_channels=48,
        logical_matrix_unit_responses=384,imaginary_matrix_unit_responses=96,
        actual_Z_saved_record_returns=96,basis_success_labels=8,coherent_success_labels_diagnostic=4)


def mutation_checks(payload):
    mutations = [
        ('inverse encoder',('cases',1,'source_unitary',0,0,0),'2'),
        ('source column',('cases',0,'source_columns',0,'output_catalogue'),1),
        ('source formation',('cases',0,'formation',0,'bit'),True),
        ('actual source Gram',('cases',0,'formation',0,'gram',0,0,0),'0'),
        ('Choi coherence',('cases',0,'formation',0,'reference_density',0,6,0),'0'),
        ('source mixture',('cases',0,'averaged_reference_density',0,0,0),'0'),
        ('wire Kraus',('cases',0,'wire_codes',0,'kraus',0,0,0,0),'0'),
        ('wire completeness',('cases',0,'wire_codes',0,'gram',0,0,0),'0'),
        ('off-diagonal response',('cases',0,'wire_codes',0,'logical_matrix_unit_responses',0,1,0,1,0),'0'),
        ('imaginary response',('cases',0,'wire_codes',0,'logical_i_E01_responses',0,0,1,1),'0'),
        ('conditioned fidelity',('cases',0,'wire_codes',0,'conditioned_fidelities',0),'1/2'),
        ('coherent flag',('cases',0,'wire_codes',0,'coherent_success'),False),
        ('bool-as-index',('cases',0,'wire_codes',0,'wire'),False),
        ('noncanonical rational',('cases',0,'source_unitary',0,0,0),'1/1'),
        ('boolean matrix coefficient',('cases',0,'source_unitary',0,0,0),True),
        ('float catalogue index',('catalogue',0,'index'),0.0),
        ('label multiplicity',('counts','target_multiplicities',0,'count'),5),
        ('classical count',('counts','basis_labels'),4),
        ('coherent diagnostic',('counts','coherent_labels_diagnostic'),8),
        ('false Lean claim',('counts','coherent_fraction_Lean_exact_claim'),True),
        ('leakage countercontrol',('controls','classical_target_does_not_fix_coherence','fidelities',1),'1'),
        ('CNOT matrix',('controls','parity_positive','decoder_matrix',0,0,0),'0'),
        ('CNOT resources',('controls','parity_positive','resources','gates'),0),
        ('CNOT Ref return',('controls','parity_positive','conditioned_reference_outputs',0,0,3,0),'0'),
        ('saved record law',('controls','free_classical_processing','actual_saved_record_returns',0,'rows',0,'record_law',3),'0'),
        ('saved physical record',('controls','free_classical_processing','actual_saved_record_returns',0,'rows',0,'saved_physical_record'),0),
        ('actual handler',('controls','free_classical_processing','actual_saved_record_returns',0,'rows',0,'handler_output'),False),
        ('measurement bill',('controls','free_classical_processing','measurement_rounds'),0),
        ('free history coherence claim',('controls','free_classical_processing','coherent_recovery_claim'),True),
        ('admissibility',('controls','fiber_admissibility','lens',0),1),
        ('skew mass',('controls','skew_name_measure','inverse_fiber_label_weights',0),'1/4'),
        ('zero-weight row',('controls','zero_weight_row','supported_rows',1),True),
        ('approximate exactness',('controls','approximate_mixture','exact_extremality_hypothesis'),True),
        ('global scope',('scope','full_goal_complete'),True),
        ('free literal loophole',('controls','budgeted_classical_processing','primitive_costs','literal'),0),
        ('free NOT loophole',('controls','budgeted_classical_processing','primitive_costs','neg'),0),
        ('postprocessor budget',('controls','budgeted_classical_processing','postprocessor_budget'),1),
        ('postprocessor syntax',('controls','budgeted_classical_processing','programs',0,'postprocessor',0),'neg'),
        ('actual charged handler',('controls','budgeted_classical_processing','programs',0,'handler',0),True),
        ('charged source response',('controls','budgeted_classical_processing','programs',0,'source_responses',0,'original_diary_outputs',0),False),
        ('charged label success',('controls','budgeted_classical_processing','successful_labels'),24),
        ('unpaid readout',('controls','budgeted_classical_processing','paid_readout_delta'),0),
        ('false equal total budgets',('controls','budgeted_classical_processing','quantum_source_instruction_depth'),1),
        ('free-handler scope leakage',('controls','budgeted_classical_processing','arbitrary_free_handlers_in_this_class'),True),
    ]
    expected = expected_payload()
    # A stale metadata or unrelated baseline failure must never make a
    # scientific corruption appear rejected for the intended reason.
    same_typed(payload, expected)
    accepted = []
    for name, path, value in mutations:
        changed = copy.deepcopy(payload)
        node = changed
        for key in path[:-1]:
            node = node[key]
        if node[path[-1]] == value and type(node[path[-1]]) is type(value):
            raise AssertionError(f'ineffective mutation {name}')
        node[path[-1]] = value
        try:
            same_typed(changed, expected)
        except ValueError:
            accepted.append(name)
        else:
            raise AssertionError(f'accepted corruption {name}')
    for name, path in [('unsupported top field',()),('unsupported nested field',('cases',0))]:
        changed=copy.deepcopy(payload);node=changed
        for key in path:node=node[key]
        node['unsupported_scientific_claim']=True
        try:same_typed(changed,expected)
        except ValueError:accepted.append(name)
        else:raise AssertionError(name)
    try:
        json.loads('{"duplicate_science":false,"duplicate_science":true}',
                   object_pairs_hook=reject_duplicate_keys)
    except ValueError:
        accepted.append('duplicate JSON key')
    else:
        raise AssertionError('accepted duplicate JSON key')
    return accepted


