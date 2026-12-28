#!/usr/bin/env python3
"""Independent original-language coverage, full-readout effects and source returns.

The finite inventory is rebuilt by the antecedent independent checker, which
examines the full power set of physical gate placements. No coverage producer
or model builder is imported. Generic all-width coverage is a separate Lean
result; this checker covers the declared one-input-qubit finite certificate.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp

from check_multiwire_program_models import fixed_layers, word_semantics, bill, clean, read_matrix
from check_quantum_code_models import fixed_sources, check_code

ROOT = Path(__file__).resolve().parents[1]
MODEL = 'certificates/decoder_coverage_v1/models.json'
INPUTS = dict(multiwire='certificates/multiwire_programs_v1/models.json',
              multiwire_manifest='certificates/multiwire_programs_v1/manifest.json',
              quantum='certificates/quantum_codes_v1/models.json',
              quantum_manifest='certificates/quantum_codes_v1/manifest.json')
SCOPE = ('Complete original one-input-qubit ancilla-cap-one gate-depth-one catalogue projection; '
         'no new depth minimum, fidelity optimum, or all-width claim')
CONVENTIONS = dict(physical_width=1, ancilla_cap=1, gate_depth_bound=1,
    alphabet=['h', 's', 'sdg', 'x', 'z', 't', 'tdg', 'cx'],
    prefixes='empty or one nonempty disjoint placed-gate layer; all-to-all CX',
    classical='mandatory full computational-Z readout then every Boolean map of all physical and fresh bits',
    coherent='gate-only prefix; Unit classical map; one selected output wire; unique singleton chart',
    terminal_order='increasing full bitstring integer; wire 0 least significant',
    handler_order='integer mask; bit y gives output on terminal y',
    gate_order='inherited literal native word order; no semantic pruning/deduplication',
    currencies='depth is gate layers plus measurement rounds; gate_depth excludes terminal readout')


def require(value, message):
    if not value:
        raise ValueError(message)


def same(actual, expected, where):
    require(type(actual) is type(expected), where + ': type')
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), where + ': keys')
        for key in expected:
            same(actual[key], expected[key], where + '/' + key)
    elif isinstance(expected, list):
        require(len(actual) == len(expected), where + ': length')
        for a, b in zip(actual, expected, strict=True):
            same(a, b, where)
    else:
        require(actual == expected, where)


def exact_matrix(raw, expected, where):
    require(type(raw) is list and len(raw) == expected.rows, where + ': rows')
    for row in raw:
        require(type(row) is list and len(row) == expected.cols, where + ': columns')
        for coefficient in row:
            require(type(coefficient) is list and len(coefficient) == 4 and
                    all(type(q) is str for q in coefficient), where + ': four exact rational coefficients')
    actual = read_matrix(raw, expected.rows, expected.cols)
    require(clean(actual - expected) == sp.zeros(expected.rows, expected.cols), where)


def native_words(width):
    return [[]] + [[layer] for layer in fixed_layers(width)]


def check_payload(data, multiwire, quantum, input_pins):
    same(set(data), set(('schema_version', 'scope', 'inputs', 'conventions', 'prefixes',
                        'classical_codes', 'coherent_codes', 'excluded_native_measurement_codes',
                        'inventories')), 'closed payload schema')
    same(data['schema_version'], 1, 'schema version')
    same(data['scope'], SCOPE, 'finite original-class scope')
    same(data['conventions'], CONVENTIONS, 'original language and currencies')
    same(data['inputs'], {role: dict(path=path, sha256=input_pins[role])
                          for role, path in INPUTS.items()}, 'same frozen source inputs')
    require(type(data['prefixes']) is list and type(data['classical_codes']) is list and
            type(data['coherent_codes']) is list and type(data['excluded_native_measurement_codes']) is list,
            'finite ordered catalogues')
    require(type(multiwire['bounded']) is list and len(multiwire['bounded']) == 2,
            'both original finite ancilla cohorts')

    prefixes, expected_quantum, matrices = [], [], {}
    for a, cohort in enumerate(multiwire['bounded']):
        width = a + 1
        same(cohort['ancillas'], a, 'source fresh-zero count')
        same(cohort['width'], width, 'source actual width')
        words = native_words(width)
        same([row['word'] for row in cohort['words']], words, 'complete original native word inventory')
        preparation = sp.Matrix(1 << width, 2, lambda i, j: int(i == j))
        exact_matrix(cohort['preparation'], preparation, 'actual fresh-zero preparation')
        for j, word in enumerate(words):
            for q in range(width):
                expected_quantum.append((a, j, word, q))
            if any(layer['kind'] != 'gates' for layer in word):
                continue
            identifier = f'a{a}/w{j}'
            native = cohort['words'][j]
            hs = word_semantics(width, word)
            require(len(hs) == 1, 'gate-only prefix has no measured record')
            unitary = hs[0][1]
            require(len(native['operators']) == 1, 'gate-only native operator')
            exact_matrix(native['operators'][0], unitary, 'literal chronological physical gates')
            same(native['costs'], bill(word), 'actual native gate prefix currencies')
            classical = bill(word + [dict(kind='measure', axes=['z'] * width)])
            coherent = bill(word)
            classical['fresh_ancillas'] = coherent['fresh_ancillas'] = a
            expected = dict(id=identifier, ancillas=a, width=width,
                            native_cohort_index=a, native_word_index=j, word=word,
                            bills=dict(classical=classical, coherent=coherent))
            prefixes.append(expected)
            matrices[identifier] = unitary * preparation

    require(len(data['prefixes']) == len(prefixes), 'every and only original gate prefix')
    classical_expectations, bills_by_prefix = [], {}
    for actual, expected in zip(data['prefixes'], prefixes, strict=True):
        require(set(actual) == set(expected) | {'terminal_rows'}, 'closed gate-prefix schema')
        for key in expected:
            same(actual[key], expected[key], 'literal original prefix ' + key)
        identifier, width = expected['id'], expected['width']
        operation = matrices[identifier]
        rows = actual['terminal_rows']
        require(type(rows) is list and len(rows) == 1 << width, 'ALL terminal full-bitstring branches')
        kraus = []
        for y, row in enumerate(rows):
            require(set(row) == {'outcome', 'bits', 'kraus'}, 'closed terminal row')
            same(row['outcome'], y, 'terminal row order')
            same(row['bits'], [(y >> q) & 1 for q in range(width)], 'all original bits in physical order')
            operator = operation[y:y + 1, :]
            exact_matrix(row['kraus'], operator, 'actual full-Z readout Kraus row')
            kraus.append(operator)
        require(clean(sum((k.conjugate().T * k for k in kraus), sp.zeros(2))) == sp.eye(2),
                'complete all-input terminal instrument')
        bills_by_prefix[identifier] = expected
        for mask in range(1 << (1 << width)):
            labels = [(mask >> y) & 1 for y in range(1 << width)]
            effects = [clean(sum((k.conjugate().T * k for y, k in enumerate(kraus)
                                 if labels[y] == bit), sp.zeros(2))) for bit in range(2)]
            classical_expectations.append((dict(id=f'{identifier}/f{mask}', prefix_id=identifier,
                handler_mask=mask, output_by_terminal_bits=labels), effects))
    require(len(data['classical_codes']) == len(classical_expectations), 'ALL original free classical maps')
    for actual, (expected, effects) in zip(data['classical_codes'], classical_expectations, strict=True):
        require(set(actual) == set(expected) | {'effects'}, 'closed classical code')
        for key in expected:
            same(actual[key], expected[key], 'free classical code ' + key)
        require(type(actual['effects']) is list and len(actual['effects']) == 2, 'both Boolean outputs')
        for raw, effect in zip(actual['effects'], effects, strict=True):
            exact_matrix(raw, effect, 'actual ALL-input classical effect')

    same([row['id'] for row in quantum['codes']],
         [f'a{a}/w{j}/q{q}' for a, j, _, q in expected_quantum], 'complete native quantum code identities')
    sources = fixed_sources()
    require(type(quantum['sources']) is list and len(quantum['sources']) == len(sources),
            'all three actual referenced source constructors')
    for actual, (name, (specification, density)) in zip(quantum['sources'], sources.items(), strict=True):
        require(set(actual) == {'name', 'spec', 'density'}, 'closed original source row')
        same(actual['name'], name, 'same original source name')
        same(actual['spec'], specification, 'same actual original source circuit')
        exact_matrix(actual['density'], density, 'same full original referenced source density')
    retained, excluded, semantic_cases = [], [], []
    for index, (source, coordinates) in enumerate(zip(quantum['codes'], expected_quantum, strict=True)):
        a, j, word, q = coordinates
        identifier = f'a{a}/w{j}/q{q}'
        same(source['word'], word, 'source quantum syntax')
        if any(layer['kind'] != 'gates' for layer in word):
            excluded.append(dict(id=identifier, native_code_index=index, native_word_index=j,
                                 reason='contains_native_measurement_instruction'))
            continue
        semantic_cases.append((source, coordinates))
        retained.append(dict(id=identifier, native_code_index=index, prefix_id=f'a{a}/w{j}',
            native_word_index=j, output=[q], wire_chart='singleton wire value unchanged',
            native_run_links=[dict(run_index=i, source=name) for i, name in enumerate(sources)]))
    same(data['coherent_codes'], retained, 'all original gate-only quantum outputs/charts/source links')
    same(data['excluded_native_measurement_codes'], excluded, 'syntactic exclusion; never failed gate codes')
    inventories = {}
    for name, codes in [('classical', [x[0] for x in classical_expectations]), ('coherent', retained)]:
        inventories[name] = []
        for cap in range(2):
            for depth in range(2):
                ids = [c['id'] for c in codes if
                       bills_by_prefix[c['prefix_id']]['ancillas'] <= cap and
                       bills_by_prefix[c['prefix_id']]['bills'][name]['gate_depth'] <= depth]
                inventories[name].append(dict(ancilla_cap=cap, gate_depth_bound=depth, code_ids=ids))
    same(data['inventories'], inventories, 'complete original RESOURCE grades with distinct terminal bills')
    # After all structural and effect checks, validate every retained original
    # quantum code through the antecedent INDEPENDENT physical reconstruction.
    # It checks complete channels and full referenced outputs, not just links.
    for source, coordinates in semantic_cases:
        check_code(source, coordinates, sources)
    return dict(prefixes=len(prefixes), classical_codes=len(classical_expectations),
                coherent_codes=len(retained), excluded_native_measurement_codes=len(excluded),
                coherent_full_source_returns=3 * len(semantic_cases), resource_inventories=8,
                exact_all_input_terminal_effects=True, coverage='declared finite executable family only')


def main():
    path = ROOT / 'certificates/decoder_coverage_v1/manifest.json'
    manifest = json.loads(path.read_text())
    require(set(manifest) == {'sources', 'artifacts'}, 'closed coverage manifest')
    require(set(manifest['artifacts']) == {MODEL}, 'single coverage artifact')
    required = {'scripts/run_decoder_coverage.py', 'src/six_birds_bh/decoder_coverage.py',
                'src/six_birds_bh/recovery.py', 'src/six_birds_bh/classical_adequacy.py',
                'src/six_birds_bh/multiwire_programs.py'} | set(INPUTS.values())
    require(required == set(manifest['sources']), 'exact original source input bindings')
    for domain in ('sources', 'artifacts'):
        for name, digest in manifest[domain].items():
            require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, 'unchanged source/artifact: ' + name)
    inputs = {role: json.loads((ROOT / name).read_text()) for role, name in INPUTS.items()}
    for model, parent_manifest in [('multiwire', 'multiwire_manifest'), ('quantum', 'quantum_manifest')]:
        parent = inputs[parent_manifest]
        require(set(parent) == {'sources', 'artifacts'}, 'closed parent manifest')
        require(set(parent['artifacts']) == {INPUTS[model]}, 'exact parent artifact')
        for domain in ('sources', 'artifacts'):
            for name, digest in parent[domain].items():
                require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest,
                        'unchanged parent physical source/artifact: ' + name)
        same(parent['artifacts'][INPUTS[model]], manifest['sources'][INPUTS[model]], 'same native input bytes')
    pins = {role: manifest['sources'][name] for role, name in INPUTS.items()}
    result = check_payload(json.loads((ROOT / MODEL).read_text()), inputs['multiwire'], inputs['quantum'], pins)
    print('PASS original decoder coverage:', json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
