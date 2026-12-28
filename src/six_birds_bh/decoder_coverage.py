"""Literal projection of existing native catalogues to original C.2 syntax.

The classical branch computes the full terminal-Z instrument followed by
quantum-output discard: its Kraus operators are the rows <y|U prep. Every
Boolean handler is retained. The coherent branch keeps each unchanged
gate-only native output and explicit source/run links; native measurement
cases are syntactically excluded, never labelled unsuccessful gate codes.
The classical quantum-output selector is projected away by output-trace
preservation of the recorded law, with unchanged cost. Prefix/handler
multiplicities remain even when their two effects coincide: this is neither
a literal count of all CircuitCode selector fields nor a distinct-effect count.
No denotational pruning, new source success test or new optimum is used.
"""
import json
import re

import sympy as sp

from .classical_adequacy import read_matrix
from .multiwire_programs import costs
from .recovery import matrix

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


def need(value, message):
    if not value:
        raise ValueError(message)


def clean(value):
    return value.applyfunc(sp.simplify)


def word_key(word):
    return json.dumps(word, sort_keys=True, separators=(',', ':'))


def gate_only(word):
    need(type(word) is list and len(word) <= 1, 'existing native depth-one syntax')
    need(all(type(layer) is dict and layer.get('kind') in ('gates', 'measure') for layer in word),
         'known native instruction kind')
    return all(layer['kind'] == 'gates' for layer in word)


def prefix_bills(a, word):
    coherent = dict(costs(word), fresh_ancillas=a)
    need(coherent['measurement_rounds'] == 0 and coherent['depth'] == coherent['gate_depth'],
         'original gate-only prefix bill')
    classical = dict(costs(word + [dict(kind='measure', axes=['z'] * (1 + a))]), fresh_ancillas=a)
    need(classical['measurement_rounds'] == 1 and classical['depth'] == coherent['gate_depth'] + 1,
         'one mandatory FULL-Z round in nonempty original register')
    return dict(classical=classical, coherent=coherent)


def build_models(multiwire, quantum, input_pins):
    """Inputs are the two unchanged parsed native models and four byte pins."""
    need(set(input_pins) == set(INPUTS) and
         all(type(h) is str and re.fullmatch('[0-9a-f]{64}', h) is not None for h in input_pins.values()),
         'four exact input SHA256 pins')
    need(type(multiwire['bounded']) is list and len(multiwire['bounded']) == 2,
         'existing ancilla-zero/one native cohorts')
    prefixes, classical_codes = [], []
    native_indices, by_id = {}, {}
    for a, cohort in enumerate(multiwire['bounded']):
        width = 1 + a
        need(type(cohort['ancillas']) is int and cohort['ancillas'] == a and
             type(cohort['width']) is int and cohort['width'] == width, 'existing physical/fresh register chart')
        preparation = read_matrix(cohort['preparation'])
        need(preparation.shape == (1 << width, 2) and
             preparation == sp.Matrix(1 << width, 2, lambda i, j: int(i == j)),
             'literal original input plus fresh zero preparation')
        for j, native in enumerate(cohort['words']):
            word = native['word']
            key = (a, word_key(word))
            need(key not in native_indices, 'native words retained without syntactic duplicates')
            native_indices[key] = j
            if not gate_only(word):
                continue
            need(len(native['operators']) == 1 and native['costs'] == costs(word),
                 'one actual gate-only operator and unchanged primitive bill')
            unitary = read_matrix(native['operators'][0])
            need(unitary.shape == (1 << width, 1 << width) and
                 clean(unitary.conjugate().T * unitary) == sp.eye(1 << width),
                 'complete actual native prefix operator')
            operation = clean(unitary * preparation)
            kraus = [operation[y:y + 1, :] for y in range(1 << width)]
            effects = [clean(operator.conjugate().T * operator) for operator in kraus]
            need(clean(sum(effects, sp.zeros(2))) == sp.eye(2), 'actual all-input FULL-Z instrument completeness')
            identifier = f'a{a}/w{j}'
            prefix = dict(id=identifier, ancillas=a, width=width,
                          native_cohort_index=a, native_word_index=j, word=word,
                          terminal_rows=[dict(outcome=y, bits=[(y >> q) & 1 for q in range(width)],
                                              kraus=matrix(operator)) for y, operator in enumerate(kraus)],
                          bills=prefix_bills(a, word))
            prefixes.append(prefix)
            by_id[identifier] = prefix
            for mask in range(1 << (1 << width)):
                labels = [(mask >> y) & 1 for y in range(1 << width)]
                grouped = [clean(sum((effect for y, effect in enumerate(effects) if labels[y] == bit),
                                    sp.zeros(2))) for bit in range(2)]
                need(clean(sum(grouped, sp.zeros(2))) == sp.eye(2), 'both total Boolean handler effects')
                classical_codes.append(dict(id=f'{identifier}/f{mask}', prefix_id=identifier,
                    handler_mask=mask, output_by_terminal_bits=labels,
                    effects=[matrix(effect) for effect in grouped]))

    coherent_codes, excluded = [], []
    for index, native in enumerate(quantum['codes']):
        a = native['ancillas']
        need(type(a) is int and 0 <= a <= 1 and native['width'] == 1 + a, 'native quantum source width')
        key = (a, word_key(native['word']))
        need(key in native_indices, 'quantum source word is SAME native word')
        j = native_indices[key]
        output = native['output']
        need(type(output) is list and len(output) == 1 and type(output[0]) is int and
             0 <= output[0] < 1 + a, 'original singleton quantum output')
        identifier = f'a{a}/w{j}/q{output[0]}'
        need(native['id'] == identifier, 'unchanged native code identity')
        if not gate_only(native['word']):
            excluded.append(dict(id=identifier, native_code_index=index, native_word_index=j,
                                 reason='contains_native_measurement_instruction'))
            continue
        prefix_id = f'a{a}/w{j}'
        need(prefix_id in by_id and native['costs'] == costs(native['word']) and
             native['wire_chart'] == 'singleton wire value unchanged' and
             native['classical_readout'] == 'Unit; discarded',
             'unchanged gate-only output chart/Unit map/resource semantics')
        coherent_codes.append(dict(id=identifier, native_code_index=index, prefix_id=prefix_id,
            native_word_index=j, output=output, wire_chart=native['wire_chart'],
            native_run_links=[dict(run_index=r, source=run['source']) for r, run in enumerate(native['runs'])]))

    inventories = {}
    for name, codes in [('classical', classical_codes), ('coherent', coherent_codes)]:
        inventories[name] = []
        for cap in range(2):
            for depth in range(2):
                selected = [code['id'] for code in codes
                            if by_id[code['prefix_id']]['ancillas'] <= cap and
                            by_id[code['prefix_id']]['bills'][name]['gate_depth'] <= depth]
                inventories[name].append(dict(ancilla_cap=cap, gate_depth_bound=depth, code_ids=selected))
    need(len({c['id'] for c in classical_codes}) == len(classical_codes) and
         len({c['id'] for c in coherent_codes}) == len(coherent_codes), 'literal code IDs, no denotational deduplication')
    return dict(schema_version=1, scope=SCOPE,
                inputs={role: dict(path=path, sha256=input_pins[role]) for role, path in INPUTS.items()},
                conventions=CONVENTIONS, prefixes=prefixes, classical_codes=classical_codes,
                coherent_codes=coherent_codes, excluded_native_measurement_codes=excluded,
                inventories=inventories)
