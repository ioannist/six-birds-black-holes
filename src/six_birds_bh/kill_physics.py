"""Raw exact physical evolution for the frozen small P5 public cases.

build_physics reads physical source/word/noise fields only. It never reads
expected outcomes, positive-decoder promises, prediction rules or statuses.
Clock zero precedes the initial word and noise. Formation preparation already
belongs to the input source at clock zero. Physical wire0 is least significant;
the quantum input has inaccessible Ref as its most significant qubit.

The cumulative channel is a complete full-physical-input Kraus family,
independent of the catalogue. No branch is postselected or removed for having
zero mass on a source. Kraus order is old-index outer/new-index inner. A diary
dephasing channel acts before the initial word; emitted-wire reset acts after
the step gates, before that wire joins the radiation. Bills count post-zero
operations, excluding input diary/catalogue preparation. dephasing_rounds is
the number of dephasing-channel applications, not a decoder-cost theorem.
"""
from fractions import Fraction

import sympy as sp

from .circuits import DenseState
from .multiwire_programs import gate_unitary
from .recovery import matrix
from .replacement import marginal

GATES = ('h', 's', 'sdg', 'x', 'z', 't', 'tdg', 'cx')
NOISE = ('none', 'Z_dephase_diary_before_first_emission',
         'reset_emitted_to_I2_after_step_gate_before_emission')


def need(value, message):
    if not value:
        raise ValueError(message)


def clean(value):
    return value.applyfunc(sp.simplify)


def rational(text):
    need(type(text) is str, 'exact rational input text')
    value = Fraction(text)
    need(str(value) == text, 'canonical rational input')
    return value


def checked_word(word, allowed):
    need(type(word) is list, 'literal physical word')
    for gate in word:
        need(type(gate) is dict and set(gate) == {'name', 'wires'} and gate['name'] in GATES,
             'declared physical gate')
        wires = gate['wires']
        need(type(wires) is list and len(wires) == (2 if gate['name'] == 'cx' else 1) and
             all(type(q) is int and q in allowed for q in wires) and len(set(wires)) == len(wires),
             'distinct allowed physical gate supports')


def complete(operators, size):
    need(operators and all(operator.shape == (size, size) for operator in operators),
         'full physical channel operator dimensions')
    need(clean(sum((operator.conjugate().T * operator for operator in operators), sp.zeros(size))) ==
         sp.eye(size), 'actual full-input channel completeness')


def compose(previous, following):
    return [clean(new * old) for old in previous for new in following]


def apply_channel(operators, density):
    result = clean(sum((operator * density * operator.conjugate().T for operator in operators),
                       sp.zeros(density.rows)))
    need(result == result.conjugate().T and sp.simplify(sp.trace(result)) == 1,
         'actual normalized complete-channel output')
    return result


def dephase_diary(n, wire):
    size = 1 << n
    return [sp.diag(*(int(((j >> wire) & 1) == bit) for j in range(size))) for bit in range(2)]


def reset_emitted(n, wire):
    size, mask = 1 << n, 1 << wire
    return [sp.Matrix(size, size, lambda i, j: sp.sqrt(2) / 2
                      if ((j >> wire) & 1) == old and i == ((j & ~mask) | (new << wire)) else 0)
            for new in range(2) for old in range(2)]


def input_sources(spec, n, formation):
    catalogue = spec['formation_catalog']
    need(type(catalogue) is list and catalogue, 'nonempty actual formation catalogue')
    need(len({entry['label'] for entry in catalogue}) == len(catalogue) and
         all(type(entry['label']) is str for entry in catalogue), 'distinct formation labels')
    weights = [rational(entry['weight']) for entry in catalogue]
    need(all(weight >= 0 for weight in weights) and sum(weights) == 1, 'normalized formation law')
    diary_weights = [rational(weight) for weight in spec['diary_law']]
    need(len(diary_weights) == 2 and all(weight >= 0 for weight in diary_weights) and
         sum(diary_weights) == 1, 'normalized one-bit diary law')
    flip = gate_unitary(n, dict(name='x', wires=[0]))
    mean = sp.zeros(1 << len(formation))
    quantum = sp.zeros(1 << (n + 1))
    conditioned = []
    for entry, weight in zip(catalogue, weights, strict=True):
        checked_word(entry['preparation'], set(formation))
        state = DenseState(n)
        for gate in entry['preparation']:
            state.gate(gate['name'], *gate['wires'])
        zero = sp.Matrix(state.vector)
        one = clean(flip * zero)
        need(sp.simplify((zero.conjugate().T * zero)[0, 0]) == 1, 'normalized prepared formation ket')
        density = clean(zero * zero.conjugate().T)
        mean += sp.Rational(weight.numerator, weight.denominator) * marginal(density, formation)
        # Actual catalogue preparation on F, with untouched D initially zero,
        # gives Bell(D,Ref) by this literal coherent reference lift.
        reference_ket = clean(sp.Matrix.vstack(zero, one) / sp.sqrt(2))
        quantum += sp.Rational(weight.numerator, weight.denominator) * (
            reference_ket * reference_ket.conjugate().T)
        for d, vector in enumerate((zero, one)):
            conditioned.append(dict(diary=d, formation_label=entry['label'],
                                    weight=str(diary_weights[d] * weight),
                                    density=clean(vector * vector.conjugate().T)))
    # Stable declared order: diary-major, then original catalogue position.
    conditioned.sort(key=lambda row: row['diary'])
    return clean(mean), clean(quantum), conditioned


def build_physics(case_spec):
    """Return matrices/physical bills only; no expected-value classification."""
    n, m, k = case_spec['n'], case_spec['m'], case_spec['k']
    need(type(n) is int and 1 <= n <= 3 and type(m) is int and m == 1 and
         type(k) is int and k in (0, 1) and m + k <= n, 'declared small physical register scope')
    formation = [1] if k else []
    blank = list(range(m + k, n))
    for name, expected in [('diary_wires', [0]), ('formation_wires', formation), ('blank_wires', blank)]:
        need(type(case_spec[name]) is list and all(type(q) is int for q in case_spec[name]) and
             case_spec[name] == expected, 'literal original D/F/Z wire chart')
    order = case_spec['emission_order']
    need(type(order) is list and len(order) == n and all(type(q) is int for q in order) and
         sorted(order) == list(range(n)), 'each actual physical wire emitted once')
    word = case_spec['initial_gate_word']
    checked_word(word, set(range(n)))
    noise = case_spec['noise']
    need(noise in NOISE, 'declared channel mode')
    formation_mean, quantum_initial, conditioned_initial = input_sources(case_spec, n, formation)
    size = 1 << n
    need(formation_mean == formation_mean.conjugate().T and sp.trace(formation_mean) == 1 and
         quantum_initial == quantum_initial.conjugate().T and sp.trace(quantum_initial) == 1,
         'computed mean/source trace and Hermiticity')
    operators, radiation, clocks = [sp.eye(size)], [], []
    initial_unitary = sp.eye(size)
    for gate in word:
        initial_unitary = clean(gate_unitary(n, gate) * initial_unitary)
    for t in range(n + 1):
        complete(operators, size)
        conditioned = []
        for source in conditioned_initial:
            physical = apply_channel(operators, source['density'])
            reduced = clean(marginal(physical, radiation))
            purity = sp.simplify(sp.trace(reduced * reduced))
            need(purity.is_Rational is True and 0 < purity <= 1, 'exact rational radiation purity in declared scope')
            conditioned.append(dict(diary=source['diary'], formation_label=source['formation_label'],
                                    weight=source['weight'], physical_density=matrix(physical),
                                    radiation_density=matrix(reduced), purity=str(purity)))
        referenced = apply_channel([sp.kronecker_product(sp.eye(2), operator) for operator in operators],
                                   quantum_initial)
        clocks.append(dict(time=t, radiation=list(radiation), channel_kraus=[matrix(operator) for operator in operators],
            conditioned=conditioned, quantum_reference_physical_density=matrix(referenced),
            operation_bill=dict(physical_gate_count=len(word) if t else 0,
                                physical_t_count=sum(gate['name'] in ('t', 'tdg') for gate in word) if t else 0,
                                dephasing_rounds=int(t > 0 and noise == 'Z_dephase_diary_before_first_emission'),
                                discarded_emitted_qubits=t if noise == 'reset_emitted_to_I2_after_step_gate_before_emission' else 0,
                                prepared_mixed_qubits=t if noise == 'reset_emitted_to_I2_after_step_gate_before_emission' else 0,
                                channel_kraus_count=len(operators))))
        if t == n:
            break
        if t == 0:
            if noise == 'Z_dephase_diary_before_first_emission':
                operators = compose(operators, dephase_diary(n, 0))
            operators = compose(operators, [initial_unitary])
        emitted = order[t]
        if noise == 'reset_emitted_to_I2_after_step_gate_before_emission':
            operators = compose(operators, reset_emitted(n, emitted))
        radiation.append(emitted)
    return dict(id=case_spec['id'], n=n, m=m, k=k,
                formation_mean_density=matrix(formation_mean), clocks=clocks)
