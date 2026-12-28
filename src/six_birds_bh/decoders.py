"""Exact one-wire radiation-only decoder language and bounded-code experiments."""
from itertools import product
import sympy as sp
from .circuits import DenseState, initial_state
from .recovery import matrix, scalar

ALPHABET = ('h', 's', 'sdg', 'x', 'z', 't', 'tdg')
INVERSE = dict(h='h', s='sdg', sdg='s', x='x', z='z', t='tdg', tdg='t')
LANGUAGE = dict(width=1, fresh_ancillas=0, output_wires=[0], discarded_wires=[],
    alphabet=list(ALPHABET), inverses=INVERSE, connectivity='one wire',
    depth='one nonempty gate per layer; chronological serial word length',
    measurements=False, classical_postprocessing=False, free_gates=[],
    basis_order='reference first, radiation second; physical wire 0; reference wire 1',
    gate_count='word length', t_count='number of t or tdg gates',
    t_depth='t_count on one serial wire', success='squared Bell fidelity >= 1 - epsilon')


def words_at_most(depth):
    if type(depth) is not int or depth < 0:
        raise ValueError('invalid decoder depth')
    return [list(w) for n in range(depth + 1) for w in product(ALPHABET, repeat=n)]


def word_matrix(word):
    if any(g not in ALPHABET for g in word):
        raise ValueError('undeclared one-wire decoder gate')
    columns=[]
    for a in range(2):
        state=DenseState(1)
        state.vector=[sp.Integer(i==a) for i in range(2)]
        for g in word:state.gate(g,0)
        columns.append(sp.Matrix(state.vector))
    return sp.Matrix.hstack(*columns).applyfunc(sp.simplify)


def source(gate):
    state=initial_state(DenseState,n=1,m=1,k=0,quantum_diary=True,purify_formation=True)
    if gate:state.gate(gate,0)
    return state.density([0,1])


def build_models(depth=3):
    codes=words_at_most(depth)
    matrices=[word_matrix(word) for word in codes]
    bell=source(None)
    fixtures=[]
    for gate in (None,'h','s'):
        rho=source(gate)
        rows=[]
        for word,U in zip(codes,matrices,strict=True):
            lifted=sp.kronecker_product(sp.eye(2),U)
            out=(lifted*rho*lifted.conjugate().T).applyfunc(sp.simplify)
            f=sp.simplify(sp.trace(bell*out))
            rows.append(dict(word=word,depth=len(word),gate_count=len(word),
                t_count=sum(g in ('t','tdg') for g in word),
                t_depth=sum(g in ('t','tdg') for g in word),matrix=matrix(U),
                output=matrix(out),squared_bell_fidelity=scalar(f),exact=out==bell))
        winners=[row for row in rows if row['exact']]
        minimum=min(row['depth'] for row in winners)
        epsilons=[sp.Integer(0),sp.Rational(1,4),sp.Rational(1,2),sp.Rational(3,4)]
        profile=[]
        for d in range(depth+1):
            best=max(scalar_to_expr(row['squared_bell_fidelity']) for row in rows if row['depth']<=d)
            profile.append(dict(depth=d,maximum_squared_bell_fidelity=scalar(best),
                epsilon_success=[dict(epsilon=scalar(e),success=bool(best>=1-e)) for e in epsilons]))
        fixtures.append(dict(name='idle' if gate is None else 'one_diary_'+gate,
            registers=dict(n=1,m=1,k=0),schedule=[dict(emitted=0,gates=[] if gate is None else [dict(name=gate,wires=[0])])],
            time=1,radiation=[0],interior=[],reference=[1],formation_environment=[],
            source=matrix(rho),codes=rows,minimum_exact_depth=minimum,
            exact_witness=next(row['word'] for row in winners if row['depth']==minimum),
            excluded_smaller=[row['word'] for row in rows if row['depth']<minimum],profile=profile))
    return dict(schema_version=1,scope='Complete one-wire zero-ancilla bounded language; original finite source. Not a general decoder complexity lower bound.',
        language=LANGUAGE,maximum_enumerated_depth=depth,code_count=len(codes),fixtures=fixtures)


def scalar_to_expr(v):
    a,b,c,d=map(sp.Rational,v)
    return a+b*sp.sqrt(2)+sp.I*(c+d*sp.sqrt(2))
