"""Actual unconditional coherent code outputs and original terminal compilation."""
from itertools import product
import sympy as sp
from .circuits import DenseState,initial_state
from .coherent import specs,bell_matrix
from .recovery import matrix,scalar
from .multiwire_programs import gate_layers,measurement_layers,program_operators,output_ops,costs,INVERSE


def clean(P):return P.applyfunc(sp.simplify)


def reference_run(ops,P):
    lifted=[sp.kronecker_product(sp.eye(2),A) for A in ops]
    return clean(sum((A*P*A.conjugate().T for A in lifted),sp.zeros(4)))


def fidelity(P,d=2):return sp.simplify(sp.trace(bell_matrix(d)*P))


def one_sources():
    sources=[]
    for name,gates in [('idle',[]),('h',[dict(name='h',wires=[0])]),('s',[dict(name='s',wires=[0])])]:
        state=initial_state(DenseState,n=1,m=1,k=0,quantum_diary=True)
        for g in gates:state.gate(g['name'],*g['wires'])
        sources.append(dict(name=name,spec=dict(n=1,m=1,k=0,schedule=[dict(gates=gates,emitted=0)]),density=matrix(state.density([0,1]))))
    return sources


def one_code_cases():
    sources=one_sources();codes=[]
    for a in range(2):
        width=1+a;prep=sp.zeros(1<<width,2);prep[0,0]=prep[1,1]=1
        words=[[]]+[[l] for l in gate_layers(width)+measurement_layers(width)]
        for index,word in enumerate(words):
            hs=program_operators(width,word)
            for output in range(width):
                # All visible histories join the hidden channel index. No conditioning.
                ops=[T*A*prep for h,A in hs for T in output_ops(width,[output])]
                if clean(sum((A.conjugate().T*A for A in ops),sp.zeros(2)))!=sp.eye(2):raise AssertionError('not a total quantum code')
                runs=[]
                for source in sources:
                    from .classical_adequacy import read_matrix
                    returned=reference_run(ops,read_matrix(source['density']));F=fidelity(returned)
                    runs.append(dict(source=source['name'],output=matrix(returned),squared_bell_fidelity=scalar(F),
                        exact=returned==bell_matrix(2)))
                codes.append(dict(id=f'a{a}/w{index}/q{output}',ancillas=a,width=width,word=word,
                    costs=costs(word),output=[output],wire_chart='singleton wire value unchanged',
                    classical_readout='Unit; discarded',histories=[h for h,A in hs],
                    kraus=[matrix(A) for A in ops],runs=runs))
    profiles=[]
    for source_index,source in enumerate(sources):
        for cap,depth in product(range(2),repeat=2):
            admissible=[i for i,c in enumerate(codes) if c['ancillas']<=cap and c['costs']['depth']<=depth]
            from .classical_adequacy import read_scalar
            fs=[read_scalar(codes[i]['runs'][source_index]['squared_bell_fidelity']) for i in admissible]
            best=max(fs);witness=admissible[fs.index(best)]
            profiles.append(dict(source=source['name'],ancilla_cap=cap,depth=depth,
                code_indices=admissible,maximum_fidelity=scalar(best),witness=witness,
                exact=any(codes[i]['runs'][source_index]['exact'] for i in admissible),
                tolerances=[dict(infidelity=str(e),success=bool(1-e<=best)) for e in
                    [sp.Rational(0),sp.Rational(1,4),sp.Rational(1,2),sp.Rational(3,4),sp.Rational(1)]]))
    return sources,codes,profiles


def terminal_quantum_cases():
    out=[]
    for spec in specs():
        n,m,k=spec['n'],spec['m'],spec['k'];forward=[g for step in spec['schedule'] for g in step['gates']]
        inverse=[dict(name=INVERSE[g['name']],wires=g['wires']) for g in reversed(forward)]
        word=[dict(kind='gates',gates=[g]) for g in inverse];hs=program_operators(n,word)
        assert len(hs)==1;U=hs[0][1];physical_outputs=list(range(m));ops=[T*U for T in output_ops(n,physical_outputs)]
        total=n+m+k;state=initial_state(DenseState,n=n,m=m,k=k,quantum_diary=True,purify_formation=True)
        initial=state.density(range(total))
        for g in forward:state.gate(g['name'],*g['wires'])
        full=state.density(range(total));V=sp.kronecker_product(sp.eye(1<<(m+k)),U)
        restored=clean(V*full*V.conjugate().T)
        if restored!=initial:raise AssertionError('external source correlations not restored')
        lifted=[sp.kronecker_product(sp.eye(1<<(m+k)),A) for A in ops]
        with_environment=clean(sum((A*full*A.conjugate().T for A in lifted),sp.zeros(1<<(2*m+k))))
        expected=sp.kronecker_product(sp.eye(1<<k)/(1<<k),bell_matrix(1<<m))
        if with_environment!=expected:raise AssertionError('joint Bell/E_F output mismatch')
        # Trace E_F after the actual physical output channel.
        dr=1<<(2*m)
        output=sp.Matrix(dr,dr,lambda i,j:sum(with_environment[e*dr+i,e*dr+j] for e in range(1<<k)))
        runs=[]
        for f in range(1<<k):
            s=initial_state(DenseState,n=n,m=m,k=k,formation=f,quantum_diary=True)
            for g in forward:s.gate(g['name'],*g['wires'])
            P=s.density(range(n+m));L=[sp.kronecker_product(sp.eye(1<<m),A) for A in ops]
            result=clean(sum((A*P*A.conjugate().T for A in L),sp.zeros(1<<(2*m))))
            runs.append(dict(formation=f,source=matrix(P),output=matrix(result),fidelity=scalar(fidelity(result,1<<m))))
        out.append(dict(spec=spec,compiled_word=forward,inverse=inverse,program=word,costs=costs(word),
            ancillas=0,physical_output=physical_outputs,logical_wire_order=physical_outputs,
            reference=list(range(n,n+m)),formation_environment=list(range(n+m,total)),
            histories=[h for h,A in hs],inverse_operator=matrix(U),kraus=[matrix(A) for A in ops],
            original_purified=matrix(full),initial_purified=matrix(initial),restored=matrix(restored),
            reference_environment_output=matrix(with_environment),reference_output=matrix(output),
            fidelity=scalar(fidelity(output,1<<m)),conditioned=runs))
    return out


def controls(sources):
    from .classical_adequacy import read_matrix
    P=read_matrix(sources[1]['density']);X=sp.Matrix([[0,1],[1,0]])
    bad=reference_run([X],P)
    x=sp.Matrix([[0,1],[1,0]]);I=sp.eye(2)
    measurement=reference_run([(I+x)/2,(I-x)/2],P)
    return dict(basis_flip=dict(scope='X is a charged gate, not an output-wire chart.',
        output=matrix(bad),fidelity=scalar(fidelity(bad)),actual_gate_cost=1),
        classical_x_measurement=dict(scope='An X diary readout is not a coherent Bell decoder.',
            output=matrix(measurement),fidelity=scalar(fidelity(measurement)),exact=measurement==bell_matrix(2)))


def build_models():
    sources,codes,profiles=one_code_cases()
    return dict(schema_version=1,
        scope='Finite coherent code denotation and original full-emission compiler; exact complete cap-one/depth-one/one-logical-wire outputs and zero-code fidelity/tolerance audit. No partial-access or growing-depth optimum.',
        convention=dict(physical_wires=1,logical_wires=1,ancilla_cap=1,total_depth_bound=1,
            fixed_in_advance=True,outputs='all singleton wires',charts='wire bijections only; bit values fixed',
            classical_history='unconditionally forgotten; no postselection or conditional gates',
            fidelity='squared Bell fidelity on the full referenced output',
            basis='physical least significant; reference then formation environment'),
        sources=sources,codes=codes,profiles=profiles,terminal=terminal_quantum_cases(),controls=controls(sources))
