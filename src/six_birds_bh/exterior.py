"""Bounded exterior law profiles, finite description programs and Bayes rows."""
from itertools import combinations,product
import sympy as sp
from .circuits import DenseState,initial_state
from .recovery import matrix,scalar
from .predictive import reduced,word_matrix,clean
from .tomography import test_word
from .multiwire_programs import program_operators,costs


def specifications():
    def step(e,*g):return dict(emitted=e,gates=[dict(name=a[0],wires=list(a[1:])) for a in g])
    def primary(d):return dict(kind='primary',diary=d)
    def fixture(name,n,m,k,schedule,sources):return dict(name=name,n=n,m=m,k=k,e=k,schedule=schedule,sources=sources)
    return [fixture('empty',0,0,0,[],[primary(0)]),
      fixture('native_idle',1,1,0,[step(0)],[primary(0),primary(1)]),
      fixture('native_y',1,1,0,[step(0,('h',0),('s',0))],[primary(0),primary(1)]),
      fixture('native_bell',2,1,0,[step(0,('h',0),('cx',0,1)),step(1)],[primary(0),primary(1)]),
      fixture('purified_formation',2,1,1,[step(1,('h',0),('cx',0,1)),step(0,('s',0))],[primary(0),primary(1)]),
      fixture('complex_mixed_control',1,0,0,[step(0,('sdg',0))],[dict(kind='positive_mixed')])]


def initial(spec,source):
    if spec['n']==0:return sp.eye(1)
    if source['kind']=='positive_mixed':
        return sp.Matrix([[sp.Rational(2,3),sp.Rational(1,6)+sp.I/9],
          [sp.Rational(1,6)-sp.I/9,sp.Rational(1,3)]])
    return initial_state(DenseState,n=spec['n'],m=spec['m'],k=spec['k'],diary=source['diary'],
        purify_formation=True).density(range(spec['n']+spec['e']))


def subsets(n):return [list(s) for size in range(min(2,n)+1) for s in combinations(range(n),size)]


def local_laws(R):
    n=R.rows.bit_length()-1;out=[]
    for subset in subsets(n):
        L=reduced(R,subset,n);tests=[]
        for labels in product(range(4),repeat=len(subset)):
            word=test_word(labels);ops=program_operators(len(subset),word)
            probabilities=[sp.simplify(sp.trace(A*L*A.conjugate().T)) for _,A in ops]
            assert sum(probabilities)==1 and all(0<=p<=1 for p in probabilities)
            tests.append(dict(labels=list(labels),word=word,costs=costs(word),probabilities=[scalar(p) for p in probabilities]))
        out.append(dict(subset=subset,density=matrix(L),tests=tests))
    return out


def probability_bin(N,p):return min(N,int(sp.floor(N*p)))


def profile(R,t,k,N,locals_):
    from .classical_adequacy import read_scalar
    bins=[];errors=[]
    for local in locals_:
        if len(local['subset'])>k:continue
        for test in local['tests']:
            for raw in test['probabilities']:
                p=read_scalar(raw);b=probability_bin(N,p);bins.append(b)
                if N:errors.append(p-sp.Rational(b,N))
    coefficients=[scalar(c) for c in R.charpoly().all_coeffs()]
    tape=[['clock',t],['spectral',coefficients]]+[['bin',b] for b in bins]
    return dict(body_order=k,cells=N,tape=tape,max_probability_error=scalar(max(errors)) if N else None,
        fiber_entry_bounds=[dict(subset=x['subset'],bound=scalar(sp.Rational(4**len(x['subset']),N)))
            for x in locals_ if len(x['subset'])<=k] if N else None)


def build_fixture(spec):
    rows=[];n=spec['n'];total=n+spec['e']
    for source in spec['sources']:
        P=initial(spec,source);cuts=[];radiation=[]
        for t in range(n+1):
            R=reduced(P,radiation,total);laws=local_laws(R)
            cuts.append(dict(clock=t,radiation_wires=list(radiation),radiation=matrix(R),locals=laws,
                profiles=[profile(R,t,k,N,laws) for k in range(min(2,t)+1) for N in [0,1,2,4]]))
            if t<n:
                step=spec['schedule'][t];U=word_matrix(total,step['gates'])
                P=clean(U*P*U.conjugate().T);radiation.append(step['emitted'])
        rows.append(dict(source=source,cuts=cuts))
    return dict(spec=spec,sources=rows)


def run(code,tape):
    if code['op']=='ret':return code['value']
    return run(code['yes'] if tape[code['slot']]==code['value'] else code['no'],tape)


def size(code):return 1 if code['op']=='ret' else 1+size(code['yes'])+size(code['no'])
def steps(code,tape):return 1 if code['op']=='ret' else 1+steps(code['yes'] if tape[code['slot']]==code['value'] else code['no'],tape)
def ret(b):return dict(op='ret',value=b)
def compare(i,v):return dict(op='branch',slot=i,value=v,yes=ret(True),no=ret(False))


def compile_table(inputs,values,width):
    out=ret(False)
    for row,value in reversed(list(zip(inputs,values,strict=True))):
        yes=ret(value)
        for i in reversed(range(width)):yes=dict(op='branch',slot=i,value=row[i],yes=yes,no=out)
        out=yes
    return out


def code_census():
    inputs=[list(x) for x in product([0,1],repeat=2)];rows=[]
    for values in product([False,True],repeat=4):
        code=compile_table(inputs,values,2)
        assert [run(code,x) for x in inputs]==list(values)
        rows.append(dict(values=list(values),code=code,size=size(code),steps=[steps(code,x) for x in inputs]))
    return dict(scope='Every Boolean map on exactly two binary input fields; generic coverage is a Lean theorem.',inputs=inputs,programs=rows)


def native_decoder(fixtures):
    cuts=[row['cuts'][1] for row in fixtures[1]['sources']];runs=[]
    for N in [1,2,4]:
        views=[next(p for p in c['profiles'] if p['body_order']==1 and p['cells']==N) for c in cuts]
        # Empty subset occupies slot 2; four one-qubit settings have two outcomes each.
        code=compare(10,['bin',N])
        values=[run(code,v['tape']) for v in views];assert values==[False,True]
        runs.append(dict(cells=N,code=code,size=size(code),steps=[steps(code,v['tape']) for v in views],outputs=values))
    return runs


def native_kernels(fixtures):
    host=list(product(range(2),[False,True]));out=[]
    for N in [0,1,2,4]:
        observations={}
        for t,d in host:
            cut=fixtures[1]['sources'][int(d)]['cuts'][t]
            view=next(p for p in cut['profiles'] if p['body_order']==t and p['cells']==N)
            observations[t,d]=(t,run(compare(10,['bin',N]),view['tape']) if t and N else False)
        q=lambda h:observations[h]
        future=lambda h:q((1,h[1]));rows=[]
        for y in host:
            fiber=[h for h in host if q(h)==y];posterior=fiber or host
            probabilities=[sp.Rational(sum(future(h)==z for h in posterior),len(posterior)) for z in host]
            rows.append(dict(current=list(y),support_mass=scalar(sp.Rational(len(fiber),4)),
                future_probabilities=[scalar(p) for p in probabilities]))
        out.append(dict(cells=N,host=[list(h) for h in host],prior=[scalar(sp.Rational(1,4))]*4,
            observations=[list(q(h)) for h in host],next_host=[[1,h[1]] for h in host],rows=rows,
            conditional_entropy_log2_coefficient=scalar(sp.Rational(1,2) if N else 0),
            intrinsic_deficit_log2_coefficient=scalar(sp.Rational(1,2) if N else 0),misspecification=scalar(0)))
    return out


def build_models():
    fixtures=[build_fixture(s) for s in specifications()]
    return dict(schema_version=1,scope=dict(probability_laws=True,sampled_c5_records=False,
        current_radiation_only=True,spectral_code_faithful=True,free_classical_processing=True,
        polynomial_compiler=False,semiclassical_formed_layer=False,gravitational_closure=False),
        fixtures=fixtures,description_census=code_census(),native_decoder=native_decoder(fixtures),native_kernels=native_kernels(fixtures))
