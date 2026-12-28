#!/usr/bin/env python3
"""Independent signed sources, local effects, profile fibers and source Bayes rows."""
import hashlib,json,sys
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import require,read_matrix,scalar,StabilizerState,full_stabilizer_density,reduced
from check_multiwire_program_models import gate_matrix,word_semantics,bill,clean
from check_tomography_models import effect,expected_word


def expected_specs():
    def step(e,*g):return dict(emitted=e,gates=[dict(name=a[0],wires=list(a[1:])) for a in g])
    def primary(d):return dict(kind='primary',diary=d)
    def fixture(name,n,m,k,schedule,sources):return dict(name=name,n=n,m=m,k=k,e=k,schedule=schedule,sources=sources)
    return [fixture('empty',0,0,0,[],[primary(0)]),
      fixture('native_idle',1,1,0,[step(0)],[primary(0),primary(1)]),
      fixture('native_y',1,1,0,[step(0,('h',0),('s',0))],[primary(0),primary(1)]),
      fixture('native_bell',2,1,0,[step(0,('h',0),('cx',0,1)),step(1)],[primary(0),primary(1)]),
      fixture('purified_formation',2,1,1,[step(1,('h',0),('cx',0,1)),step(0,('s',0))],[primary(0),primary(1)]),
      fixture('complex_mixed_control',1,0,0,[step(0,('sdg',0))],[dict(kind='positive_mixed')])]


def original_source(spec,source):
    if spec['n']==0:return sp.eye(1)
    if source['kind']=='positive_mixed':
        P=sp.Matrix([[sp.Rational(2,3),sp.Rational(1,6)+sp.I/9],
          [sp.Rational(1,6)-sp.I/9,sp.Rational(1,3)]])
        require(P.det()>0 and P[0,0]>0,'positive mixed control with genuine complex entries')
        return P
    st=StabilizerState(spec['n']+spec['e'])
    for q in range(spec['m']):
        if (source['diary']>>q)&1:st.gate('x',q)
    for q in range(spec['k']):
        st.gate('h',spec['m']+q);st.gate('cx',spec['m']+q,spec['n']+q)
    return full_stabilizer_density(st)


@lru_cache(None)
def actual_effects(labels):
    n=len(labels);ops=word_semantics(n,expected_word(labels));effects=[]
    for (history,A),bits in zip(ops,product(range(2),repeat=n),strict=True):
        b=sum(x<<q for q,x in enumerate(bits))
        E=effect(n,labels,b)
        require(E==clean(A.conjugate().T*A),'actual independent program returns the local effect')
        require(n==0 or history[-1]==list(bits),'outcome chart')
        effects.append(E)
    require(sum(effects,sp.zeros(1<<n))==sp.eye(1<<n),'complete local POVM')
    return effects


def check_profile(profile,t,k,N,coefficients,locals_):
    require(set(profile)=={'body_order','cells','tape','max_probability_error','fiber_entry_bounds'},'only declared profile fields')
    require(profile['body_order']==k and profile['cells']==N,'independent body order and precision')
    tape=profile['tape'];require(type(tape) is list and len(tape)>=2,'encoded input tape')
    require(tape[:2]==[['clock',t],['spectral',coefficients]],'clock and faithful full characteristic polynomial key')
    probabilities=[p for subset,_,tests in locals_ if len(subset)<=k for row in tests for p in row]
    expected=[int((N*p).p//(N*p).q) for p in probabilities]
    require(tape[2:]==[['bin',b] for b in expected],'all and only quantized current local law coordinates')
    require(all(type(x[1]) is int and 0<=x[1]<=N for x in tape[2:]),'bounded integer bin values')
    if N:
        errors=[p-sp.Rational(b,N) for p,b in zip(probabilities,expected,strict=True)]
        require(all(0<=e<sp.Rational(1,N) for e in errors),'exact endpoint-safe floor error bound')
        require(scalar(profile['max_probability_error'])==max(errors),'actual largest probability-coordinate error')
        bounds=profile['fiber_entry_bounds'];selected=[s for s,_,_ in locals_ if len(s)<=k]
        require(len(bounds)==len(selected),'every selected marginal precision bound')
        for raw,s in zip(bounds,selected,strict=True):
            require(raw['subset']==s and scalar(raw['bound'])==sp.Rational(4**len(s),N),'explicit Pauli dimension factor in matrix-entry precision')
    else:require(profile['max_probability_error'] is None and profile['fiber_entry_bounds'] is None,'coarse precision supplies no nonzero-resolution bound')
    return len(probabilities)


def empty_counts():return dict(fixtures=0,sources=0,cuts=0,local_densities=0,local_test_laws=0,
    probabilities=0,profiles=0,quantized_coordinates=0,equal_profile_pairs=0,entry_pair_bounds=0)


def check_fixture(fixture,spec):
    require(fixture['spec']==spec,'independently frozen original source/schedule')
    require(len(fixture['sources'])==len(spec['sources']),'complete diary and control family')
    n,e=spec['n'],spec['e'];counts=empty_counts();decoded=[];active=set(range(n))
    for step in spec['schedule']:
        require(step['emitted'] in active,'one active physical emission per step')
        for g in step['gates']:require(set(g['wires'])<=active,'no gate on emitted radiation or E')
        active.remove(step['emitted'])
    require(not active,'complete emission')
    for raw,source in zip(fixture['sources'],spec['sources'],strict=True):
        require(raw['source']==source and len(raw['cuts'])==n+1,'source binding and all actual cuts')
        P=original_source(spec,source);radiation=[];source_cuts=[]
        for cut,t in zip(raw['cuts'],range(n+1),strict=True):
            R=reduced(P,radiation,n+e);dim=1<<t
            require(cut['clock']==t and cut['radiation_wires']==radiation,'actual emission order/current clock')
            require(read_matrix(cut['radiation'],dim,dim)==R,'actual signed-source radiation marginal')
            subsets=[list(s) for j in range(min(2,t)+1) for s in combinations(range(t),j)]
            require(len(cut['locals'])==len(subsets),'all allowed current radiation subsets')
            local_rows=[]
            for local,subset in zip(cut['locals'],subsets,strict=True):
                L=reduced(R,subset,t);s=len(subset)
                require(local['subset']==subset and read_matrix(local['density'],1<<s,1<<s)==L,'actual selected-radiation partial trace')
                labels=list(product(range(4),repeat=s));require(len(local['tests'])==len(labels),'complete fixed local tomography family')
                tests=[]
                for test,ls in zip(local['tests'],labels,strict=True):
                    word=expected_word(ls)
                    require(test['labels']==list(ls) and test['word']==word and test['costs']==bill(word),'actual same-language local test and separate quantum bill')
                    probabilities=[sp.simplify(sp.trace(E*L)) for E in actual_effects(ls)]
                    require(len(test['probabilities'])==1<<s,'every local outcome')
                    require([scalar(v) for v in test['probabilities']]==probabilities,'actual local Born law')
                    require(sum(probabilities)==1 and all(p.is_Rational and 0<=p<=1 for p in probabilities),'complete rational nonnegative laws')
                    tests.append(probabilities);counts['local_test_laws']+=1;counts['probabilities']+=len(probabilities)
                local_rows.append((subset,L,tests));counts['local_densities']+=1
            profiles=[(k,N) for k in range(min(2,t)+1) for N in [0,1,2,4]]
            require(len(cut['profiles'])==len(profiles),'all declared body-order/precision controls')
            coefficients=cut['profiles'][0]['tape'][1][1]
            require([scalar(x) for x in coefficients]==R.charpoly().all_coeffs(),'actual full spectrum including multiplicities')
            for profile,(k,N) in zip(cut['profiles'],profiles,strict=True):
                counts['quantized_coordinates']+=check_profile(profile,t,k,N,coefficients,local_rows);counts['profiles']+=1
            source_cuts.append((R,local_rows,cut['profiles']));counts['cuts']+=1
            if t<n:
                for gate in spec['schedule'][t]['gates']:
                    U=gate_matrix(n+e,gate);P=clean(U*P*U.conjugate().T)
                radiation.append(spec['schedule'][t]['emitted'])
        decoded.append(source_cuts);counts['sources']+=1
    # Equal encoded profiles must obey the proved dimension-dependent bound
    # for actual density pairs; no positivity of a rounded matrix is assumed.
    for a,b in combinations(decoded,2):
        for (_,al,ap),(_,bl,bp) in zip(a,b,strict=True):
            for x,y in zip(ap,bp,strict=True):
                if x['tape']!=y['tape']:continue
                counts['equal_profile_pairs']+=1;k,N=x['body_order'],x['cells']
                if not N:continue
                for (subset,L,_),(_,M,_) in zip(al,bl,strict=True):
                    if len(subset)>k:continue
                    bound=sp.Rational(4**len(subset),N)
                    for i in range(L.rows):
                        for j in range(L.cols):
                            delta=sp.expand(L[i,j]-M[i,j]);require(sp.simplify(delta*sp.conjugate(delta))<=bound**2,'actual same-profile complex-entry bound')
                            counts['entry_pair_bounds']+=1
    counts['fixtures']=1
    return counts,decoded


def execute(code,tape):
    require(type(code) is dict and code.get('op') in ['ret','branch'],'declared finite instruction')
    if code['op']=='ret':
        require(set(code)=={'op','value'} and type(code['value']) is bool,'Boolean constant instruction')
        return code['value'],1,1
    require(set(code)=={'op','slot','value','yes','no'},'field comparison has no extra source input')
    i=code['slot'];require(type(i) is int and 0<=i<len(tape),'legal encoded profile slot')
    yes,sy,zy=execute(code['yes'],tape);no,sn,zn=execute(code['no'],tape)
    value,steps=(yes,sy) if tape[i]==code['value'] else (no,sn)
    return value,1+steps,1+zy+zn


def check_census(data):
    inputs=[list(x) for x in product([0,1],repeat=2)]
    require(data['scope']=='Every Boolean map on exactly two binary input fields; generic coverage is a Lean theorem.','finite compiler census scope')
    require(data['inputs']==inputs and len(data['programs'])==16,'every two-field Boolean input and map')
    for row,values in zip(data['programs'],product([False,True],repeat=4),strict=True):
        require(row['values']==list(values) and len(row['steps'])==4,'complete table binding')
        for j,(tape,value) in enumerate(zip(inputs,values,strict=True)):
            found,steps,size=execute(row['code'],tape)
            require(found==value and steps==row['steps'][j]<=size==row['size'],'compiled map return and structural execution bound')
    return 64


def view_at(cut,k,N):return next(p for p in cut[2] if p['body_order']==k and p['cells']==N)


def check_native_decoder(rows,native):
    require(len(rows)==3,'every positive native precision')
    for row,N in zip(rows,[1,2,4],strict=True):
        require(row['cells']==N and row['size']==3 and row['steps']==[2,2] and row['outputs']==[False,True],'one uniform three-node program and execution count')
        require(row['code']==dict(op='branch',slot=10,value=['bin',N],yes=dict(op='ret',value=True),no=dict(op='ret',value=False)),'fixed Z-one endpoint projection independent of diary')
        for d in [0,1]:
            v=view_at(native[d][1],1,N);found,steps,size=execute(row['code'],v['tape'])
            require(found==bool(d) and size==3 and steps==2,'actual original source law/profile/program return')


def check_kernels(rows,native):
    host=list(product(range(2),[False,True]));require(len(rows)==4,'all precision-indexed kernels')
    unsupported=0
    for row,N in zip(rows,[0,1,2,4],strict=True):
        require(row['cells']==N and row['host']==[list(h) for h in host],'original native clock/catalog host')
        require([scalar(x) for x in row['prior']]==[sp.Rational(1,4)]*4,'original declared uniform prior')
        observed=[]
        for t,d in host:
            v=view_at(native[int(d)][t],t,N)
            observed.append((t,v['tape'][10]==['bin',N] if t and N else False))
        require(row['observations']==[list(y) for y in observed] and row['next_host']==[[1,d] for t,d in host],'kernel readout returns actual current profile and existing absorbing clock successor')
        future=[observed[host.index((1,d))] for t,d in host]
        require(len(row['rows'])==4,'total conditional kernel including unsupported rows')
        entropy=0
        for raw,y in zip(row['rows'],host,strict=True):
            indices=[i for i in range(4) if observed[i]==y];support=sp.Rational(len(indices),4)
            active=indices or list(range(4));p=[sp.Rational(sum(future[i]==z for i in active),len(active)) for z in host]
            require(raw['current']==list(y) and scalar(raw['support_mass'])==support,'actual observation support')
            require([scalar(x) for x in raw['future_probabilities']]==p,'Bayes law with original-prior fallback on unsupported rows')
            require(sum(p)==1 and all(x>=0 for x in p),'total stochastic row')
            entropy+=support*(-sum(x*sp.log(x) for x in p if x))
            if not indices:unsupported+=1
        coefficient=sp.simplify(sp.expand_log(entropy,force=True)/sp.log(2))
        require(scalar(row['conditional_entropy_log2_coefficient'])==coefficient==scalar(row['intrinsic_deficit_log2_coefficient']),'actual deterministic conditional entropy and intrinsic deficit')
        require(coefficient==(sp.Rational(1,2) if N else 0) and scalar(row['misspecification'])==0,'positive refined-target deficit and zero clock-only ablation; true kernel attains')
    return unsupported


def check_payload(data):
    require(data['schema_version']==1,'exterior schema')
    require(data['scope']==dict(probability_laws=True,sampled_c5_records=False,current_radiation_only=True,
        spectral_code_faithful=True,free_classical_processing=True,polynomial_compiler=False,
        semiclassical_formed_layer=False,gravitational_closure=False),'precise exterior law, computation and physical scope')
    specs=expected_specs();require(len(data['fixtures'])==len(specs),'all original and positive-control fixtures')
    counts=empty_counts();decoded={}
    for raw,spec in zip(data['fixtures'],specs,strict=True):
        found,cuts=check_fixture(raw,spec)
        for key,value in found.items():counts[key]+=value
        decoded[spec['name']]=cuts
    idle=decoded['native_idle'];bell=decoded['native_bell']
    for N in [0,1,2,4]:
        a,b=[view_at(cuts[1],1,N) for cuts in idle]
        require(a['tape'][1]==b['tape'][1] and (a['tape']==b['tape'])==(N==0),'full-spectrum native strictness and precision ablation')
        require(view_at(idle[0][1],0,N)['tape']==view_at(idle[1][1],0,N)['tape'],'body-order-zero native ablation')
        require(view_at(bell[0][2],1,N)['tape']==view_at(bell[1][2],1,N)['tape'],'one-body blind Bell phase control')
        a,b=[view_at(cuts[2],2,N) for cuts in bell]
        require((a['tape']==b['tape'])==(N in [0,1]),'two-body phase visibility requires sufficient precision')
    counts['description_maps']=16;counts['description_executions']=check_census(data['description_census'])
    check_native_decoder(data['native_decoder'],idle)
    counts['unsupported_kernel_rows']=check_kernels(data['native_kernels'],idle);counts['kernel_rows']=16
    counts.update(native_full_spectrum_strictness=True,body_order_control=True,precision_control=True,
        source_kernel_return=True,semiclassical_formed_layer=False)
    return counts


def main():
    base=ROOT/'certificates/exterior_v1';manifest=json.loads((base/'manifest.json').read_text())
    for section in ['sources','artifacts']:
        for name,digest in manifest[section].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,'exterior manifest '+name)
    result=check_payload(json.loads((base/'models.json').read_text()))
    print('PASS independent bounded exterior profile/program/source-kernel check: '+json.dumps(result,sort_keys=True),flush=True)
if __name__=='__main__':main()
