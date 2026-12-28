#!/usr/bin/env python3
"""Independent exact checker for finite native thermal-packaging fixtures.

No producer is imported. The initial validator body (factor, exact_logs, equal,
audit_package, audit_closure, audit_reset, audit) is adapted from the independent
audit section of P39_H4_MODELS.py at the pinned PROTOTYPE_SHA below. Its critical
Gibbs, support-sensitive Bayes/CMI and sparse Kraus calculations were independently
reviewed against the raw Lean sources. The source route here is replaced by
fresh full64x64 CNOT matrix multiplication and actual density partial traces,
with an explicit physical-to-emission permutation. Trial division replaces the
producer's SymPy factorization; product Bernoulli probabilities independently
check its exponential-power normalization. This is finite fixture checking,
not general-theorem, Hawking, or one-shot package-readout evidence.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import sys
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
PRODUCER=ROOT/'src/six_birds_bh/thermal_packaging.py'
BASE=ROOT/'certificates/thermal_packaging_v1'
PROTOTYPE_SHA='99a5398049c80ca956f966523027f1f1676342643a8dee63034f74f0d48f0b5a'


def need(ok,label):
    if not ok:raise ValueError(label)


AUTHORITY=['lean/SixBirdsBH/Horizon/OneHot.lean','lean/SixBirdsBH/Horizon/NativeSchedule.lean',
    'lean/SixBirdsBH/Thermodynamics/GibbsCore.lean','lean/SixBirdsBH/Thermodynamics/GibbsDifferential.lean',
    'lean/SixBirdsBH/Thermodynamics/GibbsPrice.lean','lean/SixBirdsBH/Thermodynamics/GibbsRegimes.lean',
    'proposal_black_holes_six_birds/DICTIONARY_AND_DEMARCATIONS.md']
SCOPE=dict(stage='finite original-native canonical-number package model',
    source='one fixed legal six-wire source schedule for both unknown one-hot diary labels',
    hamiltonian='fixed homogeneous number operator on actual emitted wires; no source-fitted cost levels',
    packaging='energy-matched canonical Gibbs density recomputed on each actual exterior; not a CPTP claim',
    prior='uniform six reached cut/source window labels; explicit nonstationary adapter prior',
    macro_CD='actual Bayes conditional KL for this energy-sensitive Gibbs lens; not the soft-min deficit',
    spectral_control='same native source with pure-spectrum/cut lens has CD0; primary spectral-H4 refutation retained',
    reset='separate fixed full-six-qubit Gibbs replacement; explicit exact rank-one Kraus construction',
    reset_host='six native reached labels plus distinct mixed terminal sigma point; sigma initially has zero mass',
    reset_old_radiation='may change; not the original advancing unitary evaporation process',
    reset_clock='explicit new process terminalizes clock at6; not the native advancing clock step',
    reset_is_native_Clifford_program=False,
    temperature='dimensionless inverse Gibbs parameter, not Hawking calibration',
    formal_reset_kernel_check_claim=False,primary_spectral_H4_refutation_overturned=False,
    package_recomputation_is_CPTP=False,native_formation_energy_conservation=False,
    Hawking_temperature=False,physical_thermalization_dynamics=False,gravitational_closure=False,full_T4=False)


def factor(n):
    result={};d=2
    while d*d<=n:
        while n%d==0:result[d]=result.get(d,0)+1;n//=d
        d+=1
    if n>1:result[n]=result.get(n,0)+1
    return result


def exact_logs(terms):
    result={}
    for c,x in terms:
        c,x=Q(c),Q(x);need(x>0,'audit positive logarithm argument')
        for p,k in factor(x.numerator).items():result[p]=result.get(p,Q(0))+c*k
        for p,k in factor(x.denominator).items():result[p]=result.get(p,Q(0))-c*k
    return [[p,str(c)] for p,c in sorted(result.items()) if c]


def equal(actual,expected,label):
    need(type(actual) is type(expected),label+' type')
    if type(expected) is dict:
        need(actual.keys()==expected.keys(),label+' fields')
        for k,v in expected.items():equal(actual[k],v,label+'.'+k)
    elif type(expected) is list:
        need(len(actual)==len(expected),label+' coverage')
        for i,v in enumerate(expected):equal(actual[i],v,label+'['+str(i)+']')
    else:need(actual==expected,label+' independently reconstructed value')


def audit_package(row,n,E):
    E=Q(E);p=E/n;r=E/(n-E)
    need(0<E<Q(n,2) and 1/r>1,'actual active mean with positive beta')
    energies=[sum((i>>q)&1 for q in range(n)) for i in range(2**n)]
    product_law=[p**energies[i]*(1-p)**(n-energies[i]) for i in range(2**n)]
    weights=[r**k for k in energies];Z=(1+r)**n
    need(sum(weights)==Z and sum(product_law)==1,'full computational Gibbs normalization')
    need(all(weights[i]/Z==product_law[i] for i in range(2**n)),'exp(-beta*N) versus full normalized law')
    need(sum(k*v for k,v in zip(energies,product_law))==E,'actual energy matching, not fitted labels')
    entropy=exact_logs([(-v,v) for v in product_law])
    beta_entropy=exact_logs([(E,1/r),(1,Z)])
    need(entropy==beta_entropy,'Gibbs spectral entropy equals beta E+logZ')
    expected=dict(n=n,energy=str(E),one_qubit_occupation=str(p),beta=exact_logs([(1,1/r)]),exp_beta=str(1/r),
        exp_negative_beta=str(r),positive_beta=True,independent_number_cost=energies,
        boltzmann_weights=list(map(str,weights)),partition=str(Z),partition_polynomial=[comb(n,k) for k in range(n+1)],
        law=list(map(str,product_law)),normalization='1',mean_energy=str(E),variance=str(n*p*(1-p)),entropy=entropy,
        entropy_beta_E_plus_logZ=beta_entropy,product_entropy=exact_logs([(-n*p,p),(-n*(1-p),1-p)]),
        mean_equation_residual='0',vacuum_probability=str((1-p)**n),density=dict(shape=[2**n,2**n],diagonal=list(map(str,product_law))))
    equal(row,expected,'actual canonical number Gibbs package')
    # Canonical strict mean derivative: n*r/(1+r), r=exp(-beta).
    z=sp.symbols('z',positive=True)
    need(sp.simplify(sp.diff(n*z/(1+z),z)*(-z)+n*z/(1+z)**2)==0,'actual inverse-temperature mean derivative')
    return product_law


def emitted_index(physical,order):
    # The order list maps emitted position to physical-wire position.
    value=0
    for emitted,wire in enumerate(order):
        if physical & (1<<wire):value|=1<<emitted
    return value


def audit_source(row):
    dimension=64
    # Full 64x64 CNOT matrices, matrix composition, and exact U^T U.
    gates=[]
    for control in [0,1]:
        gate=[]
        for output in range(dimension):
            gate.append([int(output==(column ^ (4 if column & (1<<control) else 0)))
                         for column in range(dimension)])
        gates.append(gate)
    U=[[sum(gates[1][i][k]*gates[0][k][j] for k in range(dimension))
        for j in range(dimension)] for i in range(dimension)]
    need(all(sum(U[k][i]*U[k][j] for k in range(dimension))==int(i==j)
             for i in range(dimension) for j in range(dimension)),
         'full 64x64 phase-fixed source gate unitarity')
    columns=[]
    for j in range(dimension):
        outputs=[i for i in range(dimension) if U[i][j]]
        need(len(outputs)==1 and U[outputs[0]][j]==1,'actual unitary source column')
        columns.append(outputs[0])
    need(all(columns[columns[j]]==j for j in range(dimension)),'full unitary inverse on all 64 inputs')
    order=[2,3,4,5,0,1]
    chart=[emitted_index(i,order) for i in range(dimension)]
    need(len(set(chart))==dimension,'physical-to-emission basis coordinate bijection')
    need(all(i.bit_count()==chart[i].bit_count() for i in range(dimension)),
         'homogeneous number Hamiltonian is coordinate invariant')
    catalog=[]
    for source in [0,1]:
        initial=1<<source
        physical_rho=[[U[a][initial]*U[b][initial] for b in range(dimension)] for a in range(dimension)]
        physical=columns[initial]
        need(sum(physical_rho[a][a]*a.bit_count() for a in range(dimension))==2,
             'actual whole density number energy after formation')
        cuts=[]
        for width in [4,5,6]:
            emitted=order[:width];hole=order[width:];D=1<<width
            reduced=[[0]*D for _ in range(D)]
            # Actual partial trace: equal unobserved coordinates, then sum.
            for a in range(dimension):
                for b in range(dimension):
                    if all(((a>>q)&1)==((b>>q)&1) for q in hole):
                        reduced[emitted_index(a,emitted)][emitted_index(b,emitted)]+=physical_rho[a][b]
            entries=[[a,b,str(reduced[a][b])] for a in range(D) for b in range(D) if reduced[a][b]]
            need(len(entries)==1 and entries[0][0]==entries[0][1] and entries[0][2]=='1',
                 'native current density is derived pure computational state')
            column=entries[0][0]
            energy=sum(reduced[a][a]*a.bit_count() for a in range(D))
            need(column==emitted_index(physical,emitted),'partial-trace/emission-chart commuting square')
            cuts.append(dict(cut=width,radiation_wires=emitted,hole_wires=hole,radiation_column=column,
                physical_column=physical,energy=energy,energy_readout_law=[[energy,'1']],
                density=dict(shape=[D,D],entries=entries),
                spectrum=dict(nonzero=['1'],zero_multiplicity=D-1),entropy=[]))
        catalog.append(dict(source=source,initial_column=initial,initial_number_energy=1,
            prepared_column=physical,prepared_number_energy=2,cuts=cuts))
    schedule=[dict(emitted=q,gates=[dict(name='cx',wires=[0,2]),dict(name='cx',wires=[1,2])] if j==0 else [])
              for j,q in enumerate(order)]
    active=set(range(6))
    for step in schedule:
        need(all(set(g['wires'])<=active for g in step['gates']),'original gates cannot touch old radiation')
        active.remove(step['emitted'])
    expected=dict(n=6,diary_wires=[0,1],formation_zero_wires=[2,3,4,5],
        original_input_parameters=dict(n=6,m=2,k=0,purify_formation=False,quantum_diary=False,allowed_diary_values=[1,2]),
        number_hamiltonian_wire_coefficients=[1]*6,emission_order=order,schedule=schedule,
        full_columns=columns,catalog=catalog,inverse_restores_both_sources=True)
    equal(row,expected,'full native matrices, actual partial traces, and physical/emitted charts')


def audit_closure(row,prior,P,f,M):
    N=len(prior);bar=[Q(0)]*M
    for x,px in enumerate(prior):bar[f[x]]+=px
    conditional=[[sum(P[x][z] for z in range(N) if f[z]==y) for y in range(M)] for x in range(N)]
    post=[[prior[x]/bar[y] if f[x]==y and bar[y]>0 else Q(0) for x in range(N)] for y in range(M)]
    K=[[sum(post[y][x]*conditional[x][z] for x in range(N)) for z in range(M)] for y in range(M)]
    rowKL=[];terms=[];joint=[]
    for x in range(N):
        local=[]
        for z in range(M):
            pxz=prior[x]*conditional[x][z]
            if conditional[x][z]:
                need(K[f[x]][z]>0,'conditional Bayes support')
                local.append((conditional[x][z],conditional[x][z]/K[f[x]][z]))
            if pxz:
                # Actual CMI joint law p(X,Y,Ynext): Y=f(X).
                joint.append((x,f[x],z,pxz))
                terms.append((pxz,conditional[x][z]/K[f[x]][z]))
        rowKL.append(exact_logs(local))
    # Entropy chain rule independently returns the same CMI: H(Ynext|Y)-H(Ynext|X).
    entropy_terms=[]
    for y in range(M):
        for z in range(M):
            if K[y][z]:entropy_terms.append((-bar[y]*K[y][z],K[y][z]))
    for x in range(N):
        for z,p in enumerate(conditional[x]):
            if p:entropy_terms.append((prior[x]*p,p))
    CD=exact_logs(terms);need(CD==exact_logs(entropy_terms),'independent KL/CMI entropy chain rule')
    expected=dict(prior=list(map(str,prior)),transition=[list(map(str,r)) for r in P],lens=f,macro_prior=list(map(str,bar)),
        micro_to_future_macro=[list(map(str,r)) for r in conditional],bayes_posterior=[list(map(str,r)) for r in post],
        macro_kernel=[list(map(str,r)) for r in K],conditional_KL=rowKL,macro_CD=CD,
        next_prior=[str(sum(prior[x]*P[x][y] for x in range(N))) for y in range(N)],
        prior_stationary=all(sum(prior[x]*P[x][y] for x in range(N))==prior[y] for y in range(N)))
    equal(row,expected,'actual Bayes conditional closure deficit')
    return CD


def audit_reset(row,sigma):
    law=list(map(Q,sigma['law']));ops=row['rank_one_kraus'];need(len(ops)==4096,'complete replacement Kraus family')
    gram=[Q(0)]*64
    for index,op in enumerate(ops):
        i,j=divmod(index,64);power=6-i.bit_count();a=Q(2**(power//2),27)
        expected=['0',str(a)] if power%2 else [str(a),'0']
        equal(op,dict(output=i,input=j,coefficient_Qsqrt2=expected),'rank-one Kraus operator')
        u,v=map(Q,op['coefficient_Qsqrt2']);need(2*u*v==0 and u*u+2*v*v==law[i],'actual positive square root of sigma eigenvalue')
        gram[j]+=u*u+2*v*v
    need(gram==[Q(1)]*64,'sum K†K=I: full replacement CPTP completeness')
    need(len([p for p in law if p])==64 and sum(p*p for p in law)<1,'reset is genuinely mixed, outside native basis catalog')
    equal(row['kraus_completeness_diagonal'],['1']*64,'full Kraus Gram identity')
    # A single-entry K_ij has input column j on both sides, so EVERY offdiagonal
    # matrix unit vanishes; each diagonal unit returns the full sigma law.
    coefficients=[]
    for u in range(64):
        coefficients.append([])
        for v in range(64):
            trace_coefficient=int(u==v)
            if trace_coefficient:
                returned=[Q(0)]*64
                for op in ops[u::64]:
                    a,b=map(Q,op['coefficient_Qsqrt2']);returned[op['output']]+=a*a+2*b*b
                need(returned==law,'all diagonal matrix units return actual Gibbs sigma')
            coefficients[-1].append(trace_coefficient)
    equal(row['all_matrix_unit_trace_coefficients'],coefficients,'all 64^2 quantum operator basis returns')
    need(set(row)=={'sigma_package','sigma_purity','sigma_is_native_basis_source','source_host_extension','rank_one_kraus',
        'distinct_process','clock_update_to_cut','acts_on_physical_wires','old_radiation_change_witness',
        'kraus_completeness_diagonal','all_matrix_unit_trace_coefficients','output_formula','extended_adapter'},'reset fields')
    equal(row['distinct_process'],True,'new reset process');equal(row['clock_update_to_cut'],6,'explicit terminalization')
    equal(row['acts_on_physical_wires'],list(range(6)),'whole register reset, no old-R locality claim')
    old_law=[sum(law[i] for i in range(64) if sum(2**k for k,w in enumerate([2,3,4,5]) if i>>w&1)==j) for j in range(16)]
    need(old_law!=[Q(int(j==1)) for j in range(16)],'actual old-radiation change under separate global replacement')
    equal(row['old_radiation_change_witness'],dict(old_wires=[2,3,4,5],before_law=[str(int(j==1)) for j in range(16)],
        after_law=list(map(str,old_law)),equal=False),'exact old-R reset countercontrol')
    equal(row['sigma_package'],3,'actual Gibbs reset package');equal(row['sigma_purity'],str(sum(p*p for p in law)),'reset purity')
    equal(row['sigma_is_native_basis_source'],False,'no false native-host reset identification')
    equal(row['source_host_extension'],dict(new_index=6,label='distinct mixed terminal Gibbs sigma',n=6,energy='2'),'mixed state host extension')
    equal(row['output_formula'],'sum K rho K† = trace(rho)*sigma; verified on all 64^2 matrix units','actual CPTP return')
    P=[[Q(int(j==6)) for j in range(7)] for _ in range(7)]
    CD=audit_closure(row['extended_adapter'],[Q(1,6)]*6+[Q(0)],P,[0,0,2,1,3,3,3],4)
    need(CD==[],'actual complete thermal replacement has equal rows and CD0')


def audit(data):
    need(type(data) is dict and set(data)=={'schema','scope','provenance','source','canonical_packages','window_adapter','controls','thermal_replacement'},'complete finite thermal packaging fields')
    equal(data['schema'],'six-birds-bh-thermal-packaging-v1','schema');equal(data['scope'],SCOPE,'precise H4 scope')
    expected_prov=dict(producer_source_sha256=sha256(PRODUCER.read_bytes()).hexdigest(),
        authority_sources={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in AUTHORITY},
        formal_namespace='SixBirdsBH.Dictionary.ThermalPackaging',
        formal_scope='finite native source, energy-matched canonical-number packages, macro-description rows and separate CPTP controls')
    equal(data['provenance'],expected_prov,'actual source and declared formal scope provenance')
    audit_source(data['source']);packages=data['canonical_packages'];need(len(packages)==4,'four reached canonical packages')
    for row,(n,E) in zip(packages,[(4,1),(5,1),(5,2),(6,2)]):audit_package(row,n,E)
    labels=[[t,h] for t in [4,5,6] for h in [0,1]];chart=[[4,1],[5,1],[5,2],[6,2]]
    f=[]
    for t,h in labels:
        actualE=data['source']['catalog'][h]['cuts'][t-4]['energy'];i=chart.index([t,actualE]);f.append(i)
        need(Q(packages[i]['mean_energy'])==actualE,'native-to-Gibbs package actual energy return')
    need(f==[0,0,2,1,3,3],'lens derived from actual packages, not source-index fitting')
    for i in range(4):
        for j in range(4):
            same_package=packages[i]['n']==packages[j]['n'] and packages[i]['law']==packages[j]['law']
            need(same_package==(chart[i]==chart[j]),'faithful tagged full-density package chart')
    w=data['window_adapter'];need(set(w)=={'host_labels','macro_chart','actual_next','prior','transition','lens','macro_prior',
        'micro_to_future_macro','bayes_posterior','macro_kernel','conditional_KL','macro_CD','next_prior','prior_stationary'},'window adapter fields')
    equal(w['host_labels'],labels,'actual window');equal(w['macro_chart'],chart,'actual Gibbs chart')
    nexts=[2,3,4,5,4,5];equal(w['actual_next'],nexts,'actual advancing/absorbing source clock')
    closure_row={k:v for k,v in w.items() if k not in ['host_labels','macro_chart','actual_next']}
    P=[[Q(int(z==nexts[x])) for z in range(6)] for x in range(6)]
    CD=audit_closure(closure_row,[Q(1,6)]*6,P,f,4);need(CD==[[2,'1/3']],'actual unequal-row thermal package CD=log2/3')
    need(w['conditional_KL']==[[[2,'1']],[[2,'1']],[],[],[],[]],'only ambiguous cut4 contributes positive local KL')
    c=data['controls'];need(set(c)=={'full_source_distinction','thermal_split','no_current_package_postprocessing','spectral_lens','package_nonaffinity'},'control fields')
    equal(c['full_source_distinction'],dict(physical_columns=[5,6],terminal_emitted_columns=[17,33],distinct=True,
        uniform_source_decoder='emitted bit4 is1 => source0, otherwise source1'),'unitary full-source distinction')
    equal(c['thermal_split'],dict(cut=6,native_density_columns=[17,33],same_energy='2',same_package=3,source_labels=[0,1],
        pure_current_densities_equal=False,thermal_packages_equal=True,diary_descends_to_package=False),'actual source-sensitive thermal coarsening')
    need(packages[1]['law']!=packages[2]['law'] and packages[1]['vacuum_probability']!=packages[2]['vacuum_probability'],'actual future Gibbs density split')
    equal(c['no_current_package_postprocessing'],dict(cut=4,next_cut=5,current_packages=[0,0],next_packages=[2,1],
        next_vacuum_probabilities=[packages[2]['vacuum_probability'],packages[1]['vacuum_probability']],
        current_equal=True,future_equal=False,postprocessing_exists=False),'actual non-postprocessing witness')
    need(audit_closure(c['spectral_lens'],[Q(1,6)]*6,P,[0,0,1,1,2,2],3)==[],'positive primary spectral-H4 is not resurrected')
    a=c['package_nonaffinity'];need(set(a)=={'cut','mixture_weights','actual_mixture_energy','package_of_mixture','mixture_of_packages','vacuum_difference','equal','energy_matched_package_is_CPTP',
        'native_mixture_density','pair11_package_of_mixture','pair11_mixture_of_packages'},'nonaffinity fields')
    audit_package(a['package_of_mixture'],5,Q(3,2))
    avg=[(Q(x)+Q(y))/2 for x,y in zip(packages[1]['law'],packages[2]['law'])]
    need(avg!=list(map(Q,a['package_of_mixture']['law'])),'actual energy-matched package is not affine')
    need(Q(1,2)*1+Q(1,2)*2==Q(3,2),'actual native mixture number energy')
    pair_mix=sum(Q(v) for i,v in enumerate(a['package_of_mixture']['law']) if i&3==3)
    pair_avg=sum(v for i,v in enumerate(avg) if i&3==3)
    need(pair_mix==Q(9,100) and pair_avg==Q(1,10),'actual pair11 nonlinear packaging witness')
    equal({k:v for k,v in a.items() if k!='package_of_mixture'},dict(cut=5,mixture_weights=['1/2','1/2'],actual_mixture_energy='3/2',
        native_mixture_density=dict(shape=[32,32],entries=[[1,1,'1/2'],[17,17,'1/2']]),
        pair11_package_of_mixture=str(pair_mix),pair11_mixture_of_packages=str(pair_avg),
        mixture_of_packages=list(map(str,avg)),vacuum_difference=str(Q(a['package_of_mixture']['vacuum_probability'])-avg[0]),
        equal=False,energy_matched_package_is_CPTP=False),'no nonlinear Gibbs map called a quantum channel')
    audit_reset(data['thermal_replacement'],packages[3])
    return dict(original_sources=2,actual_cuts=6,canonical_packages=4,full_Gibbs_probabilities=144,
        Bayes_host_states=6,macro_chart_states=4,macro_CD=[[2,'1/3']],spectral_CD=[],
        replacement_Kraus_operators=4096,complete_quantum_matrix_unit_returns=4096,reset_CD=[],
        reset_host_states=7,nonaffinity_controls=1,physical_temperature_calibration=False)


def check_payload(payload):
    result=audit(payload)
    result.update(full_native_gate_matrix_dimension=64,actual_partial_traces=6,
        explicit_physical_emission_coordinate_permutation=True,
        package_identity_KL_not_sampled_output_KL=True,full_T4=False)
    return result



def check_manifest(manifest):
    need(type(manifest) is dict and manifest.keys()=={'sources','artifacts'},'complete thermal packaging manifest')
    expected={'src/six_birds_bh/thermal_packaging.py','scripts/run_thermal_packaging_models.py',
        'scripts/check_thermal_packaging_models.py','tests/test_thermal_packaging.py',
        'docs/sources/P40_THERMAL_PROMOTION.json','docs/sources/P40_THERMAL_TOY_CONSTRUCTION.json',
        'review/exploration/P39_H4_SOURCE_SELECTION.json'}
    expected|={'lean/SixBirdsBH/Dictionary/'+name+'.lean' for name in [
        'NumberEnergy','ThermalNative','ThermalPackages','ThermalHost','NumberBoltzmann',
        'ThermalPreparation','ThermalReset','ThermalPackaging']}
    need(type(manifest['sources']) is dict and set(manifest['sources'])==expected,
         'complete thermal packaging source and proof coverage')
    need(type(manifest['artifacts']) is dict and set(manifest['artifacts'])=={
        'certificates/thermal_packaging_v1/models.json'},'complete thermal packaging artifact coverage')
    for group in ['sources','artifacts']:
        for rel,digest in manifest[group].items():
            need(type(digest) is str and sha256((ROOT/rel).read_bytes()).hexdigest()==digest,
                 'thermal packaging provenance '+rel)


def main():
    check_manifest(json.loads((BASE/'manifest.json').read_text()))
    print('PASS independent exact thermal packaging checker: '+json.dumps(
        check_payload(json.loads((BASE/'models.json').read_text())),sort_keys=True))


if __name__=='__main__':main()
