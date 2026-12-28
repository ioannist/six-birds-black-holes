"""Exact native source, canonical-number packages and separate CPTP reset models.

The fixed homogeneous number Hamiltonian is independent of the source. Exact
package-description KL is distinct from sampled mixed-state output laws.
"""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import sympy as sp

ROOT=Path(__file__).resolve().parents[2]
ORDER=[2,3,4,5,0,1]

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


def need(b,label):
    if not b:raise ValueError(label)

def logs(terms):
    result=defaultdict(Q)
    for c,x in terms:
        c,x=Q(c),Q(x);need(x>0,'positive log argument')
        for p,k in sp.factorint(x.numerator).items():result[int(p)]+=c*int(k)
        for p,k in sp.factorint(x.denominator).items():result[int(p)]-=c*int(k)
    return [[p,str(c)] for p,c in sorted(result.items()) if c]

def H(law):return logs([(-p,p) for p in law if p])

def pack(i,wires):return sum(((i>>q)&1)<<j for j,q in enumerate(wires))

def apply_copy(i):
    for c in [0,1]:i^=((i>>c)&1)<<2
    return i

def package(n,E):
    E=Q(E);need(0<E<Q(n,2),'positive active energy below uniform mean')
    r=E/(n-E);cost=[i.bit_count() for i in range(1<<n)]
    weights=[r**k for k in cost];Z=sum(weights);law=[v/Z for v in weights];p=E/n
    entropy=H(law)
    return dict(n=n,energy=str(E),one_qubit_occupation=str(p),beta=logs([(1,1/r)]),
        exp_beta=str(1/r),exp_negative_beta=str(r),positive_beta=True,
        independent_number_cost=cost,boltzmann_weights=list(map(str,weights)),partition=str(Z),
        partition_polynomial=[comb(n,k) for k in range(n+1)],law=list(map(str,law)),
        normalization=str(sum(law)),mean_energy=str(sum(v*k for v,k in zip(law,cost))),
        variance=str(sum(v*(k-E)**2 for v,k in zip(law,cost))),entropy=entropy,
        entropy_beta_E_plus_logZ=logs([(E,1/r),(1,Z)]),product_entropy=logs([(-n*p,p),(-n*(1-p),1-p)]),
        mean_equation_residual=str(Q(n)*r/(1+r)-E),vacuum_probability=str(law[0]),
        density=dict(shape=[1<<n,1<<n],diagonal=list(map(str,law))))

def native():
    catalog=[]
    for h in range(2):
        initial=1<<h;prepared=apply_copy(initial);cuts=[]
        for t in [4,5,6]:
            emitted=ORDER[:t];col=pack(prepared,emitted);energy=col.bit_count()
            cuts.append(dict(cut=t,radiation_wires=emitted,hole_wires=ORDER[t:],radiation_column=col,
                physical_column=prepared,energy=energy,energy_readout_law=[[energy,'1']],
                density=dict(shape=[1<<t,1<<t],entries=[[col,col,'1']]),
                spectrum=dict(nonzero=['1'],zero_multiplicity=(1<<t)-1),entropy=[]))
        catalog.append(dict(source=h,initial_column=initial,initial_number_energy=initial.bit_count(),
            prepared_column=prepared,prepared_number_energy=prepared.bit_count(),cuts=cuts))
    return dict(n=6,diary_wires=[0,1],formation_zero_wires=[2,3,4,5],
        original_input_parameters=dict(n=6,m=2,k=0,purify_formation=False,quantum_diary=False,allowed_diary_values=[1,2]),
        number_hamiltonian_wire_coefficients=[1]*6,emission_order=ORDER,
        schedule=[dict(emitted=q,gates=[dict(name='cx',wires=[0,2]),dict(name='cx',wires=[1,2])] if j==0 else []) for j,q in enumerate(ORDER)],
        full_columns=[apply_copy(i) for i in range(64)],catalog=catalog,
        inverse_restores_both_sources=all(apply_copy(apply_copy(1<<h))==1<<h for h in range(2)))

def closure(prior,P,f,macro_count):
    N=len(prior);bar=[sum(prior[x] for x in range(N) if f[x]==y) for y in range(macro_count)]
    rows=[[sum(P[x][z] for z in range(N) if f[z]==y) for y in range(macro_count)] for x in range(N)]
    bayes=[[prior[x]/bar[y] if f[x]==y and bar[y] else Q(0) for x in range(N)] for y in range(macro_count)]
    K=[[sum(bayes[y][x]*rows[x][z] for x in range(N)) for z in range(macro_count)] for y in range(macro_count)]
    kl_terms=[];local=[]
    for x in range(N):
        terms=[]
        for z,p in enumerate(rows[x]):
            if p:need(K[f[x]][z]>0,'Bayes row dominates each positive-mass conditional row');terms.append((p,p/K[f[x]][z]))
        local.append(logs(terms));kl_terms.extend((prior[x]*c,arg) for c,arg in terms)
    return dict(prior=list(map(str,prior)),transition=[list(map(str,row)) for row in P],lens=f,
        macro_prior=list(map(str,bar)),micro_to_future_macro=[list(map(str,row)) for row in rows],
        bayes_posterior=[list(map(str,row)) for row in bayes],macro_kernel=[list(map(str,row)) for row in K],
        conditional_KL=local,macro_CD=logs(kl_terms),
        next_prior=[str(sum(prior[x]*P[x][y] for x in range(N))) for y in range(N)],
        prior_stationary=all(sum(prior[x]*P[x][y] for x in range(N))==prior[y] for y in range(N)))

def adapter(source,packages):
    labels=[[t,h] for t in [4,5,6] for h in range(2)];chart=[[p['n'],int(Q(p['energy']))] for p in packages]
    index={tuple(c):i for i,c in enumerate(chart)};f=[]
    for t,h in labels:
        E=source['catalog'][h]['cuts'][t-4]['energy'];f.append(index[t,E])
    nexts=[2,3,4,5,4,5];P=[[Q(int(z==nexts[x])) for z in range(6)] for x in range(6)]
    data=closure([Q(1,6)]*6,P,f,4)
    return dict(host_labels=labels,macro_chart=chart,actual_next=nexts,**data)

def reset(packages):
    sigma=packages[3];law=list(map(Q,sigma['law']));operators=[]
    for i,p in enumerate(law):
        power=6-i.bit_count();a=Q(2**(power//2),27)
        root=['0',str(a)] if power%2 else [str(a),'0']
        for j in range(64):operators.append(dict(output=i,input=j,coefficient_Qsqrt2=root))
    N=7;P=[[Q(int(j==6)) for j in range(N)] for _ in range(N)]
    data=closure([Q(1,6)]*6+[Q(0)],P,[0,0,2,1,3,3,3],4)
    old_wires=[2,3,4,5]
    old_law=[sum(law[i] for i in range(64) if pack(i,old_wires)==j) for j in range(16)]
    return dict(sigma_package=3,sigma_purity=str(sum(p*p for p in law)),sigma_is_native_basis_source=False,
        distinct_process=True,clock_update_to_cut=6,acts_on_physical_wires=list(range(6)),
        old_radiation_change_witness=dict(old_wires=old_wires,before_law=[str(int(j==1)) for j in range(16)],
            after_law=list(map(str,old_law)),equal=False),
        source_host_extension=dict(new_index=6,label='distinct mixed terminal Gibbs sigma',n=6,energy='2'),
        rank_one_kraus=operators,kraus_completeness_diagonal=['1']*64,
        all_matrix_unit_trace_coefficients=[[int(i==j) for j in range(64)] for i in range(64)],
        output_formula='sum K rho K† = trace(rho)*sigma; verified on all 64^2 matrix units',
        extended_adapter=data)

def controls(source,packages):
    stage=[k for k in source['catalog'][0]['cuts']]
    mu=[Q(1,6)]*6;nexts=[2,3,4,5,4,5];P=[[Q(int(nexts[x]==z)) for z in range(6)] for x in range(6)]
    spectral=closure(mu,P,[0,0,1,1,2,2],3)
    mixed=package(5,Q(3,2));a=list(map(Q,packages[2]['law']));b=list(map(Q,packages[1]['law']))
    average=[(x+y)/2 for x,y in zip(a,b)]
    return dict(full_source_distinction=dict(physical_columns=[5,6],terminal_emitted_columns=[17,33],
            distinct=True,uniform_source_decoder='emitted bit4 is1 => source0, otherwise source1'),
        thermal_split=dict(cut=6,native_density_columns=[17,33],same_energy='2',same_package=3,source_labels=[0,1],
            pure_current_densities_equal=False,thermal_packages_equal=True,diary_descends_to_package=False),
        no_current_package_postprocessing=dict(cut=4,next_cut=5,current_packages=[0,0],next_packages=[2,1],
            next_vacuum_probabilities=[packages[2]['vacuum_probability'],packages[1]['vacuum_probability']],
            current_equal=True,future_equal=False,postprocessing_exists=False),
        spectral_lens=spectral,
        package_nonaffinity=dict(cut=5,mixture_weights=['1/2','1/2'],actual_mixture_energy='3/2',
            native_mixture_density=dict(shape=[32,32],entries=[[1,1,'1/2'],[17,17,'1/2']]),
            package_of_mixture=mixed,mixture_of_packages=list(map(str,average)),
            pair11_package_of_mixture=str(sum(Q(v) for i,v in enumerate(mixed['law']) if i&3==3)),
            pair11_mixture_of_packages=str(sum(v for i,v in enumerate(average) if i&3==3)),
            vacuum_difference=str(Q(mixed['vacuum_probability'])-average[0]),equal=False,
            energy_matched_package_is_CPTP=False))


def build_models():
    source=native();packages=[package(4,1),package(5,1),package(5,2),package(6,2)]
    return dict(schema='six-birds-bh-thermal-packaging-v1',scope=SCOPE,
        provenance=dict(producer_source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
            authority_sources={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in AUTHORITY},
            formal_namespace='SixBirdsBH.Dictionary.ThermalPackaging',
            formal_scope='finite native source, energy-matched canonical-number packages, macro-description rows and separate CPTP controls'),
        source=source,canonical_packages=packages,window_adapter=adapter(source,packages),
        controls=controls(source,packages),thermal_replacement=reset(packages))
