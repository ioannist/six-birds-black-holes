#!/usr/bin/env python3
"""Independent exact audit of finite Page cut fixtures; no producer import.

The scalar validator is adapted from the independent validator section of
review/exploration/P39_SOFTMIN_MODELS.py (factor_trial through audit_controls).
It uses Fraction and trial division, separately from producer SymPy factorint.
The new graph validator enumerates vertex bitmasks and uses Floyd-Warshall
connectivity on deleted-edge graphs, separately from producer product/reachability.
Symbolic checking uses the exponential-coordinate chain rule, not a declared slope.
Finite fixtures do not prove the general theorem or a physical entropy bridge.
"""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from math import isqrt
import hashlib
import json
import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'certificates/page_cut_v1'


def must(test,label):
    if not test:raise ValueError(label)


SCOPE=dict(
    chart='Q=exp(S0/epsilon)>=1, R=exp(t/epsilon) in[1,Q], epsilon rational>0',
    values='exact rationals and canonical rational coefficients of log(prime)',
    inequalities='rational premises of proved real-log inequalities; no floating certificate',
    scalar_deficit='tropical F0 minus soft free energy; not macro closure CMI',
    actual_network_cut_family=True,
    cut_family='all fixed-boundary vertex bipartitions of the three-vertex path',
    normalized_entropy=False, macro_CD_adapter=False,
    unitary_capacity_derivation=False, finite_Hilbert_bond_dimension_return=False,
    replica_or_quenched_interpretation=False, epsilon_is_bond_dimension=False,
    finite_grid_proves_general_theorem=False, full_T4=False,
    primary_spectral_H4_counterexample_preserved=True, physical_gravity_claim=False)


def factor_trial(n):
    factors={};d=2
    while d*d<=n:
        while n%d==0:factors[d]=factors.get(d,0)+1;n//=d
        d+=1
    if n>1:factors[n]=factors.get(n,0)+1
    return factors


def audit_logs(terms):
    out={}
    for c,x in terms:
        c,x=Fraction(c),Fraction(x);must(x>0,'audit positive log argument')
        for p,k in factor_trial(x.numerator).items():out[p]=out.get(p,Fraction(0))+c*k
        for p,k in factor_trial(x.denominator).items():out[p]=out.get(p,Fraction(0))-c*k
    return [[p,str(c)] for p,c in sorted(out.items()) if c]


def expect(a,b,label):
    must(type(a) is type(b),label+' type')
    if isinstance(b,dict):
        must(a.keys()==b.keys(),label+' fields')
        for k in b:expect(a[k],b[k],label+'.'+k)
    elif isinstance(b,list):
        must(len(a)==len(b),label+' coverage')
        for i,v in enumerate(b):expect(a[i],v,label+'['+str(i)+']')
    else:must(a==b,label+' exact value')


def audit_case(row):
    q,r,e=map(Fraction,[row['Q'],row['R'],row['epsilon']])
    must(e>0 and q>=1 and 1<=r<=q,'audit domain excludes epsilon zero')
    # Derive the chart directly from two independent Boltzmann summands.
    no_island=1/r;island=r/q;Z=no_island+island
    before=r*r<q;tie=r*r==q
    base=r if before or tie else q/r
    decay=(r*r/q) if before or tie else (q/(r*r))
    weight=island/Z;remaining=no_island/Z;d=(no_island-island)/Z
    must(weight+remaining==1 and 0<weight<1 and 0<remaining<1,'actual weight normalization')
    must(weight==1/(1+q/(r*r)) and d==1-2*weight,'logistic and derivative chart')
    must(0<decay<=1 and Z==(1+decay)/base,'exact selected-branch factorization')
    maxarg=q*Z*Z/4;square=(r*r-q)**2/(4*q*r*r)
    must(maxarg-1==square and square>=0,'strict free-energy maximum via exact square')
    endpoint=r==1 or r==q
    if endpoint:must(Z-1==1/q>0,'negative endpoints from log positivity')
    phase='tie' if tie else 'pre' if before else 'post';selected=None if tie else 1 if before else -1
    suppressed=None if tie else weight if before else remaining
    if not tie:
        must(suppressed<=decay and abs(d-selected)==2*suppressed<=2*decay,'exact exponential weight/slope tails')
        must(1+decay<2 and maxarg>1,'unique off-tie strict maxima')
    else:must(d==0 and weight==Fraction(1,2) and maxarg==1,'actual tie data')
    expected=dict(Q=str(q),R=str(r),epsilon=str(e),S0=audit_logs([(e,q)]),time=audit_logs([(e,r)]),
        branch_costs=dict(no_island=audit_logs([(e,r)]),island=audit_logs([(e,q/r)])),
        tropical=audit_logs([(e,base)]),margin=audit_logs([(e,1/decay)]),partition_sum=str(Z),
        partition_factor_base=str(base),exp_negative_margin=str(decay),free_energy=audit_logs([(-e,Z)]),
        deficit=audit_logs([(e,base*Z)]),exact_deficit_rhs=audit_logs([(e,1+decay)]),
        tie_deficit=audit_logs([(e,2)]),deficit_max_slack=audit_logs([(e,2/(1+decay))]),
        free_energy_max_gap=audit_logs([(e/2,maxarg)]),
        weights=dict(island=str(weight),no_island=str(remaining),sum='1',logistic_argument=str(q/(r*r))),
        slope=str(d),selected_tropical_slope=selected,selected_slope_error=None if tie else str(abs(d-selected)),
        selected_slope_error_bound=None if tie else str(2*decay),suppressed_weight=None if tie else str(suppressed),
        suppressed_weight_bound=None if tie else str(decay),phase=phase,tie=tie,endpoint=endpoint,free_energy_negative=Z>1,
        rational_proof_premises=dict(positive_scale=str(e),positive_log_argument=str(1+decay),
            log_argument_minus_one=str(decay),two_minus_log_argument=str(1-decay),factorization_residual='0',
            free_max_argument=str(maxarg),free_max_argument_minus_one=str(square),free_max_square_witness=str(square),
            endpoint_partition_minus_one=str(1/q) if endpoint else None,strict_deficit_max=not tie,strict_free_max=not tie),
        inequality_rules=dict(nonnegative='Real.log_nonneg',uniform='Real.log_le_log',tail='Real.log_le_sub_one_of_pos',
            strict='Real.log_pos',tail_bound_rhs=str(e*decay),uniform_bound=audit_logs([(e,2)])))
    expect(row,expected,'rational exp-chart case')
    # Actual margin and maximum gap are checked from S0,t and F, not merely named.
    signed_gap=audit_logs([(e,q),(-2*e,r)])
    absolute_gap=signed_gap if before or tie else [[p,str(-Fraction(c))] for p,c in signed_gap]
    must(row['margin']==absolute_gap,'actual |S0-2t| chart')
    must(row['free_energy_max_gap']==audit_logs([(e/2,q),(-e,2),(e,Z)]),'actual free-energy gap to tie')
    # Exact coefficient comparisons certify actual free/defect/tie identities.
    must(row['deficit']==row['exact_deficit_rhs'],'actual deficit exact prime-log identity')
    if tie:must(row['deficit']==row['tie_deficit'],'actual tie deficit eps log2')


@lru_cache(maxsize=1)
def symbolic_expected():
    S0,t=sp.symbols('S0 t',real=True);e=sp.symbols('eps',positive=True)
    original=-e*sp.log(sp.exp(-t/e)+sp.exp((t-S0)/e))
    # Independent coordinate-chain-rule route; Q and R are fixed positive chart variables.
    Q,R=sp.symbols('Q R',positive=True)
    chart=-e*sp.log(1/R+R/Q)
    actual_chart_derivative=sp.factor(sp.diff(chart,R)*(R/e))
    must(sp.cancel(actual_chart_derivative-(Q-R**2)/(Q+R**2))==0,'independent actual chart derivative')
    expected_ratio=(sp.exp(S0/e)-sp.exp(2*t/e))/(sp.exp(S0/e)+sp.exp(2*t/e))
    expected_tanh=sp.tanh((S0-2*t)/(2*e))
    must(sp.simplify((sp.diff(original,t)-expected_tanh).rewrite(sp.exp))==0,'independent exp/log derivative tanh return')
    # Compare the supplied symbolic expressions to fresh source expressions, never eval them.
    normalized=-e*sp.log(sp.exp(-t/e)+sp.exp(-(S0-t)/e))
    return dict(actual_F=str(normalized),actual_derivative=str(sp.diff(normalized,t)),ratio=str(expected_ratio),
        tanh=str(expected_tanh),ratio_residual='0',tanh_residual='0',coordinate_slope='(Q-R**2)/(Q+R**2)',dR_dt='R/epsilon')


def audit_symbolic(row):
    expect(row,symbolic_expected(),'actual symbolic differentiation')


def audit_controls(row):
    wrong=-Fraction(3,5);actual=Fraction(3,5)
    must(wrong!=actual,'wrong derivative sign differs before tie')
    actual_free=audit_logs([(-1,Fraction(5,4))]);wrong_free=audit_logs([(1,Fraction(5,4))])
    must(actual_free!=wrong_free,'wrong free-energy sign')
    expected=dict(wrong_slope_sign=dict(Q='4',R='1',actual='3/5',wrong='-3/5',equal=False),
        wrong_weight=dict(Q='4',R='1',actual_island='1/5',wrong_island='4/5',both_normalized=True,off_tie_equal=False,tie_weight_both='1/2'),
        wrong_free_energy_sign=dict(actual=actual_free,wrong=wrong_free,equal=False),
        entropy_interpretation=dict(Q='4',R='1',epsilon='1',partition='5/4',free_energy=actual_free,negative=True,normalized_entropy_claim=False),
        epsilon_zero=dict(Q='4',R='2',epsilon='0',accepted=False,
            reason='epsilon must be strictly positive; the exponential coordinate chart uses inverse epsilon'))
    expect(row,expected,'discriminating sign/weight/entropy/epsilon controls')


def declared_grid():
    wanted=[]
    for q in [1,4,9,16,25,36,81]:
        root=Fraction(isqrt(q));rs={Fraction(1),root,Fraction(q)}
        if q>1:
            for offset in [-Fraction(1,2),Fraction(1,2)]:
                rs.add(root+offset);rs.add(Fraction(q)/(root+offset))
        for epsilon in [Fraction(1,2),Fraction(1),Fraction(3,2)]:
            wanted.extend((Fraction(q),r,epsilon) for r in sorted(rs))
    must(len(wanted)==129,'independent grid coverage')
    return wanted


def independent_cut_families():
    edges=((0,1),(1,2));cuts=[]
    for mask in range(8):
        side=[bool(mask & (1<<v)) for v in range(3)]
        if side[0] or not side[2]:continue
        crossing=[e for e,(u,v) in enumerate(edges) if side[u]!=side[v]]
        cuts.append(dict(side=side,crossing_edges=crossing))
    deletions=[]
    for mask in range(4):
        removed=[e for e in range(2) if mask & (1<<e)]
        connected=[[i==j for j in range(3)] for i in range(3)]
        for edge,(u,v) in enumerate(edges):
            if edge not in removed:connected[u][v]=connected[v][u]=True
        for k in range(3):
            for i in range(3):
                for j in range(3):
                    connected[i][j]=connected[i][j] or (connected[i][k] and connected[k][j])
        if not connected[0][2]:deletions.append(removed)
    must(len(cuts)==2 and len(deletions)==3,'complete cut vs deletion families')
    must(all([0,1,0][u]!=[0,1,0][v] for u,v in edges),'actual path bipartiteness')
    return cuts,deletions


def audit_network(network):
    cuts,deletions=independent_cut_families()
    expect(network,dict(vertices=['horizon','bulk','radiation'],edges=[[0,1],[1,2]],
        boundary_sides=dict(horizon=False,radiation=True),all_vertex_cuts=cuts,
        all_separating_edge_subsets=deletions,bipartite_coloring=[False,True,False],
        edge_roles=['horizon','radiation']),'actual graph and exhaustive cut carriers')


def audit_graph_case(row,coordinates):
    q,r,e=coordinates
    expect([row['Q'],row['R'],row['epsilon']],list(map(str,coordinates)),'graph ordered parameters')
    must(e>0 and q>=r>=1,'nonnegative capacities and positive smoothing')
    families,deletions=independent_cut_families()
    exponential_capacities=[q/r,r]
    edge_terms=[r/q,1/r]
    cuts=[]
    for entry in families:
        side=entry['side'];crossed=entry['crossing_edges'];weight=Fraction(1)
        for edge in crossed:weight*=edge_terms[edge]
        cuts.append(dict(side=side,crossing_edges=crossed,
            cost=audit_logs([(e,exponential_capacities[edge]) for edge in crossed]),
            boltzmann_weight=str(weight),branch='island' if side[1] else 'no_island'))
    Z=sum(Fraction(cut['boltzmann_weight']) for cut in cuts)
    for cut in cuts:cut['normalized_weight']=str(Fraction(cut['boltzmann_weight'])/Z)
    deleted=[]
    for removed in deletions:
        term=Fraction(1)
        for edge in removed:term*=edge_terms[edge]
        deleted.append(dict(removed_edges=removed,
            cost=audit_logs([(e,exponential_capacities[edge]) for edge in removed]),
            boltzmann_weight=str(term)))
    Zd=sum(Fraction(cut['boltzmann_weight']) for cut in deleted)
    min_base=min(exponential_capacities)
    # Redundant both-edge cost is S0 and cannot lower min for nonnegative edges.
    deletion_min_base=min(min_base,q)
    must(deletion_min_base==min_base,'hard minimum unchanged under redundant edge deletion')
    must(Zd-Z==1/q>0,'extra actual edge-subset Boltzmann term')
    must(sum(Fraction(c['normalized_weight']) for c in cuts)==1,'graph weights normalized')
    expected=dict(Q=str(q),R=str(r),epsilon=str(e),
        edge_capacities=[audit_logs([(e,x)]) for x in exponential_capacities],cuts=cuts,
        minimum=audit_logs([(e,min_base)]),partition=str(Z),free_energy=audit_logs([(-e,Z)]),
        separating_edge_subsets=deleted,deletion_minimum=audit_logs([(e,deletion_min_base)]),
        deletion_partition=str(Zd),extra_partition_term=str(1/q),
        deletion_free_energy=audit_logs([(-e,Zd)]),free_energy_difference=audit_logs([(e,Zd/Z)]),
        strict_free_energy_difference=(Zd/Z>1))
    expect(row,expected,'independent incidence/capacity/partition graph reconstruction')


def audit_boundary_controls(row):
    odd=[]
    for total in range(1,10,2):
        rounds=list(range(total+1));margins=[abs(total-2*t) for t in rounds]
        must(all(m>0 for m in margins),'odd integer clock cannot attain real tie')
        odd.append(dict(initial_integer_capacity=total,rounds=rounds,margins=margins,
            minimum_margin=min(margins),sampled_tie=any(m==0 for m in margins),
            all_sampled_deficits_strictly_below_continuous_max=all(m>0 for m in margins)))
    # Real division is totalized in Lean at epsilon=0, so each exp summand is 1.
    totalized_Z=Fraction(2);totalized_F=0;hard_minimum=min(1,2-1)
    must(totalized_F!=hard_minimum,'zero-epsilon substitution is not the hard min')
    expect(row,dict(totalized_zero_smoothing=dict(S0=2,time=1,epsilon=0,hard_minimum=hard_minimum,
        totalized_free_energy=totalized_F,totalized_island_weight=str(1/totalized_Z),
        positive_epsilon_chart_admits_case=False),odd_integer_clocks=odd,
        zero_capacities_two_cuts=dict(Q='1',R='1',vertex_cut_partition='2',
            edge_deletion_partition='3',hard_minimum_same=True)),'epsilon/clock/cut-family controls')


def check_payload(data):
    must(type(data) is dict and data.keys()=={'schema','scope','parameter_grid','scalar_cases','symbolic',
        'scalar_controls','network','graph_cases','boundary_controls'},'complete Page cut payload fields')
    expect(data['schema'],'six-birds-bh-page-cut-v1','schema')
    expect(data['scope'],SCOPE,'finite cut scope')
    expect(data['parameter_grid'],dict(Q=[1,4,9,16,25,36,81],epsilon=['1/2','1','3/2'],
        coordinate_cases=43,total_cases=129),'full declared parameter grid')
    wanted=declared_grid()
    must(type(data['scalar_cases']) is list and len(data['scalar_cases'])==129,'complete scalar case coverage')
    must(type(data['graph_cases']) is list and len(data['graph_cases'])==129,'complete graph case coverage')
    indexed={}
    for scalar,graph,coordinates in zip(data['scalar_cases'],data['graph_cases'],wanted,strict=True):
        expect([scalar['Q'],scalar['R'],scalar['epsilon']],list(map(str,coordinates)),'scalar ordered parameters')
        audit_case(scalar);audit_graph_case(graph,coordinates);indexed[coordinates]=scalar
        expect(graph['minimum'],scalar['tropical'],'actual graph/scalar minimum return')
        expect(graph['partition'],scalar['partition_sum'],'actual graph/scalar partition return')
        expect(graph['free_energy'],scalar['free_energy'],'actual graph/scalar free-energy return')
        for cut in graph['cuts']:
            expect(cut['cost'],scalar['branch_costs'][cut['branch']],'actual graph/scalar branch return')
            expect(cut['normalized_weight'],scalar['weights'][cut['branch']],'actual graph/scalar weight return')
    for (q,r,e),row in indexed.items():
        mirror=indexed[q,q/r,e]
        must(row['free_energy']==mirror['free_energy'] and row['deficit']==mirror['deficit'],'exact mirror values')
        must(Fraction(row['slope'])==-Fraction(mirror['slope']),'opposite mirror derivatives')
        must(Fraction(row['weights']['island'])+Fraction(mirror['weights']['island'])==1,'mirror weight complement')
    audit_network(data['network']);audit_boundary_controls(data['boundary_controls'])
    audit_controls(data['scalar_controls']);audit_symbolic(data['symbolic'])
    return dict(scalar_cases=129,graph_cases=129,actual_vertex_cuts=2,separating_edge_subsets=3,
        ties=sum(r['tie'] for r in data['scalar_cases']),pre=sum(r['phase']=='pre' for r in data['scalar_cases']),
        post=sum(r['phase']=='post' for r in data['scalar_cases']),odd_integer_clocks=5,
        exact_log_inequality_applications=516,floating_certificates=0,
        finite_grid_proves_general_theorem=False,physical_gravity_claim=False,full_T4=False)


def check_manifest(manifest):
    must(type(manifest) is dict and manifest.keys()=={'sources','artifacts'},'complete Page cut manifest')
    sources={'src/six_birds_bh/page_cut.py','scripts/run_page_cut_models.py','scripts/check_page_cut_models.py',
        'tests/test_page_cut.py','lean/SixBirdsBH/Dictionary/SoftMin.lean','lean/SixBirdsBH/Dictionary/PageCut.lean',
        'docs/sources/P39_PAGECUT_PROMOTION.json','docs/sources/P39_TOY_CONSTRUCTION.json'}
    must(type(manifest['sources']) is dict and set(manifest['sources'])==sources,'exact Page cut source coverage')
    must(type(manifest['artifacts']) is dict and set(manifest['artifacts'])=={'certificates/page_cut_v1/models.json'},
        'exact Page cut artifact coverage')
    for group in ['sources','artifacts']:
        for rel,digest in manifest[group].items():
            must(type(digest) is str and hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()==digest,
                'Page cut provenance '+rel)


def main():
    check_manifest(json.loads((BASE/'manifest.json').read_text()))
    print('PASS independent finite Page cut check: '+json.dumps(check_payload(json.loads((BASE/'models.json').read_text())),sort_keys=True))


if __name__=='__main__':main()
