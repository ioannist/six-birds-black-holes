#!/usr/bin/env python3
"""Independent full-column/partial-trace audit of the original native match.

Producer uses the original SymPy interpreter. Auditor reuses only P51 exact
Fraction-tuple scalar arithmetic and literal gate propagation, then independently
traces the physical source. No old model, fixture, or full iid-word run occurs.
"""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib
import json
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'src'))
import check_status_core as e

NAMES=('product','ghz','bell_AB','bell_BH')
SOURCE_FILES=('src/six_birds_bh/wedge_source.py','scripts/check_wedge_source.py',
              'src/six_birds_bh/native_source.py','src/six_birds_bh/native_grid.py',
              'src/six_birds_bh/statuses.py','src/six_birds_bh/circuits.py','scripts/check_status_core.py')


def dec(m):
    return [[tuple(F(v) for v in x) for x in row] for row in m]


@lru_cache(maxsize=None)
def operator(tokens):
    return e.propagate(3,tokens)


def partial(rho,keep):
    out=e.zeros(1<<len(keep))
    lost=tuple(q for q in range(3) if q not in keep)
    for a,b in product(range(8),repeat=2):
        ba=tuple((a>>(2-q))&1 for q in range(3));bb=tuple((b>>(2-q))&1 for q in range(3))
        if tuple(ba[q] for q in lost)!=tuple(bb[q] for q in lost):continue
        i=sum(ba[q]<<(len(keep)-1-k) for k,q in enumerate(keep))
        j=sum(bb[q]<<(len(keep)-1-k) for k,q in enumerate(keep))
        out[i][j]=e.add(out[i][j],rho[a][b])
    return out


def scale(q,m):return [[e.mul(q,x) for x in row] for row in m]


def expected_words():
    return ((('t',0),)*8,
            (('h',0),('cx',0,1),('cx',0,2),('t',0),('t',0),('s',0),('s',0),('s',0)),
            (('h',1),('cx',1,2))+(('h',0),)*6,
            (('h',2),('cx',2,0))+(('h',0),)*6)


def audit_record(r,words):
    d,f,t=r['d'],r['f'],r['clock'];assert d in (0,1) and f in (0,1) and t in range(4)
    tokens=tuple(g for w in words[:t] for g in w)
    u=operator(tokens);assert dec(r['prefix'])==u
    assert e.mm(e.dag(u),u)==e.eye(8)
    ket=e.col(u,4*d+2*f);assert dec(r['ket'])==ket
    emitted=(1,2,0)[:t];assert r['emitted']==list(emitted)
    rho=partial(e.pure(ket),emitted);assert dec(r['radiation'])==rho
    assert e.tr(rho)==e.O
    square=e.mm(rho,rho);p=e.tr(square)
    assert p in (e.O,e.q(F(1,2)))
    assert square==scale(p,rho)  # actual flat positive spectrum, including zeros
    assert e.q(F(r['purity']))==p
    index=int(p==e.q(F(1,2)));assert r['index']==index
    return rho,index


def audit_catalog(data,curves):
    joint=[[F(sum(p[1]==i and p[2]==j for p in curves),16) for j in range(4)] for i in range(4)]
    current=[sum(r) for r in joint];future=[sum(joint[i][j] for i in range(4)) for j in range(4)]
    assert [[F(v) for v in r] for r in data['joint']]==joint
    assert [F(v) for v in data['current']]==current
    assert [F(v) for v in data['future']]==future
    assert data['supported_rows']==[0,1] and data['catalog_mass']=='1/16'
    for i in range(4):
        # Exact owned unsupported posterior fallback is the original next marginal.
        row=[v/current[i] for v in joint[i]] if current[i] else future
        assert [F(v) for v in data['rows'][i]]==row
        assert F(data['row_TV_to_island'][i])==sum(abs(v-int(j==1)) for j,v in enumerate(row))/2
    assert all(joint[i][j]==(F(1,4) if i<2 and j<2 else 0) for i,j in product(range(4),repeat=2))
    assert F(data['weighted_TV_to_island'])==F(1,2)


def parent_matrix(raw):
    return [[e.q(F(*z)) for z in row] for row in raw]


def verify(data):
    assert data['schema']=='original-native-MM-wedge-match-v1'
    assert data['physical_scope']==dict(n=3,diary_wire=0,formation_wire=1,blank_wire=2,
        inaccessible_reference_qubits=0,formation_conditioned=True,all_DF_flags_retained=True,
        basis='physical H,A,B big endian',emission_order=[1,2,0],j=1,clock_pair=[1,2],
        same_history_and_flags_both_clocks=True)
    assert data['scope']==dict(conditional_match_is_unconditioned_source=False,
        equality_of_density_laws_for_all_flags=False,Gaussian_measure_or_continuum_computation=False,
        physical_evaporation_recognition=False,large_N_or_typicality_claim=False,old_model_entrypoints_run=False)
    parent=ROOT/data['parent_gravity_certificate']
    assert str(parent.relative_to(ROOT))=='certificates/replica_gravity_v2.json'
    assert hashlib.sha256(parent.read_bytes()).hexdigest()==data['parent_gravity_sha256']
    old=json.loads(parent.read_text())  # accepted artifact; no old model execution
    assert len(data['histories'])==2
    initial=expected_words();assert len(set(initial))==4
    matrices={}
    for family,lengths in (('empty_suffix',(0,0,0,8)),('eight_suffix',(0,8,8,8))):
        h=next(x for x in data['histories'] if x['family']==family)
        assert h['lengths_by_hole']==list(lengths) and h['emission_order']==[1,2,0]
        count=1
        for n in (1,2,3):
            letters=tuple((name,q) for name in ('h','s','t') for q in range(n))+tuple(
                ('cx',a,b) for a,b in product(range(n),repeat=2) if a!=b)
            assert len(set(letters))==n*(n+2)
            count*=len(letters)**lengths[n]
        q=F(1,count)
        assert h['full_iid_history_cardinality']==count
        assert F(h['full_iid_history_atom_mass'])==q
        assert F(h['selected_four_event_mass'])==4*q
        assert F(h['unconditioned_bad_cell_lower_bound'])==q
        assert F(h['unconditioned_weighted_TV_lower_bound'])==2*q
        assert len(h['selected'])==4
        curves=[];bad_cells={(0,0):0,(1,0):0}
        for v,name in enumerate(NAMES):
            s=h['selected'][v];assert s['label']==name
            words=tuple(tuple(tuple(g) for g in w) for w in s['words'])
            tails=((),()) if family=='empty_suffix' else ((('t',0),)*8,)*2
            assert words==(initial[v],*tails)
            for step,w in enumerate(words):
                active=set((1,2,0)[step:])
                assert len(w)==lengths[3-step] and all(set(g[1:])<=active for g in w)
            assert len(s['records'])==16
            assert {(r['d'],r['f'],r['clock']) for r in s['records']}==set(product(range(2),range(2),range(4)))
            path_by_flags={}
            for r in s['records']:
                rho,index=audit_record(r,words)
                matrices[family,name,r['d'],r['f'],r['clock']]=rho
                path_by_flags.setdefault((r['d'],r['f']),{})[r['clock']]=index
                if r['d']==r['f']==0 and r['clock'] in (1,2):
                    field='A' if r['clock']==1 else 'AB'
                    assert rho==parent_matrix(old['states'][name][field])
            for df,path in path_by_flags.items():
                p=[path[t] for t in range(4)];curves.append(p)
                assert p==[0,(0,1,1,0)[v],(0,1,0,1)[v],0]
                if (p[1],p[2]) in bad_cells:bad_cells[p[1],p[2]]+=1
            if family=='eight_suffix':
                for d,f,t in product(range(2),range(2),range(4)):
                    assert matrices[family,name,d,f,t]==matrices['empty_suffix',name,d,f,t]
        # Each bad word covers ALL4 unchanged flag masses1/4; no all-word table asserted.
        assert bad_cells=={(0,0):4,(1,0):4}
        audit_catalog(h['conditional_catalog'],curves)
    late=(('h',0),('t',0))+(('s',0),)*6
    words=(initial[1],(('t',0),)*8,late)
    assert [r['clock'] for r in data['late_tail_control']]==[1,2,3]
    for r in data['late_tail_control']:
        rho,index=audit_record(r,words)
        baseline=matrices['eight_suffix','ghz',0,0,r['clock']]
        if r['clock']<3:assert rho==baseline
        else:assert rho!=baseline
    broken=(('s',0),)+initial[1][1:]
    assert [r['clock'] for r in data['ablation']]==[1,2]
    for r in data['ablation']:
        _,index=audit_record(r,(broken,(),()))
        assert index==0  # literal H->S ablation destroys the GHZ entropy, not a field deletion
    tail=data['summed_out_last_tail'];q=F(1,15**8*8**8)
    assert F(tail['history_event_mass'])==4*q
    assert F(tail['each_bad_cell_lower_bound'])==q
    assert F(tail['weighted_TV_lower_bound'])==2*q


def rejections(data):
    bad=[]
    v=deepcopy(data);v['physical_scope']['inaccessible_reference_qubits']=1;bad.append(v)
    v=deepcopy(data);v['physical_scope']['formation_conditioned']=False;bad.append(v)
    v=deepcopy(data);v['physical_scope']['emission_order']=[0,1,2];bad.append(v)
    v=deepcopy(data);v['scope']['conditional_match_is_unconditioned_source']=True;bad.append(v)
    v=deepcopy(data);v['histories'][0]['selected'][0]['records'].pop();bad.append(v)
    v=deepcopy(data);v['histories'][0]['selected'][0]['records'][0]['prefix'][0][0][0]='2';bad.append(v)
    v=deepcopy(data);v['histories'][0]['selected'][1]['records'][1]['purity']='1';bad.append(v)
    v=deepcopy(data);v['histories'][0]['conditional_catalog']['rows'][2]=['0']*4;bad.append(v)
    v=deepcopy(data);v['histories'][0]['selected_four_event_mass']='1';bad.append(v)
    v=deepcopy(data);v['histories'][0]['unconditioned_bad_cell_lower_bound']='1/4';bad.append(v)
    v=deepcopy(data);v['parent_gravity_sha256']='0'*64;bad.append(v)
    v=deepcopy(data);v['late_tail_control'][0]['index']=0;bad.append(v)
    v=deepcopy(data);v['ablation'][0]['index']=1;bad.append(v)
    v=deepcopy(data);v['summed_out_last_tail']['weighted_TV_lower_bound']='1';bad.append(v)
    for v in bad:
        try:verify(v)
        except (AssertionError,ValueError,IndexError,KeyError):pass
        else:raise AssertionError('corrupted certificate accepted')
    return len(bad)


def main():
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--output',type=Path);g.add_argument('--check',type=Path);args=ap.parse_args()
    if args.check:
        data=json.loads(args.check.read_text());verify(data)
        for p,h in data['audit']['source_sha256'].items():assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==h
        print('PASS independent existing certificate');return
    from six_birds_bh.wedge_source import build
    # Normalize JSON tuple representation before corruptions/audit.
    data=json.loads(json.dumps(build()));verify(data);n=rejections(data)
    data['audit']=dict(main_source_clock_returns=128,full_prefix_columns=256,
        late_tail_controls=3,operation_ablation_controls=2,rejected_corruptions=n,
        source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in SOURCE_FILES})
    assert not args.output.exists();args.output.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print(json.dumps(dict(status='PASS',**data['audit'],certificate=str(args.output))))


if __name__=='__main__':main()
