"""Matched original three-wire native histories for P6.WEDGE_SOURCE.

Uses the existing original native source and exact matrix interpreter. The
four-history conditional catalog and the unconditioned iid-law lower bounds
are separate outputs. No full iid-word enumeration or old model runs.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import json
import sympy as sp

from . import native_source as ns
from . import native_grid
from .circuits import Gate

ROOT = Path(__file__).resolve().parents[2]
NAMES = ('product', 'ghz', 'bell_AB', 'bell_BH')


def words():
    h = lambda q: Gate('h',(q,))
    t = Gate('t',(0,));s = Gate('s',(0,))
    cx = lambda c,q: Gate('cx',(c,q))
    return ((t,)*8,
            (h(0),cx(0,1),cx(0,2),t,t,s,s,s),
            (h(1),cx(1,2))+(h(0),)*6,
            (h(2),cx(2,0))+(h(0),)*6)


def reduced(state, keep):
    """Trace named discarded physical wires from an actual pure state."""
    discarded=tuple(q for q in range(3) if q not in keep)
    bits=lambda i:tuple((i>>(2-q))&1 for q in range(3))
    out=sp.zeros(1<<len(keep))
    for i in range(8):
        for j in range(8):
            bi,bj=bits(i),bits(j)
            if all(bi[q]==bj[q] for q in discarded):
                ri=sum(bi[q]<<(len(keep)-1-k) for k,q in enumerate(keep))
                rj=sum(bj[q]<<(len(keep)-1-k) for k,q in enumerate(keep))
                out[ri,rj]+=state[i]*sp.conjugate(state[j])
    return sp.ImmutableMatrix(out.applyfunc(sp.simplify))


def record(history,d,f,t):
    u=history.prefix_matrix(t)
    state=u[:,4*d+2*f]  # conditioned formation f, blank B initially zero
    rho=reduced(state,history.radiation(t))
    p=sp.simplify(sp.trace(rho*rho))
    if p not in (sp.Integer(1),sp.Rational(1,2)):
        raise ValueError('control is not a derived flat rank-one/two state')
    index=native_grid.nearest_grid_index(F(str(p)),3,1)
    return dict(d=d,f=f,clock=t,emitted=list(history.radiation(t)),
                prefix=ns.encode_matrix(u),ket=ns.encode_matrix(state),
                radiation=ns.encode_matrix(rho),purity=str(p),index=index)


def finite_law(curves):
    joint=[[F(sum(p[1]==i and p[2]==j for p in curves),len(curves))
            for j in range(4)] for i in range(4)]
    current=[sum(r) for r in joint];future=[sum(joint[i][j] for i in range(4)) for j in range(4)]
    rows=[[x/current[i] if current[i] else future[j] for j,x in enumerate(r)]
          for i,r in enumerate(joint)]
    tv=[sum(abs(x-int(j==1)) for j,x in enumerate(r))/2 for r in rows]
    return dict(catalog_mass='1/16',joint=[[str(x) for x in r] for r in joint],
                current=[str(x) for x in current],future=[str(x) for x in future],
                rows=[[str(x) for x in r] for r in rows],row_TV_to_island=[str(x) for x in tv],
                supported_rows=[i for i,p in enumerate(current) if p],
                weighted_TV_to_island=str(sum(p*x for p,x in zip(current,tv))))


def build():
    histories=[]
    for family,lengths in (('empty_suffix',(0,0,0,8)),('eight_suffix',(0,8,8,8))):
        spec=ns.NativeSourceSpec(3,lengths,(1,2,0))
        selected=[];curves=[]
        for v,word in enumerate(words()):
            tails=((),()) if family=='empty_suffix' else ((Gate('t',(0,)),)*8,)*2
            history=ns.NativeHistory(spec,(word,*tails))
            records=[record(history,d,f,t) for d,f,t in product(range(2),range(2),range(4))]
            for d,f in product(range(2),repeat=2):
                curves.append([r['index'] for r in records if r['d']==d and r['f']==f])
            selected.append(dict(label=NAMES[v],words=[list(ns.gate_tokens(w)) for w in history.words],records=records))
        histories.append(dict(family=family,lengths_by_hole=list(lengths),emission_order=[1,2,0],
                              full_iid_history_cardinality=spec.cardinality,
                              full_iid_history_atom_mass=str(spec.atom_mass),
                              selected_four_event_mass=str(4*spec.atom_mass),
                              unconditioned_bad_cell_lower_bound=str(spec.atom_mass),
                              unconditioned_weighted_TV_lower_bound=str(2*spec.atom_mass),
                              selected=selected,conditional_catalog=finite_law(curves)))
    # One actual change to an unobserved later word, rather than deletion of its sample.
    spec=ns.NativeSourceSpec(3,(0,8,8,8),(1,2,0))
    late=(Gate('h',(0,)),Gate('t',(0,)))+(Gate('s',(0,)),)*6
    changed=ns.NativeHistory(spec,(words()[1],(Gate('t',(0,)),)*8,late))
    late_control=[record(changed,0,0,t) for t in (1,2,3)]
    # A literal source ablation of the GHZ Hadamard, with its word length retained.
    broken=(Gate('s',(0,)),)+words()[1][1:]
    ablated=ns.NativeHistory(ns.NativeSourceSpec(3,(0,0,0,8),(1,2,0)),(broken,(),()))
    ablation=[record(ablated,0,0,t) for t in (1,2)]
    parent=ROOT/'certificates/replica_gravity_v2.json'
    return dict(schema='original-native-MM-wedge-match-v1',
        physical_scope=dict(n=3,diary_wire=0,formation_wire=1,blank_wire=2,
            inaccessible_reference_qubits=0,formation_conditioned=True,all_DF_flags_retained=True,
            basis='physical H,A,B big endian',emission_order=[1,2,0],j=1,
            clock_pair=[1,2],same_history_and_flags_both_clocks=True),
        histories=histories,late_tail_control=late_control,ablation=ablation,
        summed_out_last_tail=dict(history_event_mass=str(F(4,15**8*8**8)),
            each_bad_cell_lower_bound=str(F(1,15**8*8**8)),weighted_TV_lower_bound=str(F(2,15**8*8**8))),
        parent_gravity_certificate=str(parent.relative_to(ROOT)),
        parent_gravity_sha256=hashlib.sha256(parent.read_bytes()).hexdigest(),
        scope=dict(conditional_match_is_unconditioned_source=False,equality_of_density_laws_for_all_flags=False,
            Gaussian_measure_or_continuum_computation=False,physical_evaporation_recognition=False,
            large_N_or_typicality_claim=False,old_model_entrypoints_run=False))
