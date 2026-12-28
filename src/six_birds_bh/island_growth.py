#!/usr/bin/env python3
"""Exact two-wire Clifford code-square producer (not an independent checker).

Basis order is |diary,formation>, integer index 2*diary+formation.
All amplitudes use Gaussian rationals plus explicit squared normalization.
No numerical floating-point, eigensolver, or imported scientific producer.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json

SCHEMA = 'P46-ISLAND-CODE-SQUARE-v1'
KEYS = {
    'top': {'schema','producer_sha256','source','uniform_decoder','corrupted_decoder','matrix_units','pauli_states','bell_reference_input','sectors','scope'},
    'source': {'basis_order','logical_qubits','formation_qubits','physical_qubits','gate_word','emission_schedule','raw_unitary','normalization_squared','raw_gram','normalized_unitarity','resources'},
    'schedule': {'clock_before','available_wires','gate_word','emitted_wire','clock_after'},
    'gate': {'gate','wires'},
    'resources': {'physical_input_qubits','physical_output_qubits','additional_ancilla_qubits','discarded_existing_qubits','gate_count','measurement_rounds','T_count'},
    'decoder': {'gate_word','raw_inverse','normalization_squared','raw_kraus','raw_kraus_gram_sum','normalized_completeness','resources'},
    'sector': {'formation_bit','append_isometry','raw_code_isometry','normalization_squared','raw_code_gram','normalized_isometry','raw_decoder_code_products','matrix_unit_returns','complex_phase_return','pauli_density_returns','reference_choi','first_radiation_collision','corrupted_decoder_control'},
    'unit_input': {'row','column','operator'},
    'state_input': {'name','density'},
    'unit_return': {'row','column','input','cut_square_returns','terminal_physical','decoded','identity_return'},
    'cut_return': {'clock','emitted_wires','direct_code_route','prepare_evolve_discard_route','equal'},
    'phase_return': {'input','terminal_physical','decoded','identity_return'},
    'state_return': {'name','input_density','terminal_physical_density','decoded_density','identity_return'},
    'choi': {'reference_qubits','reference_physical_density','decoded_reference_logical_density','decoded_bell_equal','reference_physical_trace','reference_physical_purity'},
    'collision': {'logical_inputs','terminal_physical_densities','first_radiation_densities','current_equal','terminal_physical_distinct','logical_Z_values','terminal_decoded_densities','terminal_target_return'},
    'corruption': {'logical_input','terminal_physical_density','actual_decoded_density','required_density','difference_actual_minus_required','actual_logical_Z','required_logical_Z','absolute_Z_defect','trace_distance','fails_return'},
    'scope': {'finite_source_and_schedule','decoder_uniform_over_formation_bit','all_four_complex_matrix_units','complex_phase_probe','six_pauli_eigenstate_densities','full_reference_choi_return','first_radiation_collision','actual_corrupted_decoder_failure','unknown_quantum_description_access','early_island_claim','Page_time_claim','geometric_claim','Lean_kernel_result_claim','independent_checker_claim'},
}


def closed(kind, **values):
    if set(values) != KEYS[kind]:
        raise ValueError(f'{kind} schema keys: {set(values)^KEYS[kind]}')
    return values


@dataclass(frozen=True)
class QI:
    re: F = F(0)
    im: F = F(0)
    def __post_init__(self):
        object.__setattr__(self, 're', F(self.re))
        object.__setattr__(self, 'im', F(self.im))
    def __add__(self, other):
        other = qi(other)
        return QI(self.re+other.re, self.im+other.im)
    __radd__ = __add__
    def __neg__(self): return QI(-self.re, -self.im)
    def __sub__(self, other): return self+-qi(other)
    def __mul__(self, other):
        other = qi(other)
        return QI(self.re*other.re-self.im*other.im, self.re*other.im+self.im*other.re)
    __rmul__ = __mul__
    def conj(self): return QI(self.re, -self.im)


def qi(value): return value if isinstance(value, QI) else QI(value)
ZERO, ONE, II = QI(), QI(1), QI(0, 1)


def need(condition, description):
    if not condition: raise ValueError(description)


def ident(n): return [[qi(int(i==j)) for j in range(n)] for i in range(n)]
def zero(r,c): return [[ZERO for _ in range(c)] for _ in range(r)]
def adjoint(a): return [[a[j][i].conj() for j in range(len(a))] for i in range(len(a[0]))]
def mul(a,b):
    need(len(a[0])==len(b), 'matrix product dimensions')
    return [[sum((x*y for x,y in zip(row,col,strict=True)),ZERO) for col in zip(*b)] for row in a]
def add(a,b):
    need(len(a)==len(b) and len(a[0])==len(b[0]), 'matrix sum dimensions')
    return [[x+y for x,y in zip(r,s,strict=True)] for r,s in zip(a,b,strict=True)]
def scale(c,a): return [[qi(c)*x for x in row] for row in a]
def sub(a,b): return add(a,scale(-1,b))
def kron(a,b): return [[x*y for x in ar for y in br] for ar in a for br in b]
def trace(a): return sum((a[i][i] for i in range(len(a))),ZERO)
def conjugate(raw,normalization_squared,a): return scale(normalization_squared,mul(mul(raw,a),adjoint(raw)))
def unit(r,c,n=2):
    a=zero(n,n);a[r][c]=ONE;return a

def encode(a):
    if isinstance(a,QI): return [str(a.re),str(a.im)]
    if isinstance(a,F): return str(a)
    if isinstance(a,list): return [encode(x) for x in a]
    if isinstance(a,tuple): return [encode(x) for x in a]
    if isinstance(a,dict): return {k:encode(v) for k,v in a.items()}
    return a


def gate(name,*wires): return closed('gate',gate=name,wires=list(wires))
# Fixed independently, before evaluation of any source or target state.
SOURCE_WORD = [gate('H',0),gate('CX',0,1)]
DECODER_WORD = [gate('CX',0,1),gate('H',0)]
CORRUPTED_WORD = [gate('CX',0,1),gate('H',0),gate('X',0)]


def raw_gate(g,n):
    need(set(g)==KEYS['gate'] and g['gate'] in ('H','CX','X'), 'closed Clifford gate grammar')
    op,wires=g['gate'],g['wires'];need(len(wires)==(2 if op=='CX' else 1), 'gate arity')
    need(len(set(wires))==len(wires) and all(type(w) is int and 0<=w<n for w in wires), 'actual gate support')
    m=zero(2**n,2**n)
    for col in range(2**n):
        bits=[(col>>(n-1-w))&1 for w in range(n)]
        if op=='H':
            for out in (0,1):
                b=bits.copy();b[wires[0]]=out;row=sum(x<<(n-1-w) for w,x in enumerate(b))
                m[row][col]=qi(-1 if bits[wires[0]]==out==1 else 1)
        else:
            b=bits.copy()
            if op=='X' or bits[wires[0]]: b[wires[-1]]^=1
            row=sum(x<<(n-1-w) for w,x in enumerate(b));m[row][col]=ONE
    return m,F(1,2) if op=='H' else F(1)


def compile_word(word,n):
    m=ident(2**n);normalization=F(1)
    for g in word:
        gm,gn=raw_gate(g,n);m=mul(gm,m);normalization*=gn
    need(scale(normalization,mul(adjoint(m),m))==ident(2**n),'word is actual normalized isometry')
    return m,normalization


def resources(word,input_qubits,output_qubits,discard):
    return closed('resources',physical_input_qubits=input_qubits,physical_output_qubits=output_qubits,
                  additional_ancilla_qubits=0,discarded_existing_qubits=discard,
                  gate_count=len(word),measurement_rounds=0,T_count=0)


def decoder(word):
    raw,norm=compile_word(word,2)
    kraus=[[[raw[2*d+b][i] for i in range(4)] for d in range(2)] for b in range(2)]
    gram=zero(4,4)
    for k in kraus:gram=add(gram,mul(adjoint(k),k))
    need(scale(norm,gram)==ident(4),'decoder exact total Kraus completeness')
    desc=closed('decoder',gate_word=word,raw_inverse=raw,normalization_squared=norm,
                raw_kraus=kraus,raw_kraus_gram_sum=gram,normalized_completeness=ident(4),
                resources=resources(word,2,1,1))
    return kraus,norm,desc


def apply_decoder(kraus,norm,a,reference=False):
    n=4 if reference else 2;out=zero(n,n)
    for k in kraus:
        op=kron(ident(2),k) if reference else k
        out=add(out,conjugate(op,norm,a))
    return out


def append(f):
    j=zero(4,2)
    for d in (0,1):j[2*d+f][d]=ONE
    return j


def retain_prefix(a,count):
    # At clock count, the first count physical wires have actually emitted.
    need(count in (0,1,2),'declared finite clock')
    dim=2**count;rest=2**(2-count)
    return [[sum((a[i*rest+r][j*rest+r] for r in range(rest)),ZERO) for j in range(dim)] for i in range(dim)]


def assert_pure_density(a,description):
    need(a==adjoint(a),description+' Hermitian')
    need(trace(a)==ONE and mul(a,a)==a,description+' trace-one Hermitian projector (PSD certificate)')


def logical_z(a): return (a[0][0]-a[1][1]).re


def pauli_states():
    return [
        {'name':'Z+','density':unit(0,0)}, {'name':'Z-','density':unit(1,1)},
        {'name':'X+','density':scale(F(1,2),[[ONE,ONE],[ONE,ONE]])},
        {'name':'X-','density':scale(F(1,2),[[ONE,qi(-1)],[qi(-1),ONE]])},
        {'name':'Y+','density':scale(F(1,2),[[ONE,-II],[II,ONE]])},
        {'name':'Y-','density':scale(F(1,2),[[ONE,II],[-II,ONE]])},
    ]


def build():
    u,un=compile_word(SOURCE_WORD,2);ks,kn,dsc=decoder(DECODER_WORD);bad,bn,badsc=decoder(CORRUPTED_WORD)
    need(dsc['raw_inverse']==adjoint(u),'independently declared decoder is actual unitary inverse')
    need(un==kn==bn==F(1,2),'one actual H normalization per word')
    schedule=[closed('schedule',clock_before=0,available_wires=[0,1],gate_word=SOURCE_WORD,emitted_wire=0,clock_after=1),
              closed('schedule',clock_before=1,available_wires=[1],gate_word=[],emitted_wire=1,clock_after=2)]
    for stage in schedule:
        need(all(set(g['wires'])<=set(stage['available_wires']) for g in stage['gate_word']),'legal source gate support at emission round')
        need(stage['emitted_wire'] in stage['available_wires'],'actual emitted wire')
    source=closed('source',basis_order=['00','01','10','11'],logical_qubits=1,formation_qubits=1,physical_qubits=2,
                  gate_word=SOURCE_WORD,emission_schedule=schedule,raw_unitary=u,normalization_squared=un,
                  raw_gram=mul(adjoint(u),u),normalized_unitarity=ident(4),resources=resources(SOURCE_WORD,2,2,0))
    units=[closed('unit_input',row=i,column=j,operator=unit(i,j)) for i,j in product((0,1),repeat=2)]
    states=[closed('state_input',**state) for state in pauli_states()]
    for x in states:assert_pure_density(x['density'],'logical '+x['name'])
    bell=scale(F(1,2),[[ONE if i in (0,3) and j in (0,3) else ZERO for j in range(4)] for i in range(4)])
    assert_pure_density(bell,'reference/logical Bell input')
    sectors=[]
    for f in (0,1):
        j=append(f);w=mul(u,j)
        need(scale(un,mul(adjoint(w),w))==ident(2),'actual W_f dagger W_f=I')
        products=[mul(k,w) for k in ks]
        need(products==[scale(2 if b==f else 0,ident(2)) for b in (0,1)],'actual decoder/code products earn uniform all-complex return')
        unit_returns=[]
        for entry in units:
            p=entry['operator'];physical=conjugate(w,un,p);decoded=apply_decoder(ks,kn,physical)
            need(decoded==p,'all four actual complex matrix-unit responses')
            cuts=[]
            for clock in (0,1,2):
                evolve=ident(4) if clock==0 else u;en=F(1) if clock==0 else un
                direct=retain_prefix(conjugate(mul(evolve,j),en,p),clock)
                prepared=conjugate(j,F(1),p)
                alternate=retain_prefix(conjugate(evolve,en,prepared),clock)
                need(direct==alternate,'actual prepare/evolve/discard code square at every finite clock')
                cuts.append(closed('cut_return',clock=clock,emitted_wires=list(range(clock)),direct_code_route=direct,
                                   prepare_evolve_discard_route=alternate,equal=True))
            unit_returns.append(closed('unit_return',row=entry['row'],column=entry['column'],input=p,
                                       cut_square_returns=cuts,terminal_physical=physical,decoded=decoded,identity_return=True))
        phase=scale(II,unit(0,1));phasephysical=conjugate(w,un,phase);phaseout=apply_decoder(ks,kn,phasephysical)
        need(phaseout==phase,'actual complex phase response, not merely real populations')
        phase_record=closed('phase_return',input=phase,terminal_physical=phasephysical,decoded=phaseout,identity_return=True)
        state_returns=[]
        for entry in states:
            p=entry['density'];physical=conjugate(w,un,p);decoded=apply_decoder(ks,kn,physical)
            assert_pure_density(physical,'encoded '+entry['name']);need(decoded==p,'six actual Pauli state returns')
            state_returns.append(closed('state_return',name=entry['name'],input_density=p,terminal_physical_density=physical,
                                        decoded_density=decoded,identity_return=True))
        rw=kron(ident(2),w);choi=conjugate(rw,un,bell);outchoi=apply_decoder(ks,kn,choi,reference=True)
        assert_pure_density(choi,'full reference/physical Choi');need(outchoi==bell,'decoded full reference/logical Bell')
        choirecord=closed('choi',reference_qubits=1,reference_physical_density=choi,decoded_reference_logical_density=outchoi,
                          decoded_bell_equal=True,reference_physical_trace=trace(choi),reference_physical_purity=trace(mul(choi,choi)))
        logical=[unit(0,0),unit(1,1)];physical=[conjugate(w,un,p) for p in logical]
        current=[retain_prefix(p,1) for p in physical];decoded=[apply_decoder(ks,kn,p) for p in physical]
        need(current[0]==current[1]==scale(F(1,2),ident(2)),'actual first-radiation diary collision')
        need(physical[0]!=physical[1] and decoded==logical,'actual terminal separation and target return')
        collision=closed('collision',logical_inputs=logical,terminal_physical_densities=physical,first_radiation_densities=current,
                         current_equal=True,terminal_physical_distinct=True,logical_Z_values=list(map(logical_z,logical)),
                         terminal_decoded_densities=decoded,terminal_target_return=True)
        required=logical[0];actual=apply_decoder(bad,bn,physical[0]);diff=sub(actual,required)
        need(actual==logical[1] and actual!=required,'actual X-corrupted decoder defect at logical0')
        need(logical_z(required)==1 and logical_z(actual)==-1,'corrupted physical decoder logical-Z defect')
        need(all(diff[i][j]==ZERO for i in range(2) for j in range(2) if i!=j),'actual corruption difference diagonal')
        distance=sum(abs(diff[i][i].re) for i in range(2))/2
        zdefect=abs(logical_z(actual)-logical_z(required))
        need(distance==1 and zdefect==2,'actual diagonal trace-distance and Z-defect computation')
        corruption=closed('corruption',logical_input=required,terminal_physical_density=physical[0],actual_decoded_density=actual,
                          required_density=required,difference_actual_minus_required=diff,actual_logical_Z=logical_z(actual),
                          required_logical_Z=logical_z(required),absolute_Z_defect=zdefect,trace_distance=distance,fails_return=True)
        sectors.append(closed('sector',formation_bit=f,append_isometry=j,raw_code_isometry=w,normalization_squared=un,
                              raw_code_gram=mul(adjoint(w),w),normalized_isometry=ident(2),raw_decoder_code_products=products,
                              matrix_unit_returns=unit_returns,complex_phase_return=phase_record,pauli_density_returns=state_returns,
                              reference_choi=choirecord,first_radiation_collision=collision,corrupted_decoder_control=corruption))
    scope=closed('scope',finite_source_and_schedule=True,decoder_uniform_over_formation_bit=True,all_four_complex_matrix_units=True,
                 complex_phase_probe=True,six_pauli_eigenstate_densities=True,full_reference_choi_return=True,
                 first_radiation_collision=True,actual_corrupted_decoder_failure=True,unknown_quantum_description_access=False,
                 early_island_claim=False,Page_time_claim=False,geometric_claim=False,Lean_kernel_result_claim=False,independent_checker_claim=False)
    return encode(closed('top',schema=SCHEMA,producer_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),source=source,
                         uniform_decoder=dsc,corrupted_decoder=badsc,matrix_units=units,pauli_states=states,
                         bell_reference_input=bell,sectors=sectors,scope=scope))
