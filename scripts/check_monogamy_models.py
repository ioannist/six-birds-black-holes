#!/usr/bin/env python3
"""Independent exact projector entries, signed original sources and joint records."""
import hashlib,json,sys
from pathlib import Path
from itertools import product
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import require,read_matrix,scalar,StabilizerState,full_stabilizer_density,reduced


def bell():return sp.Matrix(4,4,lambda i,j:sp.Rational(1,2) if i in [0,3] and j in [0,3] else 0)

def projectors():
    def triple(i):return i>>2,(i>>1)&1,i&1
    def entry(i,j,side):
        a,b,c=triple(i);d,e,f=triple(j)
        return sp.Rational(1,2) if (a==b and d==e and c==f if side==0 else a==d and b==c and e==f) else 0
    return [sp.Matrix(8,8,lambda i,j:entry(i,j,k)) for k in range(2)]


def check_spectrum(row):
    P,Q=projectors();S=P+Q
    for key,A in [('infall',P),('exterior',Q),('sum',S)]:require(read_matrix(row[key],8,8)==A,'actual adjacent Bell projector '+key)
    for projection in (P, Q):
        require(projection.H == projection and projection**2 == projection,
                'selfadjoint idempotence of each physical Bell projector')
    # The squared operator norm of PQ is the largest eigenvalue of (PQ)*PQ.
    product_gram = (P * Q).H * (P * Q)
    require(product_gram == Q * P * Q == Q / 4, 'actual adjacent Bell compression')
    require(product_gram.eigenvals() == {sp.Rational(1, 4): 2, sp.Integer(0): 6},
            'squared singular values of the physical projector product')
    values=[sp.Rational(3,2)]*2+[sp.Rational(1,2)]*2+[0]*4
    require([scalar(x) for x in row['eigenvalues']]==values,'all eight eigenvalues and multiplicities')
    E=read_matrix(row['eigenbasis'],8,8);V=read_matrix(row['inverse'],8,8)
    require(V*E==E*V==sp.eye(8) and S*E==E*sp.diag(*values),'invertible exact eigenbasis of the actual operator')
    require(E*sp.diag(*values)*V==S,'actual diagonalization, not only a polynomial table')
    require([scalar(x) for x in row['charpoly_coefficients']]==S.charpoly().all_coeffs(),'complete actual characteristic polynomial')
    gram=[scalar(x) for x in row['gap_diagonal']]
    require(len(gram)==8 and all(x>=0 for x in gram),'nonnegative exact Gram weights')
    gap=sp.Rational(3,2)*sp.eye(8)-S
    require(read_matrix(row['gap'],8,8)==gap==E*sp.diag(*gram)*E.conjugate().T,'universal PSD gap certificate')
    sharp=read_matrix(row['sharp_density'],8,8)
    require(sharp==E[:,0]*E[:,0].conjugate().T/(E[:,0].conjugate().T*E[:,0])[0],'actual positive pure maximizer')
    require(sp.trace(sharp)==1 and scalar(row['sharp_overlap'])==sp.trace(S*sharp)==sp.Rational(3,2),'sharp bound attained on a normalized density')
    require(len(row['product_linear_coefficients'])==4,'all symbolic one-qubit matrix coefficients')
    for row,(i,j) in zip(row['product_linear_coefficients'],product(range(2),repeat=2),strict=True):
        require((row['row'],row['column'])==(i,j),'linear coefficient source coordinate')
        A=sp.zeros(2);A[i,j]=1
        # Direct index contraction, independent of the producer tensor.
        full=sp.Matrix(8,8,lambda a,b:A[a>>2,b>>2]*bell()[a&3,b&3])
        expected=sp.Rational(1,4) if i==j else 0
        require(scalar(row['opposite_overlap'])==sp.trace(P*full)==expected,'opposite overlap equals one quarter of trace for every operator')


def source_spec(family,s):
    gates=[dict(name='h',wires=[0]),dict(name='cx',wires=[0,1])] if family!='exterior' else [dict(name='h',wires=[1]),dict(name='cx',wires=[1,2])]
    return dict(n=3,m=1 if family=='phase' else 3,k=0,diary=s if family!='infall' else s<<2,
        schedule=[dict(gates=gates if t==0 else [],emitted=q) for t,q in enumerate([1,2,0] if family=='phase' else [0,1,2])])


def check_sources(rows):
    expected=list(product(['infall','exterior','phase'],range(2)));require(len(rows)==6,'six original legal sources')
    out={}
    for row,(family,s) in zip(rows,expected,strict=True):
        spec=source_spec(family,s)
        require(row['family']==family and row['bit']==s and row['spec']==spec and row['matrix_order']==[2,1,0],'fixed original source and physical coordinate chart')
        state=StabilizerState(3)
        for q in range(spec['m']):
            if (spec['diary']>>q)&1:state.gate('x',q)
        initial=reduced(full_stabilizer_density(state),[2,1,0],3)
        require(read_matrix(row['initial'],8,8)==initial,'original normalized catalog preparation')
        active=set(range(3))
        for step in spec['schedule']:
            for g in step['gates']:
                require(set(g['wires'])<=active,'preparation acts only on active physical wires')
                state.gate(g['name'],*g['wires'])
            require(step['emitted'] in active,'legal actual emission');active.remove(step['emitted'])
        P=reduced(full_stabilizer_density(state),[2,1,0],3)
        require(read_matrix(row['density'],8,8)==P,'actual original evolved signed source')
        AB=reduced(P,[1,2],3);BC=reduced(P,[0,1],3)
        for key,A in [('infall',AB),('exterior',BC),('a',reduced(P,[2],3)),('b',reduced(P,[1],3))]:
            require(read_matrix(row[key],A.rows,A.cols)==A,'actual source partial trace '+key)
        require(scalar(row['infall_overlap'])==sp.trace(bell()*AB) and scalar(row['exterior_overlap'])==sp.trace(bell()*BC),'actual marginal Bell readouts')
        require(sp.trace(P)==sp.trace(P*P)==1,'actual pure normalized source')
        out[family,s]=(P,AB,BC)
    require(out['infall',0][1]==out['infall',1][1]==bell() and out['infall',0][2]!=out['infall',1][2],'original infall-patch fiber split')
    require(out['exterior',0][2]==out['exterior',1][2]==bell() and out['exterior',0][1]!=out['exterior',1][1],'original exterior-patch fiber split')
    for family in ['infall','exterior']:
        opposite=2 if family=='infall' else 1
        require(all(sp.trace(bell()*out[family,s][opposite])==sp.Rational(1,4) for s in range(2)),'opposite scalar is constant although full marginals split')
    require(out['phase',0][2]==out['phase',1][2],'fixed-schedule phase bit hidden from the whole exterior density')
    require([sp.trace(bell()*out['phase',s][1]) for s in range(2)]==[1,0],'actual interior/exterior-pair readout separates the phase bit')
    return out


def check_joint(rows,sources,costs):
    require(costs==dict(measurement_rounds=1,total_instruction_depth=1,measured_wires=['A','B'],classical_parity_free=True),'one simultaneous disjoint local X round and free parity processing')
    require(len(rows)==2,'both original phase sources')
    for row,s in zip(rows,range(2),strict=True):
        require(row['bit']==s and len(row['branches'])==4,'full two-instrument history, no postselection')
        P=sources['phase',s][0];probs={};total=sp.zeros(8);complete=sp.zeros(8)
        for branch,(a,b) in zip(row['branches'],product(range(2),repeat=2),strict=True):
            def local(x,y,o):return sp.Rational(1,2) if x==y else (-1)**o*sp.Rational(1,2)
            E=sp.Matrix(8,8,lambda i,j:local(i>>2,j>>2,a)*local((i>>1)&1,(j>>1)&1,b) if i%2==j%2 else 0)
            B=E*P*E.conjugate().T;p=sp.trace(B)
            require((branch['a'],branch['b'],branch['parity'])==(a,b,a^b),'actual retained joint outcomes and free readout')
            require(read_matrix(branch['operator'],8,8)==E and read_matrix(branch['branch'],8,8)==B,'compatible actual local product instrument and branch')
            require(scalar(branch['probability'])==p== (sp.Rational(1,2) if a^b==s else 0),'exact joint phase law')
            probs[a,b]=p;total+=B;complete+=E.conjugate().T*E
        require(complete==sp.eye(8) and sum(probs.values())==1,'complete unconditionally normalized joint instrument')
        require([scalar(x) for x in row['left_probabilities']]==[sum(probs[a,b] for b in range(2)) for a in range(2)]==[sp.Rational(1,2)]*2,'first record alone hides the diary')
        require([scalar(x) for x in row['right_probabilities']]==[sum(probs[a,b] for a in range(2)) for b in range(2)]==[sp.Rational(1,2)]*2,'second record alone hides the diary')
        require([scalar(x) for x in row['parity_probabilities']]==[sum(v for (a,b),v in probs.items() if a^b==d) for d in range(2)]==[int(d==s) for d in range(2)],'joint record returns the original phase bit')
        require(read_matrix(row['unconditional_output'],8,8)==total and row['state_preserved'] is False and total!=P,'classical joint readout does not preserve the quantum source')


def check_payload(data):
    require(data['schema_version']==1,'monogamy certificate schema')
    require(data['convention']==dict(basis='A high bit, B middle bit, C low bit',targets='adjacent AB and BC Bell projectors',
        source='original legal classical catalog preparations and finite H/CX schedules',
        quantum_scope='all normalized positive three-qubit densities in Lean; exact rational matrix certificate here',
        access_scope='single-patch marginal carriers; no universal bounded joint-record F37 exclusion'),'explicit physical and class scopes')
    check_spectrum(data['spectrum']);sources=check_sources(data['sources']);check_joint(data['phase_joint'],sources,data['joint_costs'])
    return dict(eigenvalues=8,distinct_eigenvalues=3,gap_rank=6,sharp_bound='3/2',product_linear_coefficients=4,
        original_sources=6,original_single_patch_split_pairs=2,fixed_schedule_phase_sources=2,compatible_joint_branches=8,
        exact_opposite_overlap='1/4',quantum_reference_channel_bridge='Lean general theorem',universal_budgeted_f37_complete=False)


def main():
    base=ROOT/'certificates/monogamy_v1';m=json.loads((base/'manifest.json').read_text())
    for group in ['sources','artifacts']:
        for name,h in m[group].items():require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,'monogamy provenance')
    print('PASS independent Bell-spectrum/Gram/signed-source/joint-leakage check:',json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)
if __name__=='__main__':main()
