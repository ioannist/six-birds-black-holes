"""Exact three-qubit monogamy certificates and original legal source controls."""
import sympy as sp
from .circuits import DenseState,initial_state
from .recovery import matrix,scalar


def bell():
    v=sp.Matrix([1,0,0,1]);return v*v.T/2


def partial(P,keep):
    rest=[q for q in range(3) if q not in keep]
    def at(x,z):return sum(((x>>j)&1)<<q for j,q in enumerate(keep))+sum(((z>>j)&1)<<q for j,q in enumerate(rest))
    return sp.Matrix(1<<len(keep),1<<len(keep),lambda i,j:sum(P[at(i,z),at(j,z)] for z in range(1<<len(rest))))


def spectral_certificate():
    P=sp.kronecker_product(bell(),sp.eye(2));Q=sp.kronecker_product(sp.eye(2),bell());S=P+Q
    E=sp.zeros(8)
    for col,idx,values in [(0,[0,3,6],[2,1,1]),(1,[7,1,4],[2,1,1]),
        (2,[0,3,6],[0,1,-1]),(3,[7,1,4],[0,1,-1]),(4,[0,3,6],[-1,1,1]),(5,[7,1,4],[-1,1,1]),(6,[2],[1]),(7,[5],[1])]:
        for i,v in zip(idx,values,strict=True):E[i,col]=v
    values=[sp.Rational(3,2)]*2+[sp.Rational(1,2)]*2+[0]*4
    inverse=sp.diag(sp.Rational(1,6),sp.Rational(1,6),sp.Rational(1,2),sp.Rational(1,2),sp.Rational(1,3),sp.Rational(1,3),1,1)*E.T
    gram=[0,0,sp.Rational(1,2),sp.Rational(1,2),sp.Rational(1,2),sp.Rational(1,2),sp.Rational(3,2),sp.Rational(3,2)]
    sharp=E[:,0]*E[:,0].T/6
    assert inverse*E==sp.eye(8) and E*sp.diag(*values)*inverse==S
    assert E*sp.diag(*gram)*E.T==sp.Rational(3,2)*sp.eye(8)-S
    coefficients=[]
    for i in range(2):
        for j in range(2):
            A=sp.zeros(2);A[i,j]=1;full=sp.kronecker_product(A,bell())
            coefficients.append(dict(row=i,column=j,opposite_overlap=scalar(sp.trace(P*full))))
    return dict(infall=matrix(P),exterior=matrix(Q),sum=matrix(S),eigenbasis=matrix(E),inverse=matrix(inverse),
        eigenvalues=[scalar(x) for x in values],gap_diagonal=[scalar(x) for x in gram],
        gap=matrix(sp.Rational(3,2)*sp.eye(8)-S),charpoly_coefficients=[scalar(x) for x in S.charpoly().all_coeffs()],
        sharp_density=matrix(sharp),sharp_overlap=scalar(sp.trace(S*sharp)),product_linear_coefficients=coefficients)


def schedule(gates,order):return [dict(gates=gates if t==0 else [],emitted=q) for t,q in enumerate(order)]


def original_sources():
    rows=[]
    for family in ['infall','exterior','phase']:
        for s in range(2):
            gates=[dict(name='h',wires=[0]),dict(name='cx',wires=[0,1])] if family!='exterior' else [dict(name='h',wires=[1]),dict(name='cx',wires=[1,2])]
            n,m,k=3,1 if family=='phase' else 3,0
            diary=s if family in ['phase','exterior'] else s<<2
            order=[1,2,0] if family=='phase' else [0,1,2]
            state=initial_state(DenseState,n=n,m=m,k=k,diary=diary)
            prep=state.density([2,1,0])
            for g in gates:state.gate(g['name'],*g['wires'])
            P=state.density([2,1,0]);a=partial(P,[2]);b=partial(P,[1]);ab=partial(P,[1,2]);bc=partial(P,[0,1])
            rows.append(dict(family=family,bit=s,spec=dict(n=n,m=m,k=k,diary=diary,schedule=schedule(gates,order)),
                matrix_order=[2,1,0],initial=matrix(prep),density=matrix(P),infall=matrix(ab),exterior=matrix(bc),
                a=matrix(a),b=matrix(b),infall_overlap=scalar(sp.trace(bell()*ab)),exterior_overlap=scalar(sp.trace(bell()*bc))))
    return rows


def phase_joint_records(rows):
    from .classical_adequacy import read_matrix
    X=sp.Matrix([[0,1],[1,0]]);I=sp.eye(2);out=[]
    for row in rows[-2:]:
        P=read_matrix(row['density']);branches=[];dephased=sp.zeros(8)
        for a in range(2):
            for b in range(2):
                E=sp.kronecker_product((I+(-1)**a*X)/2,(I+(-1)**b*X)/2,I)
                branch=E*P*E;prob=sp.trace(branch);dephased+=branch
                branches.append(dict(a=a,b=b,parity=a^b,operator=matrix(E),branch=matrix(branch),probability=scalar(prob)))
        out.append(dict(bit=row['bit'],branches=branches,
            left_probabilities=[scalar(sum(sp.trace(read_matrix(x['branch'])) for x in branches if x['a']==a)) for a in range(2)],
            right_probabilities=[scalar(sum(sp.trace(read_matrix(x['branch'])) for x in branches if x['b']==b)) for b in range(2)],
            parity_probabilities=[scalar(sum(sp.trace(read_matrix(x['branch'])) for x in branches if x['parity']==d)) for d in range(2)],
            unconditional_output=matrix(dephased),state_preserved=dephased==P))
    return out


def build_models():
    rows=original_sources()
    return dict(schema_version=1,convention=dict(basis='A high bit, B middle bit, C low bit',
        targets='adjacent AB and BC Bell projectors',source='original legal classical catalog preparations and finite H/CX schedules',
        quantum_scope='all normalized positive three-qubit densities in Lean; exact rational matrix certificate here',
        access_scope='single-patch marginal carriers; no universal bounded joint-record F37 exclusion'),
        spectrum=spectral_certificate(),sources=rows,phase_joint=phase_joint_records(rows),
        joint_costs=dict(measurement_rounds=1,total_instruction_depth=1,measured_wires=['A','B'],classical_parity_free=True))
