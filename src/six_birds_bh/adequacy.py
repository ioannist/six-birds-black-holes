"""Physical encoded HS directions and Schur residuals, with exact matrices."""
from itertools import combinations
import sympy as sp
from .circuits import DenseState
from .coherent import specs,logical_pauli,bell_matrix
from .recovery import matrix,scalar


def reduce_operator(P,wires,n):
    rest=[q for q in range(n) if q not in wires]
    def index(a,b):
        return sum(((a>>j)&1)<<q for j,q in enumerate(wires))+sum(((b>>j)&1)<<q for j,q in enumerate(rest))
    return sp.Matrix(1<<len(wires),1<<len(wires),lambda a,b:
        sum(P[index(a,e),index(b,e)] for e in range(1<<len(rest))))


def hs_coordinates(P):
    if P!=P.conjugate().T:raise ValueError('non-Hermitian direction')
    return sp.Matrix([P[i,i] for i in range(P.rows)]+
        [sp.sqrt(2)*part(P[i,j]) for i in range(P.rows) for j in range(i+1,P.rows) for part in (sp.re,sp.im)])


def physical_unitary(n,gates):
    cols=[]
    for a in range(1<<n):
        state=DenseState(n);state.vector=[sp.Integer(i==a) for i in range(1<<n)]
        for g in gates:state.gate(g['name'],*g['wires'])
        cols.append(sp.Matrix(state.vector))
    return sp.Matrix.hstack(*cols)


def build_fixture(spec):
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m;dimension=d*d-1
    labels=[(x,z) for x in range(d) for z in range(d) if x or z]
    logical=[logical_pauli(m,x,z)/sp.sqrt(d) for x,z in labels]
    tau=sp.diag(*[sp.Rational(i+1,d*(d+1)//2) for i in range(d)])
    margin=tau[0,0];epsilon=margin*sp.sqrt(d)/2
    def prepare(P):
        return sp.Matrix(1<<n,1<<n,lambda a,b:
            P[a&(d-1),b&(d-1)]/(1<<k) if a>>m==b>>m and a>>(m+k)==0 else 0)
    active=list(range(n));radiation=[];gates=[];clocks=[]
    for t in range(n+1):
        U=physical_unitary(n,gates)
        if U.conjugate().T*U!=sp.eye(1<<n):raise AssertionError('physical word not unitary')
        encode=lambda P:(U*prepare(P)*U.conjugate().T).applyfunc(sp.simplify)
        physical=[encode(P) for P in logical]
        V=sp.Matrix.hstack(*[hs_coordinates(P) for P in physical]);C=(V.T*V).applyfunc(sp.simplify)
        if C.det()==0:raise AssertionError('noninjective full physical encoding')
        invroot=C.inv().cholesky();cuts=[]
        for size in range(len(active)+1):
            for I in combinations(active,size):
                access=sorted(set(radiation)|set(I));selected=[reduce_operator(P,access,n) for P in physical]
                L=sp.Matrix.hstack(*[hs_coordinates(P) for P in selected]);W=L*invroot
                Wplus=W.pinv();Xi=(invroot*(sp.eye(dimension)-Wplus*W)*invroot.T).applyfunc(sp.simplify)
                R=(Xi*C).applyfunc(sp.simplify);rows=list(R.T.rref()[1]);added=R.extract(rows,list(range(dimension)))
                if L.col_join(added).rank()!=dimension:raise AssertionError('incomplete scalar repair')
                cuts.append(dict(minimum_scalar_repair=len(rows),repair_rows=rows,repair_probe=matrix(added),
                    repaired_residual=matrix(sp.zeros(dimension)),interior=list(I),access=access,observation=matrix(L),rank=L.rank(),
                    residual=matrix(Xi),adequate=Xi==sp.zeros(dimension),base=matrix(reduce_operator(encode(tau),access,n))))
        clocks.append(dict(time=t,physical_support_margin=scalar(margin/(1<<k)),physical_base=matrix(encode(tau)),physical_directions=[matrix(P) for P in physical],
            audit_gram=matrix(C),cuts=cuts))
        if t<n:
            step=spec['schedule'][t];gates+=step['gates'];q=step['emitted'];active.remove(q);radiation.append(q)
    return dict(spec=spec,logical_labels=[list(p) for p in labels],logical_base=matrix(tau),
        logical_margin=scalar(margin),basis_path_epsilon=scalar(epsilon),clocks=clocks)


def converse_control():
    Z=sp.diag(1,-1);B=bell_matrix(2);T=sp.kronecker_product(sp.eye(2),Z)
    choi=(2*B+T*B*T)/3
    return dict(name='uniform_I_I_Z',scope='General CPTP control; not a primary Clifford evaporation schedule.',
        weights=['2/3','1/3'],choi=matrix(choi),response=matrix(sp.diag(sp.Rational(1,3),sp.Rational(1,3),1)),
        linear_inverse=matrix(sp.diag(3,3,1)),residual=matrix(sp.zeros(3)),coherent_recovery=False,
        phase_bell_offdiagonal=scalar(-sp.Rational(1,2)),target_bell_offdiagonal=scalar(sp.Rational(1,2)))


def build_models():
    return dict(schema_version=1,scope='Original physical prepare/evolve/discard logical response, actual HS image metric and exact Schur residuals on fixed source circuits; nonsymmetric positive logical bases and two-sided Pauli direction paths. Primary converse tested only on these cells; separate general CPTP converse obstruction. No resource/depth or gravitational claim.',
        fixtures=[build_fixture(s) for s in specs()],converse=converse_control(),
        degenerate_base=dict(base=matrix(sp.diag(1,0)),support_margin=scalar(0),
            direction=matrix(sp.diag(1,-1)),step=scalar(sp.Rational(1,4)),perturbed=matrix(sp.diag(sp.Rational(5,4),-sp.Rational(1,4)))))
