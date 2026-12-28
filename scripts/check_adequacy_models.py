#!/usr/bin/env python3
"""Independent signed-source Choi reconstruction and kernel-Gram Schur check."""
import hashlib
import json
import sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from check_coherent_models import (expected_specs,initial_sources,pauli_tensor,read_matrix,
    scalar,require,full_stabilizer_density,reduced,bell_target)


def choi_response(choi,P):
    d=P.rows;a=choi.rows//d
    return sp.Matrix(a,a,lambda i,j:sp.simplify(d*sum(P[r,s]*choi[r*a+i,s*a+j]
        for r in range(d) for s in range(d))))


def coordinates(P):
    require(P==P.conjugate().T,'Hermitian physical matrix')
    return sp.Matrix([sp.re(P[i,i]) for i in range(P.rows)]+
        [part(P[i,j])*sp.sqrt(2) for i in range(P.rows) for j in range(i+1,P.rows) for part in (sp.re,sp.im)])


def positive_definite(P):
    return P==P.conjugate().T and all(P[:i,:i].det()>0 for i in range(1,P.rows+1))


def check_fixture(data,spec,recovery):
    require(data['spec']==spec,'frozen physical adequacy source')
    n,m,k=spec['n'],spec['m'],spec['k'];d=1<<m;g=d*d-1
    labels=[(x,z) for x in range(d) for z in range(d) if x or z]
    require(data['logical_labels']==[list(p) for p in labels],'complete logical Hermitian basis')
    basis=[pauli_tensor(m,x,z)/sp.sqrt(d) for x,z in labels]
    tau=sp.diag(*[sp.Rational(i+1,d*(d+1)//2) for i in range(d)])
    require(read_matrix(data['logical_base'],d,d)==tau,'actual nonsymmetric logical base')
    require(positive_definite(tau) and len(set(tau.diagonal()))==d,'nondegenerate positive logical spectrum')
    margin=tau[0,0];epsilon=margin*sp.sqrt(d)/2
    require(scalar(data['logical_margin'])==margin and scalar(data['basis_path_epsilon'])==epsilon,'base margin and two-sided path scale')
    for P in basis:
        require(sp.trace(P)==0 and sp.trace(P*P)==1,'trace-zero HS basis normalization')
        for sign in (-1,1):require(positive_definite(tau+sign*epsilon*P),'honest two-sided density path')
    state,_,_=initial_sources(spec);active=list(range(n));radiation=[]
    require(len(data['clocks'])==n+1,'complete physical adequacy clock')
    for t,row in enumerate(data['clocks']):
        require(row['time']==t,'adequacy clock binding')
        rho=full_stabilizer_density(state);total=n+m+k;ref=list(range(n,n+m))
        full_choi=reduced(rho,list(range(n))+ref,total)
        physical=[choi_response(full_choi,P) for P in basis]
        require(len(row['physical_directions'])==g,'all physical directions')
        for raw,P in zip(row['physical_directions'],physical,strict=True):require(read_matrix(raw,1<<n,1<<n)==P,'physical direction from original signed Choi source')
        baseline=choi_response(full_choi,tau)
        require(read_matrix(row['physical_base'],1<<n,1<<n)==baseline and sp.trace(baseline)==1,'physical nondegenerate-family base')
        require(scalar(row['physical_support_margin'])==margin/(1<<k),'physical code-support margin')
        z=sp.Symbol('lambda')
        expected=z**((1<<n)-d*(1<<k))
        for weight in tau.diagonal():expected*= (z-weight/(1<<k))**(1<<k)
        require(sp.expand(baseline.charpoly(z).as_expr()-expected)==0,'actual physical base spectrum and support margin')
        C=sp.Matrix(g,g,lambda i,j:sp.simplify(sp.trace(physical[i]*physical[j])))
        require(read_matrix(row['audit_gram'],g,g)==C and positive_definite(C),'actual positive physical HS audit form')
        require(len(row['cuts'])==1<<len(active),'complete legal subset enumeration')
        for cell,original in zip(row['cuts'],recovery['clocks'][t]['cuts'],strict=True):
            require(cell['interior']==original['interior'] and cell['access']==original['access'],'original selected physical access')
            access=cell['access'];a=1<<len(access);ra=reduced(rho,access+ref,total)
            observed=[choi_response(ra,P) for P in basis]
            L=sp.Matrix.hstack(*[coordinates(P) for P in observed])
            require(read_matrix(cell['observation'],a*a,g)==L,'actual partial-trace Hermitian probe')
            require(cell['rank']==L.rank(),'actual probe rank')
            null=L.nullspace()
            if null:
                H=sp.Matrix.hstack(*null)
                Xi=(H*(H.T*C*H).inv()*H.T).applyfunc(sp.simplify)
            else:Xi=sp.zeros(g)
            require(read_matrix(cell['residual'],g,g)==Xi,'Schur residual from independent hidden-kernel Gram')
            r=len(null);rows=cell['repair_rows']
            require(cell['minimum_scalar_repair']==r,'minimum real scalar repair rank')
            require(type(rows) is list and len(rows)==r and len(set(rows))==r and all(type(i) is int and 0<=i<g for i in rows),'legal target residual row selection')
            R=Xi*C;added=R.extract(rows,list(range(g)))
            if r:require(read_matrix(cell['repair_probe'],r,g)==added,'actual selected residual rows')
            else:require(cell['repair_probe']==[],'zero-row scalar repair')
            require(L.col_join(added).rank()==g,'scalar repair gives exact physical linear adequacy')
            require(read_matrix(cell['repaired_residual'],g,g)==sp.zeros(g),'repaired residual is zero')
            require(type(cell['adequate']) is bool and cell['adequate']==(not null),'linear adequacy')
            require(cell['adequate']==original['decoupled'],'fixed primary cells: linear/coherent comparison')
            require(read_matrix(cell['base'],a,a)==choi_response(ra,tau),'selected nondegenerate-family base')
            if original['decoupled']:
                ops=[read_matrix(K,d,a) for K in original['channel']['kraus']]
                for P,Y in zip(basis,observed,strict=True):
                    returned=sum((K*Y*K.conjugate().T for K in ops),sp.zeros(d)).applyfunc(sp.simplify)
                    require(returned==P,'actual physical decoder returns every Hermitian direction')
        if t<n:
            step=spec['schedule'][t]
            for gate in step['gates']:state.gate(gate['name'],*gate['wires'])
            q=step['emitted'];active.remove(q);radiation.append(q)


def check_converse(c):
    require(c['name']=='uniform_I_I_Z' and c['weights']==['2/3','1/3'],'declared general CPTP mixture')
    Z=sp.diag(1,-1);B=bell_target(2);T=sp.kronecker_product(sp.eye(2),Z)
    phase=T*B*T;choi=(2*B+phase)/3
    require(read_matrix(c['choi'],4,4)==choi,'actual noisy-phase Choi state')
    require(phase[0,3]==scalar(c['phase_bell_offdiagonal'])==-sp.Rational(1,2),'distinct positive phase-Bell component')
    require(B[0,3]==scalar(c['target_bell_offdiagonal'])==sp.Rational(1,2),'Bell target phase control')
    basis=[pauli_tensor(1,x,z)/sp.sqrt(2) for x,z in [(1,0),(1,1),(0,1)]]
    L=sp.Matrix(3,3,lambda i,j:sp.trace(basis[i]*choi_response(choi,basis[j])))
    require(read_matrix(c['response'],3,3)==L,'actual noisy response')
    require(read_matrix(c['linear_inverse'],3,3)*L==sp.eye(3),'linear inverse exists')
    require(read_matrix(c['residual'],3,3)==sp.zeros(3) and not L.nullspace(),'zero linear residual')
    require(c['coherent_recovery'] is False,'separate no-physical-recovery control')
    # Lean proves the obstruction via positive Bell-mixture extremality. Here
    # verify its physical components and the nonpositive inverse explicitly.
    plus=sp.ones(2)/2
    inv_plus=sp.Matrix(2,2,lambda i,j:plus[i,j] if i==j else 3*plus[i,j])
    require(inv_plus.det()<0,'linear inverse is not a positive channel')


def check_degenerate(c):
    B=read_matrix(c['base'],2,2);H=read_matrix(c['direction'],2,2);s=scalar(c['step'])
    require(B==sp.diag(1,0) and H==sp.diag(1,-1),'actual rank-one base and trace-zero direction')
    require(scalar(c['support_margin'])==0 and s==sp.Rational(1,4),'degenerate zero full spectral margin')
    P=read_matrix(c['perturbed'],2,2)
    require(P==B+s*H and P[1,1]<0,'failed physical perturbation outside positive cone')


def check_payload(data):
    require(data['schema_version']==1,'physical adequacy schema')
    specs=expected_specs();old=json.loads((ROOT/'certificates/coherent_v1/models.json').read_text())
    require(len(data['fixtures'])==len(specs),'adequacy source coverage')
    for row,spec,prior in zip(data['fixtures'],specs,old['fixtures'],strict=True):check_fixture(row,spec,prior)
    check_converse(data['converse'])
    check_degenerate(data['degenerate_base'])
    return dict(fixtures=len(specs),subset_cells=sum(len(t['cuts']) for f in data['fixtures'] for t in f['clocks']))


def main():
    base=ROOT/'certificates/adequacy_v1';manifest=json.loads((base/'manifest.json').read_text())
    for group in ('sources','artifacts'):
        for n,h in manifest[group].items():require(hashlib.sha256((ROOT/n).read_bytes()).hexdigest()==h,'adequacy provenance hash')
    print('PASS exact physical-source/HS/null/Schur/base-point check:',json.dumps(check_payload(json.loads((base/'models.json').read_text())),sort_keys=True),flush=True)


if __name__=='__main__':main()
