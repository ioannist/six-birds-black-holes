#!/usr/bin/env python3
"""Independent exact EF metric/source/clock checker; no producer imports."""
import argparse
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json

ROOT=Path(__file__).resolve().parents[1]


def need(ok,message):
    if not ok:
        raise ValueError(message)


def rational(value):
    need(isinstance(value,str),'rational string')
    x=F(value);need(str(x)==value,'canonical rational')
    return x


def array(value,depth):
    if depth==0: return rational(value)
    need(isinstance(value,list) and len(value)==4,'tensor shape')
    return [array(v,depth-1) for v in value]


def zero():
    return [[F(0)]*4 for _ in range(4)]


def identity():
    return [[F(i==j) for j in range(4)] for i in range(4)]


def product(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def transpose(a):
    return list(map(list,zip(*a)))


def invert(a):
    rows=[list(row)+unit for row,unit in zip(a,identity())]
    for col in range(4):
        pivot=next((j for j in range(col,4) if rows[j][col]),None)
        need(pivot is not None,'nondegenerate matrix')
        rows[col],rows[pivot]=rows[pivot],rows[col]
        divisor=rows[col][col];rows[col]=[x/divisor for x in rows[col]]
        for j in range(4):
            if j!=col:
                factor=rows[j][col]
                rows[j]=[x-factor*y for x,y in zip(rows[j],rows[col])]
    need([row[:4] for row in rows]==identity(),'exact inverse elimination')
    return [row[4:] for row in rows]


def geometry(m,r,s,c):
    g=zero();g[0][0]=2*m/r-1;g[0][1]=g[1][0]=F(1)
    g[2][2]=r*r;g[3][3]=r*r*s*s
    inv=invert(g)
    # Differentiate the ORIGINAL coefficients directly, independently of
    # producer jets. d(sin theta)/dtheta=cos theta at the declared angle.
    dg=[zero() for _ in range(4)]
    dg[1][0][0]=-2*m/(r*r);dg[1][2][2]=2*r;dg[1][3][3]=2*r*s*s
    dg[2][3][3]=2*r*r*s*c
    connection=[[[sum(inv[a][d]*(dg[b][d][cc]+dg[cc][d][b]-dg[d][b][cc]) for d in range(4))/2
                  for cc in range(4)] for b in range(4)] for a in range(4)]
    f=1-2*m/r;frame=zero()
    frame[0][0]=frame[0][1]=F(1);frame[1][0]=(f-1)/2;frame[1][1]=(f+1)/2
    frame[2][2]=1/r;frame[3][3]=1/(r*s)
    return g,inv,dg,connection,frame


def check_geometry(record,expected):
    name,m,r,s,c,k=expected
    need(record['name']==name,'geometric record identity')
    need([rational(record[key]) for key in ['M','r','sin','cos','kappa']]==[m,r,s,c,k],
         'actual geometric source parameters')
    need(m>0 and r>0 and s>0 and s*s+c*c==1 and k>0,'regular exact angle/domain')
    g,inv,dg,connection,frame=geometry(m,r,s,c)
    for key,expected_value,depth in [('metric',g,2),('inverse',inv,2),('derivatives',dg,3),
            ('frame',frame,2),('inverse_frame',invert(frame),2),('connection',connection,3)]:
        need(array(record[key],depth)==expected_value,'actual '+key)
    need(product(g,inv)==product(inv,g)==identity(),'metric inverse identities')
    eta=identity();eta[0][0]=-1
    need(product(product(transpose(frame),g),frame)==eta,'actual Lorentz frame/signature')
    for b in range(4):
        for a in range(4):
            for cc in range(4):
                need(connection[a][b][cc]==connection[a][cc][b],'torsion-free connection')
                need(dg[b][a][cc]==sum(connection[d][b][a]*g[d][cc]+connection[d][b][cc]*g[a][d]
                                       for d in range(4)),'actual metric compatibility')
    v=[F(0),-k,F(0),F(0)]
    need(array(record['tangent'],1)==v,'actual affine tangent')
    acc=[sum(connection[a][b][cc]*v[b]*v[cc] for b in range(4) for cc in range(4)) for a in range(4)]
    need(array(record['covariant_acceleration'],1)==acc==[0]*4,'actual affine geodesic equation')
    null=sum(v[a]*g[a][b]*v[b] for a in range(4) for b in range(4))
    energy=-sum(g[0][b]*v[b] for b in range(4))
    need(rational(record['null_value'])==null==0,'actual null tangent')
    need(rational(record['killing_normalization'])==energy==k,'Killing normalization')
    return dict(metric=g,inverse=inv,frame=frame,connection=connection)


def audit(data, *, public=False):
    contract=json.loads((ROOT/'bridges/singularity/calibration/CONTRACT.json').read_text())
    protocol=contract['frozen_exact_model_protocol']
    need(data['schema']=='bh-spacetime-calibration-v1' and data['scope']=='declared_stationary_symbolic_sampler','scope')
    need(data['parent_evidence']==contract['parent_evidence'],'frozen accepted parent evidence')
    if not public:
        for item in data['parent_evidence']:
            need(hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest()==item['sha256'],'accepted parent identity')
    need(len(data['experiments'])==len(protocol['experiments'])==3,'experiment coverage')
    expected_metrics=[];states=0;squares=0;steps=0;live=0;cases={}
    for case,spec in zip(data['experiments'],protocol['experiments']):
        need(all(case[key]==value for key,value in spec.items()),'frozen experiment')
        m,r0,delta,k,v0,phi0,s,c=[rational(case[key]) for key in ['M','r0','delta','kappa','v0','phi0','sin','cos']]
        need(min(m,r0,delta,k)>0 and r0<2*m,'independent trapped experiment')
        known_angles={'pi/2':(F(1),F(0)),'arcsin(3/5)':(F(3,5),F(4,5))}
        need(known_angles.get(case['angle'])==(s,c),'actual finite angle description/jet')
        ratio=r0/delta;n=(ratio.numerator+ratio.denominator-1)//ratio.denominator
        need(case['cell_count']==n and type(case['cell_count']) is int,'spatial cell count')
        need(n>=1 and (n-1)*delta<r0<=n*delta,'independent positive spatial cells')
        for j in range(n): expected_metrics.append((f"{case['name']}:{j}",m,r0-j*delta,s,c,k))
        def payload(cursor):
            return f"{case['name']}:{cursor}" if r0-cursor*delta>0 else None
        def encode(cursor,receipt):
            return [max(n-cursor,0),int(receipt)]
        def lens(state):
            return payload(n-state[0]) if state[0]>0 and state[1]>0 else None
        def h9(state):
            budget,receipt=state
            chosen=budget>0
            return [max(budget-1,0),1 if chosen else max(receipt-1,0)]
        need(len(case['states'])==n+2,'actual trajectory coverage through first absence/receipt expiry')
        cursor,receipt=0,True;actual_state=[n,1]
        for j,row in enumerate(case['states']):
            need(row['round']==j and row['cursor']==cursor and row['receipt'] is receipt,'source trajectory')
            need(row['op_state']==actual_state==encode(cursor,receipt),'actual H9/source encoding')
            source_current=payload(cursor) if receipt else None;state_current=lens(actual_state)
            need(row['source_current']==source_current==row['state_current']==state_current,'full source/current lens return')
            if source_current is not None:
                time=rational(row['affine_time']);radius=rational(row['source_radius'])
                need(time==j*delta/k and radius==r0-j*delta==r0-k*time>0,'actual metric-derived affine clock')
                need(radius<2*m and 0<=time,'actual trapped source point')
                live+=1
            else:
                need(row['affine_time'] is None and row['source_radius'] is None,'no physical event after endpoint')
            if j<n+1: steps+=1
            old_cursor=cursor;cursor+=1;receipt=r0-old_cursor*delta>0
            actual_state=h9(actual_state);states+=1
        need(len(case['encoding_squares'])==2*(n+2),'encoding square coverage')
        for row,(cursor,receipt) in zip(case['encoding_squares'],
                [(j,flag) for j in range(n+2) for flag in [False,True]]):
            need(row['cursor']==cursor and row['receipt'] is receipt,'square source state')
            encoded=encode(cursor,receipt);nxt=encode(cursor+1,r0-cursor*delta>0)
            need(row['encoded']==encoded and row['encoded_next']==nxt==row['h9_next']==h9(encoded),
                 'actual source/operational step square')
            need(row['source_current']==(payload(cursor) if receipt else None)
                 ==row['state_current']==lens(encoded),'every-state lens square')
            squares+=1
        cases[case['name']]=dict(spec=spec,M=m,r0=r0,delta=delta,kappa=k,n=n,sin=s,cos=c)
    for spec in protocol['diagnostic_points']:
        expected_metrics.append((spec['name'],*(rational(spec[key]) for key in ['M','r','sin','cos','kappa'])))
    need(len(data['metric_records'])==len(expected_metrics),'full metric coverage')
    metrics={}
    for row,params in zip(data['metric_records'],expected_metrics):
        need(row['name'] not in metrics,'unique metric payload')
        metrics[row['name']]=check_geometry(row,params)
    need(set(metrics)=={v[0] for v in expected_metrics},'all payload references resolved')
    controls=data['controls']
    names=['wrong_clock','receipt_is_not_current_point','radius_does_not_fix_mass_metric',
           'radius_does_not_fix_angle_metric','nonaffine_null_reparametrization',
           'horizon_chart','angular_pole','deleted_acquisition']
    need([x['name'] for x in controls]==names,'control coverage')
    cc=controls[0];p=cases[cc['experiment']];need(cc['experiment']=='partial_cell' and cc['round']==1,'clock control instance')
    wrong=rational(cc['incorrect_affine_time']);correct=rational(cc['correct_affine_time'])
    need(wrong==p['delta'] and correct==p['delta']/p['kappa'] and wrong!=correct,'wrong versus correct clock')
    need(rational(cc['incorrect_radius'])==p['r0']-p['kappa']*wrong
         !=rational(cc['correct_radius'])==p['r0']-p['delta'],'actual clock mismatch')
    cc=controls[1];p=cases[cc['experiment']]
    need(cc['experiment']=='partial_cell' and cc['round']==p['n'] and cc['screen']==1 and cc['current'] is None,'retained receipt control')
    need(rational(cc['raw_radius'])==p['r0']-p['n']*p['delta']<=0,'receipt cannot identify current point')
    cc=controls[2];r,m1,m2=[rational(cc[key]) for key in ['r','M1','M2']]
    need((r,m1,m2)==(1,1,2),'mass split instances')
    need(rational(cc['gvv1'])==2*m1/r-1!=rational(cc['gvv2'])==2*m2/r-1,'same radius different actual mass metric')
    need(rational(cc['difference'])==2*(m2-m1)/r!=0,'mass metadata split')
    cc=controls[3];r,s1,s2=[rational(cc[key]) for key in ['r','sin1','sin2']]
    need((r,rational(cc['M']),s1,s2)==(1,1,1,F(3,5)),'angular split instances')
    need(rational(cc['gphiphi1'])==r*r*s1*s1!=rational(cc['gphiphi2'])==r*r*s2*s2,'full coordinate payload retains angle')
    cc=controls[4];r0,k,t=[rational(cc[key]) for key in ['r0','kappa','time']]
    need((r0,k,t)==(F(3,2),1,F(1,4)),'nonaffine instance')
    r=r0-k*t*t;v=[F(0),-2*k*t,F(0),F(0)];a=[F(0),-2*k,F(0),F(0)]
    need(rational(cc['radius'])==r>0 and array(cc['velocity'],1)==v and array(cc['acceleration'],1)==a,'actual reparametrized derivatives')
    g,_,_,gamma,_=geometry(F(1),r,F(1),F(0))
    need(rational(cc['null_value'])==sum(v[i]*g[i][j]*v[j] for i in range(4) for j in range(4))==0,'same null ray')
    need(rational(cc['killing_energy'])==-sum(g[0][i]*v[i] for i in range(4))!=k,'nonconstant Killing scale')
    cov=[a[i]+sum(gamma[i][b][d]*v[b]*v[d] for b in range(4) for d in range(4)) for i in range(4)]
    need(cov==a and cov!=[0]*4,'null reparametrization is not affine')
    cc=controls[5]
    need(cc['metric_record']=='horizon' and rational(cc['static_lapse'])==0 and cc['ef_regular'] is True
         and cc['static_transform_valid'] is False,'horizon chart distinction')
    need(product(metrics['horizon']['metric'],metrics['horizon']['inverse'])==identity(),'actual horizon regularity')
    cc=controls[6]
    need([rational(cc[key]) for key in ['M','r','sin','cos']]==[1,1,0,1] and cc['regular'] is False,'angular pole domain failure')
    gp=zero();gp[0][0]=gp[0][1]=gp[1][0]=gp[2][2]=F(1)
    need(array(cc['metric'],2)==gp,'actual pole coordinate metric')
    kernel=array(cc['kernel_vector'],1)
    need(kernel==[0,0,0,1] and all(sum(gp[i][j]*kernel[j] for j in range(4))==0 for i in range(4)),
         'pole chart has genuine coordinate kernel')
    cc=controls[7];p=cases[cc['experiment']]
    need(cc['experiment']=='exact_cells' and cc['round']==1 and cc['op_state']==[p['n']-1,0],
         'actual acquisition deletion changes receipt')
    need(p['r0']-p['delta']>0 and cc['source_point']=='exact_cells:1' and cc['state_current'] is None,
         'deleting acquisition actually breaks live geometric return')
    return dict(experiments=3,full_metric_points=len(metrics),connection_entries=64*len(metrics),
                metric_compatibility_identities=64*len(metrics),actual_source_states=states,
                actual_transitions=steps,encoding_squares=squares,live_affine_payloads=live,
                controls=len(controls),parent_identities=0 if public else len(data['parent_evidence']))


def rejections(original, *, public=False):
    changes=[
        lambda d:d['metric_records'][0]['metric'][0].__setitem__(0,'0'),
        lambda d:d['metric_records'][0]['inverse'][0].__setitem__(1,'0'),
        lambda d:d['metric_records'][0]['derivatives'][1][0].__setitem__(0,'0'),
        lambda d:d['metric_records'][0]['connection'][0][0].__setitem__(0,'0'),
        lambda d:d['metric_records'][0]['frame'][0].__setitem__(0,'0'),
        lambda d:d['metric_records'][0]['covariant_acceleration'].__setitem__(1,'1'),
        lambda d:d['metric_records'][0].__setitem__('null_value','1'),
        lambda d:d['metric_records'][0].__setitem__('killing_normalization','2'),
        lambda d:d['experiments'][0].__setitem__('cell_count',5),
        lambda d:d['experiments'][0]['states'][0]['op_state'].__setitem__(0,0),
        lambda d:d['experiments'][0]['states'][4].__setitem__('source_current','exact_cells:0'),
        lambda d:d['experiments'][0]['states'][1].__setitem__('affine_time','1'),
        lambda d:d['experiments'][0]['encoding_squares'][0]['encoded_next'].__setitem__(0,0),
        lambda d:d['metric_records'][0].__setitem__('M','2'),
        lambda d:d['experiments'][0]['states'][4]['op_state'].__setitem__(1,0),
        lambda d:d['controls'][5].__setitem__('static_transform_valid',True)
    ]
    for index,change in enumerate(changes,1):
        bad=deepcopy(original);change(bad)
        try:
            audit(bad, public=public)
        except (ValueError,KeyError,IndexError,ZeroDivisionError):
            continue
        raise ValueError(f'corruption {index} accepted')
    return len(changes)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('--public', action='store_true', help='recompute scientific data without historical review files')
    args = parser.parse_args()
    data=json.loads(args.certificate.read_text());report=audit(data, public=args.public)
    report['corruptions_rejected']=rejections(data, public=args.public)
    print(json.dumps(dict(status='PASS',**report),sort_keys=True))
