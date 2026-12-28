"""Exact fixed-observable signed comparison model; not an independent checker."""
import hashlib,itertools,json
from pathlib import Path
import sympy as s

ROOT=Path(__file__).resolve().parents[2]
Q=s.Rational
I=s.eye(2)
Y=s.Matrix([[0,-s.I],[s.I,0]])
E=[(I+Y)/2,(I-Y)/2]
N=E[1]
bell=s.Matrix([[1,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,1]])/2
independent=s.eye(4)/4
tensor=s.kronecker_product

def scalar(z):
 z=s.expand_complex(s.simplify(z))
 a,b=z.as_real_imag()
 assert a.is_Rational and b.is_Rational,(a,b)
 return [str(a),str(b)]

def matrix(M):return [[scalar(z) for z in M.row(i)] for i in range(M.rows)]
def vector(v):return [str(x) for x in v]
def delta(x):
 a,b,r=x
 return (a+b,b+r,a-r)
def cycle(c):return c[0]-c[1]-c[2]
def forest_lift(c,omitted):
 x,y,z=c
 return [(z,y,0),(0,x,-z),(0,x,y-x)][omitted]

def produce():
 na,nb,nr=tensor(N,I,I),tensor(I,N,I),tensor(I,I,N)
 comparison=[na+nb,nb+nr,na-nr]
 assert comparison[0]-comparison[1]-comparison[2]==s.zeros(8)
 pair_sum=tensor(N,I)+tensor(I,N)
 pair_diff=tensor(N,I)-tensor(I,N)
 assert pair_sum*bell==bell
 assert s.trace(pair_diff*independent)==0
 D=s.Matrix([[1,1,0],[0,1,1],[1,0,-1]])
 Z=s.Matrix([[1,-1,-1]])
 assert D.rank()==2 and Z*D==s.zeros(1,3)
 anchors=[]
 for a,r in itertools.product(range(2),repeat=2):
  c=(1,1,a-r)
  allowed=[b for b in range(2) if a!=b and b!=r]
  probability=s.trace(tensor(E[a],E[r])*independent)
  assert probability==Q(1,4)
  assert len(allowed)==(1 if a==r else 0)
  anchors.append(dict(anchor=[a,r],probability=scalar(probability),
   contrast=str(a-r),datum=vector(c),cycle=str(cycle(c)),
   nonzero_class=cycle(c)!=0,allowed_global_middle_bits=allowed,
   compatible_rational_lift=None if cycle(c) else vector((a,1-a,r))))
 forests=[]
 for c in itertools.product([-1,0,1],repeat=3):
  for omitted in range(3):
   x=forest_lift(c,omitted);actual=delta(x)
   assert all(actual[k]==c[k] for k in range(3) if k!=omitted)
   forests.append(dict(datum=vector(c),omitted_edge=omitted,lift=vector(x),actual=vector(actual)))
 outcomes=[]
 for a,b,r in itertools.product(range(2),repeat=3):
  c=delta((a,b,r));assert cycle(c)==0
  outcomes.append(dict(bits=[a,b,r],comparison=vector(c),cycle=str(cycle(c)),
   both_Bell_anti_supports=(a!=b and b!=r)))
 covers=[{0,2},{0,1},{1,2}]
 assert not set.intersection(*covers)
 source=ROOT/'lean/SixBirdsBH/Access/Cech/Comparison.lean'
 return dict(schema='signed-affine-Y-comparison-v1',
  physical=dict(number_effect=matrix(N),local_Y_effects=[matrix(e) for e in E],
   bell_density=matrix(bell),independent_density=matrix(independent),
   number_operators=[matrix(x) for x in [na,nb,nr]],comparison_operators=[matrix(x) for x in comparison],
   universal_operator_residual=matrix(comparison[0]-comparison[1]-comparison[2]),
   bell_pair_sum=matrix(pair_sum),bell_eigen_residual=matrix(pair_sum*bell-bell),
   independent_unconditional_contrast=scalar(s.trace(pair_diff*independent)),
   bell_Y_probabilities=[[scalar(s.trace(tensor(E[a],E[b])*bell)) for b in range(2)] for a in range(2)]),
  signed_complex=dict(delta=matrix(D),cycle_row=matrix(Z),rank=2,h1_dimension=1,
   physical_positive_AR01_datum=['1','1','-1'],physical_cycle='1',
   endpoint_signs=[[1,-1],[1,-1],[1,1]],all_endpoint_maps_invertible=True,
   cover=[sorted(x) for x in covers],intersections=[sorted(covers[i]&covers[j]) for i,j in [(0,1),(1,2),(0,2)]],
   triple_intersection=[],unconditional_mean_datum=['1','1','0'],
   unconditional_mean_lift=['1/2','1/2','1/2']),
  anchors=anchors,forest_checks=forests,global_outcome_controls=outcomes,
  scope=dict(field='rational',actual_Bell_Y_supports=True,
   datum_uses_positive_AR01_event=True,datum_is_unconditional_AR_mean=False,
   affine_comparison_local_system=True,literal_density_marginal_presheaf=False,
   same_restriction_linear_forest_solvability=True,forest_PSD_gluing=False,
   vanishing_class_sufficient_for_quantum_extension=False,original_H5_complete=False,
   island_growth_or_Page_identification=False,full_T5=False,independently_checked=False),
  source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
   for p in [Path(__file__).resolve(),source,ROOT/'lean/SixBirdsBH/Access/Cech/Support/Quantum.lean']})
