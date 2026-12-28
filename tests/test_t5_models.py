"""T5 certificate boundaries: exact scope, source coverage and false claims."""
import ast,copy,importlib,json,sys
from pathlib import Path
import pytest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
CECH=importlib.import_module('check_cech_models')
ISLAND=importlib.import_module('check_island_growth_models')
BUNDLES=[('cech_v1',CECH),('island_growth_v1',ISLAND)]

def payload(name):return json.loads((ROOT/'certificates'/name/'models.json').read_text())

@pytest.mark.parametrize('name,checker',BUNDLES)
def test_current_certificate_and_complete_manifest(name,checker):
 checker.audit(payload(name))
 checker.check_manifest(json.loads((ROOT/'certificates'/name/'manifest.json').read_text()),
                        f'certificates/{name}/models.json')

@pytest.mark.parametrize('name,checker',BUNDLES)
@pytest.mark.parametrize('flag',['certificate_alone_full_T5','physical_geometric_patch_recognition','quantum_PSD_converse'])
def test_actual_proof_boundary_cannot_be_overclaimed(name,checker,flag):
 d=payload(name);d['scope'][flag]=True
 with pytest.raises((ValueError,TypeError,AssertionError)):checker.audit(d)

@pytest.mark.parametrize('name,checker',BUNDLES)
def test_false_scope_requires_boolean_type(name,checker):
 d=payload(name);d['scope']['certificate_alone_full_T5']=0
 with pytest.raises((ValueError,TypeError,AssertionError)):checker.audit(d)

@pytest.mark.parametrize('name,checker',BUNDLES)
def test_undeclared_outer_claim_rejected(name,checker):
 d=payload(name);d['original_T5_proved']=True
 with pytest.raises((ValueError,TypeError,AssertionError)):checker.audit(d)

@pytest.mark.parametrize('name,checker',BUNDLES)
@pytest.mark.parametrize('source',['lean/SixBirdsBH/Access/Cech/Support/Positive.lean',
 'lean/SixBirdsBH/Access/Island/Core.lean','scripts/check_cech_support_core.py'])
def test_actual_math_and_independent_checker_sources_required(name,checker,source):
 d=json.loads((ROOT/'certificates'/name/'manifest.json').read_text());del d['sources'][source]
 with pytest.raises((ValueError,TypeError,AssertionError)):
  checker.check_manifest(d,f'certificates/{name}/models.json')

@pytest.mark.parametrize('field,value',[
 ('literal_F_empty_dimension',0),('relative_H1_dimension',0),
 ('relative_B_restrictions_surjective',True),('relative_G_B_is_augmentation_kernel',False),
 ('signed_extension_min','0'),('split_B_anchor_probability','0'),
 ('relative_C1_dimension',2)])
def test_relative_support_failure_is_not_laundered(field,value):
 d=payload('cech_v1');d['support_relative'][field]=value
 with pytest.raises((ValueError,TypeError,AssertionError)):CECH.audit(d)

def test_signed_comparison_independent_false_target_controls():
 core=importlib.import_module('check_cech_comparison_core')
 assert len(core.mutation_checks(payload('cech_v1')['signed_comparison']))==26

def test_native_code_independent_false_target_controls():
 core=importlib.import_module('check_island_growth_core')
 assert len(core.mutations(payload('island_growth_v1')['native_code']))==22

@pytest.mark.parametrize('name,checker',BUNDLES)
def test_duplicate_json_claims_rejected(name,checker,tmp_path):
 p=tmp_path/(name+'.json');p.write_text('{"scope":false,"scope":true}')
 with pytest.raises((ValueError,TypeError,AssertionError)):checker.read_json(p)

def test_arithmetic_authorities_do_not_import_producers():
 for filename in ['check_cech_support_core.py','check_cech_comparison_core.py','check_island_growth_core.py']:
  tree=ast.parse((ROOT/'scripts'/filename).read_text())
  for node in ast.walk(tree):
   if isinstance(node,ast.Import):names=[x.name for x in node.names]
   elif isinstance(node,ast.ImportFrom):names=[node.module or '']
   else:continue
   assert all('six_birds_bh' not in n and 'sympy' not in n for n in names)

@pytest.mark.parametrize('name,checker',BUNDLES)
def test_actual_owned_producer_values_reproduce(name,checker):
 if name=='cech_v1':
  from six_birds_bh.cech_support import produce as support
  from six_birds_bh.cech_comparison import produce as comparison
  expected={'schema':'finite-cech-comparison-v1','support_relative':support(),
            'signed_comparison':comparison(),'scope':copy.deepcopy(checker.SCOPE)}
 else:
  from six_birds_bh.island_growth import build
  expected={'schema':'finite-island-growth-v1','native_code':build(),'scope':copy.deepcopy(checker.SCOPE)}
 assert expected==payload(name)
