#!/usr/bin/env python3
"""Check the current additive import root without rewriting historical proof pins."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKETS = ['P143_FINAL_CHANNEL', 'P146_QUANTUM_PREFIX', 'P152_UNIFORM_PURITY',
           'P164_EARLY_CLASSICAL', 'P166_SATURATION', 'P175_INPUT_KERNEL',
           'P179_RECOVERY_FAILURE', 'P182_RECOVERY_TIME',
           'P192_ENTROPY_CONDITIONAL', 'P201_REGULARIZED_ISLAND', 'P204_AVERAGED_ISLAND',
           'P221_GEOMETRIC_FRONTIER', 'P224_ENTROPY_AMBIGUITY', 'P225_GRID_MARGINS', 'P246_NATIVE_ACQUISITION', 'P259_LITERAL_NATIVE', 'P269_RUNTIME_NATIVE',
           'P281_SELECTIVE_CERTIFICATE_RECOVERY', 'P285_CURRENT_NATIVE_LAW']
OLD_UMBRELLA_SHA = 'd64fa69bf30de6641316db75a1e68e181bc39e3da93f9828fa03a3e60f4acc3d'


def main():
    umbrella = ROOT/'lean/SixBirdsBH.lean'
    assert hashlib.sha256(umbrella.read_bytes()).hexdigest() == OLD_UMBRELLA_SHA
    modules, roots = [], set()
    for packet in PACKETS:
        manifest = json.loads((ROOT/'docs/sources'/(packet+'_PROMOTION.json')).read_text())
        for row in manifest['files']:
            modules.append(row['owned_module'])
            assert not roots.intersection(row['owned_queried_roots'])
            roots.update(row['owned_queried_roots'])
    assert len(modules) == len(set(modules)) == 197 and len(roots) == 1201
    expected = 'import SixBirdsBH\n'+''.join('import '+m+'\n' for m in modules)
    # P2 is additive: retain exact197/1201 above as the historical baseline.
    selection = ROOT/'docs/sources/P2_PETZ_CANONICAL_SOURCE_SELECTION_v01.json'
    assert hashlib.sha256(selection.read_bytes()).hexdigest() == '9fdb1a6fd8ed99c9f222aa65f19f6c4add81f483551ff17feee98c390b0a5b6c'
    petz = json.loads(selection.read_text())
    for name, digest in petz['historical_promotions_sha256'].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest
    assert modules == petz['historical_post_P128_module_order']
    assert roots == set(petz['historical_curated_roots'])
    added = petz['module_order']
    assert len(added) == len(set(added)) == 17 and not set(modules).intersection(added)
    assert len(petz['public_query_roots']) == 243
    assert not roots.intersection(petz['public_query_roots'])
    assert petz['proper_public_roots'] == ['SixBirdsBH.Adequacy.OriginalPetz.original_P2_Petz_public_return']
    expected += ''.join('import '+m+'\n' for m in added)
    assert len(modules)+len(added) == 214 and len(expected.splitlines()) == 215
    assert (ROOT/'lean/SixBirdsBH/Theory.lean').read_text() == expected
    old_audit = (ROOT/'lean/AxiomAudit.lean').read_text()
    assert old_audit.startswith('import SixBirdsBH\n')
    # Historical AxiomAudit remains unchanged. Only the current theory audit
    # gains the exact16 retained component namespace ownership clauses.
    assert hashlib.sha256(old_audit.encode()).hexdigest() == petz['historical_unmodified_sources_sha256']['lean/AxiomAudit.lean']
    base = old_audit.replace('import SixBirdsBH\n', 'import SixBirdsBH.Theory\n', 1)
    marker = '    if name.toString.startsWith "SixBirdsBH." ||\n        name.toString.startsWith "_private.SixBirdsBH." then'
    namespaces = petz['retained_component_namespace_prefixes']
    assert len(namespaces) == len(set(namespaces)) == 16
    extra = ' ||\n'.join('        name.toString.startsWith "'+n+'."' for n in namespaces)
    replacement = '    if name.toString.startsWith "SixBirdsBH." ||\n        name.toString.startsWith "_private.SixBirdsBH." ||\n'+extra+' then'
    assert base.count(marker) == 1
    expected_audit = base.replace(marker, replacement)
    current_audit = (ROOT/'lean/AxiomAuditTheory.lean').read_text()
    assert current_audit == expected_audit
    assert current_audit.replace(replacement, marker, 1) == base
    print('PASS_SOURCE_ONLY: unchanged historical197modules/1201curated roots plus17P2 modules;214postP128/215importlines; exact16namespace additive audit. Kernel acceptance is separate.')


if __name__ == '__main__':
    main()
