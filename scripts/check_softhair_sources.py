#!/usr/bin/env python3
"""Check exact selected T3 imports and mechanical owned proof promotions."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked(path, digest):
    p = ROOT / path
    assert sha(p) == digest, str(path)
    return p


def nonblank(text):
    return [line for line in text.splitlines() if line.strip()]


def main():
    selection = ROOT / 'docs/sources/P38_MEMORY_SOURCE_SELECTION.json'
    memory = json.loads(selection.read_text())
    vendor = set()
    for row in memory['files']:
        # A sibling may advance later. Frozen staged bytes bind the import.
        checked(row['staged'], row['staged_sha256'])
        checked(row['target'], row['target_sha256'])
        assert row['source_sha256'] == row['staged_sha256'] == row['target_sha256']
        assert row['unchanged_bytes']
        vendor.add(row['target'])
    assert vendor == {str(p.relative_to(ROOT)) for p in
                      (ROOT/'lean/vendor/memory').rglob('*.lean')}
    assert len(vendor) == memory['module_count'] == 19
    checked(memory['staging_manifest'], memory['staging_manifest_sha256'])

    promotion = json.loads((ROOT/'docs/sources/P38_MEMORY_PROMOTION.json').read_text())
    checked(promotion['source_receipt'], promotion['source_receipt_sha256'])
    assert sha(selection) == promotion['selected_vendor_manifest_sha256']
    owned = set()
    for row in promotion['files']:
        source = checked(row['source'], row['source_sha256'])
        target = checked(row['target'], row['target_sha256'])
        text = source.read_text()
        for old, new in promotion['import_module_map'].items():
            text = text.replace('import '+old+'\n', 'import '+new+'\n')
        for old, new in promotion['namespace_map'].items():
            text = text.replace(old, new)
        text = '\n'.join(line for line in text.splitlines()
                         if not line.startswith('#print axioms '))
        assert nonblank(text) == nonblank(target.read_text()), row['target']
        assert row['proof_body_changes'] is False
        owned.add(row['target'])
    assert len(owned) == 7
    endpoint = json.loads((ROOT/'docs/sources/P38_MEMORY_ENDPOINT.json').read_text())
    for row in endpoint['files']:
        checked(row['target'], row['target_sha256'])
        owned.add(row['target'])

    protocol = json.loads((ROOT/'docs/sources/P38_PROTOCOL_SOURCE_SELECTION.json').read_text())
    protocols = set()
    for row in protocol['files']:
        checked(row['staged'], row['sha256'])
        checked(row['target'], row['sha256'])
        assert row['unchanged']
        protocols.add(row['target'])
    assert len(protocols) == 8
    assert protocols == {str(p.relative_to(ROOT)) for p in
                         (ROOT/'lean/vendor/protocol').rglob('*.lean')}
    for row in protocol['promotion']:
        source = checked(row['source'], row['source_sha256'])
        target = checked(row['target'], row['target_sha256'])
        text = source.read_text().replace('SixBirdsBH.P38Protocol',
                                          'SixBirdsBH.SoftHair.Protocol')
        text = '\n'.join(line for line in text.splitlines()
                         if not line.startswith('#print axioms '))
        assert nonblank(text) == nonblank(target.read_text()), row['target']
        owned.add(row['target'])
    receipts_path = ROOT/'docs/sources/P38_RECEIPTS_SOURCE_SELECTION.json'
    receipt_count = 0
    if receipts_path.exists():
        receipts = json.loads(receipts_path.read_text())
        checked(receipts['staging_manifest'], receipts['staging_manifest_sha256'])
        targets = set()
        for row in receipts['files']:
            checked(row['staged'], row['sha256'])
            checked(row['target'], row['sha256'])
            assert row['unchanged']
            targets.add(row['target'])
        assert targets == {str(p.relative_to(ROOT)) for p in
                           (ROOT/'lean/vendor/receipts').rglob('*.lean')}
        assert len(targets) == receipts['module_count'] == 60
        receipt_count = len(targets)
    receipt_promotion_path = ROOT/'docs/sources/P38_RECEIPTS_PROMOTION.json'
    promotions = 8
    if receipt_promotion_path.exists():
        receipt_promotion = json.loads(receipt_promotion_path.read_text())
        checked(receipt_promotion['source_receipt'], receipt_promotion['source_receipt_sha256'])
        checked(receipt_promotion['source_harness'], receipt_promotion['source_harness_sha256'])
        assert len(receipt_promotion['files']) == 4
        for row in receipt_promotion['files']:
            source = checked(row['source'], row['source_sha256'])
            target = checked(row['target'], row['target_sha256'])
            text = source.read_text()
            for old, new in receipt_promotion['import_module_map'].items():
                text = text.replace('import '+old+'\n', 'import '+new+'\n')
            for old, new in receipt_promotion['namespace_map'].items():
                text = text.replace(old, new)
            text = '\n'.join(line for line in text.splitlines()
                             if not line.startswith('#print axioms '))
            assert nonblank(text) == nonblank(target.read_text()), row['target']
            assert row['proof_body_changes'] is False
            owned.add(row['target'])
        promotions += 4
    original_owned = len(owned)
    # The later accepted BMS and greybody packets extend the original T3 tree.
    # Their source pins supplement, rather than replace, the T3 promotion checks.
    for packet, milestone in [('BMS', 'P8.BMS'), ('GREYBODY', 'P8.GREYBODY')]:
        acceptance = json.loads((ROOT/
            f'review/execution/P8_{packet}_ACCEPTANCE_v01.json').read_text())
        assert acceptance['milestone'] == milestone
        assert acceptance['status'].startswith('accepted_proved_'), milestone
        scoped_path = checked(acceptance['scoped_component_check'],
                              acceptance['scoped_component_check_sha256'])
        scoped = json.loads(scoped_path.read_text())
        assert scoped['milestone'] == milestone and scoped['checks_pass'] is True
        for row in scoped['passed_compile_receipts']:
            checked(row['source'], row['source_sha256'])
            assert row['source'] not in owned, 'duplicate source ownership'
            owned.add(row['source'])
    assert owned == {str(p.relative_to(ROOT)) for p in
                     (ROOT/'lean/SixBirdsBH/SoftHair').rglob('*.lean')}
    print(f'PASS: {len(vendor)+len(protocols)+receipt_count} exact T3 imports; '
          f'{promotions} mechanical promotions and one new native endpoint '
          f'({original_owned} original modules); {len(owned)-original_owned} '
          'accepted P8 modules; complete soft-hair source coverage.')


if __name__ == '__main__':
    main()
