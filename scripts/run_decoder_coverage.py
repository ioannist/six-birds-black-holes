#!/usr/bin/env python3
"""Original C.2 projection of two frozen finite native catalogues; Root-only run.

No old models are regenerated. Full source manifests are retained as inputs;
their model-artifact hashes are rejoined before computing the new terminal
instrument rows/effects. Independent checking and any acceptance are separate.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from six_birds_bh.decoder_coverage import INPUTS, build_models


def main():
    raw = {role: (ROOT / path).read_bytes() for role, path in INPUTS.items()}
    pins = {role: hashlib.sha256(blob).hexdigest() for role, blob in raw.items()}
    source = {role: json.loads(blob) for role, blob in raw.items()}
    for model, parent in [('multiwire', 'multiwire_manifest'), ('quantum', 'quantum_manifest')]:
        manifest = source[parent]
        if set(manifest) != {'sources', 'artifacts'} or set(manifest['artifacts']) != {INPUTS[model]}:
            raise ValueError('exact old model/manifest domain')
        if manifest['artifacts'][INPUTS[model]] != pins[model]:
            raise ValueError('unchanged native model bytes must join its old manifest')
    result = build_models(source['multiwire'], source['quantum'], pins)
    output = ROOT / 'certificates/decoder_coverage_v1'
    output.mkdir(parents=True, exist_ok=True)
    target = output / 'models.json'
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    paths = [Path(__file__).resolve(), ROOT / 'src/six_birds_bh/decoder_coverage.py',
             ROOT / 'src/six_birds_bh/recovery.py', ROOT / 'src/six_birds_bh/classical_adequacy.py',
             ROOT / 'src/six_birds_bh/multiwire_programs.py'] + [ROOT / path for path in INPUTS.values()]
    manifest = dict(sources={str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                             for path in paths},
                    artifacts={str(target.relative_to(ROOT)): hashlib.sha256(target.read_bytes()).hexdigest()})
    (output / 'manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True) + '\n')
    print('Generated original decoder coverage:', len(result['prefixes']), 'gate prefixes,',
          len(result['classical_codes']), 'classical record projections,', len(result['coherent_codes']),
          'gate-only coherent outputs,', len(result['excluded_native_measurement_codes']),
          'explicit native measurement exclusions.', flush=True)


if __name__ == '__main__':
    main()
