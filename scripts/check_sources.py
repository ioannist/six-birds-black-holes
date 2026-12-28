#!/usr/bin/env python3
"""Verify frozen proposal bytes and the locally owned dependency pin."""
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    snapshot = json.loads((ROOT/'docs/sources/PLANNING_SNAPSHOT.json').read_text())
    checked = 0
    for row in snapshot['source_records']:
        path = Path(row['path'])
        # External worktrees can advance; only copied imports become build dependencies.
        if path.is_relative_to(ROOT):
            assert hashlib.sha256(path.read_bytes()).hexdigest() == row['sha256'], path
            checked += 1
    manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    for package in manifest['packages']:
        path = ROOT/'lean/.lake/packages'/package['name']
        assert path.is_dir() and path.resolve() == path, f'non-owned package: {path}'
        head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=path,text=True).strip()
        assert head == package['rev'], f'wrong revision: {path}'
        dirty = subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=path,text=True)
        assert not dirty, f'tracked dependency changes: {path}: {dirty}'
    if (ROOT/'lean/vendor/manifest.json').exists():
        subprocess.run(['python3','-B','scripts/vendor_lean_reuse.py','--check'],cwd=ROOT,check=True)
    if (ROOT/'lean/vendor/adequacy_manifest.json').exists():
        subprocess.run(['python3','-B','scripts/vendor_adequacy_reuse.py','--check'],cwd=ROOT,check=True)
    if (ROOT/'lean/vendor/selfcarried_manifest.json').exists():
        subprocess.run(['python3','-B','scripts/check_selfcarried_imports.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P37_GIBBS_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_thermodynamics_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P38_MEMORY_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_softhair_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P39_PAGECUT_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_page_cut_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P40_THERMAL_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_thermal_packaging_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P41_INTERIOR_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_interior_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P42_CECH_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_cech_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P43_T9_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_t9_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P48_T5_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_t5_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P49_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_t8_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P50_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_counting_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P51_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_status_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P53_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_synthesis_oracle_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P71_PARTIAL_CUT_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_partial_cut_decoder_sources.py'],cwd=ROOT,check=True)
    if (ROOT/'docs/sources/P80_TWO_COORD_PROMOTION.json').exists():
        subprocess.run(['python3','-B','scripts/check_two_coordinate_sources.py'],cwd=ROOT,check=True)
    # Historical guards retain their exact configuration/proof-source scope.
    # Their only two configuration differences are checked additive extensions;
    # the current assembled theory is built/audited in the actual workspace.
    subprocess.run(['python3','-B','scripts/check_historical_theory_sources.py',
                    '--reuse-unchanged'],cwd=ROOT,check=True)
    print(f'PASS: {checked} frozen repo sources; {len(manifest["packages"])} owned dependency revisions and clean tracked sources.')


if __name__ == '__main__': main()
