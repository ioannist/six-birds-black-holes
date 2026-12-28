#!/usr/bin/env python3
"""Copy/check the selected complete sibling Lean source closure, without live imports."""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT.parent/'six-birds-qg-gr/lean'
DEST=ROOT/'lean/vendor/qggr'
MANIFEST=ROOT/'lean/vendor/manifest.json'
ROOTS=['SixBirdsQGGR.Foundation.PartialTraceTransport','SixBirdsQGGR.Entropy.Renyi',
       'SixBirdsQGGR.Foundation.Frobenius','SixBirdsQGGR.Tensors.CutReduction']
IMPORT=re.compile(r'^(?:public )?import\s+([A-Za-z_][\w.]*)',re.M)


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def closure(base,roots):
    found={}
    def visit(module):
        if module in found:return
        path=base/(module.replace('.','/')+'.lean')
        if not path.is_file():raise ValueError(f'missing source {module}: {path}')
        found[module]=path
        for imported in IMPORT.findall(path.read_text()):
            if imported.startswith('SixBirdsQGGR.'):visit(imported)
            elif imported.split('.')[0] not in {'Mathlib','Lean','Std','Init','Batteries'}:
                raise ValueError(f'unaccounted import {imported} in {module}')
    for module in roots:visit(module)
    return found


def main():
    parser=argparse.ArgumentParser()
    action=parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--copy',action='store_true')
    action.add_argument('--check',action='store_true')
    options=parser.parse_args()
    if options.copy:
        files=closure(SOURCE,ROOTS)
        before={module:sha(path) for module,path in files.items()}
        entries=[]
        for module,path in sorted(files.items()):
            target=DEST/path.relative_to(SOURCE)
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(path,target)
            entries.append(dict(module=module,source=str(path),target=str(target.relative_to(ROOT)),
                                sha256=before[module]))
        assert before=={module:sha(path) for module,path in files.items()},'source changed during copy'
        configs={name:sha(SOURCE/name) for name in ['lean-toolchain','lakefile.toml','lake-manifest.json']}
        head=subprocess.run(['git','rev-parse','--verify','HEAD'],cwd=SOURCE,text=True,capture_output=True)
        data=dict(schema_version=1,source_repository=str(SOURCE.parent),
                  source_head=head.stdout.strip() if head.returncode==0 else None,
                  toolchain=(SOURCE/'lean-toolchain').read_text().strip(),
                  mathlib_revision='8f9d9cff6bd728b17a24e163c9402775d9e6a365',
                  source_configuration_sha256=configs,roots=ROOTS,files=entries,
                  provenance_note='Unmodified worktree copies from the QG-GR owner; module roots preserved. No root LICENSE file was present; no new license is asserted. No XiCore or tower module is imported by this selected quantum closure.')
        MANIFEST.parent.mkdir(parents=True,exist_ok=True)
        MANIFEST.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    data=json.loads(MANIFEST.read_text())
    assert data['roots']==ROOTS,'selected roots changed without updating copy specification'
    actual=closure(DEST,data['roots'])
    assert set(actual)=={row['module'] for row in data['files']},'incomplete/excess import closure'
    for row in data['files']:
        path=ROOT/row['target']
        assert path==actual[row['module']] and sha(path)==row['sha256'],f'vendored drift: {path}'
    print(f'PASS: {len(actual)} exact vendored modules; complete selected source closure.')


if __name__=='__main__':main()
