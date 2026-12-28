#!/usr/bin/env python3
"""Pin the selected QG-GR/Needles adequacy closure as local source copies."""
import argparse
import hashlib
import json
import re
import shutil
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT.parent/'six-birds-qg-gr/lean'
MANIFEST=ROOT/'lean/vendor/adequacy_manifest.json'
ROOTS=['SixBirdsQGGR.Adequacy.LinearRepair','SixBirdsQGGR.Adequacy.HermitianAdapter']
BASES={'SixBirdsQGGR':(SOURCE,ROOT/'lean/vendor/qggr'),
       'SixBirdsNeedles':(SOURCE/'vendor/xi',ROOT/'lean/vendor/xi'),
       'Sbtq':(SOURCE/'vendor/quantum',ROOT/'lean/vendor/quantum')}
IMPORT=re.compile(r'^(?:public )?import\s+([A-Za-z_][\w.]*)',re.M)


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def closure(copied):
    found={}
    def visit(module):
        if module in found:return
        prefix=module.split('.')[0]
        src,dst=BASES[prefix]
        p=(dst if copied else src)/(module.replace('.','/')+'.lean')
        assert p.is_file(),f'missing selected module: {p}'
        found[module]=p
        for dep in IMPORT.findall(p.read_text()):
            if dep.split('.')[0] in BASES:visit(dep)
            else:assert dep.split('.')[0] in {'Mathlib','Lean','Std','Init','Batteries'},(module,dep)
    for m in ROOTS:visit(m)
    return found


def main():
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--copy',action='store_true');group.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.copy:
        modules=closure(False);before={m:sha(p) for m,p in modules.items()}
        existing=json.loads((ROOT/'lean/vendor/manifest.json').read_text())
        shared={x['module']:x['sha256'] for x in existing['files']}
        upstream=json.loads((SOURCE/'vendor/manifest.json').read_text())
        upstream_rows={x['module']:x for x in upstream['files']}
        entries=[]
        for m,p in sorted(modules.items()):
            src,dst=BASES[m.split('.')[0]];target=dst/p.relative_to(src)
            if m in shared:assert shared[m]==before[m],f'changed shared source: {m}'
            if m.split('.')[0] in {'SixBirdsNeedles','Sbtq'}:
                assert upstream_rows[m]['sha256']==before[m],f'upstream provenance mismatch: {m}'
            target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target)
            row=dict(module=m,source=str(p),target=str(target.relative_to(ROOT)),sha256=before[m])
            if m in upstream_rows:row['upstream_provenance']=upstream_rows[m]
            entries.append(row)
        assert before=={m:sha(p) for m,p in modules.items()},'source changed during copy'
        license_src=SOURCE/'vendor/xi/LICENSE';license_dst=ROOT/'lean/vendor/xi/LICENSE'
        shutil.copy2(license_src,license_dst)
        upstream_dst=ROOT/'lean/vendor/xi/upstream_manifest.json'
        shutil.copy2(SOURCE/'vendor/manifest.json',upstream_dst)
        attribution_dst=ROOT/'lean/vendor/xi/UPSTREAM_ATTRIBUTION.md'
        shutil.copy2(SOURCE/'vendor/README.md',attribution_dst)
        data=dict(schema_version=1,roots=ROOTS,files=entries,
            toolchain=(SOURCE/'lean-toolchain').read_text().strip(),
            mathlib_revision='8f9d9cff6bd728b17a24e163c9402775d9e6a365',
            source_configuration_sha256={n:sha(SOURCE/n) for n in ['lean-toolchain','lakefile.toml','lake-manifest.json']},
            auxiliary_files=[dict(target=str(p.relative_to(ROOT)),sha256=sha(p)) for p in [license_dst,upstream_dst,attribution_dst]],
            provenance_note='Unmodified selected QG-GR worktree copies. XiCore is the QG-GR pinned copy from Six Birds Needles; its upstream source records and license are retained. No live sibling imports, no absent Adequacy/Interface.lean, and no native-pinching identification with physical partial trace are asserted.')
        MANIFEST.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    data=json.loads(MANIFEST.read_text());assert data['roots']==ROOTS
    assert data['toolchain']==(ROOT/'lean/lean-toolchain').read_text().strip()
    local=closure(True);assert set(local)=={x['module'] for x in data['files']}
    for x in data['files']:
        p=ROOT/x['target'];assert p==local[x['module']] and sha(p)==x['sha256'],p
    for x in data['auxiliary_files']:assert sha(ROOT/x['target'])==x['sha256'],x['target']
    print(f'PASS: {len(local)} exact adequacy closure modules with pinned XiCore provenance and license.')


if __name__=='__main__':main()
