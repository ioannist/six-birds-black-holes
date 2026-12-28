#!/usr/bin/env python3
"""Evidence index for Appendix M.3 of the black-hole paper (version 2, public tree only).

For every row of the correspondence table in paper/manuscript/appendices/app_l.tex it
  * checks that each Lean module named in the row exists and that each declaration named after it
    is declared there (for a directory, in one of its .lean files);
  * checks that each named file exists and lies in the public tree;
  * checks that each verifier family written \\texttt{verify: NAME} is a family of
    scripts/verify_claims.py (read from its --list output);
  * fails if any token of the row names a path outside the public tree (review/, docs/, handoffs/,
    dispatches/, .codex/, .agents/, or paper/prep/ outside tools/ and verification/).
It writes paper/prep/verification/EVIDENCE_INDEX.tsv with the SHA-256 of every bound file.
Declarations are checked for existence only, not for what they state; the assignment of
declarations to clauses is the paper's.

Usage (repository root):  python3 -I paper/prep/tools/evidence_index.py
"""
import hashlib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
APP = ROOT / "paper/manuscript/appendices/app_l.tex"
OUT = ROOT / "paper/prep/verification/EVIDENCE_INDEX.tsv"
LEAN = "lean/SixBirdsBH/"
FILE_EXT = (".json", ".md", ".py", ".txt", ".log", ".tsv")
PRIVATE = ("review/", "docs/", "handoffs/", "dispatches/", ".codex/", ".agents/", ".claude/")
PUBLIC_PREP = ("paper/prep/tools/", "paper/prep/verification/")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def is_private(rel):
    if rel.startswith(PRIVATE):
        return True
    return rel.startswith("paper/prep/") and not rel.startswith(PUBLIC_PREP)


def resolve(mod):
    return ROOT / (mod if mod.startswith("lean/") else LEAN + mod)


def declared(path, name):
    files = sorted(path.rglob("*.lean")) if path.is_dir() else [path]
    pat = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|abbrev|structure|instance|class|inductive)\s+(?:[\w.']*\.)?" + re.escape(name) + r"(?![\w'])", re.M)
    return any(pat.search(f.read_text(encoding="utf-8", errors="ignore")) for f in files)


def families():
    out = subprocess.run([sys.executable, "-B", "scripts/verify_claims.py", "--list"], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout
    return {line.split()[0] for line in out.splitlines() if line.strip()}


def main():
    tex = APP.read_text(encoding="utf-8")
    a = tex.index(r"\multicolumn{3}{@{}l}{\emph{Section~\ref{sec:s02}")
    b = tex.index(r"\end{longtable}", a)
    rows = [r for r in tex[a:b].split("\\\\") if "&" in r]
    fams = families()
    fails, out, ndecl, nfam = [], ["result\tsource\tpath\tsha256"], 0, 0
    for row in rows:
        res, grade, ev = (c.strip() for c in row.split("&", 2))
        labels = ",".join(re.findall(r"\\ref\{([^}]+)\}", res))
        files, current = [], None
        for tok in re.findall(r"\\texttt\{([^}]*)\}", ev):
            tok = tok.replace("\\_", "_").replace("-{}-", "--")
            if tok.startswith("verify: "):
                nfam += 1
                if tok[8:].strip() not in fams:
                    fails.append(f"{labels}: verifier family {tok[8:]} not in scripts/verify_claims.py")
                files.append(("verifier", ROOT / "scripts/verify_claims.py"))
                continue
            rel = tok if tok.startswith(("lean/", "certificates/", "bridges/", "closure/", "scripts/", "src/", "paper/")) or "/" not in tok or tok.endswith((".lean", "/")) and not tok.startswith(PRIVATE) else tok
            if any(tok.startswith(p) for p in PRIVATE) or is_private(tok):
                fails.append(f"{labels}: {tok} is outside the public tree")
                continue
            if tok.endswith(FILE_EXT) and "/" in tok:
                f = ROOT / tok
                if f.is_file():
                    files.append(("named file", f))
                else:
                    fails.append(f"{labels}: file {tok} missing")
                continue
            if tok.endswith(".lean") or tok.endswith("/"):
                current = resolve(tok)
                if not current.exists():
                    fails.append(f"{labels}: module {tok} missing")
                    current = None
                    continue
                mods = sorted(current.rglob("*.lean")) if current.is_dir() else [current]
                files += [("lean", f) for f in mods]
            elif current is None:
                fails.append(f"{labels}: declaration {tok} has no module")
            else:
                ndecl += 1
                if not declared(current, tok):
                    fails.append(f"{labels}: {tok} not declared in {current.relative_to(ROOT)}")
        if re.search(r"\bentr(?:y|ies)\b", ev):
            fails.append(f"{labels}: row still cites a results-table entry")
        for src, f in dict.fromkeys(files):
            out.append(f"{labels}\t{src}\t{f.relative_to(ROOT)}\t{sha(f)}")
    OUT.write_text("\n".join(out) + "\n", encoding="utf-8")
    for f in fails:
        print("FAIL", f)
    print(f"{len(rows)} rows; {ndecl} declarations checked; {nfam} verifier families checked; "
          f"{len(out) - 1} file bindings; {len(fails)} failures; index written to {OUT.relative_to(ROOT)}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
