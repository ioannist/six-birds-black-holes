#!/usr/bin/env python3
"""Constants table for the black-hole paper (PROCESS section 6, rule 8; OUTLINE section 5, Table 3).

Written by Claude (paper lane). Scope: every exact constant in the statements of the theorems and
propositions of Sections 2-10, the constants of the appendix proofs listed below, and the counts quoted
in Sections 11 and 13. Each row is checked as follows.
  * USE      - each listed manuscript passage contains the full displayed value (whitespace-normalized).
  * SOURCE   - each listed governing artifact contains its literal; each source-bound fragment lies inside
               a literal, and a value's fragments together carry every numeral of the printed value.
  * DERIVE   - where a value follows from other values, from a definition, or from an artifact
               (score certificate, audit file, receipt, manifest), it is recomputed. Each derivation
               carries a label saying what was executed.
  * COVERAGE - every numeral in a theorem or proposition statement of Sections 2-10 must lie, at its own
               position, inside a printed value of a row that names that result and be one of that
               value's numerals, or lie inside a listed structural snippet of that statement.
The script writes paper/manuscript/appendices/app_k_table.tex, so Appendix K is generated from this
list and never retyped. Exit status is nonzero if any check fails.

Usage (repository root):  python3 -B paper/prep/tools/constants_check.py  (needs sympy and mpmath)
"""
import hashlib
import json
import pathlib
import re
import sys
from fractions import Fraction as F

import mpmath as mp
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[3]
MS = ROOT / "paper/manuscript"
OUT = MS / "appendices/app_k_table.tex"
STRUCT_OUT = ROOT / "paper/prep/verification/STRUCTURAL_NUMERALS.md"
RUN = "paper/prep/verification/public_run_00057b337/"
RECEIPT = RUN + "verification.json"
PYTEST = RUN + "pytest.log"
SCORE = "certificates/scoreboard/table_returns_v1.json"
AUDIT = "lean/AxiomAuditAllSixFinite.lean"



# Folders and files of the public repository that a constant may be checked against.
PUBLIC = ("lean/", "scripts/", "src/", "tests/", "certificates/", "bridges/", "closure/",
          "paper/manuscript/", "paper/prep/tools/", "paper/prep/verification/", "proposal_black_holes_six_birds/")

BODY_ORDER = ["s01", "s02", "s03", "s05", "s07", "s08", "s09", "s06", "s10", "s04", "s11", "s12", "s13", "s14"]


def statement_order():
    """Map each result label to (section, in Appendix A, position): the order of the statements in the paper."""
    import re as _re
    key = {}
    for i, sec in enumerate(BODY_ORDER):
        f = MS / f"sections/{sec}.tex"
        if f.exists():
            for m in _re.finditer(r"\\label\{((?:thm|prop|lem|cor):[^}]*)\}", f.read_text(encoding="utf-8")):
                key[m.group(1)] = (i, 0, m.start())
    t = (MS / "appendices/app_o.tex").read_text(encoding="utf-8")
    cur = None
    for m in _re.finditer(r"\\label\{(sec:(s\d\d)[^}]*|(?:thm|prop|lem|cor|rem):[^}]*)\}", t):
        if m.group(2):
            cur = m.group(2)
        elif cur in BODY_ORDER:
            key[m.group(1)] = (BODY_ORDER.index(cur), 1, m.start())
    return key


def natkey(s):
    import re as _re
    return [int(x) if x.isdigit() else x for x in _re.split(r"(\d+)", s)]


def secname(sec, order):
    """Group heading: the section, and Appendix A only if one of its results there is listed."""
    inA = any(v[0] == sec and v[1] == 1 for v in order.values())
    tail = " and its results in Appendix~\\ref{app:o}" if inA else ""
    return f"\\emph{{Section~\\ref{{sec:{BODY_ORDER[sec]}}}{tail}}}"


def resname(lab):
    """Name a result by its label prefix (theorem and proposition share a counter, so cleveref cannot)."""
    kind = {"thm": "Thm.", "prop": "Prop.", "lem": "Lem.", "cor": "Cor.", "rem": "Rem."}[lab.split(":")[0]]
    return f"{kind}~\\ref{{{lab}}}"

def text(p):
    return (ROOT / p).read_text(encoding="utf-8")


def norm(s):
    return re.sub(r"\s+", " ", s)


def contains(p, needle):
    return norm(needle) in norm(text(p))


# ---------------------------------------------------------------- derivations
# Each returns True on success. LABEL gives the honest description shown in the table.

def d_fivewire():
    return F(1, 4) * F(1, 4) == F(1, 16) and F(1, 16) + F(9, 16) == F(5, 8)


def d_gibbs():
    b = sp.symbols("b", positive=True)
    w = [1 - b, b / 3, b / 3, b / 3]
    mean = sum(wi * ci for wi, ci in zip(w, [0, 1, 1, 1]))
    return sp.simplify(sum(w) - 1) == 0 and sp.simplify(mean - b) == 0 and sp.solve(sp.Eq(1 - b, b / 3), b) == [sp.Rational(3, 4)]


def d_tv():
    return F(57355, 524288) < F(11, 100) and F(57355, 524288) < F(1, 8)


def d_pass():
    return 1 - F(1, 100) == F(99, 100)


def d_receiver():
    return F(383, 512) > F(7, 10)


def d_bell4d():
    return F(147559, 207360) > F(7, 10) and d_deadline()


def d_deadline():
    return F("0.21") == F(21, 100)


def d_codewords():
    j = json.loads(text("certificates/perfect_tensor_v1/source_selection_perfect_tensor_cut3_decoder_word_v01.json"))
    return len(j["decoder_execution_order"]) == 19


def d_page():
    return F(17341187, 25920000) > F(2, 3) and F(12073037, 25920000) < F(15, 32)


def d_passive():
    # TV of the raw and partner-forgotten laws: half the sum of four cell differences of 1/8. A common map
    # with output law c has TV(c, p) + TV(c, q) >= TV(p, q) by the triangle inequality.
    return F(1, 2) * 4 * F(1, 8) == F(1, 4)


def d_prior():
    # A registered Z outcome leaves |z><z| (x) rho; its overlap with the ideal Bell projector is rho_zz/2 <= 1/2.
    r00, r11 = sp.symbols("r00 r11", nonnegative=True)
    c = sp.symbols("c")
    rho = sp.Matrix([[r00, c], [sp.conjugate(c), r11]])
    phi = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
    ok = True
    for z, val in ((sp.Matrix([[1, 0], [0, 0]]), r00), (sp.Matrix([[0, 0], [0, 1]]), r11)):
        ok &= sp.simplify((phi.H * sp.kronecker_product(z, rho) * phi)[0] - val / 2) == 0
    return ok


def d_exponents():
    beta = (F(8, 3) - F(659, 300)) / 47
    gamma = (beta - F(1, 1000)) / 4
    return beta == F(1, 100) and beta / 9 < gamma < beta / 4 and 4 * gamma - beta == F(-1, 1000)


def d_sharedport():
    return 1 - F(5, 8) == F(3, 8) and F(1, 16) + F(9, 16) == F(5, 8)


def d_terminal():
    a = (31 - sp.sqrt(63)) / 64 - sp.Rational(1, 3)
    b = (45 - sp.sqrt(93)) / 64 - sp.Rational(1, 2)
    # 31 - 64/3 = 29/3 > sqrt 63 iff 841/9 > 63; 45 - 32 = 13 > sqrt 93 iff 169 > 93.
    return bool(a > 0) and bool(b > 0) and F(841, 9) > 63 and 169 > 93


def d_matched():
    return F(1199, 1620) - F(4, 250) > F(7, 10)


def d_memory():
    e = F(1, 64000)
    return 1 - e == F(63999, 64000) and F(1, 2) + e == F(32001, 64000)


def d_normalflux():
    return F(2, 3) - F(1, 128) > F(61, 128)


def d_purity():
    return 72 ** 2 + 8 ** 2 + 1 == 5249 and 81 ** 2 == 6561 and F(5249, 6561) / 2 == F(5249, 13122)


def d_noisy():
    q = (2 + sp.sqrt(2)) / 4
    return bool(q > sp.Rational(17, 20)) and bool(q < 1)


def d_early():
    r = sp.symbols("r", positive=True, integer=True)
    nL = 2 * r - 1          # the Lean carrier: n_L + 1 = 2r wires
    n = nL + 1              # the paper's n: the total wire count
    return sp.simplify((sp.Rational(1, 9) - 2 ** (-2 * r)) - (sp.Rational(1, 9) - 2 ** (-n))) == 0


def d_lueders():
    a, b, c = sp.symbols("a b c", real=True)
    out1, out2 = sp.Matrix([[sp.Rational(1, 2), 0], [0, sp.Rational(1, 2)]]), sp.Matrix([[1, 0], [0, 0]])
    ht = lambda X: sum(abs(e) * k for e, k in X.eigenvals().items()) / 2
    mid = (out1 + out2) / 2
    return ht(out1 - out2) == sp.Rational(1, 2) and ht(mid - out1) == sp.Rational(1, 4) and ht(mid - out2) == sp.Rational(1, 4)


def d_parity():
    C_, B_, delta = sp.symbols("C B delta")
    M = sp.symbols("M", integer=True, nonnegative=True)
    # wire count 2M+delta+2: even exactly at delta=0, odd exactly at delta=1
    even = sp.Mod(2 * M + 0 + 2, 2) == 0 and sp.Mod(2 * M + 1 + 2, 2) == 1
    lim = (13 - (-1) ** delta * 15 * C_ / B_) / 64
    return (even and sp.simplify(lim.subs(delta, 0) - (13 - 15 * C_ / B_) / 64) == 0
            and sp.simplify(lim.subs(delta, 1) - (13 + 15 * C_ / B_) / 64) == 0)


def d_forecast():
    d = json.loads(text(SCORE))
    heads = {}
    for x in d["forecast_cells"]:
        h = x["cell_id"].split("/")[0]
        p, t = heads.get(h, (0, 0))
        heads[h] = (p + (x["verdict"] == "pass"), t + 1)
    c = d["counts"]
    return (heads == {"entropy": (7, 81), "resource": (29, 108), "joint": (0, 3)}
            and c["passes"] == 36 and c["failures"] == 156 and c["declared_cells"] == 192)


def d_neutral():
    a, M = sp.symbols("a M", positive=True)
    beta = 32 * sp.pi * sp.log(2) / a * M
    return sp.simplify(beta.subs(a, 4 * sp.log(2)) - 8 * sp.pi * M) == 0


def d_normalization():
    G, M, hb = sp.symbols("G M hbar", positive=True)
    A = 4 * sp.pi * (2 * G * M) ** 2
    S = A / (4 * G * hb)
    return sp.simplify(A - 16 * sp.pi * G ** 2 * M ** 2) == 0 and sp.simplify(sp.diff(S, M) - 8 * sp.pi * G * M / hb) == 0


def d_hawking():
    x, u, Phi = sp.symbols("x u Phi", positive=True)
    return sp.simplify((x * (2 * u - x) / (4 * Phi)).subs(x, u) - u ** 2 / (4 * Phi)) == 0


def d_a1():
    mp.mp.dps = 40
    h = lambda x: mp.mpf(8) / 3 * x * (1 + x ** 2) / (mp.exp(2 * mp.pi * x) - 1)
    num = mp.quad(lambda x: x * h(x), [0, mp.inf])
    closed = 2 * mp.zeta(3) / (3 * mp.pi ** 3) + 2 * mp.zeta(5) / mp.pi ** 5
    return abs(num - closed) < mp.mpf(10) ** -30


def d_path():
    s, c, th = sp.symbols("s c vartheta", positive=True)
    E = ((1 + 3 * c * s) ** sp.Rational(-1, 3)) ** 2
    t = (th ** sp.Rational(-3, 2) - 1) / (3 * c)
    return sp.simplify(E - (1 + 3 * c * s) ** sp.Rational(-2, 3)) == 0 and sp.simplify(E.subs(s, t) - th) == 0


def d_clip():
    c0 = sp.exp(-430) / 9
    return sp.simplify((1 - c0) + c0 / 4 - (1 - sp.exp(-430) / 12)) == 0


def d_catalan():
    l = sp.symbols("l", positive=True, integer=True)
    C = lambda k: sp.binomial(2 * k, k) / (k + 1)
    r = sp.combsimp(C(l + 1) / C(l))
    diff = sp.simplify(r.subs(l, l + 1) - r - 6 / ((l + 2) * (l + 3)))
    return sp.simplify(r - 2 * (2 * l + 1) / (l + 2)) == 0 and diff == 0


def d_greybody():
    k = sp.pi / 2
    ok = True
    for Q, bound, gamma in ((sp.Rational(1, 4), sp.Rational(11, 10), sp.Rational(100, 121)),
                            (sp.Rational(5, 4), sp.Rational(7, 2), sp.Rational(4, 49))):
        a = 1 + Q * sp.exp(Q / k) / (2 * k)
        ok &= bool(sp.N(a, 50) <= bound) and 1 / bound ** 2 == gamma
    return ok


def d_typea():
    ell = sp.symbols("ell", positive=True)
    a, h = ell ** sp.Rational(3, 2), ell ** 6
    slope = 1 / (h * a)
    current = slope / a ** 2
    return sp.simplify(slope - ell ** sp.Rational(-15, 2)) == 0 and sp.simplify(current - ell ** sp.Rational(-21, 2)) == 0


def d_counting():
    # Two of the targets and eight of the labels are hit, and each fraction is 1/3; so the totals are 6 and 24.
    return F(2, 6) == F(1, 3) and F(8, 24) == F(1, 3)


def d_cstab():
    mp.mp.dps = 30
    c = mp.nprod(lambda j: 1 - mp.mpf(2) ** (-j), [1, mp.inf])
    return 0 < c < 1 and abs((1 - c) - mp.mpf("0.7112119")) < mp.mpf(10) ** -6


def receipt():
    return json.loads(text(RECEIPT))


def d_checks():
    c = receipt()["claims"][0]["checks"]
    return len(c) == 1325 and sum(x["status"] == "PASS" for x in c) == 1325


def d_seconds():
    return round(receipt()["seconds"]) == 29302


def d_declarations():
    c = receipt()["claims"][0]["checks"]
    lean = [x for x in c if "axioms" in x.get("details", {})]
    ok = all(set(x["details"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for x in lean)
    return ok and len(lean) == 1209 and sum(x["details"].get("declaration_count", 0) for x in lean) == 97742


def d_audit():
    return sum(1 for x in text(AUDIT).splitlines() if x.startswith("#print axioms")) == 46


LABEL = {
    d_deadline: "exact: the Lean bound \\(21/100\\)", d_codewords: "gate count of the certified decoder word",
    d_fivewire: "exact sum", d_gibbs: "symbolic", d_tv: "exact comparison", d_pass: "exact complement",
    d_receiver: "exact comparison", d_bell4d: "exact comparison", d_page: "exact comparisons",
    d_passive: "exact cell sum and the triangle inequality",
    d_prior: "symbolic overlap of a product with the Bell projector", d_exponents: "exact solve for the exponents",
    d_sharedport: "exact arithmetic", d_terminal: "exact comparison of surds", d_matched: "exact comparison",
    d_memory: "exact complements", d_normalflux: "exact comparison", d_purity: "exact numerator and halving",
    d_noisy: "exact comparison", d_early: "symbolic", d_forecast: "recount from the score certificate",
    d_neutral: "symbolic", d_normalization: "symbolic area and derivative", d_hawking: "symbolic",
    d_a1: "40-digit quadrature of the first moment", d_path: "symbolic square and inversion", d_clip: "symbolic",
    d_catalan: "symbolic, from the binomial formula", d_greybody: "50-digit evaluation; exact reciprocal squares",
    d_typea: "symbolic power counting", d_counting: "exact totals from the hit counts and fractions",
    d_cstab: "30-digit infinite product", d_checks: "recount from the receipt", d_seconds: "rounded from the receipt",
    d_declarations: "sum over the axiom checks of the receipt", d_audit: "count of audit queries",
}

# ---------------------------------------------------------------- the table
S02, S03, S04, S05, S06, S07, S08, S09, S10 = (f"sections/s{n:02d}.tex" for n in range(2, 11))
SO = "appendices/app_o.tex"  # results moved from Sections 5-10 by owner decision 49
APPG, APPJ = "appendices/app_g.tex", "appendices/app_j.tex"
MAIN = "lean/SixBirdsBH/AllSixFinite/Main.lean"
CONTRACT = "closure/approximate/CONTRACT.json"
NFJ = "closure/smoothness_adapter/NORMAL_FLUX_4D_FIELD_MEMORY_RECOVERY_RETURN_v01.json"
NFC = "closure/smoothness_adapter/NORMAL_FLUX_COMPLETE_OUTGOING_QUANTUM_CARRIER_RETURN_v01.json"


def V(d, k="occ", p=None, u=None):
    """One displayed component: TeX d; kind k = 'src' (each fragment in p, a string or a list, must lie
    inside a source literal of the row, and together the fragments must carry every numeral of d),
    'der' (recomputed by the row's derivation) or 'occ' (occurrence in the paper only); u, if given,
    is the printed form that must occur in the row's manuscript passages (default d)."""
    return dict(d=d, k=k, p=[p] if isinstance(p, str) else p, u=u or d)


def R(id, q, comps, res, uses, entry, cat, src, der=None, derlabel=None):
    return dict(id=id, q=q, comps=comps, res=res, uses=uses, entry=entry, cat=cat, src=src, der=der, derlabel=derlabel)


C = [
    # Section 2
    R("K1", "Five-qubit circuit: flagged test YES and NO contributions to the Bell overlap of \\(B\\) with \\(C_{\\rm dec}\\), and their total",
      [V(r"\(1/16\)", "src", "trace.re = 1 / 16"), V(r"\(9/16\)", "src", "trace.re = 9 / 16"), V(r"\(5/8\)", "src", "trace.re = 5 / 8")],
      ["thm:one"], [(S02, r"contributing \(1/16\); NO contributes \(9/16\); the total is \(5/8\)"), (S02, r"over both outcomes, is then \(5/8\)"),
                   (S02, r"blocks exceeds \(5/8\)")],
      3, "5/8", [(MAIN, "(SixBirdsBH.P3FlaggedPortOptimum.R false * yesBlock).trace.re = 1 / 16"),
                 (MAIN, "(SixBirdsBH.P3FlaggedPortOptimum.R false * noBlock).trace.re = 9 / 16"),
                 (MAIN, "(yesBlock + noBlock)).trace.re = 5 / 8")], d_fivewire),
    R("K2b", "Five-qubit circuit: least interior-access budgets of descriptive, classical operational and coherent recovery at cuts 0 to 5",
      [V(r"\(1,1,1,0,0,0\)", "src", ["descriptiveBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0]", "operationalBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0]", "coherentBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0]"])], ["thm:one"],
      [(S02, r"recovery is \(1,1,1,0,0,0\) at cuts")],
      3, "five", [(MAIN, "SixBirdsBH.Recovery.descriptiveBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0] t"),
                  (MAIN, "SixBirdsBH.Recovery.operationalBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0] t"),
                  (MAIN, "SixBirdsBH.Recovery.coherentBudget sourceSchedule t = ![1, 1, 1, 0, 0, 0] t")]),
    R("K2", "Five-qubit circuit at cut 1: localization index, and the cell-trace and symmetric capacities of the route space",
      [V(r"\(1/4\)", "src", "localizationCells = 1 / 4"), V(r"\(1/2\)", "src", "localizationCells = 1 / 2")],
      ["thm:one"], [(S02, r"the localization index is \(1/4\), and the cell-trace and symmetric capacities are both \(1/2\)")],
      3, "five", [(MAIN, "(SixBirdsBH.Singularity.Localization.frameSpace localizationFrame) localizationCells = 1 / 4"),
                  (MAIN, "cellTraceCapacity localizationFrame localizationCells = 1 / 2"),
                  (MAIN, "symmetricCapacity localizationFrame 4 = 1 / 2")]),
    R("K3", "Five-qubit circuit: Gibbs weights at mean cost \\(b\\), and the range of \\(b\\)",
      [V(r"\(1-b\)", "src", "then 1 - b else b / 3"), V(r"\(b/3\)", "src", "then 1 - b else b / 3"), V(r"\(0<b<3/4\)", "src", "0 < b → b < 3 / 4")],
      ["thm:one"], [(S02, r"the Gibbs weights at mean cost \(0<b<3/4\) are \(1-b\) and \(b/3\)")],
      3, "five", [(MAIN, "∀ b : ℝ, 0 < b → b < 3 / 4 →"), (MAIN, "if f = (false, false) then 1 - b else b / 3")], d_gibbs, "symbolic: weights normalize, mean is \\(b\\), and 00 is most likely exactly for \\(b<3/4\\)"),
    R("K3b", "Three-slice sweep comparison: endpoint costs originally, after additive completion, and after bottleneck completion",
      [V(r"\(8/3\)", "src", "s.dist 0 2 = 8 / 3"), V(r"\(2\)", "src", "PathCompletion.additive s).dist 0 2 = 2"), V(r"\(1\)", "src", "PathCompletion.bottleneck s).dist 0 2 = 1")],
      ["rem:threeslice"], [(SO, r"endpoint costs, \(8/3\) originally and \(2\) and \(1\) after additive and bottleneck completion")],
      3, "three-slice", [(MAIN, "s.dist 0 2 = 8 / 3 ∧"),
                         (MAIN, "(SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.additive s).dist 0 2 = 2 ∧"),
                         (MAIN, "(SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.bottleneck s).dist 0 2 = 1")]),
    R("K4", "Wire minima: the Bell-overlap premise, the least formation-qubit count of the early class, and the least wire count in both classes",
      [V(r"\(1/2\)", "src", "(1/2 : ℝ) <"), V(r"\(k\ge2\)", "src", "2 ≤ k"), V(r"\(5\)", "src", ["5 ≤ m + k + 2", "5 ≤ m + 4"], u=r"\ge5\)")],
      ["prop:wireminima"], [(S02, r"Bell overlap above \(1/2\) on every entry"), (S02, r"Then \(k\ge2\)"), (S02, r"\(n\ge m+k+2\ge5\)"), (S02, r"\(n\ge m+4\ge5\)")],
      4, "1/2", [("lean/SixBirdsBH/AllSixFinite/Minimality.lean", "(hbell : ∀ x, (1/2 : ℝ) <"),
                 ("lean/SixBirdsBH/AllSixFinite/Minimality.lean", "(h : ¬ Commute f g) : 2 ≤ k"),
                 ("lean/SixBirdsBH/AllSixFinite/Minimality.lean", "5 ≤ m + k + 2 ∧ m + k + 2 ≤ n"),
                 ("lean/SixBirdsBH/AllSixFinite/Minimality.lean", "n + m ≤ 2 * p ∧ 5 ≤ m + 4 ∧ m + 4 ≤ n")]),
    R("K5", "Dissipative midpoint: factor on quadratic storage",
      [V(r"\(13/29\)", "src", "(13/29 : ℚ)")], ["prop:companions-models"], [(SO, r"multiplies quadratic storage by \(13/29\)")],
      4, "midpoint", [("lean/SixBirdsBH/AllSixFinite/Obstructions.lean", "p37Cayleyᵀ * p37Cayley = (13/29 : ℚ)")]),
    R("K6", "Fixed-language synthesis target probability",
      [V(r"\(9/25\)", "src", "= 9/25")], ["prop:companions-models"], [(SO, r"Exact synthesis of \(9/25\)"), (SO, r"the specified probability \(9/25\)")],
      4, "9/25", [("lean/SixBirdsBH/AllSixFinite/Obstructions.lean", "Complex.normSq (Interior.NonIsometric.V 0 2) = 9/25")]),
    # Section 3
    R("K6b", "Approximate assembly: cutoff of the entropy-deficit tail event used to bound mispredictions outside the exceptional cuts",
      [V(r"\(1/4\)", "src", "≥ 1/4")], ["prop:approx"], [(S03, r"at least \(1/4\) bit, the proposition's fixed threshold")],
      None, None, [("lean/SixBirdsBH/Closure/Approximate/NativeMomentTail.lean", "nativeEntropy order x σ.marginalRight c.val ≥ 1/4")]),
    R("K7", "127-qubit instance: joint-law and row-weighted TV bounds against the finite island law",
      [V(r"\(57355/524288\)", "src", "tau=57355/524288"), V(r"\(<0.11\)", "der", u=r"57355/524288<0.11")],
      ["prop:instance"], [(S03, r"at most \(57355/524288<0.11\)")],
      2, "57355/524288", [(CONTRACT, "full-clock law tau=57355/524288<1/8")], d_tv),
    R("K8", "127-qubit instance: probability that one drawn circuit passes all six checks (lower bound)",
      [V(r"\(99/100\)", "der")], ["prop:instance"], [(S03, r"passes all six checks with probability above \(99/100\)")],
      2, "127", [(CONTRACT, "rational conservative union<1/100")], d_pass, "exact complement of the source's failure union \\(<1/100\\)"),
    R("K9", "127-qubit instance: receiver Bell YES probability on a passing circuit (lower bound); the native synthesis error, and separately the error in the physical operation of the receiver (upper bound), under which it holds; and the \\(7/10\\) threshold with which the lower bound is compared",
      [V(r"\(383/512\)", "src", "Bell>=383/512"), V(r"\(1/1024\)", "src", "native synthesis error1/1024"),
       V(r"\(\le1/1024\)", "src", "total physical error<=1/1024", u=r"at most \(1/1024\) in the physical operation"),
       V(r"\(7/10\)", "src", "Bell>=383/512>7/10", u=r"about five points above the \(7/10\) threshold")],
      ["prop:instance"], [(S03, r"Bell YES probability is at least \(383/512\) (about \(0.748\))"), (S03, r"native synthesis error of \(1/1024\)"), (S03, r"at most \(1/1024\) in the physical operation"), (S03, r"about five points above the \(7/10\) threshold")],
      2, "383/512", [(CONTRACT, "Bell>=383/512>7/10 when total physical error<=1/1024"), (CONTRACT, "literal native synthesis error1/1024")], d_receiver),
    # Section 4
    R("K10", "Four-dimensional history: early Bell YES probability (strict lower bound) and the handler's proper-time limit",
      [V(r"\(147559/207360\)", "src", "147559/207360 < mass (yes b) X"), V(r"\(>7/10\)", "der", u=r"147559/207360>7/10"), V(r"\(0.21M\)", "der")],
      ["thm:bell", "thm:history"], [(S04, r"probability above \(147559/207360>7/10\)"), (S04, r"Before \(0.21M\) of the handler's proper time"),
                                   (S04, r"strictly above \(147559/207360\) (about \(0.712\)) before \(0.21M\)")],
      5, "147559/207360", [('lean/SixBirdsBH/Closure/Smoothness/AppendedHandler.lean', '(∀ b, 147559/207360 < mass (yes b) X) ∧ scale*actual < 21/100*scale')], d_bell4d),
    R("K11", "Four-dimensional history: ordered bare prefix purities",
      [V(r"\(17341187/25920000\)", "src", "17341187 / 25920000"), V(r"\(12073037/25920000\)", "src", "12073037 / 25920000"),
       V(r"\(2/3\)", "src", "(2 / 3 : ℝ) < purity ρ_early"), V(r"\(15/32\)", "src", "purity ρ_late < 15 / 32")],
      ["prop:prefix", "thm:history"], [(S04, r"\(P_{\rm early}\) exceeds \(17341187/25920000\) (about \(0.669\)), above \(2/3\), and \(P_{\rm late}\) lies below \(12073037/25920000\) (about \(0.466\)), below \(15/32\)")],
      5, "17341187/25920000", [('lean/SixBirdsBH/Closure/Smoothness/FourDHistoryReadouts.lean', 'def k11EarlyPurityFloor : ℝ := 17341187 / 25920000'),
                  ('lean/SixBirdsBH/Closure/Smoothness/FourDHistoryReadouts.lean', 'def k11LatePurityCeil : ℝ := 12073037 / 25920000'),
                  ('lean/SixBirdsBH/Closure/Smoothness/FourDHistoryReadouts.lean', '(2 / 3 : ℝ) < purity ρ_early ∧ purity ρ_early ≤ 1 ∧ 0 < purity ρ_late ∧ purity ρ_late < 15 / 32'),
                  ('lean/SixBirdsBH/Closure/Smoothness/AppendedHandler.lean', '(∀ t ≤ receipt, k11EarlyPurityFloor < P t'),
                  ('lean/SixBirdsBH/Closure/Smoothness/AppendedHandler.lean', 'P release < k11LatePurityCeil')], d_page),
    R("K12", "Ideal prior-measurement control: YES probability (upper bound)",
      [V(r"\(1/2\)", "der")], ["prop:priorread"], [(S04, r"Then YES has probability at most \(1/2\)")], 5, "Bell", [], d_prior),
    R("K13", "Relative-entropy growth: the tied exponent choice and its train-cost exponent",
      [V(r"\(4\gamma_{\rm tr}-\beta_{\rm tr}=-1/1000\)", "src", "4 * k13GammaTr - k13BetaTr = -1 / 1000"), V(r"\(659/300\)", "src", "= 659 / 300")],
      ["thm:entropy"], [(S04, r"\(4\gamma_{\rm tr}-\beta_{\rm tr}=-1/1000\)"), (S04, r"659/300")],
      6, "1/1000", [('lean/SixBirdsBH/Closure/Smoothness/FourDHistoryReadouts.lean', '(8 / 3 : ℝ) - 47 * k13BetaTr = 659 / 300 ∧ 4 * k13GammaTr - k13BetaTr = -1 / 1000')], d_exponents),
    R("K14", "Spectator allowance on the protected reader (strict upper bound), on the four-dimensional history and on the complete terminal outgoing field",
      [V(r"\(1/1024\)", "src", "a_kd < 1 / 1024")], ["thm:entropy", "prop:terminal-field"],
      [(S04, r"spectator allowance below \(1/1024\)"), (SO, r"spectator allowance below \(1/1024\)")],
      24, "reader", [('lean/SixBirdsBH/Closure/Smoothness/FourDHistoryReadouts.lean', 'a_kd < 1 / 1024 ∧'),
           ('lean/SixBirdsBH/Access/TerminalFieldPreservation.lean', 'a_kd < 1 / 1024 ∧')]),
    # Section 5
    R("K15", "Island criterion (iii): limit of the current-row-weighted TV error on the step into the cut, where \\(C_{\\rm stab}=\\prod_{j\\ge1}(1-2^{-j})\\)",
      [V(r"\(1-\Cstab>0\)", "der")], ["thm:island"], [(S05, r"tends to \(1-\Cstab>0\)")], 14, "island", [], d_cstab),
    R("K15b", "Repair theorem: island shift on the classical branch (on the quantum branch it is the retained reference width)",
      [V(r"\(\meff=0\)", "occ")], ["thm:repair"], [(S05, r"with \(\meff=0\) on the classical branch")], 13, "repair", []),
    R("K16", "Clock resampling: TV distance of the resampled from each retained joint law",
      [V(r"\(1/2\)", "src", "= 1/2")], ["prop:twotime"], [(SO, r"at TV distance \(1/2\) from each retained joint law")],
      15, "1/2", [('lean/SixBirdsBH/Replica/QuantumAmbiguity/Law.lean', 'TV SixBirdsBH.Prediction.EntropyAmbiguity.resampledJoint leftJoint = 1/2 ∧ TV SixBirdsBH.Prediction.EntropyAmbiguity.resampledJoint rightJoint = 1/2')]),
    R("K17", "Perfect-tensor circuits: gate counts, least interior-access budgets at clocks 0 to 4, unitary dimension, and the two-copy design tolerance",
      [V("19-gate", "der"), V("56-gate", "src", "len(word) == 56"), V(r"\((1,2,1,0,0)\)", "src", "[1, 2, 1, 0, 0]"),
       V(r"\((2,2,1,0,0)\)", "src", "[2, 2, 1, 0, 0]"), V("dimension-16", "src", "full_dimension=16"), V(r"\(e_2\le1/64\)", "src", ["N*e2 ≤ 1/4", "diamond_tolerance = s.Rational(1, 64)"])],
      ["prop:codes"], [(SO, r"a 19-gate radiation decoder at cut three"), (SO, r"The 56-gate double-perfect-tensor circuit"),
                       (SO, r"For the 56-gate source"), (SO, r"are \((1,2,1,0,0)\) for each"), (SO, r"and \((2,2,1,0,0)\) for recovering"),
                       (SO, r"full dimension-16 unitary fails the full two-copy moment-channel diamond tolerance \(e_2\le1/64\)")],
      16, "1/2", [('scripts/check_double_perfect_tensor.py', 'len(word) == 56'),
                  ('scripts/check_double_perfect_tensor.py', "budgets[key] == [1, 2, 1, 0, 0] for key in ('descriptive', 'classical', 'quantum')"),
                  ('scripts/check_double_perfect_tensor.py', "budgets['full_input'] == [2, 2, 1, 0, 0]"),
                  ('scripts/check_double_perfect_tensor.py', 'full_dimension=16'),
                  ('scripts/check_double_perfect_tensor.py', 'diamond_tolerance = s.Rational(1, 64)'),
                  ('scripts/check_double_perfect_tensor.py', 'output_norm > diamond_tolerance'),
                  ('lean/SixBirdsBH/Closure/SourceIndependence/DesignFailure.lean', 'N*e2 ≤ 1/4')], d_codewords),
    R("K18", "Native depth-zero codes with one-qubit output: squared Bell overlap (upper bound)",
      [V(r"\(1/2\)", "src", "s.Rational(1, 2)")], ["prop:codes"], [(SO, r"squared Bell overlap at most \(1/2\)")],
      16, "1/2", [('scripts/check_double_perfect_tensor.py', "max(fidelities.values()) == fidelities['1'] == s.Rational(1, 2)")]),
    R("K19", "Matched wedge comparison: TV distance on both rows of positive probability",
      [V(r"\(1/2\)", "src", "TV1/2")], ["prop:replica"], [(SO, r"gives TV distance \(1/2\) on both rows of positive probability")],
      18, "1/2", [("closure/wedge_source/RESULTS.json", "exact supported and weighted TV1/2")]),
    # Section 6
    R("K20", "Partner-first and raw laws: masses of the supported YES and NO cells, and of each partner-split atom",
      [V(r"\(1/16\)", "src", "then 1/16"), V(r"\(3/16\)", "src", "else 3/16"), V(r"\(1/8\)", "src", "then 1/8"), V(r"\(3/8\)", "src", "else 3/8")],
      ["prop:chronology"], [(SO, r"each supported YES cell has mass \(1/16\) and each supported NO cell \(3/16\); the raw law puts \(1/8\) and \(3/8\)"),
                            (SO, r"two atoms of mass \(1/16\) each")],
      20, "1/16", [('lean/SixBirdsBH/Access/Partner/OriginalLudersG0History.lean', 'def weight (b : Bool) : ℝ := if b then 1/16 else 3/16'),
                  ('lean/SixBirdsBH/Access/Partner/RecordLawCounterexample.lean', 'def weight (b : Bool) : ℝ := if b then 1/8 else 3/8')]),
    R("K21", "Retained product-\\(X\\) refinement, each fixed diary input: TV distance of the raw and partner-forgotten laws; lower bound on the sum of the two errors of a common passive raw map",
      [V(r"\(1/4\) (TV)", "src", "total_variation='1/4'", u=r"\(1/4\)"), V(r"\(1/4\) (sum of errors)", "der", u=r"\(1/4\)")], ["prop:passive"],
      [(SO, r"at total-variation (TV) distance \(1/4\)"), (SO, r"whose sum is at least \(1/4\)")],
      21, "1/4", [('scripts/check_passive_records.py', 'QUARTER = sp.Rational(1, 4)'),
                  ('scripts/check_passive_records.py', "require(HALF * sum(distances) == QUARTER, 'TV at either fixed diary input')"),
                  ('scripts/check_passive_records.py', "[sp.Rational(1, 8)] * 4"),
                  ('scripts/check_passive_records.py', "total_variation='1/4'")], d_passive),
    R("K21b", "Nonselective binary L\\\"uders channel with \\(A\\) inside and \\(B\\) outside: worst-case half-trace error of any simulation from the initial exterior state, on the inputs \\(|00\\rangle\\) and \\(|10\\rangle\\) (lower bound)",
      [V(r"\(1/4\)", "src", "sp.Rational(1, 4)")], ["prop:passive"],
      [(SO, r"half-trace error at least \(1/4\)")],
      21, "1/4", [('scripts/check_passive_records.py', 'QUARTER = sp.Rational(1, 4)'),
                  ('scripts/check_passive_records.py', "require(worst_case == QUARTER, 'worst-case exterior-only error lower bound')"),
                  ('lean/SixBirdsBH/Closure/Smoothness/CausalBellBoundary.lean', 'outside (binaryChannel (input 0).matrix) = (1 / 2 : ℂ) • (1 : CMatrix Qubit Qubit)'),
                  ('lean/SixBirdsBH/Closure/Smoothness/CausalBellBoundary.lean', 'outside (binaryChannel (input 1).matrix) = (basisState (0 : Qubit)).matrix')], d_lueders,
      "exact: the two exterior outputs \\(I/2\\) and \\(|0\\rangle\\langle0|\\) are at half-trace distance \\(1/2\\), so one output is within \\(1/4\\) of both at best"),
    R("K22", "Shared-port source: sharp flagged optimum of the Bell overlap on \\(B C_{\\rm dec}\\) (worst-input and average), its YES and NO parts, and the least half-trace distance to the target",
      [V(r"\(5/8\)", "src", "≤5/8"), V(r"\(1/16\)", "der"), V(r"\(9/16\)", "der"), V(r"\(3/8\)", "src", "'minimum_half_trace_distance': '3/8'")],
      ["prop:sharedqubit"], [(S06, r"at most \(5/8\), counting both flags"), (S06, r"are both \(5/8\). One native channel reaches \(5/8\)"),
                             (S06, r"Bell target is \(3/8\)"), (S06, r"block contributes \(1/16\) and the NO block at most \(9/16\)")],
      22, "5/8", [('lean/SixBirdsBH/Access/Quantum/FlaggedPortCompatibility.lean', '(Matrix.trace ((phaseBell d).matrix*(bcPort (M.apply rho)).matrix)).re≤5/8'),
                  ('scripts/check_flagged_bell_port.py', "'optimal_overlap': '5/8', 'minimum_half_trace_distance': '3/8'")], d_sharedport),
    R("K23", "Sum of the two prescribed Bell overlaps on \\(AB\\) and \\(BC\\) (upper bound)",
      [V(r"\(3/2\)", "src", "≤ 3/2")], ["prop:sumbound"], [(SO, r"sum to at most \(3/2\)")],
      22, "3/2", [("lean/SixBirdsBH/Access/MonogamyBound.lean", "exteriorFidelity ρ ≤ 3/2")]),
    R("K24", "Interior surrogates: input-projector values on \\(u\\) and \\(v\\), and the six attained reconstruction error radii",
      [V(r"\(1/25\)", "src", "else 1/25"), V(r"\(16/25\)", "src", "then 16/25"),
       V(r"\(0\), \(3/5\), \(3/10\), \(24/25\), \(24/25\) and \(3/5\)", "src", "GlobalRadius lowPackage loss low_feasible=0 ∧ GlobalRadius pairPackage loss pair_feasible=3/5 ∧ GlobalRadius midpointPackage loss midpoint_feasible=3/10 ∧ GlobalRadius rawFixedPackage loss raw_fixed_feasible=24/25 ∧ GlobalRadius channelFixedPackage loss channel_fixed_feasible=24/25 ∧ GlobalRadius productPackage loss product_feasible=3/5")],
      ["prop:interior"], [(SO, r"takes the values \(1/25\) on \(u\) and \(16/25\) on \(v\)"),
                          (SO, r"radii \(0\), \(3/5\), \(3/10\), \(24/25\), \(24/25\) and \(3/5\)")],
      23, "24/25", [("lean/SixBirdsBH/Interior/SurrogateSource.lean", "def pairReadout (b : Bool) : Rat := if b then 16/25 else 1/25"),
                    ("lean/SixBirdsBH/Interior/FiniteReturn.lean", "GlobalRadius lowPackage loss low_feasible=0 ∧ GlobalRadius pairPackage loss pair_feasible=3/5 ∧ GlobalRadius midpointPackage loss midpoint_feasible=3/10 ∧ GlobalRadius rawFixedPackage loss raw_fixed_feasible=24/25 ∧ GlobalRadius channelFixedPackage loss channel_fixed_feasible=24/25 ∧ GlobalRadius productPackage loss product_feasible=3/5")]),
    R("K25", "Terminal field: decoder half-trace errors on the earlier calibration and joint states (lower bounds)",
      [V(r"\((31-\sqrt{63})/64>1/3\)", "src", ["(31 - Real.sqrt 63) / 64", "1 / 3 < e"]), V(r"\((45-\sqrt{93})/64>1/2\)", "src", ["(45 - Real.sqrt 93) / 64", "1 / 2 < e"])],
      ["prop:terminal-field"], [(SO, r"\((31-\sqrt{63})/64>1/3\)"), (SO, r"\((45-\sqrt{93})/64>1/2\)")],
      24, "1/3", [('lean/SixBirdsBH/Access/TerminalDecoderFloor.lean', '(31 - Real.sqrt 63) / 64 ≤ e ∧ 1 / 3 < e'),
                  ('lean/SixBirdsBH/Access/TerminalDecoderFloor.lean', '(45 - Real.sqrt 93) / 64 ≤ e ∧ 1 / 2 < e')], d_terminal),
    R("K25b", "Terminal field: calibration-error and private-copy disagreement allowance (hypothesis upper bound)",
      [V(r"\(1/64\)", "src", "privateCopyMismatch q ≤ 1 / 64")],
      ["prop:terminal-field"], [(SO, r"calibration errors and private-copy disagreement masses each at most \(1/64\)")],
      24, "1/64", [('lean/SixBirdsBH/Access/TerminalDecoderFloor.lean', '(hm : privateCopyMismatch q ≤ 1 / 64)')]),
    R("K26", "Prescribed \\(1+1\\) mixed source: completed early Bell YES probability (lower bound)",
      [V(r"\(1199/1620-4/250\)", "src", "1199/1620 - 4/250")], ["prop:realizations"], [(SO, r"probability exceeds \(1199/1620-4/250\)")],
      35, "1199/1620", [('lean/SixBirdsBH/Closure/Smoothness/StoppedEndpoints.lean', '1199/1620 - 4/250 < mass completedRecords (blocks (test R) σ)')], d_matched),
    R("K27", "Prescribed \\(1+1\\) mixed source: conditioned bare purities at the early prefixes and at the later \\(D\\) cut, the record deadline on the central observer's clock, and the word-length bound of the admitted class",
      [V(r"\(2/3\)", "src", "(2:ℝ)/3 < purity τ.marginalRight"), V(r"\(15/32\)", "src", "purity (late τ f) < 15/32"), V(r"\(0.21M\)", "der"), V(r"\(16\)", "src", "lim.length ≤ 16")],
      ["prop:realizations"], [(SO, r"purities exceed \(2/3\) at the early prefixes"), (SO, r"below \(15/32\)"),
                              (SO, r"complete before \(0.21M\)"), (SO, r"words of length at most \(16\)")],
      35, "15/32", [('lean/SixBirdsBH/Closure/Smoothness/StoppedEndpoints.lean', '(2:ℝ)/3 < purity τ.marginalRight ∧ (2:ℝ)/3 < purity τ ∧'),
                  ('lean/SixBirdsBH/Closure/Smoothness/StoppedEndpoints.lean', 'purity (late τ f) < 15/32 := by'),
                  ('lean/SixBirdsBH/Closure/Smoothness/PhysicalRealizationGeometry.lean', 'τ_complete < (21 / 100 : ℝ) * M'),
                  ('lean/SixBirdsBH/Closure/Smoothness/StoppedContexts.lean', '(hl : lim.length ≤ 16)')], d_deadline),
    R("K28", "Global JT memory on the fixed refined member, with the admitted empty context, the original Bell input on \\(D\\) and the reference, and the formation/reference construction retained, at the common cut \\(\\tau_{\\rm JT}=69/50\\) of global strip time (the first value): held-memory floor \\(1-e_m\\) and ceiling \\(1/2+e_m\\) for every normal qubit decoder of the simultaneous postcollector outgoing algebra, at the permitted bound \\(e_m\\le1/64000\\)",
      [V(r"\(69/50\)", "src", "(34 : ℝ) / 25 < 69 / 50"), V(r"\(63999/64000\)", "der"), V(r"\(32001/64000\)", "der")],
      ["prop:realizations"], [(SO, r"\tau_{\rm JT}=69/50"), (SO, r"Bell overlap at least \(63999/64000\)"), (SO, r"at most \(32001/64000\)")],
      35, "69/50", [('lean/SixBirdsBH/Closure/Smoothness/PhysicalRealizationGeometry.lean', '((34 : ℝ) / 25 < 69 / 50 ∧ (69 : ℝ) / 50 - 34 / 25 = 1 / 50)'),
                  ('lean/SixBirdsBH/Closure/Smoothness/ThreePhysicalRealizations.lean', '63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R ∧'),
                  ('lean/SixBirdsBH/Closure/Smoothness/ThreePhysicalRealizations.lean', 'cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000 := by')],
      d_memory, "exact: \\(1-e_m\\) and \\(1/2+e_m\\) at \\(e_m=1/64000\\)"),
    R("K29", "\\(1+1\\) comparison density (not the physical field): retained coherence and failure mass",
      [V(r"\(8/27\)", "src", "(8/27 : ℂ)"), V(r"\(1/81\)", "src", "(1/81 : ℂ)")], [],
      [(APPJ, r"keeps a coherence of \(8/27\) and a failure mass of \(1/81\)")],
      35, "1199/1620", [('lean/SixBirdsBH/Closure/Smoothness/FilteredPortSource.lean', '(if i=successZero ∧ j=successOne then (8/27 : ℂ) else 0)'),
                  ('lean/SixBirdsBH/Closure/Smoothness/FilteredPortSource.lean', '(if i=failure ∧ j=failure then (1/81 : ℂ) else 0)')]),
    R("K30", "\\(1+1\\) comparison density: purity of its \\(B\\)/flag block and of its late Choi-diary block",
      [V(r"\(5249/6561\)", "src", "5249/6561"), V(r"\((72^2+8^2+1)/81^2\)", "der"), V(r"\(5249/13122\)", "src", "5249/13122")], [],
      [(APPJ, r"\((72^2+8^2+1)/81^2=5249/6561\)"), (APPJ, r"\(5249/13122\)")],
      35, "1199/1620", [('lean/SixBirdsBH/Closure/Smoothness/FilteredPortSource.lean', 'purity bBlock = 5249/6561'),
                  ('lean/SixBirdsBH/Closure/Smoothness/FilteredPortSource.lean', 'purity lateB = 5249/13122')], d_purity),
    # Section 7
    R("K31", "Noisy two-wire preparation: best Bell overlaps over all output channels at clocks 0, 1, 2",
      [V(r"\(1/4\)", "src", "Fin.cases (1/4)"), V(r"\((2+\sqrt 2)/4\)", "src", "(2+Real.sqrt 2)/4"), V(r"\(1\)", "src", "fun _ => 1")],
      ["prop:countermodels"], [(SO, r"are \(1/4\), \((2+\sqrt 2)/4\) and \(1\)"), (SO, r"The value \(1/4\), at the empty initial")],
      26, "1/4", [("lean/SixBirdsBH/Decoding/Noisy/ClockProfile.lean", "def optimum : Fin 3 → ℝ := Fin.cases (1/4) (Fin.cases noisyQ (fun _ => 1))"),
                  ("lean/SixBirdsBH/Decoding/Noisy/NoisySource.lean", "def noisyQ : ℝ := (2+Real.sqrt 2)/4")], d_noisy),
    R("K32", "Clock regime: size and time schedule, the refuted linear budget and its deviation",
      [V(r"\(n=40(\nu+1)\)", "src", "N=40(r+1)"), V(r"\(t=n/4\)", "src", "t=N/4"), V(r"\(1/4\)", "src", "linear1/4"), V(r"\(1/25\)", "src", "fixed1/25")],
      ["prop:clocks"], [(SO, r"\(n=40(\nu+1)\) and \(t=n/4\)"), (SO, r"differs from \(1/4\) by more than \(1/25\)")],
      27, "clock", [("bridges/uniformity/terminal_evidence.json", "N=40(r+1),t=N/4"),
                    ("bridges/uniformity/terminal_evidence.json", "the proposed linear1/4 value is refuted: a fixed1/25 deviation has probability tending1")]),
    R("K32b", "Native iid ensemble on the common good event: least descriptive budget at every positive clock, and the descriptive recovery time",
      [V(r"\(0\)", "src", "descriptiveBudget (nativeSampledSchedule order h) c = 0", u=r"\((0,"), V(r"\(1\)", "src", "descriptiveCollapse (nativeSampledSchedule order h)=1", u=r"\((1,")],
      ["prop:clocks"], [(SO, r"\((0,n-t,n-t)\)"), (SO, r"\((1,n,n)\)")],
      27, "clock", [("lean/SixBirdsBH/Limits/NativeBudgetReturn.lean", "descriptiveBudget (nativeSampledSchedule order h) c = 0 ∧"),
                    ("lean/SixBirdsBH/Limits/NativeTimeReturn.lean", "descriptiveCollapse (nativeSampledSchedule order h)=1 ∧")]),
    R("K33", "Classical recovery from radiation before classical saturation (probability lower bound), at \\(m=1\\), \\(k=0\\) and even \\(n\\ge4\\) (the source requires \\(r\\ge2\\)); the Lean carrier has \\(n_{\\rm L}+1=2r\\) wires, and the paper's \\(n\\) is the total wire count",
      [V(r"\(1/9-2^{-n}\)", "der")], ["prop:clocks"], [(SO, r"at least \(1/9-2^{-n}\)")],
      27, "1/9", [("lean/SixBirdsBH/Limits/EarlyClassical/Return.lean", "1/9-1/(2 : ℝ)^(2*r)≤earlyClassicalProbability"),
                  ("lean/SixBirdsBH/Limits/EarlyClassical/Return.lean", "(physicalOrder : EarlyWires Z≃Fin (n+1))"),
                  ("lean/SixBirdsBH/Limits/EarlyClassical/Return.lean", "(hnr:n+1=2*r)"),
                  ("lean/SixBirdsBH/Limits/EarlyClassical/Return.lean", "theorem original_early_classical_explicit_error (r : ℕ) (hr:2≤r)")], d_early,
      "symbolic: with \\(n=n_{\\rm L}+1=2r\\), the source bound \\(1/9-2^{-2r}\\) is exactly \\(1/9-2^{-n}\\)"),
    R("K34", "Strict ordering: limits of its probability along even and odd \\(n\\)",
      [V(r"\((13-15\Cstab/B_{+})/64\)", "der"), V(r"\((13+15\Cstab/B_{+})/64\)", "der")],
      ["prop:clocks"], [(SO, r"tends to \((13-15\Cstab/B_{+})/64\) along even \(n\) and to \((13+15\Cstab/B_{+})/64\) along odd \(n\)")],
      27, "clock", [("lean/SixBirdsBH/Limits/OrderingStrictLimit.lean", "(𝓝 ((13-(-1 : ℝ)^delta*15*C/B)/64))"),
                    ("lean/SixBirdsBH/Limits/OrderingStrictLimit.lean", "(order : ∀M,EarlyWires (Z M)≃Fin (2*M+delta+2))")], d_parity,
      "specialized from the source's single limit \\((13-(-1)^\\delta 15C/B)/64\\) on \\(2M+\\delta+2\\) wires: \\(\\delta=0\\) for even \\(n\\), \\(\\delta=1\\) for odd; symbolic"),
    R("K35", "Selected native family: tolerance of the approximate good events",
      [V(r"\(\pi/10\)", "src", "theta=pi/10")], ["prop:clocks"], [(SO, r"at tolerance \(\pi/10\)")],
      27, "clock", [(CONTRACT, "theta=pi/10 in(3/10,1/3)")]),
    R("K36", "Out-of-sample forecast test: cells passed by head (entropy, resource, joint), and in total",
      [V(r"\(7/81\)", "der"), V(r"\(29/108\)", "der"), V(r"\(0/3\)", "der"), V("36 of 192", "der"), V("156", "der", u="156 failed")],
      ["prop:forecast"], [(SO, r"\(7/81\), \(29/108\) and \(0/3\)"), (SO, r"36 of 192 precommitted forecast cells passed and 156 failed")],
      28, "7/81", [], d_forecast),
    R("K37", "Classical class on the two-wire terminal carrier: targets and labels hit, and the coherent-class fraction",
      [V("two of six", "der"), V("eight of 24", "der"), V(r"\(1/3\)", "src", "=1/3")],
      ["prop:decoding-controls"], [(S07, r"they hit two of six distinct targets and eight of 24 uniform labels"), (S07, r"by the fraction \(1/3\)")],
      29, "1/3", [("lean/SixBirdsBH/Decoding/Counting.lean", "successfulClassicalTargets.card=2 ∧\n    successfulClassicalLabels.card=8"),
                  ("lean/SixBirdsBH/Decoding/Counting.lean", "(successfulClassicalTargets.card : ℚ)/allTargets.card=1/3")], d_counting),
    R("K38", "Radiation-only recovery with the full reference at clock \\(t\\): Bell overlap (upper bound), and the power of \\(\\mu_{\\rm JT}\\) in \\(|\\eta_\\mu|\\)",
      [V(r"\(1/4+\min(1,|\eta_\mu|t)\)", "src", "≤ 1 / 4 + min 1 (|η_μ| * t)"), V(r"\(\mu_{\rm JT}^{-44}\)", "src", "μ ^ (-44 : ℤ)")],
      ["prop:thermal"], [(SO, r"at most \(1/4+\min(1,|\eta_\mu|t)\)"), (SO, r"\(|\eta_\mu|=\eta_c\mu_{\rm JT}^{-44}\)")],
      30, "thermal", [('lean/SixBirdsBH/Access/ThermalCoolingHeralded.lean', '(Matrix.trace (thermalBellProjector * ρ_out)).re ≤ 1 / 4 + min 1 (|η_μ| * t)'),
                  ('lean/SixBirdsBH/Access/ThermalCoolingHeralded.lean', '|η_μ| = η_c * μ ^ (-44 : ℤ)')]),
    R("K39", "Normal-flux member: early unconditioned Bell YES probability, and the prefix purities of the finite Page comparison",
      [V(r"\(7/10\)", "src", "7/10 < mass"), V(r"\(2/3-1/128\)", "src", "(2:ℝ)/3 - 1/128 < purity B"), V(r"\(61/128\)", "src", "purity Z < 61/128")],
      ["prop:normalflux"], [(SO, r"Bell YES probability exceeds \(7/10\)"), (SO, r"above \(2/3-1/128\) and below \(61/128\)")],
      36, "61/128", [('lean/SixBirdsBH/Closure/Smoothness/NormalProgrammeGuarded.lean', '7/10 < mass (yes true) (blocks (Executed.group Executed.counted M) σ)'),
                  ('lean/SixBirdsBH/Closure/Smoothness/NormalProgrammeGuarded.lean', '(2:ℝ)/3 - 1/128 < purity D ∧ (2:ℝ)/3 - 1/128 < purity B'),
                  ('lean/SixBirdsBH/Closure/Smoothness/NormalProgrammeGuarded.lean', 'purity Z < 61/128')], d_normalflux),
    R("K40", "Normal-flux carrier, on the refined fixed member with the original Bell input on \\(D\\) and the reference, fixed formation (or its separately retained original purification) and the admitted empty context, at the complete cut after all captures and before the first \\(D\\)/\\(F\\) handoff: held-memory floor, and ceiling for every normal qubit-output decoder of the simultaneous field (permitted bound \\(e=1/64000\\))",
      [V(r"\(63999/64000\)", "src", ">=63999/64000"), V(r"\(32001/64000\)", "src", "<=32001/64000")],
      ["prop:normalflux-cont"], [(SO, r"squared Bell overlap at least \(63999/64000\)"), (SO, r"at most \(32001/64000\)")],
      36, "1/64000", [(NFJ, '"actual_held_memory_fidelity": ">=63999/64000"'), (NFJ, '"every_normal_field_decoder_fidelity": "<=32001/64000"'),
                      (NFJ, "e=1/64000"), (NFJ, "actual complete postcapture/pre-first-DF-handoff Cauchy cut and original Bell(D,Ref) input"),
                      (NFJ, "fixed formation (or separately retained original formation purification) and admitted empty observer Context")], d_memory),
    R("K41", "Normal-flux carrier: smallness of the retarded-time coefficient variation (hypothesis)",
      [V(r"\(\delta_{\rm rel}e^{\delta_{\rm rel}}<1/2\)", "src", "delta*exp(delta)<1/2")],
      ["prop:normalflux-cont"], [(SO, r"\(\delta_{\rm rel}e^{\delta_{\rm rel}}<1/2\)")],
      36, "1/2", [(NFC, "delta*exp(delta)<1/2")]),
    # Section 8
    R("K42", "Six-wire Gibbs description: intrinsic prediction deficit",
      [V(r"\((\ln 2)/3\)", "src", "Real.log 2 / 3")], ["prop:gibbs-deficit"], [(S08, r"\((\ln 2)/3\)")],
      7, "fibre", [("lean/SixBirdsBH/Dictionary/ThermalPackaging.lean", "ENNReal.ofReal (Real.log 2 / 3)")]),
    R("K43", "Neutral continuum inverse temperature, and the area density at which it holds",
      [V(r"\(\beta_\infty=8\pi M\)", "src", "8 * Real.pi * M"), V(r"\(a=4\ln2\)", "src", "a = 4 * Real.log 2")],
      ["prop:shells"], [(S08, r"\(\beta_\infty=8\pi M\) in the stated code units exactly when \(a=4\ln2\)")],
      8, "8\\pi", [("lean/SixBirdsBH/Thermodynamics/Norm/ShellCoefficient.lean", "neutralBetaLimit a M = 8 * Real.pi * M ↔ a = 4 * Real.log 2")], d_neutral),
    R("K44", "Conditional normalization of the shell entropy to the area law: the external coefficient, the converted inverse temperature, and the assumed global area curve",
      [V(r"\(1/(4G\hbar)\)", "src", "1 / (4 * G * hbar)"), V(r"\(8\pi GM/\hbar\)", "src", "8 * Real.pi * G * Mphys / hbar"), V(r"\(16\pi G^2M^2\)", "der")],
      ["prop:normalization"], [(S08, r"\(S_{\rm sh}=A_{\rm phys}/(4G\hbar)+s_0\)"), (S08, r"\(\sigma\ln2/(\alpha a)=1/(4G\hbar)\)"), (S08, r"\(\beta_{\rm phys}(M)=8\pi GM/\hbar\)"), (S08, r"\(A_{\rm phys}(M)=16\pi G^2M^2\)")],
      8, "8\\pi", [('lean/SixBirdsBH/Thermodynamics/Norm/Units.lean', 'physicalBeta a mu sigma Mphys = 8 * Real.pi * G * Mphys / hbar ↔ physicalAreaDensity alpha sigma a = 1 / (4 * G * hbar)'),
                  ('lean/SixBirdsBH/Thermodynamics/Norm/Units.lean', '16 * Real.pi * G ^ 2 * (physicalMass mu a s) ^ 2')], d_normalization),
    R("K45", "Emission law: energy at the spectral coordinate and the high-energy inverse thermal scale",
      [V(r"\(u_{\rm sp}^2/(4\Phi_{\rm em})\)", "der"), V(r"\(\beta_{\rm H}=4\pi\Phi_{\rm em}/u_{\rm sp}\)", "src", "4 * Real.pi * Φ / u")],
      ["prop:cooling"], [(SO, r"\(E(u_{\rm sp})=u_{\rm sp}^2/(4\Phi_{\rm em})\)"), (SO, r"\(\beta_{\rm H}=4\pi\Phi_{\rm em}/u_{\rm sp}\)")],
      9, "4\\pi", [('lean/SixBirdsBH/Replica/Gravitational/HawkingDropKernel.lean', 'def spectralEnergy (Φ u : ℝ) : ℝ := u ^ 2 / (4 * Φ)'),
                  ('lean/SixBirdsBH/Replica/Gravitational/HawkingDropKernel.lean', '(4 * Real.pi * Φ / u) * recoilFrequency Φ u x + Real.pi * x ^ 2 / u = 2 * Real.pi * x')], d_hawking, "symbolic: the drop \\(x(2u-x)/(4\\Phi)\\) at \\(x=u\\)"),
    R("K46", "Emission law: mean-drop coefficient \\(c_1\\) (the scaled rate carries \\(g^2u^4\\))",
      [V(r"\(c_1=2\zeta(3)/(3\pi^3)+2\zeta(5)/\pi^5\)", "src", ["let c₁ :=", "2 * (riemannZeta 3).re / (3 * Real.pi ^ 3) + 2 * (riemannZeta 5).re / Real.pi ^ 5"])],
      ["prop:cooling"], [(SO, r"c_1=2\zeta(3)/(3\pi^3)+2\zeta(5)/\pi^5")],
      9, "cooling", [('lean/SixBirdsBH/Replica/Gravitational/HawkingFirstPassage.lean', 'let c₁ := 2 * (riemannZeta 3).re / (3 * Real.pi ^ 3) + 2 * (riemannZeta 5).re / Real.pi ^ 5')], d_a1),
    R("K47", "Emission law: limiting normalized energy and scaled first-passage time to the fraction \\(\\vartheta\\)",
      [V(r"\((1+3c_1s_{\rm em})^{-2/3}\)", "der"), V(r"\((\vartheta^{-3/2}-1)/(3c_1)\)", "src", "(θ ^ (-(3 / 2) : ℝ) - 1) / (3 * c₁)")],
      ["prop:cooling"], [(SO, r"(1+3c_1s_{\rm em})^{-2/3}"), (SO, r"\((\vartheta^{-3/2}-1)/(3c_1)\)")],
      9, "cooling", [('lean/SixBirdsBH/Replica/Gravitational/HawkingFirstPassage.lean', '(1 + 3 * c₁ * s) ^ (-(2 / 3) : ℝ)'),
                  ('lean/SixBirdsBH/Replica/Gravitational/HawkingFirstPassage.lean', 'let t := (θ ^ (-(3 / 2) : ℝ) - 1) / (3 * c₁)')], d_path),
    R("K48", "Hard-clipped source along the original subsequence \\(D_N\\): liminf lower bound on the probability that the ground space has dimension at least two; on the protected diary code, the overlap on the clipping event and the limsup bound on the late source-averaged fidelity",
      [V(r"\(e^{-430}/9\)", "src", "exp (-430) / 9"), V(r"\(1/4\)", "src", "= 1 / 4", u=r"c_0\cdot\tfrac14"),
       V(r"\(1-e^{-430}/12\)", "src", "1 - exp (-430) / 12")],
      ["prop:cooling"], [(SO, r"liminf at least \(e^{-430}/9\)"), (SO, r"has limsup at most \(1-e^{-430}/12\)"), (APPG, r"(1-c_0)\cdot1+c_0\cdot\tfrac14")],
      9, "e^{-430}", [('lean/SixBirdsBH/Replica/Gravitational/BohrWardFullDraw.lean', 'ENNReal.ofReal (exp (-430) / 9) ≤ atTop.liminf'),
                  ('lean/SixBirdsBH/Replica/Gravitational/BohrWardFullDraw.lean', 'atTop.limsup (fun n => ∫ s, F n s ∂P n) ≤ 1 - exp (-430) / 12'),
                  ('lean/SixBirdsBH/Replica/Gravitational/BohrHardClip.lean', 'bohrDiaryFidelity (hardBohrEnergy a C y) O g Ω hδ (bohrTopDiary hD) n decoder = 1 / 4')], d_clip),
    R("K49", "DARK: Bell overlap of every radiation-only decoder of the protected diary (upper bound)",
      [V(r"\(1/4\)", "src", "= 1 / 4")], ["prop:cooling"],
      [(SO, r"every radiation-only decoder of its diary has Bell overlap at most \(1/4\)")],
      9, "cooling", [('lean/SixBirdsBH/Replica/Gravitational/BohrDarkRecovery.lean', '(bohrDarkRadiationDensity (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ hnonneg code hzero n)) = 1 / 4')]),
    R("K50", "Consecutive ratios of Catalan numbers (Dyck counts)", [V(r"\(2(2\ell+1)/(\ell+2)\)", "der")], [],
      [(APPG, r"2(2\ell+1)/(\ell+2)")], 8, "Dyck", [], d_catalan),
    R("K51", "Spectral divergence: the ratio \\(d_{\\rm int}=\\widehat p/p\\), where each interaction term takes \\(\\widehat p\\) Majoranas from each bank and each local term takes \\(p\\), at the source's own value and at the synchronized bare value",
      [V(r"\(d_{\rm int}=1/2\)", "src", "=1/2"), V(r"\(d_{\rm int}=2\)", "occ")], ["prop:spectral"], [(SO, r"\(d_{\rm int}=1/2\)"), (SO, r"\(d_{\rm int}=2\)")],
      10, "1/2", [("bridges/replica/gravitational_return/ORIGINAL_RATIO_BARE_CANONICAL_HEAT_OBSTRUCTION_RETURN_v01.json", "d=phat/p=1/2")]),
    # Section 9
    R("K52", "Greybody: evaluation point (the source writes \\(k\\) for \\(\\omega\\)) and the enclosures of the greybody factors of angular modes 0 and 1",
      [V(r"\(M=1\)", "src", "schwarzschildTransmission 1 hM"), V(r"\(\omega=\pi/2\)", "src", "(Real.pi / 2)"), V(r"\(\gamma_0\in[100/121,1]\)", "src", "hk 0 ∈ Icc (100 / 121) 1"), V(r"\(\gamma_1\in[4/49,1]\)", "src", "hk 1 ∈ Icc (4 / 49) 1")],
      ["prop:scalar"], [(S09, r"At \(M=1\) and \(\omega=\pi/2\)"), (S09, r"\(\gamma_0\in[100/121,1]\) and \(\gamma_1\in[4/49,1]\)")],
      12, "100/121", [('lean/SixBirdsBH/SoftHair/Greybody/JostSchwarzschild.lean', 'schwarzschildTransmission 1 hM (Real.pi / 2) hk 0 ∈ Icc (100 / 121) 1'),
                  ('lean/SixBirdsBH/SoftHair/Greybody/JostSchwarzschild.lean', 'schwarzschildTransmission 1 hM (Real.pi / 2) hk 1 ∈ Icc (4 / 49) 1')], d_greybody),
    # Section 10
    R("K53", "Type-A response at the high-arm endpoint: powers of \\(\\ell_{\\rm A}\\) in the slope and current bounds",
      [V(r"\(\ell_{\rm A}^{-15/2}\)", "src", "x ^ (-(15/2) : ℝ)"), V(r"\(\ell_{\rm A}^{-21/2}\)", "src", "x ^ (-(21/2) : ℝ)")],
      ["prop:typea"], [(SO, r"\(-c\ell_{\rm A}^{-15/2}\)"), (SO, r"\(-c'\ell_{\rm A}^{-21/2}\)")],
      34, "15/2", [('lean/SixBirdsBH/Singularity/HighCapReturn.lean', 'slope ≤ -(c/8 * K / 2) * x ^ (-(15/2) : ℝ)'),
                  ('lean/SixBirdsBH/Singularity/HighCapReturn.lean', 'current ≤ -(c/8 * K / (4 * R ^ 2)) * x ^ (-(21/2) : ℝ)')], d_typea),
    # Sections 11 and 13 and Appendix L: counts
    R("K54", "Checks passing in the public verification run", [V("1,325", "der")], [], [("sections/s13.tex", "All 1,325\nchecks passed")],
      None, None, [(RECEIPT, '"check_count": 1325')], d_checks),
    R("K55", "Duration of that run, seconds", [V("29,302", "der")], [], [("appendices/app_l.tex", "29,302 seconds")],
      None, None, [(RECEIPT, '"seconds": 29301.7')], d_seconds),
    R("K56", "Python tests passing in that run", [V("2,750", "src", "2750 passed", u="2,750")], [], [("sections/s13.tex", "2,750 tests passing")],
      None, None, [(PYTEST, "2750 passed")]),
    R("K57", "Declaration examinations by the 1,209 axiom checks of that run, counting repeats", [V("97,742", "der")], [], [("sections/s13.tex", "97,742 declaration examinations")],
      None, None, [], d_declarations),
    R("K58", "Candidate files in the bounded search of the private records", [V("3,037", "src", "3037", u="3,037")], [], [("sections/s11.tex", "3,037")],
      None, None, [("certificates/historical_record_search_counts_20261201.txt", "EXPANDED 3037")]),
    R("K59", "Declarations queried by the standalone audit file", [V("46", "der")], [], [("appendices/app_l.tex", "46 named declarations")],
      None, None, [], d_audit),
]

# Statement numerals that are not values of a quantity, by result and numeral, with their category.
# Categories: index (a wire, cut, clock, item, label, section or ordering); range (a range of a free
# parameter in a hypothesis); formula (part of an expression in a free size or family parameter);
# factor (a factor or exponent in front of an unspecified or symbolic quantity).
STRUCT = [
    ('thm:one', 'radiation Rényi-2', 'label'),
    ('thm:one', '\\(\\min\\{t,5-t\\}\\)', 'formula'),
    ('thm:one', '\\(P_1\\)', 'label'),
    ('thm:one', '\\(\\min\\{t,6-t\\}\\)', 'formula'),
    ('thm:one', '\\(P_2\\)', 'label'),
    ('thm:one', '\\(0,\\dots,5\\)', 'index'),
    ('thm:one', 'cut 3', 'index'),
    ('thm:one', 'cuts 3--5', 'index'),
    ('thm:one', '\\(00\\)', 'index'),
    ('thm:one', 'cut 1', 'index'),
    ('thm:one', '\\(01\\)', 'index'),
    ('thm:one', '\\(V_0,V_1\\)', 'label'),
    ('thm:one', '\\(P_4\\)', 'label'),
    ('thm:one', 'cut 4', 'index'),
    ('prop:samecut', 'classical Rényi-2', 'label'),
    ('prop:rankdeficit', 'radiation Rényi-2', 'label'),
    ('prop:rankdeficit', '\\(\\min\\{t,n-t\\}-1\\)', 'formula'),
    ('prop:wireminima', '\\(n\\ge2\\)', 'hypothesis'),
    ('prop:wireminima', '\\(m\\ge1\\)', 'hypothesis'),
    ('prop:wireminima', '\\(2^{m+k}\\)', 'formula'),
    ('prop:wireminima', '\\(2^k\\)', 'formula'),
    ('prop:wireminima', '\\(p+2\\le n\\)', 'hypothesis'),
    ('prop:wireminima', 'radiation Rényi-2', 'label'),
    ('prop:wireminima', '\\(\\min\\{p+1,n-p-1+m\\}\\)', 'formula'),
    ('prop:wireminima', '\\(n+m\\le2p\\)', 'formula'),
    ('prop:companions', '\\(\\min\\{t,n-t\\}>0\\)', 'hypothesis'),
    ('prop:companions', 'radiation Rényi-2', 'label'),
    ('prop:companions', '\\(2^{-n}\\)', 'formula'),
    ('prop:companions', '\\(2^n\\)', 'formula'),
    ('thm:closure', '\\(1-\\delta\\)', 'formula'),
    ('prop:approx', 'A_{\\rm err}=\\sum_{x}\\ \\sum_{t\\notin W}\\frac{2^{\\tau(t)}\\,\\bar P(t,x)-1}{2^{1/4}-1}', 'formula'),
    ('prop:decoding-compilers', '\\(m(4s+3)\\)', 'formula'),
    ('prop:decoding-compilers', '\\(m(4s+3)+1\\)', 'formula'),
    ('prop:decoding-compilers', '\\(m(12s+5)\\)', 'formula'),
    ('thm:closure', '\\(0\\le\\delta\\le1\\)', 'hypothesis'),
    ('prop:approx', '\\(n+1\\)', 'formula'),
    ('prop:approx', '\\((|W|+A_{\\rm err})/(n+1)\\)', 'formula'),
    ('thm:history', 'of item 4', 'index'),
    ('thm:repair', 'radiation Rényi-2', 'label'),
    ('prop:iid', '\\(n/2\\)', 'formula'),
    ('prop:lastemission', '\\(t=n-1\\)', 'formula'),
    ('prop:lastemission', '\\(\\ln((qn+1)/\\eta)\\)', 'formula'),
    ('prop:lastemission', '\\(-\\ln(1-\\eta+\\eta/(qn+1))\\)', 'formula'),
    ('thm:island', '\\(0,\\ldots,n-1\\)', 'index'),
    ('thm:island', '\\(5/(3n)\\)', 'formula'),
    ('thm:island', '\\(n\\ge2\\)', 'hypothesis'),
    ('thm:island', '\\(\\eta=1/n\\)', 'formula'),
    ('thm:island', '\\(n+1\\) entropy values', 'formula'),
    ('thm:island', '\\(1-\\eta\\)', 'formula'),
    ('thm:island', '\\(1/n+10\\ln n/(3n)\\)', 'formula'),
    ('thm:island', '\\(n=2h+\\meff\\)', 'formula'),
    ('prop:twotime', 'radiation Rényi-2', 'label'),
    ('prop:twotime', 'wires 0 and 2', 'index'),
    ('prop:codes', '\\(0,3,1,2\\)', 'index'),
    ('prop:codes', 'wire 0', 'index'),
    ('prop:codes', 'wire 3', 'index'),
    ('prop:codes', 'clocks 0 to 4', 'index'),
    ('prop:codes', 'wire 1', 'index'),
    ('prop:replica', '\\(\\kappa_{\\rm reg}^{-2}\\)', 'factor'),
    ('prop:replica', '\\(O(\\kappa_{\\rm reg}^{-4})\\)', 'factor'),
    ('prop:gram', '\\(U=A_{\\rm G}^{-1/2}K_{\\rm G}B_{\\rm G}^{-1/2}\\)', 'factor'),
    ('prop:gram', '\\(n\\ge4\\)', 'hypothesis'),
    ('prop:gram', '\\(N_{\\rm G}=2^n\\)', 'formula'),
    ('prop:gram', '\\(\\min(2,2\\nu\\eta_{\\rm net})\\)', 'formula'),
    ('prop:emission', '\\(\\epsilon_{\\rm acc}^2\\)', 'factor'),
    ('prop:collapse', '\\(1+1\\)', 'label'),
    ('prop:chronology', '\\(d_{\\rm in}=0\\)', 'index'),
    ('prop:sharedqubit', '\\(5/8+\\epsilon_{AB}+\\sqrt{3\\epsilon_{AB}}/2\\)', 'formula'),
    ('prop:sharedqubit', '\\(3/8-\\epsilon_{AB}-\\sqrt{3\\epsilon_{AB}}/2\\)', 'formula'),
    ('prop:realizations', '\\(1+1\\)', 'label'),
    ('prop:countermodels', '\\(I/2\\)', 'factor'),
    ('prop:clocks', '\\((n+m+k)/2\\)', 'formula'),
    ('prop:clocks', '\\(n/2\\)', 'formula'),
    ('prop:clocks', '\\((n+m)/2\\)', 'formula'),
    ('prop:clocks', '\\(L+1\\)', 'formula'),
    ('prop:clocks', '\\(3\\cdot4^{-L}\\)', 'formula'),
    ('prop:clocks', '\\(\\varphi<1\\)', 'hypothesis'),
    ('prop:clocks', '\\(\\bar t<1\\)', 'hypothesis'),
    ('prop:clocks', '\\(2\\bar t<1+\\varphi\\)', 'hypothesis'),
    ('prop:clocks', '\\(4^m\\)', 'formula'),
    ('prop:clocks', '\\(16^m\\)', 'formula'),
    ('prop:clocks', '\\(2\\bar t\\ge1+\\varphi\\)', 'hypothesis'),
    ('prop:clocks', '\\(\\varphi=1\\)', 'hypothesis'),
    ('prop:clocks', '\\((1-4^{-m})(1-\\bar t)\\)', 'formula'),
    ('prop:clocks', '\\((1-16^{-m})(1-\\bar t)\\)', 'formula'),
    ('prop:clocks', '\\(m=1\\)', 'hypothesis'),
    ('prop:clocks', '\\(k=0\\)', 'hypothesis'),
    ('prop:clocks', '\\(n\\ge4\\)', 'hypothesis'),
    ('prop:clocks', '\\(1-e^{-n}\\)', 'formula'),
    ('prop:clocks', 'the 127-qubit', 'label'),
    ('prop:decoding-controls', '\\(2^K\\)', 'formula'),
    ('prop:decoding-controls', '\\(2K\\)', 'formula'),
    ('thm:decoding', '\\(n\\ge4\\)', 'hypothesis'),
    ('thm:decoding', '\\(1-e^{-n}\\)', 'formula'),
    ('prop:thermal', '\\(\\eta_c>0\\)', 'hypothesis'),
    ('prop:thermal', '\\(C_0C_0^*-C_1C_1^*\\)', 'label'),
    ('prop:normalflux-cont', '\\(S_{\\rm out}\\ge\\log_2N_{\\rm sq}>\\log_2d_{\\rm out}\\ge S_{\\rm full\\,native}\\)', 'factor'),
    ('prop:fibre', '\\(d\\lambda^\\star/db=-1/\\operatorname{Var}_{\\lambda^\\star}(w)\\)', 'factor'),
    ('prop:shells', '\\(2^j\\)', 'formula'),
    ('prop:shells', '\\(S_j=j\\ln2\\)', 'formula'),
    ('prop:shells', '\\(r_0\\)', 'label'),
    ('prop:shells', '\\(r_1\\)', 'label'),
    ('prop:shells', '\\(Q_0\\)', 'label'),
    ('prop:shells', '\\(\\Phi_f=(Q_0+Q_1)/(2r_1)\\)', 'formula'),
    ('prop:shells', '\\(|Q|<r_0<r_1<r_2\\)', 'hypothesis'),
    ('prop:shells', '\\(Q^2\\)', 'formula'),
    ('prop:shells', '\\(r_0r_1r_2/(r_0+r_1+r_2)\\)', 'formula'),
    ('prop:shells', '\\(R/3<M<R/2\\)', 'formula'),
    ('prop:shells', '\\(0<M<R/3\\)', 'formula'),
    ('prop:catalan', '\\(\\ell\\ge1\\)', 'hypothesis'),
    ('prop:catalan', '\\(K(\\ell)\\ge\\ell+2\\)', 'formula'),
    ('prop:catalan', '\\(m_{\\rm Cat}>0\\)', 'hypothesis'),
    ('prop:catalan', '\\(2\\ln 4/m_{\\rm Cat}^2\\)', 'formula'),
    ('prop:catalan', '\\(O(1/\\ell)\\)', 'formula'),
    ('prop:normalization', '\\(S_{\\rm sh}=A_{\\rm phys}/(4G\\hbar)+s_0\\)', 'formula'),
    ('prop:normalization', '\\(\\alpha=G^2\\mu^2\\)', 'factor'),
    ('prop:normalization', '\\(s_{\\rm conv}=s_0\\)', 'label'),
    ('prop:normalization', '\\(a=4G\\hbar\\,\\sigma\\ln2/\\alpha\\)', 'factor'),
    ('prop:cooling', '\\(\\Phi_{\\rm em}>0\\)', 'hypothesis'),
    ('prop:cooling', '\\(u_{\\rm sp}=u_0\\)', 'label'),
    ('prop:cooling', '\\(s_{\\rm em}=g^2u_0^3t_{\\rm em}\\)', 'factor'),
    ('prop:cooling', '\\(0<\\vartheta<1\\)', 'hypothesis'),
    ('prop:cooling', '\\(\\boldsymbol\\chi=(\\chi_1,\\chi_2)\\)', 'label'),
    ('prop:cooling', '\\(\\mathcal Q_0+C_{\\boldsymbol\\chi}/D+o(D^{-1})\\)', 'formula'),
    ('prop:cooling', '\\(\\mathcal Q_0\\)', 'label'),
    ('prop:cooling', '\\(\\mathcal A_0\\)', 'label'),
    ('prop:cooling', '\\(\\mathcal A_0>0\\)', 'hypothesis'),
    ('prop:cooling', '\\(\\mathcal Q_0/\\mathcal A_0+C_{\\boldsymbol\\chi}/(D\\mathcal A_0)+o(D^{-1})\\)', 'formula'),
    ('prop:cooling', '\\(0<\\epsilon_{\\rm tol}<1\\)', 'hypothesis'),
    ('prop:cooling', '\\(1-2/D-(D-1)/D^2\\)', 'formula'),
    ('prop:spectral', '\\(\\varrho(t_{\\rm R})\\,\\delta_{\\varrho(t_{\\rm R})}+(1-\\varrho(t_{\\rm R}))\\,\\delta_0\\)', 'formula'),
    ('prop:spectral', '\\(\\varrho(t_{\\rm R})<1\\)', 'hypothesis'),
    ('prop:spectral', '\\((1-\\varrho(t_{\\rm R}))/2\\)', 'formula'),
    ('prop:spectral', '\\(F_{22}\\)', 'label'),
    ('prop:memory-sixwire', 'cut 4', 'index'),
    ('prop:memory-sixwire', 'cut 6', 'index'),
    ('prop:bms', '\\(C^0\\)', 'label'),
    ('prop:scalar', '\\(0\\)', 'index'),
    ('prop:scalar', '\\(1\\)', 'index'),
    ('prop:localization', '\\(1/K\\)', 'formula'),
    ('prop:localization', '\\(2/K\\)', 'formula'),
    ('prop:sampling', '0<r_{\\rm init}/E_{\\rm K}-\\lambda_{\\rm last}\\le\\delta_{\\rm s}/E_{\\rm K}', 'hypothesis'),
    ('prop:sampling', '\\(K_{\\rm s}=2^{j+2}\\)', 'formula'),
    ('prop:sampling', '\\(2M/r^3\\)', 'formula'),
    ('prop:sampling', '\\(1/(K_{\\rm s}+K_{\\rm s}^{-2})\\)', 'formula'),
    ('prop:sampling', '\\(A_{\\rm s}K_{\\rm s}^3\\)', 'formula'),
    ('prop:sampling', '\\(A_{\\rm s}=2M/r_{\\rm init}^3\\)', 'formula'),
    ('prop:sampling', '\\(\\mu_{\\rm s}\\ge(A_{\\rm s}/2)K_{\\rm s}^2\\)', 'formula'),
    ('prop:sampling', '\\(4/K_{\\rm s}\\)', 'formula'),
    ('prop:sampling', '\\(q_{\\rm s}=(1+\\mu_{\\rm s})^{-1}\\)', 'formula'),
    ('prop:stationary', '\\(C^0\\)', 'label'),
    ('prop:stationary', '\\(0<|a|<M\\)', 'hypothesis'),
    ('prop:stationary', '\\(C^2\\)', 'label'),
    ('prop:typea', '\\(C^2\\)', 'label'),
    ('prop:wireminima', 'm+k+2', 'formula'),
    ('prop:wireminima', 'm+4', 'formula'),
    ('thm:entropy', 'S_{2,\\mathrm{rd}}', 'label'),
    ('thm:entropy', 'a_{\\rm tr}^{4\\gamma_{\\rm tr}-\\beta_{\\rm tr}}', 'factor'),
    ('thm:entropy', '\\(\\gamma_{\\rm tr}<\\beta_{\\rm tr}/4\\)', 'hypothesis'),
    ('thm:entropy', '\\tfrac12', 'factor'),
    ('thm:entropy', 'c_4a', 'label'),
    ('prop:normalization', '\\sigma\\ln2/(\\alpha a)', 'factor'),
]
STRUCT_CATEGORIES = {
    "index": "the index or label of a wire, cut, clock, item, angular mode, input, formation or ordering",
    "label": r"part of the name of a symbol or object: a subscript, R\'enyi-2, \(1+1\), \(C^0\), \(C^2\) or the 127-qubit instance",
    "hypothesis": "a value or range of a free parameter assumed in a hypothesis",
    "formula": "part of an expression or relation in free size, family or model parameters, including the subscripts of its symbols",
    "factor": "a factor, exponent or base in a symbolic formula",
}

NUM = re.compile(r"(?<![\d.])\d+(?:\.\d+)?(?:/\d+)?")
WORDS = {"one half": "1/2"}
SUBSCRIPTS = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")


ABOUT = re.compile(r"\\\((\d+)/(\d+)\\\) \(about \\\((0\.(\d+))\\\)\)")


def mask(t):
    """Hide the digits of cross-references, so that only numerals of the text are scanned (length kept).
    A rounded decimal printed as "(about x)" right after an exact fraction is also hidden: it is a display
    of that fraction, not a bound, and check_roundings() verifies it separately."""
    t = re.sub(r"\\(?:ref|eqref|label|cite)\{[^}]*\}", lambda m: re.sub(r"\d", "#", m.group(0)), t)
    return ABOUT.sub(lambda m: m.group(0)[:m.start(3) - m.start(0)] + re.sub(r"\d", "#", m.group(3)) + m.group(0)[m.end(3) - m.start(0):], t)


def check_roundings():
    """Every "(about x)" in a statement must follow an exact fraction a/b and equal a/b rounded to the
    printed number of decimals; a bare "(about" elsewhere in a statement is a failure."""
    fails, n = [], 0
    for rel, lab, body in statements_raw():
        for m in ABOUT.finditer(body):
            n += 1
            a, b, x, dec = int(m.group(1)), int(m.group(2)), m.group(3), m.group(4)
            if f"{a / b:.{len(dec)}f}" != x:
                fails.append(f"ROUNDING: {lab}: {a}/{b} is not about {x}")
        if body.count("(about \\(") != len(ABOUT.findall(body)):
            fails.append(f"ROUNDING: {lab}: an 'about' decimal does not follow an exact fraction")
    return fails, n


def tokens(t):
    """The numerals of a printed value or a source fragment, after normalizing fractions, thousands
    separators, spacing and the listed number words."""
    t = norm(t).translate(SUBSCRIPTS)
    for w, v in WORDS.items():
        t = t.replace(w, v)
    t = re.sub(r"\\[dt]?frac(\d)(\d)", r"\1/\2", t)
    t = re.sub(r"\\[dt]?frac\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}\{([^{}]*)\}", r"(\1)/(\2)", t)
    t = re.sub(r"(\d),(\d{3})(?!\d)", r"\1\2", t)
    t = re.sub(r"\s+", "", t)
    return sorted(NUM.findall(mask(t)))


def subset(a, b):
    b = list(b)
    for x in a:
        if x not in b:
            return False
        b.remove(x)
    return True


def statements_raw():
    out = []
    for rel in [f"sections/s{n:02d}.tex" for n in range(2, 11)] + [SO]:
        s = re.sub(r"(?<!\\)%.*", "", text(f"paper/manuscript/{rel}"))
        for m in re.finditer(r"\\begin\{(theorem|proposition)\}(\[[^\]]*\])?\\label\{([^}]+)\}(.*?)\\end\{\1\}", s, re.S):
            out.append((rel, m.group(3), norm(m.group(4))))
    return out


def statements():
    out = []
    for rel in [f"sections/s{n:02d}.tex" for n in range(2, 11)] + [SO]:
        s = re.sub(r"(?<!\\)%.*", "", text(f"paper/manuscript/{rel}"))
        for m in re.finditer(r"\\begin\{(theorem|proposition)\}(\[[^\]]*\])?\\label\{([^}]+)\}(.*?)\\end\{\1\}", s, re.S):
            out.append((rel, m.group(3), mask(norm(m.group(4)))))
    return out


def show(snip):
    """A structural snippet as printed in the appendix: math kept, text set upright."""
    if snip.startswith("\\("):
        return snip
    if any(ch in snip for ch in "\\^_+"):
        return "\\(" + snip + "\\)"
    return "``" + snip + "''"


def bare(t):
    return norm(t).replace(r"\(", "").replace(r"\)", "").strip()


def main():
    fails = []
    how_rows = {}
    for r in C:
        # USE: each component occurs in one of the row's manuscript passages, each passage in its file.
        for u, lit in r["uses"]:
            if not contains("paper/manuscript/" + u, lit):
                fails.append(f"{r['id']} USE: {lit!r} not in {u}")
        for c in r["comps"]:
            if not any(bare(c["u"]) in bare(lit) for _, lit in r["uses"]):
                fails.append(f"{r['id']} USE: component {c['u']!r} in no listed passage")
        # SOURCE: each literal is in its file; each source-bound component lies inside one literal.
        for p, lit in r["src"]:
            if not p.startswith(PUBLIC):
                fails.append(f"{r['id']} SOURCE: {p} is not in the public repository")
            if not contains(p, lit):
                fails.append(f"{r['id']} SOURCE: {lit!r} not in {p}")
        for c in r["comps"]:
            if c["k"] == "src":
                for frag in c["p"]:
                    if not any(norm(frag) in norm(lit) for _, lit in r["src"]):
                        fails.append(f"{r['id']} SOURCE: component {c['d']!r} bound to {frag!r}, which no source literal contains")
                have = [a for frag in c["p"] for x in tokens(frag) for a in x.split("/")]
                if not subset([a for x in tokens(bare(c["d"])) for a in x.split("/")], have):
                    fails.append(f"{r['id']} SOURCE: the fragments bound to {c['d']!r} do not carry all its numerals")
            if c["k"] == "der" and r["der"] is None:
                fails.append(f"{r['id']} DERIVE: component {c['d']!r} marked derived without a derivation")
        if r["der"] is not None and not r["der"]():
            fails.append(f"{r['id']} DERIVE: {r['der'].__name__} failed")
        parts = []
        for k, name in (("src", "source literal"), ("der", (r["derlabel"] or LABEL.get(r["der"], "")) if r["der"] else "derived"),
                        ("occ", "occurrence only")):
            cs = [c["d"] for c in r["comps"] if c["k"] == k]
            if cs:
                parts.append(f"{name}: " + ", ".join(cs) if len(r["comps"]) > 1 else name)
        if r["der"] is not None and not any(c["k"] == "der" for c in r["comps"]):
            parts.append(r["derlabel"] or LABEL[r["der"]])
        how_rows[r["id"]] = "; ".join(parts)
    # COVERAGE: every numeral of every statement must lie, at its own position, inside a printed value
    # of a row that names the result (found within one of the row's passages), and be one of the numerals
    # of that row's displayed value; otherwise it must lie inside a listed structural snippet.
    uncovered, used_struct, nstruct = [], set(), 0
    for f, lab, body in statements():
        spans = []
        for r in C:
            if lab not in r["res"]:
                continue
            for u, lit in r["uses"]:
                if u != f:
                    continue
                nl = mask(norm(lit))
                i = body.find(nl)
                while i >= 0:
                    seg = body[i:i + len(nl)]
                    for c in r["comps"]:
                        for form in dict.fromkeys((norm(c["u"]), bare(c["u"]))):
                            k = seg.find(form)
                            while k >= 0:
                                spans.append((i + k, i + k + len(form), tokens(bare(c["d"]))))
                                k = seg.find(form, k + 1)
                    i = body.find(nl, i + 1)
        sspans = []
        for (sl, snip, cat) in STRUCT:
            if sl != lab:
                continue
            for form in dict.fromkeys((snip, snip[2:-2] if snip.startswith("\\(") and snip.endswith("\\)") else snip)):
                k = body.find(form)
                while k >= 0:
                    sspans.append((k, k + len(form), (sl, snip)))
                    k = body.find(form, k + 1)
        for m in NUM.finditer(body):
            v = m.group(0)
            if any(a <= m.start() and m.end() <= b and v in toks for a, b, toks in spans):
                continue
            hit = [key for a, b, key in sspans if a <= m.start() and m.end() <= b]
            if hit:
                used_struct.update(hit)
                nstruct += 1
                continue
            uncovered.append(f"{lab} [{v}] ...{body[max(0, m.start() - 60):m.end() + 30]}")
    for u in uncovered:
        fails.append(f"COVERAGE: {u}")
    for sl, snip, cat in STRUCT:
        if (sl, snip) not in used_struct:
            fails.append(f"STRUCT: {snip!r} in {sl} contains no uncovered numeral of that statement")
        if cat not in STRUCT_CATEGORIES:
            fails.append(f"STRUCT: unknown category {cat!r}")
    rows = ["% Generated by paper/prep/tools/constants_check.py; do not edit by hand.",
            "\\begin{landscape}",
            "{\\footnotesize\\setlength{\\tabcolsep}{3pt}",
            "\\begin{longtable}{@{}>{\\raggedright\\arraybackslash}p{0.10\\linewidth}"
            ">{\\raggedright\\arraybackslash}p{0.37\\linewidth}"
            ">{\\raggedright\\arraybackslash}p{0.21\\linewidth}"
            ">{\\raggedright\\arraybackslash}p{0.24\\linewidth}l@{}}",
            "\\caption{The numerical constants of the statements, grouped by section in the order of the statements, then constants of the proofs and of the evidence record; each with its result, quantity, carrier and scope, its value, how it is checked, and its fixed script ID.}\\label{tab:constants}\\\\",
            "\\toprule", "Result & Quantity and scope & Value & Checked against & ID\\\\", "\\midrule", "\\endfirsthead",
            "\\multicolumn{5}{@{}l}{\\emph{Table~\\ref{tab:constants}, continued.}}\\\\",
            "\\toprule", "Result & Quantity and scope & Value & Checked against & ID\\\\", "\\midrule", "\\endhead",
            "\\bottomrule", "\\endfoot", "\\bottomrule", "\\endlastfoot"]
    order = statement_order()
    far = (len(BODY_ORDER), 2, 0)
    def rkey(r):
        return min((order.get(x, far) for x in r["res"]), default=far), natkey(r["id"])
    prev = None
    for r in sorted(C, key=rkey):
        refs = ", ".join(resname(x) for x in r["res"]) if r["res"] else ("Proofs" if r["id"] in ("K29", "K30", "K50") else "Record")
        q = r["q"]
        sec = rkey(r)[0][0]
        if sec != prev:
            name = (secname(sec, order)
                    if sec < len(BODY_ORDER) else "\\emph{Constants of the proofs and of the evidence record}")
            rows.append(f"\\multicolumn{{5}}{{@{{}}l}}{{{name}}}\\\\*")
            prev = sec
        else:
            rows.append("\\rowrule")
        rows.append(f"{refs} & {q} & {'; '.join(c['d'] for c in r['comps'])} & {how_rows[r['id']]} & {r['id']}\\\\")
    rows += ["\\end{longtable}}", "\\end{landscape}", ""]
    # The structural snippets go to the evidence bundle, not the paper (owner decision 58).
    by = {}
    for lab, snip, cat in STRUCT:
        by.setdefault(lab, []).append((snip, cat))
    md = ["# Structural numerals of the statements",
          "",
          "Generated by `paper/prep/tools/constants_check.py`; do not edit by hand. The coverage check reads every",
          "numeral in the statements of Sections 2-10 and Appendix A at its own position. Each must either be one of",
          "the numerals of a printed value of a constants-table row for that same result, found within one of that",
          "row's listed passages, or lie inside one of the snippets below listed for that statement, with its",
          "category. A snippet exempts only the numerals inside its own occurrences. The snippets are LaTeX source.",
          "",
          "Categories:", ""]
    md += [f"- **{k}**: {d}" for k, d in STRUCT_CATEGORIES.items()]
    md += [""]
    for lab in sorted(by, key=lambda l: order.get(l, far)):
        md.append(f"## `{lab}`")
        md.append("")
        md += [f"- `{snip}` ({cat})" for snip, cat in by[lab]]
        md.append("")
    STRUCT_OUT.write_text("\n".join(md), encoding="utf-8")
    OUT.write_text("\n".join(rows), encoding="utf-8")
    rf, nround = check_roundings()
    fails += rf
    for f in fails:
        print("FAIL", f)
    print(f"{nround} rounded decimals checked against their exact fractions")
    nnum = sum(len(NUM.findall(b)) for _, _, b in statements())
    print(f"{len(C)} rows; {nnum} statement numerals, {nstruct} inside {len(STRUCT)} structural snippets, {len(uncovered)} uncovered; "
          f"{len(fails)} failures; table written to {OUT.relative_to(ROOT)}")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
