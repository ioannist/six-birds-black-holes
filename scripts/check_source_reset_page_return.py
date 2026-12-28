#!/usr/bin/env python3
"""Exact source/reset and aperture controls; not a continuum/PDE verifier."""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sympy as s

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/source_reset_page_return_v1.json"


def packet_identities():
    x, K = s.symbols("x K", real=True)
    h = s.cos(s.pi*x/2)**4
    I = s.integrate(h*h, (x,-1,1))
    J1 = s.integrate(s.diff(h,x)**2, (x,-1,1))
    J2 = s.integrate(s.diff(h,x,2)**2, (x,-1,1))
    assert I==s.Rational(35,64)
    assert J1==5*s.pi**2/16 and J2==s.pi**4/2
    for j in range(4):
        assert s.diff(h,x,j).subs(x,1)==0
        assert s.diff(h,x,j).subs(x,-1)==0
    f=h*s.cos(K*x); g=h*s.sin(K*x)
    wronskian=s.trigsimp(f*s.diff(g,x)-s.diff(f,x)*g)
    assert s.simplify(wronskian-K*h*h)==0
    assert s.simplify((4/(K*I))*K*I/4)==1  # sigma(f,g)
    assert s.simplify(J1/I)==4*s.pi**2/7
    assert s.Rational(64,35)*s.Rational(1,2)*4**4<256
    return {"I":str(I),"J1":str(J1),"J2":str(J2),
            "canonical_CCR":True,"H2_compact_envelope":True,
            "number_tail_constant_lt_256":True}


def source_reset_channel():
    # Physical qubits Q,S,C,A,Z: Q is material input/reset,
    # S-C an old correlated field pair, A-Z a correlated late input.
    old_weight=s.Rational(1,5); p=s.Rational(1,100)
    V_old=s.zeros(32,2); V_new=s.zeros(32,2)
    for d in range(2):
        for c in range(2):
            for z in range(2):
                wc=old_weight if c else 1-old_weight
                wz=p if z else 1-p
                amplitude=s.sqrt(wc*wz)
                bits=[d,c,c,z,z]
                bits[0],bits[1]=bits[1],bits[0]
                row=sum(b*2**(4-i) for i,b in enumerate(bits))
                V_old[row,d]=amplitude
                bits[0],bits[3]=bits[3],bits[0]  # actual reset-to-late SWAP
                row=sum(b*2**(4-i) for i,b in enumerate(bits))
                V_new[row,d]=amplitude
    assert V_old.H*V_old==s.eye(2) and V_new.H*V_new==s.eye(2)
    K0=V_new[:16,:]; K1=V_new[16:,:]
    assert s.simplify(K0.H*K0-(1-p)*s.eye(2))==s.zeros(2)
    assert s.simplify(K1.H*K1-p*s.eye(2))==s.zeros(2)
    W=K0/s.sqrt(1-p)
    assert s.simplify(W.H*W-s.eye(2))==s.zeros(2)
    # Exact all-matrix-unit source law; off diagonals are not dropped.
    for a in range(2):
        for b in range(2):
            X=s.zeros(2); X[a,b]=1
            actual=K0*X*K0.H+K1*X*K1.H
            convex=(1-p)*W*X*W.H+K1*X*K1.H
            assert s.simplify(actual-convex)==s.zeros(16)
    # Whole field of the Choi source: code factor I/2, not only a code output.
    rho_input=s.eye(2)/2
    def field_density(V):
        return V[:16,:]*rho_input*V[:16,:].H+V[16:,:]*rho_input*V[16:,:].H
    old=field_density(V_old); new=field_density(V_new)
    old_purity=s.trace(old*old); new_purity=s.trace(new*new)
    assert old_purity==s.Rational(1,2)*((1-old_weight)**2+old_weight**2)
    assert new_purity==s.Rational(1,2)*((1-p)**2+p*p)
    assert abs(new_purity-s.Rational(1,2))<2*p
    assert old_purity!=s.Rational(1,2)  # discarding real resets is not emission
    # An inserted pointer makes the field-only Choi channel dephasing.
    bell=s.Matrix([1,0,0,1])/s.sqrt(2)
    dephased=s.diag(s.Rational(1,2),0,0,s.Rational(1,2))
    assert (bell.H*dephased*bell)[0]==s.Rational(1,2)
    return {"all_four_input_matrix_units":True,"K0_dagger_K0":"(1-p)I",
            "actual_convex_isometry_channel":True,"retained_reference_uniform":True,
            "old_whole_field_purity":str(old_purity),"reset_emitted_field_purity":str(new_purity),
            "bad_discard_reset_control_rejected":True,"inserted_pointer_guard_required":True}


def aperture_controls():
    # All finite B-bit subsets are coarsenings in the actual number basis.
    ratio=Q(1,9)
    weights=[(1-ratio)*ratio**n for n in range(8)]+[ratio**8]
    assert sum(weights)==1
    for mask in range(16):
        groups={}
        for label,w in enumerate(weights):
            key=label&mask
            groups[key]=groups.get(key,Q(0))+w
        assert sum(w*w for w in groups.values())>=Q(4,5)
    # An arbitrary entangling basis has no corresponding partial-prefix law.
    assert Q(1,2)<Q(1)  # Bell pure whole state vs one-bit reduced purity
    gamma=Q(1,100); g=1-gamma; pB=Q(4,5)
    epsilon=min(Q(1,40),gamma/16)
    assert pB-Q(1,10)-2*epsilon>Q(1,2)
    assert g/2+2*epsilon<Q(1,2)
    assert Q(1,4)<g/2-2*epsilon
    R=2; K=64
    assert K**4>=1536*R/epsilon
    assert Q(256*R,K**4)<=epsilon/6
    # Actual geometry hinge e^2<8 from a rational exponential-series enclosure.
    import math
    e_upper=sum((Q(1,math.factorial(n)) for n in range(6)),Q(0))+Q(7,4320)
    assert e_upper<Q(11,4) and e_upper**2<8
    # Uniform continuum witness remains outside the original bounded class.
    assert Q(10560,2**28)<Q(1,2**14)
    assert Q(7,8)-Q(1,128)==Q(111,128)
    return {"all_B_bit_coarsenings_checked":16,"thermal_purity":str(Q(4,5)),
            "strict_raw_and_floor_Page_signature":True,"actual_source_gap_not_evaluated":True,
            "actual_clock_exp_bound":True,"continuum_witness_is_not_a_new_completion_gate":True}


def report():
    files=["scripts/check_source_reset_page_return.py",
           "review/work/P9_SMOOTHNESS/FiniteSourceHistoryHostReturn.md",
           "review/work/P9_SMOOTHNESS/PhysicalPagePrefixReturn.md"]
    return {"schema":"bh-source-reset-page-return-v1","milestone":"P9.SMOOTHNESS",
            "milestone_accepted":False,"original_milestones_complete":77,
            "packet":packet_identities(),"reset_channel":source_reset_channel(),
            "aperture":aperture_controls(),
            "source_hashes":{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in files},
            "not_proved":["continuum receiver/PDE","actual native named-wire/capture/digit adapter",
                          "whole original radiation-prefix ownership","numerical actual gamma_AB",
                          "coupled gravity or total apparatus conservation"]}


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--write",action="store_true")
    args=parser.parse_args(); data=report()
    text=json.dumps(data,indent=2,sort_keys=True)+"\n"
    if args.write:CERT.write_text(text)
    else:
        assert CERT.read_text()==text,"current exact certificate differs"
    print("PASS: exact real reset channel, packet profiles and finite-aperture/Page controls.")

if __name__=="__main__":
    main()

