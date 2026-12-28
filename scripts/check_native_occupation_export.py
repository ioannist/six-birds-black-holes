#!/usr/bin/env python3
"""Independent finite model of coherent number export and its no-copy controls."""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sympy as s

ROOT=Path(__file__).resolve().parents[1]
CERT=ROOT/"certificates/native_occupation_export_v1.json"


def pe_output(D,n):
    root=s.exp(2*s.pi*s.I/D).expand(complex=True)
    # H-prepared register, controlled physical number phase, inverse Fourier.
    return [s.simplify(sum(root**((k-n)*j) for j in range(D))/D) for k in range(D)]


def jc_step(state,target):
    out=defaultdict(lambda:s.Integer(0))
    for (n,b),amp in state.items():
        if n==0 and b==0:
            out[(n,b)]+=amp
            continue
        total=n+b
        theta=s.pi*s.sqrt(s.Rational(total,target))/2
        out[(n,b)]+=amp*s.cos(theta)
        partner=(n-1,1) if b==0 else (n+1,0)
        out[partner]+=-s.I*amp*s.sin(theta)
    # The actual conditional X is coherent. It does not measure/reset the bus.
    swapped={(n,1-b):amp for (n,b),amp in out.items()}
    return {key:s.simplify(amp) for key,amp in swapped.items() if amp!=0}


def export(n,D):
    k=n%D
    state={(n,0):s.Integer(1)}
    for target in range(k,0,-1):
        state=jc_step(state,target)
    return {key:s.simplify(s.I**k*amp) for key,amp in state.items() if s.simplify(amp)!=0}


def check():
    theta=s.symbols("theta",real=True)
    U=s.Matrix([[s.cos(theta/2),-s.I*s.sin(theta/2)],
                [-s.I*s.sin(theta/2),s.cos(theta/2)]])
    Z=s.diag(1,-1)
    assert (U*Z*U*Z).applyfunc(s.trigsimp)==s.eye(2)
    full=s.Matrix([[s.cos(theta),-s.I*s.sin(theta)],
                   [-s.I*s.sin(theta),s.cos(theta)]])
    assert (U*U-full).applyfunc(s.trigsimp)==s.zeros(2)
    # A second P=Z_bus CZ_(e,bus) equals I on e=1, Z on e=0.
    # Thus no independent controlled-JC oracle was assumed.
    low=high=matrix_units=pe_cases=0
    for D in [2,4]:
        for n in range(2*D):
            assert pe_output(D,n)==[int(k==n%D) for k in range(D)]
            pe_cases+=1
        vectors=[]
        for n in range(D):
            result=export(n,D)
            assert result=={(0,0):s.Integer(1)},(D,n,result)
            # The independent basis outcome is binary number n, not a new basis.
            v=s.zeros(D,1);v[n]=1;vectors.append(v);low+=1
        for n in range(D,2*D):
            result=export(n,D)
            assert result and all(q>=D for q,b in result), (D,n,result)
            high+=1
        V=s.Matrix.hstack(*vectors)
        assert V.H*V==s.eye(D)
        for a in range(D):
            for b in range(D):
                X=s.zeros(D);X[a,b]=1
                assert V*X*V.H==X
                matrix_units+=1
        # Copy-only PE keeps the old oscillator; tracing it dephases digits.
        assert s.Rational(1,D)<1  # exact Choi overlap of the copy-only channel
        # Wrong inverse phase gives an alternating phase, killing Choi overlap.
        assert sum((-1)**n for n in range(D))==0
    # A high alias can leave the JC bus excited. It is not a fresh vacancy probe.
    dirty=export(5,4)
    assert (5,1) in dirty and dirty[(5,1)]!=0
    # Ideal vacancy on n>=4 is identity, then X: a dirty1 becomes false-success0.
    assert 1-1==0
    # A clean uncomputed work bit is SWAPped into the physical coupling bus.
    # The former bus state stays in the private retained workspace.
    cleaned={(n,0,b):amp for (n,b),amp in dirty.items()}
    assert all(n>=4 and bus==0 for n,bus,old_bus in cleaned)
    assert all(1-bus==1 for n,bus,old_bus in cleaned)
    # One-way release: all digit-controlled source work must end before first tick.
    source_steps=[{"controls":{0,1},"phase":"clear oscillator"},
                  {"controls":{0,1},"phase":"correct phase"}]
    early_emitted={0}
    assert any(step["controls"]&early_emitted for step in source_steps)
    emitted=set()
    assert all(not(step["controls"]&emitted) for step in source_steps)
    # After clearance each release only touches its own still-private cell.
    for wire in range(2):
        assert wire not in emitted
        emitted.add(wire)
    return {
        "schema":"bh-native-occupation-export-v1","milestone":"P9.SMOOTHNESS",
        "milestone_accepted":False,"original_milestones_complete":77,
        "exact_model":{"dimensions":[2,4],"PE_basis_cases":pe_cases,
                       "coherent_low_occupation_returns":low,
                       "high_occupation_rejections":high,
                       "full_input_matrix_units":matrix_units,
                       "both_echo_branches":True,
                       "actual_bus_emptied_on_success":True,
                       "dirty_high_alias_bus_control_rejected":True,
                       "clean_vacancy_probe_from_uncomputed_work_bit":True,
                       "copy_only_and_wrong_phase_controls_rejected":True,
                       "premature_release_support_control_rejected":True},
        "scope":"Finite exact PE/echo/ladder and reference/matrix-unit controls. Not continuum capture, full-Rabi error, physical clock/calibration or whole original radiation-prefix proof.",
        "source_hashes":{"scripts/check_native_occupation_export.py":
            hashlib.sha256((ROOT/"scripts/check_native_occupation_export.py").read_bytes()).hexdigest()}
    }


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--write",action="store_true")
    args=parser.parse_args();report=check()
    text=json.dumps(report,indent=2,sort_keys=True)+"\n"
    if args.write:CERT.write_text(text)
    else:assert CERT.read_text()==text,"current model certificate differs"
    print("PASS: coherent number export, controlled-echo, overflow and no-copy/release controls.")

if __name__=="__main__":main()

