#!/usr/bin/env python3
"""The actual central processor after the two prescribed null channels.

StoppedInfaller.timed proves delivery in the two different null charts.
Here we check the six-wire order at its output and account for the full
proper time of local storage and processing. The input labels are raw
local readings, before any nonlocal parity or acceptance calculation.
"""
from collections import Counter
from itertools import product
from fractions import Fraction as Q

if __package__:
    from . import check_matched_readout_execution as proc
else:
    import check_matched_readout_execution as proc


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def verify():
    check(proc.ARRIVALS == ("za", "zb", "xa", "xb", "fa", "fb"), "arrival order")
    actions = list(proc.handler())
    count = Counter(g.op for g in actions)
    check(count == Counter(new=16, H=12, X=8, T=150, CX=121), "processor word")
    # Two eleven-place station tapes, charge both latch and read,
    # including the unused places. Wait in a zero-drift store between
    # arrivals. The duration unit here is M/40000 of infaller time.
    width = (1+2)*2 + 2*2 + 1
    total = 2*2*width + len(actions)
    check(total <= 360 and Q(360, 40000) < Q(1, 100), "proper processing time")
    check(proc.run_handler(actions) == 128, "six-bit measurement with both target columns")
    observed = set()
    yes = corrupted = 0
    for za, xa, fa, zb, xb, fb in product((0, 1), repeat=6):
        a = (za, xa, fa) + (0,)*(width-3)
        b = (zb, xb, fb) + (0,)*(width-3)
        c = (((xa ^ xb, za ^ zb), (za, xa)), (fa, fb))
        observed.add(c)
        ((phase, parity), (z, x)), (flag, other) = c
        check(a[:3] == (z, x, flag) and b[:3] == (parity ^ z, phase ^ x, other),
              "sendA/sendB")
        inputs = (a[0], b[0], a[1], b[1], a[2], b[2])
        check(proc.old.register(inputs) == c, "reassembled label")
        bit = proc.old.handler(inputs)
        check(bit == int(a[:2] == b[:2] and a[2] == b[2] == 0), "accept")
        yes += bit
        corrupted += proc.old.handler(inputs[:-1] + (1,))
    check((len(observed), yes, corrupted) == (64, 4, 0), "erased B flag")
    return {"received": len(observed), "yes labels": yes, "erased yes": corrupted,
            "station capacity": width, "central slots": total}


if __name__ == "__main__":
    print(verify())
