"""Independent finite-image and legacy-pivot controls for packed elimination."""

import itertools
from functools import reduce
from operator import xor

import pytest

from six_birds_bh.stabilizer import binary_rank


def legacy_pivot_rank(rows):
    # The original dictionary/leading-bit routine, retained only as a control.
    pivots = {}
    for row in rows:
        while row:
            column = row.bit_length() - 1
            if column in pivots:
                row ^= pivots[column]
            else:
                pivots[column] = row
                break
    return len(pivots)


def image_size(rows):
    return len({reduce(xor, (row for row, c in zip(rows, coefficients) if c), 0)
                for coefficients in itertools.product([0, 1], repeat=len(rows))})


def test_column_elimination_exhaustive_small_matrices():
    # All binary matrices with <=3 rows and <=4 columns, including zero,
    # duplicate, dependent, permuted and empty rows/columns.
    for width in range(5):
        for length in range(4):
            for rows in itertools.product(range(1 << width), repeat=length):
                rank = binary_rank(iter(rows), width=width)
                assert rank == binary_rank(rows) == legacy_pivot_rank(rows)
                assert image_size(rows) == 1 << rank


def test_sparse_high_bits_and_padding_do_not_change_rank():
    rows = [1 << 70, (1 << 70) | (1 << 35), 1 << 35, 0]
    assert binary_rank(rows, width=96) == binary_rank(rows) == legacy_pivot_rank(rows) == 2
    assert image_size(rows) == 4
    assert binary_rank([], width=0) == binary_rank([0, 0], width=0) == 0


def test_invalid_packed_rows_are_rejected():
    for rows, width in [([-1], 4), ([8], 3), ([0], -1)]:
        with pytest.raises(ValueError):
            binary_rank(rows, width=width)
