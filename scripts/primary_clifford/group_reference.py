#!/usr/bin/env python3
"""Independent matrix reconstruction of ONLY the P92 group component.

Fixture/access/pool/law/control validation remains a separate, unpaid full
artifact audit. No producer or packed Pauli update is imported or executed.
"""
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import time
from . import gaussian as m

ROOT = Path(__file__).resolve().parents[2]
MODEL = 'certificates/primary_clifford_v1/models.json'
ENGINE = 'scripts/primary_clifford/gaussian.py'
ENGINE_SHA = '7cd15dfa8771f6bc62dd445682ddef93f380977a47ee2e2eba4963935216dff0'


class AuditError(ValueError):
    pass


def need(condition, path, message):
    if not condition:
        raise AuditError(path+': '+message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, separators=(',', ':'))


def content_hash(data):
    return hashlib.sha256(canonical(data).encode()).hexdigest()


def strict_pairs(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, '$parser', 'duplicate JSON key')
        out[key] = value
    return out


def reject_float(value):
    raise AuditError('$parser: no floating/nonfinite scientific scalar')


def compare(actual, expected, path='$groups'):
    need(type(actual) is type(expected), path, 'exact scalar/container type')
    if type(expected) is dict:
        need(set(actual) == set(expected), path, 'closed exact field set')
        for key in expected:
            compare(actual[key], expected[key], path+'.'+key)
    elif type(expected) is list:
        need(len(actual) == len(expected), path, 'complete exact list length')
        for index, value in enumerate(expected):
            compare(actual[index], value, path+'['+str(index)+']')
    else:
        need(actual == expected, path, 'independent exact matrix value')


@lru_cache(maxsize=1)
def expected_json():
    need(sha(ROOT/ENGINE) == ENGINE_SHA, '$authority', 'changed independent matrix engine')
    result = []
    for n in range(3):
        matrices, parents, edges = m.enumerate_matrices(n)
        lookup = {m.pauli(n, x, z, phase): (x, z, phase)
                  for x in range(1 << n) for z in range(1 << n) for phase in range(4)}
        frames, words = [], []
        for number, matrix in enumerate(matrices):
            q = m.normalization(matrix)
            frame = tuple(lookup[m.image(matrix, x, z, q)] for wire in range(n)
                for x, z in [(1 << wire, 0), (0, 1 << wire)])
            frames.append(frame)
            parent = parents[number]
            words.append([] if parent is None else words[parent[0]]+[m.generators(n).index(parent[1])])
        need(len(set(frames)) == len(frames), '$matrix', 'distinct dense classes have distinct frames')
        candidates = m.candidate_frames(n)
        need(set(frames) == candidates, '$matrix', 'complete valid signed-frame realization')
        permutation = sorted(range(len(frames)), key=frames.__getitem__)
        new_index = {old: new for new, old in enumerate(permutation)}
        classes = [dict(frame=[dict(x=x, z=z, phase=phase) for x, z, phase in frames[old]],
                        word=words[old]) for old in permutation]
        transitions = [[new_index[j] for j in edges[old]] for old in permutation]
        for column in range(len(m.generators(n))):
            need(sorted(row[column] for row in transitions) == list(range(len(classes))),
                 '$matrix', 'actual generator column must permute the complete classes')
        alphabet = [dict(name=g[0], wires=list(g[1:])) for g in m.generators(n)]
        inverses = [[i, i, i] if gate['name'] == 's' else [i] for i, gate in enumerate(alphabet)]
        sorted_frames = [row['frame'] for row in classes]
        unsigned_count = len({tuple((p[0], p[1]) for p in f) for f in frames})
        result.append(dict(hole_size=n, alphabet=alphabet, classes=classes, transitions=transitions,
            uniform_class_weight=str(Fraction(1, len(classes))),
            coverage=dict(valid_unsigned_frame_count=unsigned_count,
                valid_signed_frame_count=len(candidates), valid_frame_set_sha256=content_hash(sorted_frames),
                bfs_frame_set_sha256=content_hash(sorted_frames), inverse_generator_words=inverses),
            quotient='unitary_channels_mod_U1', word_multiplicity_used=False, finite_scalar_center_claim=False))
    return canonical(result)


def audit_groups(groups):
    compare(groups, json.loads(expected_json()))


def changed_path(data, path, replacement):
    # Copy only the ancestry; untouched JSON subtrees remain read-only.
    if not path:
        return replacement
    head, *tail = path
    out = dict(data) if type(data) is dict else list(data)
    out[head] = changed_path(data[head], tail, replacement)
    return out


def corruption_checks(groups):
    audit_groups(groups)
    cases = [
        ('signed_phase', [2, 'classes', 0, 'frame', 0, 'phase'], 2),
        ('unsigned_axis', [2, 'classes', 0, 'frame', 0, 'x'], 1),
        ('literal_word', [1, 'classes', 0, 'word'], []),
        ('generator_transition', [2, 'transitions', 0, 0], -1),
        ('class_measure', [2, 'uniform_class_weight'], '1/720'),
        ('valid_frame_census', [2, 'coverage', 'valid_unsigned_frame_count'], 1),
        ('inverse_word', [1, 'coverage', 'inverse_generator_words', 1], [1]),
        ('word_multiplicity', [2, 'word_multiplicity_used'], True),
        ('bool_is_not_index', [2, 'transitions', 0, 0], False),
    ]
    rejected = []
    for name, path, replacement in cases:
        changed = changed_path(groups, path, replacement)
        try:
            audit_groups(changed)
        except AuditError as exc:
            rejected.append(dict(name=name, diagnostic=str(exc)))
        else:
            raise AuditError('$guards: accepted '+name)
    return rejected


