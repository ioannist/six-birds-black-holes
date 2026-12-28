"""Fresh independent complete numerical audit; no raw expected-cache authority."""
from functools import lru_cache
from pathlib import Path
import json
import re
from . import group_reference as g
from . import header
from . import corruptions as mutations
from . import source_reference
from . import dynamics
from . import controls
from . import provenance

ROOT = Path(__file__).resolve().parents[2]

def parse(text):
    return json.loads(text, object_pairs_hook=g.strict_pairs,
                      parse_float=g.reject_float, parse_constant=g.reject_float)


def scientific_file(path):
    with path.open() as stream:
        return json.load(stream, object_pairs_hook=g.strict_pairs,
                         parse_float=g.reject_float, parse_constant=g.reject_float)


def bindings(values):
    for name, digest in values.items():
        g.need(not Path(name).is_absolute() and '..' not in Path(name).parts,
               '$authority', 'in-repository evidence path')
        g.need(g.sha(ROOT/name) == digest, '$authority.'+name, 'current evidence binding')


def pool_coverage(payload):
    accesses, matrices = payload['access_pool'], payload['matrix_pool']
    access_ids = {key for fixture in payload['fixtures'] for profile in fixture['source_profiles']
                  for key in profile['access_ids']}
    g.need(access_ids == set(accesses), '$access_pool', 'all and only referenced access records')
    for name, record in accesses.items():
        g.need(g.content_hash(record) == name, '$access_pool.'+name, 'actual canonical content identifier')
    refs = set()
    def visit(value):
        if type(value) is str and re.fullmatch('[0-9a-f]{64}', value):
            refs.add(value)
        elif type(value) is list:
            for child in value: visit(child)
        elif type(value) is dict:
            for child in value.values(): visit(child)
    # In these closed, typed contexts every 64-hex scalar is a matrix reference.
    # The full comparator has already enforced those contexts and their fields.
    visit(accesses); visit(payload['controls'])
    g.need(refs == set(matrices), '$matrix_pool', 'complete source/control reference closure')
    for name, record in matrices.items():
        g.need(g.content_hash(record) == name, '$matrix_pool.'+name, 'actual canonical matrix identifier')


def audit(payload):
    """Real complete comparator; every corruption invokes this same entrypoint."""
    g.compare(payload, expected(), '$')
    pool_coverage(payload)
    header.audit_header(payload)


def corruption_checks(baseline):
    # The baseline is read-only. Mutations copy its ancestry and use a freshly
    # parsed JSON replacement. No unchanged-node shortcuts occur in audit().
    audit(baseline)
    rejected = []
    for item in mutations.cases(baseline):
        replacement = parse(json.dumps(item['replacement'], sort_keys=True, separators=(',', ':')))
        candidate = mutations.changed(baseline, item['path'], replacement)
        try:
            audit(candidate)
        except g.AuditError as error:
            rejected.append(dict(family=item['family'], name=item['name'],
                                 path=item['path'], diagnostic=str(error)))
            print(json.dumps(dict(rejected=item['name'], family=item['family'])), flush=True)
        else:
            raise g.AuditError('$guards: accepted scientific corruption '+item['name'])
    parser_cases = [
        ('duplicate_key', '{"x":0,"x":1}'),
        ('nested_duplicate_key', '{"frame":{"phase":0,"phase":2}}'),
        ('floating_scalar', '{"count":1.25}'),
        ('nonfinite_nan', '{"count":NaN}'),
        ('nonfinite_infinity', '{"count":Infinity}'),
    ]
    for label, text in parser_cases:
        try:
            parse(text)
        except g.AuditError as error:
            rejected.append(dict(family='strict_scalar_types_duplicate_json_keys',
                                 name=label, diagnostic=str(error)))
        else:
            raise g.AuditError('$guards: accepted parser corruption '+label)
    contract = scientific_file(ROOT/'docs/sources/P116_PRIMARY_CLIFFORD_PROTOCOL/P92_UNIFORM_CLIFFORD_SCHEMA_CONTRACT.json')
    g.need({r['family'] for r in rejected} == set(contract['mandatory_corruption_field_families']),
           '$guards', 'every mandatory field family actually exercised')
    audit(baseline)
    return rejected



def construct_expected():
    """Reconstruct fresh numerical expectations entirely in owned modules."""
    source, native = source_reference.construct_sources()
    groups = json.loads(g.expected_json())
    fixtures, cases_by_fixture = [], {}
    for item in source['fixtures']:
        n, k = item['n'], item['k']
        assert len(native[n]) == len(groups[n]['classes'])
        for index, (frame, _, _) in enumerate(native[n]):
            g.compare([dict(x=x, z=z, phase=p) for x, z, p in frame],
                      groups[n]['classes'][index]['frame'], '$fresh.frame')
        name = f'n{n}_m1_k{k}'
        profiles = [row['access_ids'] for row in item['source_profiles']]
        cases = dynamics.expected_emission_cases(n, k, native, profiles, source['access_pool'])
        fixtures.append(dict(name=name, n=n, m=1, k=k,
            preparations=source_reference.preparations(n, k),
            source_profiles=item['source_profiles'], emission_cases=cases))
        cases_by_fixture[name] = cases
    scientific_controls, matrix_additions = controls.expected_controls(native, source, cases_by_fixture, groups)
    matrices = dict(source['matrix_pool'])
    for key, record in matrix_additions.items():
        if key in matrices: g.compare(matrices[key], record, '$fresh.control_matrix')
        matrices[key] = record
    historical = header.expected_header()
    g.compare(historical, provenance.historical_header(), '$historical_recipe')
    return dict(historical, groups=groups, fixtures=fixtures,
        matrix_pool=matrices, access_pool=source['access_pool'], controls=scientific_controls)


@lru_cache(maxsize=1)
def expected():
    # Process-local reuse only. Every fresh CLI reconstructs this independently;
    # no P106/P107 expected artifact, raw helper or persisted answer is loaded.
    return construct_expected()
