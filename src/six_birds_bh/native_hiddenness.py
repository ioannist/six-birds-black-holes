"""Original uniform classical catalogue rows on one retained native history.

Every entropy is computed for an individual diary/formation catalogue member
before averaging formation inputs. The current observation is (clock, nearest-up
grid index), and each atom has a deterministic next observation. Supported row
splits therefore certify positive intrinsic hiddenness exactly. All matrices,
purities, grid decisions, weights and formal logarithms are exact; this finite
control makes no random-ensemble or asymptotic claim.
"""
from fractions import Fraction

from .circuits import Gate, preparation_word
from . import native_source as native
from . import native_grid as grid
from .information import LogValue, audit, conditional_rows, point


def _exact():
    return grid._engine()  # Existing P51 Fraction-tuple Q(sqrt(2),i) arithmetic only.


def _natural(value, name):
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a natural number")
    return value


def controlled_h_word(control: int, target: int) -> tuple[Gate, ...]:
    """Exact native controlled-H: execute V†, CZ, V, with V Z V†=H.

    V=S H T H S† as a matrix, so its chronological word is S†,H,T,H,S.
    Every S† is replaced by S³ and every T† by T⁷; no extra letter is sampled.
    """
    _natural(control, "control wire")
    _natural(target, "target wire")
    if control == target:
        raise ValueError("controlled-H endpoints must be distinct")
    s = Gate("s", (target,)); h = Gate("h", (target,)); t = Gate("t", (target,))
    v_adjoint = (s,) * 3 + (h,) + (t,) * 7 + (h, s)
    cz = (h, Gate("cx", (control, target)), h)
    v = (s,) * 3 + (h, t, h, s)
    return v_adjoint + cz + v


def controlled_h_copy_history() -> native.NativeHistory:
    """New n=3 finite control: D=0,F=1,Z=2; emit D,F,Z in that order."""
    word = controlled_h_word(1, 0) + (Gate("cx", (0, 2)),)
    spec = native.NativeSourceSpec(3, (0, 0, 0, len(word)))
    return native.NativeHistory(spec, (word, (), ()))


def matched_identity_history() -> native.NativeHistory:
    """New matched zero control, including the same 24-letter initial depth."""
    word = (Gate("h", (0,)),) * 24  # Twelve exact H^2 pairs, with no free identity letter.
    return native.NativeHistory(native.NativeSourceSpec(3, (0, 0, 0, len(word))), (word, (), ()))


def _entropy(probabilities):
    result = LogValue()
    for probability in probabilities:
        p = Fraction(probability)
        if p:
            result += LogValue.log(p).scale(-p)
    return result


def _exact_bits(log_value):
    """Return a rational bit value when only log(2) remains; otherwise None."""
    if log_value.infinite:
        return None
    if any(prime != 2 for prime, _ in log_value.terms):
        return None
    return str(sum((coefficient for _, coefficient in log_value.terms), Fraction(0)))


def classical_catalogue_rows(history: native.NativeHistory, *, m: int, k: int, j: int) -> dict:
    """Actual two-time rows, all clocks/bins, full uniform d/f source weights.

    Zero-support rows are marked unsupported and carry no claimed conditional
    entropy. Terminal rows use the same terminal observation as their successor.
    """
    m, k = _natural(m, "diary width"), _natural(k, "formation width")
    n = history.spec.n
    if n < 1 or m + k > n:
        raise ValueError("invalid original diary/formation/blank register sizes")
    if type(j) is not int or j < 1:
        raise ValueError("nearest-up precision j must be a positive integer")
    exact = _exact()
    atom_count, width = 1 << (m + k), n*j + 1
    weight = Fraction(1, atom_count)
    prefix = [exact.propagate(n, native.gate_tokens(history.prefix_word(clock)))
              for clock in range(n + 1)]
    atoms = []
    for diary in range(1 << m):
        for formation in range(1 << k):
            total, preparation = preparation_word(n, m, k, diary, formation)
            if total != n:
                raise AssertionError("classical conditioned preparation changed the physical register")
            initial = exact.col(exact.propagate(n, native.gate_tokens(preparation)), 0)
            trajectory = []
            for clock in range(n + 1):
                ket = exact.mm(prefix[clock], initial)
                radiation = history.radiation(clock)
                reduced = exact.partial(exact.pure(ket), n, radiation)
                purity = exact.tr(exact.mm(reduced, reduced))
                # The actual radiation dimension also pays the original N bound.
                grid.validate_purity(purity, len(radiation))
                index = grid.nearest_grid_index(purity, n, j)
                if not grid.verify_half_open_bin(purity, n, j, index):
                    raise AssertionError("actual nearest-up observation failed its exact bin")
                trajectory.append(dict(clock=clock, radiation=list(radiation),
                                       density=exact.enc(reduced), purity=exact.es(purity),
                                       grid_index=index, grid_value=str(Fraction(index, j))))
            atoms.append(dict(diary=diary, formation=formation, weight=str(weight), trajectory=trajectory))
    weights = [weight] * atom_count
    clocks = []
    for clock in range(n + 1):
        next_clock = min(clock + 1, n)
        observed = [a["trajectory"][clock]["grid_index"] for a in atoms]
        successor = [a["trajectory"][next_clock]["grid_index"] for a in atoms]
        micro_rows = [point(width, index) for index in successor]
        masses, kernel = conditional_rows(weights, observed, micro_rows, width)
        decomposition = audit(weights, observed, micro_rows, kernel)
        rows, intrinsic = [], LogValue()
        for index, mass in enumerate(masses):
            members = [a for a, value in enumerate(observed) if value == index]
            support = [future for future, probability in enumerate(kernel[index]) if probability] if mass else []
            row = dict(current=[clock, index], weight=str(mass), supported=bool(mass),
                       catalogue_atoms=members, successor_clock=next_clock)
            if not mass:
                row.update(status="unsupported", successor_law=[], conditional_entropy_nats=None,
                           conditional_entropy_bits_exact=None, split_pair=None)
            else:
                law = kernel[index]
                entropy = _entropy(law)
                intrinsic += entropy.scale(mass)
                split = None
                if len(support) > 1:
                    first = members[0]
                    second = next(a for a in members if successor[a] != successor[first])
                    def witness(a):
                        return dict(atom=a, diary=atoms[a]["diary"], formation=atoms[a]["formation"],
                                    source_weight=str(weight), current=[clock, observed[a]],
                                    successor=[next_clock, successor[a]])
                    split = dict(left=witness(first), right=witness(second))
                row.update(status="positive" if len(support) > 1 else "zero",
                           successor_law=[dict(observation=[next_clock, future], probability=str(law[future]))
                                          for future in support],
                           conditional_entropy_nats=entropy.json(),
                           conditional_entropy_bits_exact=_exact_bits(entropy), split_pair=split)
            rows.append(row)
        if decomposition["intrinsic_deficit"] != intrinsic.json():
            raise AssertionError("source row entropy and deterministic-microstate intrinsic KL disagree")
        clocks.append(dict(clock=clock, successor_clock=next_clock, rows=rows,
                           intrinsic_deficit_nats=intrinsic.json(),
                           intrinsic_deficit_bits_exact=_exact_bits(intrinsic),
                           intrinsic_status="positive" if any(row["status"] == "positive" for row in rows) else "zero",
                           exact_KL_decomposition=decomposition))
    return dict(n=n, m=m, k=k, blank_width=n-m-k, j=j,
                emission_order=list(history.spec.emission_order),
                retained_words=[list(map(list, native.gate_tokens(word))) for word in history.words],
                catalogue_size=atom_count, atom_weight=str(weight),
                atoms=atoms, two_time_rows=clocks,
                semantics=dict(entropy_conditioned_before_formation_average=True,
                               full_uniform_diary_formation_catalogue=True,
                               one_retained_history_for_all_catalogue_atoms_and_clocks=True,
                               observation="(clock, nearest-up grid index), scalar=index/j",
                               terminal="absorbing at clock n", zero_support_rows="unpaid conditional entropy; not charged"))
