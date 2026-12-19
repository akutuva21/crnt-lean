#!/usr/bin/env python3
"""Exact discovery companion to CRNT.Design.RatioClosure. Read one JSON network.

All numbers are integers or rational strings. An optional positive reference
is checked against the original reactions before any ratios are reported.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import lcm, prod
from pathlib import Path
import sys


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def unit(size, index):
    return tuple(int(i == index) for i in range(size))


class Infeasible(Exception):
    """A proved obstruction to a strictly positive solution."""


class IrrationalMerge(Exception):
    """The next coefficient matrix requires algebraic arithmetic."""


def exact_root(x, degree):
    """Return the exact positive integer root, or None if irrational."""
    if degree == 1 or x == 1:
        return x
    if degree >= x.bit_length():
        return None
    lo, hi = 1, 1 << ((x.bit_length() + degree - 1) // degree)
    while lo <= hi:
        mid = (lo + hi) // 2
        power = mid ** degree
        if power == x:
            return mid
        if power < x:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def evaluate(terms):
    """Exponentiate a rational linear combination of logs without floating point."""
    degree = lcm(*(e.denominator for e in terms.values()))
    q = prod((a ** int(e * degree) for a, e in terms.items()), start=Fraction(1))
    num = exact_root(q.numerator, degree)
    den = exact_root(q.denominator, degree)
    if num is not None and den is not None:
        return Fraction(num, den)
    return {"positiveRoot": degree, "radicand": str(q)}


def combine(terms, other, factor):
    for base, power in other.items():
        terms[base] = terms.get(base, 0) + factor * power
        if not terms[base]:
            del terms[base]


class Span:
    """Echelon basis with optional right sides represented as sums of logs."""

    def __init__(self):
        self.pivots = {}

    def reduce(self, vector):
        v = tuple(map(Fraction, vector))
        terms = {}
        for p in sorted(self.pivots):
            if v[p]:
                row, rhs = self.pivots[p]
                combine(terms, rhs, v[p])
                v = subtract(v, (v[p] * x for x in row))
        return v, terms

    def insert(self, vector, ratio=Fraction(1)):
        v, known = self.reduce(vector)
        rhs = {} if ratio == 1 else {ratio: Fraction(1)}
        combine(rhs, known, -1)
        for p, x in enumerate(v):
            if x:
                self.pivots[p] = (tuple(y / x for y in v),
                                  {a: b / x for a, b in rhs.items()})
                return
        if rhs and evaluate(rhs) != 1:
            raise Infeasible("inconsistent monomial ratios")

    def value(self, vector):
        # Set the free log coordinates to zero to obtain one particular solution.
        value = evaluate(self.reduce(vector)[1])
        return str(value) if isinstance(value, Fraction) else value


def positive(value):
    if type(value) not in (int, str):
        raise ValueError("expected an integer or rational string")
    q = Fraction(value)
    if q <= 0:
        raise ValueError("rates and reference concentrations must be positive")
    return q


def exponents(v, n):
    if not isinstance(v, list) or len(v) != n or any(type(a) is not int or a < 0 for a in v):
        raise ValueError("expected a nonnegative integer exponent per species")
    return tuple(v)


def columns(data):
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    n = data["numSpecies"]
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive numSpecies")
    ref = None
    if "reference" in data:
        if not isinstance(data["reference"], list) or len(data["reference"]) != n:
            raise ValueError("reference length must equal numSpecies")
        ref = tuple(map(positive, data["reference"]))

    if not isinstance(data["reactions"], list):
        raise ValueError("expected a reactions array")
    matrix = {}
    for reaction in data["reactions"]:
        src = exponents(reaction["source"], n)
        dst = exponents(reaction["target"], n)
        flux = positive(reaction["rate"])
        col = matrix.setdefault(src, [Fraction(0)] * n)
        for s, change in enumerate(subtract(dst, src)):
            col[s] += flux * change
    return n, ref, matrix


def merged_rows(space, matrix, n):
    groups = {}
    for src in matrix:
        groups.setdefault(space.reduce(src)[0], []).append(src)
    blocks = list(groups.values())
    cols = []
    for block in blocks:
        col = [Fraction(0)] * n
        for src in block:
            _, terms = space.reduce(subtract(src, block[0]))
            weight = evaluate(terms)
            if not isinstance(weight, Fraction):
                raise IrrationalMerge
            for i, x in enumerate(matrix[src]):
                col[i] += weight * x
        cols.append(col)
    rows = Span()
    for row in zip(*cols):
        if any(row) and (min(row) >= 0 or max(row) <= 0):
            raise Infeasible("one-signed balance row")
        rows.insert(row)
    return blocks, rows


def series(blocks, rows):
    # Projective equality of two coordinate functionals on the kernel.
    # Save the *relative* scale, even when no reference has been provided.
    classes = {}
    for i, block in enumerate(blocks):
        sig, _ = rows.reduce(unit(len(blocks), i))
        pivot = next((x for x in sig if x), None)
        if pivot is None:
            raise Infeasible("an activity is forced to zero")
        key = tuple(x / pivot for x in sig)
        group = classes.setdefault(key, [])
        ratio = pivot / group[0][1] if group else Fraction(1)
        if ratio <= 0:
            raise Infeasible("activities forced into a negative ratio")
        group.append((block, pivot, ratio))
    return list(classes.values())


def factor_rows(matrix, n):
    # Carry the row operations on an appended identity matrix to recover q.
    reduced = Span()
    width = len(matrix)
    for i, row in enumerate(zip(*matrix.values())):
        charge = unit(n, i)
        yield row, charge
        reduced.insert(row + charge)
    for pivot, (row, _) in reduced.pivots.items():
        if pivot < width:
            yield row[:width], row[width:]


def discover(n, ref, matrix, proofs=()):
    basis = [unit(n, i) for i in range(n)]
    space = Span()
    rounds = []
    while True:
        try:
            old_rank = len(space.pivots)
            if proofs and not rounds:
                for proof in proofs:
                    space.insert(subtract(proof["numerator"], proof["denominator"]),
                                 Fraction(proof["ratio"]))
                classes = []
            else:
                blocks, rows = merged_rows(space, matrix, n)
                classes = series(blocks, rows)
            for group in classes:
                base = group[0][0][0]
                for block, _, ratio in group[1:]:
                    space.insert(subtract(block[0], base), ratio)
        except Infeasible as exc:
            return {"rounds": [], "residualRank": None, "toricCertified": False,
                    "feasibility": "infeasible", "reason": str(exc)}
        except IrrationalMerge:
            return {"rounds": rounds, "residualRank": None, "toricCertified": False,
                    "feasibility": "unknown", "reason": "irrational column weight"}
        if len(space.pivots) == old_rank:
            break
        rem = [space.reduce(e)[0] for e in basis]
        rounds.append({
            "rank": len(space.pivots),
            "series": [[src for block, _, _ in group for src in block] for group in classes],
            "acr": {str(s): str(ref[s]) if ref else space.value(basis[s])
                    for s in range(n) if not any(rem[s])},
            "crr": [[s, t, str(ref[s] / ref[t]) if ref else
                     space.value(subtract(basis[s], basis[t]))]
                    for s, t in combinations(range(n), 2) if rem[s] == rem[t]],
        })
    result = {"rounds": rounds, "residualRank": len(rows.pivots),
              "toricCertified": not rows.pivots}
    if ref is None:
        result["feasibility"] = "unknown"
        candidate = [space.value(e) for e in basis]
        if not rows.pivots or (all(isinstance(x, str) for x in candidate) and
                               stationary(matrix, tuple(map(Fraction, candidate)))):
            result.update(feasibility="feasible", witness=candidate)
    return result


def stationary(matrix, x):
    return all(sum(row) == 0 for row in zip(*scale_columns(matrix, x).values()))


def scale_columns(matrix, x):
    scaled = {}
    for src, column in matrix.items():
        factor = prod(t**k for t, k in zip(x, src))
        scaled[src] = [a * factor for a in column]
    return scaled


def analyze(data, factors=False, lean=False):
    n, ref, matrix = columns(data)
    if ref is not None:
        matrix = scale_columns(matrix, ref)
        if any(sum(row) for row in zip(*matrix.values())):
            raise ValueError("reference is not a steady state")
    proofs = []
    if factors:
        from positive_factors import search, lean_source
        if ref is not None:
            raise ValueError("omit reference for positive factor discovery")
        ordered = dict(sorted(matrix.items(), reverse=True))
        proofs = search(ordered, factor_rows(ordered, n))
    result = discover(n, ref, matrix, proofs)
    if lean:
        return lean_source(data, proofs, result.get("witness"))
    if factors:
        result["factorCertificates"] = proofs
        if proofs and result["rounds"]:
            result["rounds"][0]["rule"] = "positiveFactor"
    if result.get("feasibility") == "unknown" and result["rounds"]:
        result["conditionalRounds"] = result.pop("rounds")
    return result


def decide(data, timeout_ms, feasibility_only=False):
    """Independent polynomial queries, with no closure or reference assumptions."""
    try:
        import z3
    except ImportError as exc:
        raise ValueError("--decide requires the optional z3-solver package") from exc

    n, ref, matrix = columns(data)
    if ref is not None and not stationary(matrix, ref):
        raise ValueError("reference is not a steady state")
    queries = data.get("queries", [])
    if not isinstance(queries, list):
        raise ValueError("expected a queries array")
    pairs = [(exponents(q["numerator"], n), exponents(q["denominator"], n))
             for q in queries]

    def monomial(x, powers):
        return prod((v if e == 1 else v**e for v, e in zip(x, powers) if e),
                    start=z3.RealVal(1))

    def equations(x):
        monomials = [(monomial(x, src), col) for src, col in matrix.items()]
        return [v > 0 for v in x] + [
            sum(z3.RealVal(str(col[s])) * m for m, col in monomials if col[s]) == 0
            for s in range(n)]

    def solve(constraints):
        solver = z3.SolverFor("QF_NRA")
        solver.set(timeout=timeout_ms)
        solver.add(*constraints)
        status = solver.check()
        if status == z3.sat:
            return "sat", solver.model()
        if status == z3.unsat:
            return "unsat", None
        return "unknown", solver.reason_unknown()

    def number(value):
        if z3.is_rational_value(value):
            return str(value.as_fraction())
        if z3.is_algebraic_value(value):
            return {"algebraic": value.sexpr()}
        raise ValueError(f"expected an exact real value, got {value.sexpr()}")

    def point(model, variables):
        return [number(model.eval(v, model_completion=True)) for v in variables]

    x = [z3.Real(f"x{i}") for i in range(n)]
    y = [z3.Real(f"y{i}") for i in range(n)]
    system = equations(x)
    status, witness = solve(system)
    if status == "unsat":
        return {"feasibility": "infeasible"}
    if status == "unknown":
        return {"feasibility": "unknown", "reason": witness, "complete": False}

    if feasibility_only:
        return {"feasibility": "feasible", "witness": point(witness, x)}
    both = system + equations(y)
    answer = {"feasibility": "feasible", "witness": point(witness, x),
              "acr": {}, "crr": [], "ratios": {}, "varying": {}, "unknown": {}}

    def pinned(name, a, b):
        left, right = monomial(x, a), monomial(x, b)
        unequal = left * monomial(y, b) != monomial(y, a) * right
        result, evidence = solve(both + [unequal])
        if result == "sat":
            answer["varying"][name] = [point(evidence, x), point(evidence, y)]
        elif result == "unknown":
            answer["unknown"][name] = evidence
        else:
            return number(z3.simplify(witness.eval(left / right)))
        return None

    basis = [unit(n, i) for i in range(n)]
    for s in range(n):
        value = pinned(f"acr:{s}", basis[s], (0,) * n)
        if value is not None:
            answer["acr"][str(s)] = value
    for s, t in combinations(range(n), 2):
        value = pinned(f"crr:{s}/{t}", basis[s], basis[t])
        if value is not None:
            answer["crr"].append([s, t, value])
    for i, (a, b) in enumerate(pairs):
        value = pinned(f"ratio:{i}", a, b)
        if value is not None:
            answer["ratios"][str(i)] = value
    answer["complete"] = not answer["unknown"]
    return answer


def certify(data, args):
    from ratio_certificates import exclude, render, search
    n, ref, matrix = columns(data)
    queries = data.get("queries")
    if "queries" not in data:
        pairs = [(unit(n, i), (0,) * n) for i in range(n)]
    elif isinstance(queries, list) and queries:
        pairs = [(exponents(q["numerator"], n), exponents(q["denominator"], n))
                 for q in queries]
    else:
        raise ValueError("expected a nonempty queries array")
    if ref is not None:
        if not stationary(matrix, ref):
            raise ValueError("reference is not a steady state")
        answer = {"feasibility": "feasible", "witness": list(map(str, ref))}
    else:
        answer = decide(data, args.timeout_ms, feasibility_only=True)
    if answer["feasibility"] == "infeasible":
        proof = exclude(n, matrix, args.degree, args.timeout_ms)
        if args.lean_certify:
            return render(data, [proof], None, matrix)
        answer["exclusionCertificate"] = proof
        return answer
    results = search(n, matrix, pairs, args.degree, args.timeout_ms)
    if args.lean_certify:
        return render(data, results, answer.get("witness"), matrix)
    answer["crossCertificates"] = results
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, help="JSON input (default stdin)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--factors", action="store_true", help="seed closure by positive cancellation")
    mode.add_argument("--lean-factors", action="store_true", help="emit Lean proofs of factor seeds")
    mode.add_argument("--certify", action="store_true", help="search for two-copy identities")
    mode.add_argument("--lean-certify", action="store_true", help="emit Lean two-copy proofs")
    parser.add_argument("--degree", type=int, default=2, choices=range(0, 9),
                        help="maximum multiplier degree for certificate search (default 2)")
    mode.add_argument("--decide", action="store_true",
                      help="use independent Z3 queries for positive feasibility and ratios")
    parser.add_argument("--timeout-ms", type=int, default=10000,
                        help="time limit per solver check (default 10000 ms)")
    args = parser.parse_args()
    if not 1 <= args.timeout_ms <= 2**31 - 1:
        parser.error("timeout must be a positive 32-bit millisecond count")
    try:
        data = json.loads(args.file.read_text() if args.file else sys.stdin.read())
        if args.certify or args.lean_certify:
            answer = certify(data, args)
            print(answer if args.lean_certify else json.dumps(answer, indent=2))
            return
        if isinstance(data, dict) and "queries" in data and not args.decide:
            raise ValueError("custom queries require --decide, --certify or --lean-certify")
        answer = decide(data, args.timeout_ms) if args.decide else analyze(
            data, args.factors or args.lean_factors, args.lean_factors)
        print(answer if args.lean_factors else json.dumps(answer, indent=2))
    except (ValueError, KeyError, TypeError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
