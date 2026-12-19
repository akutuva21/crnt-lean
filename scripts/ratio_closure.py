#!/usr/bin/env python3
"""Exact discovery companion to CRNT.Design.RatioClosure. Read one JSON network.

All numbers are integers or rational strings. The supplied positive reference
is checked against the original reactions before any ratios are reported.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import prod
from pathlib import Path
import sys


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def unit(size, index):
    return tuple(int(i == index) for i in range(size))


class Span:
    """Echelon basis. Two vectors have the same remainder iff their gap is in the span."""

    def __init__(self):
        self.pivots = {}

    def remainder(self, vector):
        v = tuple(map(Fraction, vector))
        for p in sorted(self.pivots):
            if v[p]:
                v = subtract(v, (v[p] * x for x in self.pivots[p]))
        return v

    def insert(self, vector):
        v = self.remainder(vector)
        for p, x in enumerate(v):
            if x:
                self.pivots[p] = tuple(y / x for y in v)
                return


def positive(value):
    if type(value) not in (int, str):
        raise ValueError("expected an integer or rational string")
    q = Fraction(value)
    if q <= 0:
        raise ValueError("rates and reference concentrations must be positive")
    return q


def columns(data):
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    n = data["numSpecies"]
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive numSpecies")
    if not isinstance(data["reference"], list) or len(data["reference"]) != n:
        raise ValueError("reference length must equal numSpecies")
    ref = tuple(map(positive, data["reference"]))

    def exponents(v):
        if not isinstance(v, list) or len(v) != n or any(type(a) is not int or a < 0 for a in v):
            raise ValueError("expected a nonnegative integer exponent per species")
        return tuple(v)

    if not isinstance(data["reactions"], list):
        raise ValueError("expected a reactions array")
    matrix = {}
    for reaction in data["reactions"]:
        src = exponents(reaction["source"])
        dst = exponents(reaction["target"])
        flux = positive(reaction["rate"]) * prod(x**a for x, a in zip(ref, src))
        col = matrix.setdefault(src, [Fraction(0)] * n)
        for s, change in enumerate(subtract(dst, src)):
            col[s] += flux * change
    if any(sum(row) for row in zip(*matrix.values())):
        raise ValueError("reference is not a steady state")
    return ref, matrix


def analyze(data):
    ref, matrix = columns(data)
    n = len(ref)
    basis = [unit(n, i) for i in range(n)]
    space = Span()
    rounds = []
    while True:
        # Merge the weighted columns whose exponents agree modulo the current span.
        groups = {}
        for src in matrix:
            groups.setdefault(space.remainder(src), []).append(src)
        blocks = list(groups.values())
        rows = Span()
        for s in range(n):
            rows.insert([sum(matrix[src][s] for src in block) for block in blocks])
        # Coordinate functionals agree on the kernel iff their difference is a row.
        classes = {}
        for i, block in enumerate(blocks):
            signature = rows.remainder(unit(len(blocks), i))
            classes.setdefault(signature, []).extend(block)
        old_rank = len(space.pivots)
        for group in classes.values():
            for src in group[1:]:
                space.insert(subtract(src, group[0]))
        if len(space.pivots) == old_rank:
            break
        remainder = [space.remainder(e) for e in basis]
        rounds.append({
            "rank": len(space.pivots),
            "series": list(classes.values()),
            "acr": {str(s): str(ref[s]) for s in range(n) if not any(remainder[s])},
            "crr": [[s, t, str(ref[s] / ref[t])] for s, t in combinations(range(n), 2)
                    if remainder[s] == remainder[t]],
        })
    return {"rounds": rounds, "residualRank": len(rows.pivots),
            "toricCertified": not rows.pivots}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, help="JSON input (default stdin)")
    args = parser.parse_args()
    try:
        data = json.loads(args.file.read_text() if args.file else sys.stdin.read())
        print(json.dumps(analyze(data), indent=2))
    except (ValueError, KeyError, TypeError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
