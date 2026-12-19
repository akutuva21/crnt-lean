"""Exact positive-cofactor search and standalone Lean proof generation."""

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


def rational_root(coeffs):
    """If f(t) = (t-c) P(t), P strictly positive on t>0, recover rational c.

    Signs allow bisection even without monotonicity. After clearing denominators
    the rational root theorem bounds numerator and denominator. Two different
    fractions with denominator <= D are at least 1/D² apart.
    """
    scale = lcm(*(x.denominator for x in coeffs))
    lo, hi = Fraction(0), abs(coeffs[0] * scale)
    bound = int(abs(coeffs[-1] * scale))
    while (hi - lo) * bound**2 >= 1:
        mid = (lo + hi) / 2
        value = Fraction(0)
        for x in reversed(coeffs):
            value = value * mid + x
        if value == 0:
            return mid
        if value < 0:
            lo = mid
        else:
            hi = mid
    return ((lo + hi) / 2).limit_denominator(bound)


def divide(row, direction, charge):
    # Split the support into chains parallel to a-b. On each chain remove
    # its lowest monomial and divide the remaining univariate polynomial.
    pivot = next(i for i, d in enumerate(direction) if d)
    a = tuple(max(d, 0) for d in direction)
    b = tuple(max(-d, 0) for d in direction)
    chains = {}
    for src, coeff in row.items():
        k = src[pivot] // direction[pivot]
        base = tuple(x - k*d for x, d in zip(src, direction))
        chains.setdefault(base, {})[k] = coeff
    sign = 1 if row[max(row)] > 0 else -1
    c = None
    terms = []
    for base, chain in chains.items():
        low, high = min(chain), max(chain)
        if sign * chain[low] >= 0 or sign * chain[high] <= 0 or high - low > 128:
            return None
        poly = [sign * chain.get(k, 0) for k in range(low, high + 1)]
        if c is None:
            c = rational_root(poly)
            if c <= 0:
                return None
        q = Fraction(0)
        for k in range(high, low, -1):
            q = poly[k - low] + c*q
            if q < 0:
                return None
            if q:
                powers = tuple(x + k*d - u for x, d, u in zip(base, direction, a))
                if min(powers) < 0:
                    return None
                terms.append({"powers": powers, "coefficient": str(q)})
        if poly[0] + c*q != 0:
            return None
    return {"numerator": a, "denominator": b, "ratio": str(c),
            "charge": [str(sign*x) for x in charge], "cofactor": terms}


def search(matrix, rows):
    found = {}
    for coefficients, charge in rows:
        row = {src: x for src, x in zip(matrix, coefficients, strict=True) if x}
        if len(row) < 3:
            continue  # ordinary closure already handles binomial rows
        directions = set()
        for u, v in combinations(sorted(row), 2):
            d = tuple(y - x for x, y in zip(u, v))
            directions.add(d)
            divisor = gcd(*d)
            directions.add(tuple(x // divisor for x in d))
        for d in sorted(directions):
            proof = divide(row, d, charge)
            if proof:
                found.setdefault((d, proof["ratio"]), proof)
    return list(found.values())


def lean_network(data, witness, module="CRNT.Design.PositiveFactor"):
    """Render only validated numerical inputs. No free-form labels enter Lean."""
    def vector(xs):
        return "![" + ", ".join(map(str, xs)) + "]"

    n = data["numSpecies"]
    reactions = data["reactions"]
    m = len(reactions)
    src = vector(vector(r["source"]) for r in reactions)
    dst = vector(vector(r["target"]) for r in reactions)
    rates = vector(Fraction(r["rate"]) for r in reactions)
    out = [f"""import {module}

namespace GeneratedRatio
open CRNT
noncomputable section

def src : Fin {m} → Complex (Fin {n}) := {src}
def dst : Fin {m} → Complex (Fin {n}) := {dst}
def N : Network (Fin {n}) := ⟨Fin {m}, inferInstance, inferInstance,
  fun r => ⟨src r, dst r⟩⟩
def rates : N.RateConstants :=
  ⟨({rates} : Fin {m} → ℝ), by
    intro r
    change Fin {m} at r
    fin_cases r <;> norm_num⟩

theorem field (x : Concentration (Fin {n})) (s : Fin {n}) :
    N.massActionVectorField rates x s =
      ∑ i : Fin {m}, ({rates} : Fin {m} → ℝ) i * (src i).massActionMonomial x *
        ((dst i s : ℝ) - (src i s : ℝ)) := rfl
"""]
    expand = "Fin.sum_univ_succ, src, dst, Complex.massActionMonomial"
    if n > 1:
        expand += ", Fin.prod_univ_succ"
    if witness and all(isinstance(x, str) for x in witness):
        out.append(f"""theorem feasible : ∃ x : Concentration (Fin {n}), x.Positive ∧
    N.IsMassActionSteadyState rates x := by
  refine ⟨{vector(witness)}, ?_, ?_⟩
  · intro s
    fin_cases s
    all_goals norm_num
  · intro s
    simp only [field]
    fin_cases s
    all_goals norm_num [{expand}]
""")
    return out, expand


def lean_source(data, proofs, witness):
    """Render only validated numerical inputs. No free-form labels enter Lean."""
    if not proofs:
        raise ValueError("no positive factor certificate to export")

    def vector(xs):
        return "![" + ", ".join(map(str, xs)) + "]"

    def monomial(powers):
        return " * ".join(f"x {i} ^ {p}" for i, p in enumerate(powers) if p) or "1"

    n = data["numSpecies"]
    out, expand = lean_network(data, witness)
    for i, proof in enumerate(proofs):
        p = " + ".join(f"({t['coefficient']} : ℝ) * ({monomial(t['powers'])})"
                       for t in proof["cofactor"])
        a, b = (monomial(proof[key]) for key in ("numerator", "denominator"))
        pos = "\n".join(f"    have h{j} := hx {j}" for j in range(n))
        out.append(f"""theorem factor_{i} (x : Concentration (Fin {n})) (hx : x.Positive)
    (hs : N.IsMassActionSteadyState rates x) :
    {a} = ({proof['ratio']} : ℝ) * ({b}) := by
  apply RatioClosure.Affine.cancel_balance hs {vector(proof['charge'])} (p := {p})
  ·
{pos}
    positivity
  · simp only [field]
    simp [{expand}]
    all_goals ring
""")
    return "\n".join(out) + "\nend\nend GeneratedRatio\n"
