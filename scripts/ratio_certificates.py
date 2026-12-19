"""Bounded exact linear search for two-copy positive-orthant identities."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb

from positive_factors import lean_network


def add(a, b):
    return tuple(i + j for i, j in zip(a, b, strict=True))


def product(f, g):
    result = defaultdict(Fraction)
    for a, x in f.items():
        for b, y in g.items():
            result[add(a, b)] += x*y
    return {a: x for a, x in result.items() if x}


def shifts(n, d):
    for k in range(d + 1):
        for indices in combinations_with_replacement(range(n), k):
            yield tuple(indices.count(i) for i in range(n))


def templates(n):
    units = list(shifts(n, 1))
    yield {units[0]: 1}
    for a, b in combinations(units, 2):
        yield {a: 1, b: -1}
        if a != units[0]:
            yield {a: 1, b: 1, units[0]: -2}


def solve(z3, fields, target, degree, power, timeout):
    """Match coefficients of P D^(2m) + R + q·F. Normalize P(1) = 1."""
    n = len(next(iter(target)))
    if comb(n + degree, degree) * (2 + n + n**2) > 50000:
        raise ValueError("certificate template exceeds 50000 columns, reduce degree or species")
    powered = {(0,) * n: 1}
    for _ in range(2 * power):
        powered = product(powered, target)
    solver = z3.SolverFor("QF_LRA")
    solver.set(timeout=timeout)
    constraints = defaultdict(list)
    columns = []

    def term(kind, shift, poly, **meta):
        v = z3.Real(f"u{len(columns)}")
        if kind != "balance":
            solver.add(v >= 0)
        columns.append((v, dict(kind=kind, shift=shift, **meta), poly))
        for exponent, coeff in poly.items():
            constraints[add(exponent, shift)].append(z3.RealVal(str(coeff)) * v)
        return v

    weights = list(shifts(n, degree))
    solver.add(z3.Sum([term("positive", e, powered) for e in weights]) == 1)
    for i, field in enumerate(fields):
        if field:
            for e in weights:
                term("balance", e, field, index=i)
    for f in templates(n):
        square = product(f, f)
        for e in weights:
            term("square", e, square, base=list(f.items()))
    for row in constraints.values():
        solver.add(z3.Sum(row) == 0)
    status = solver.check()
    if status != z3.sat:
        return None, solver.reason_unknown() if status == z3.unknown else "no identity in template"
    model = solver.model()
    residual = defaultdict(Fraction)
    total = Fraction(0)
    proof = []
    for v, entry, poly in columns:
        c = model.eval(v, model_completion=True).as_fraction()
        if not c:
            continue
        if entry["kind"] != "balance" and c < 0:
            raise ValueError("negative certificate weight")
        if entry["kind"] == "positive":
            total += c
        for exponent, coeff in poly.items():
            residual[add(exponent, entry["shift"])] += c*coeff
        proof.append(dict(entry, coefficient=str(c)))
    if total != 1 or any(residual.values()):
        raise ValueError("invalid polynomial certificate")
    return proof, None


def search(n, matrix, pairs, degree, timeout):
    try:
        import z3
    except ImportError as exc:
        raise ValueError("certificate search requires z3-solver") from exc
    zero = (0,) * n
    fields = [{(a + zero if side == 0 else zero + a): col[i]
               for a, col in matrix.items() if col[i]} for side in range(2) for i in range(n)]
    results = []
    for a, b in pairs:
        target = {a+b: 1, b+a: -1} if a != b else {a+b: 0}
        result = dict(numerator=a, denominator=b)
        for power in (1, 2):
            proof, reason = solve(z3, fields, target, degree, power, timeout)
            if proof:
                result.update(power=power, terms=proof)
                break
            if reason != "no identity in template":
                break
        if not proof:
            result["unknown"] = reason
        results.append(result)
    return results


def exclude(n, matrix, degree, timeout):
    """A strictly positive sum in the balance ideal excludes every positive state."""
    import z3  # the feasibility check already loaded the optional solver
    fields = [{a: col[i] for a, col in matrix.items() if col[i]} for i in range(n)]
    proof, reason = solve(z3, fields, {(0,)*n: 1}, degree, 1, timeout)
    return {"exclude": True, "terms": proof, "power": 1} if proof else {"unknown": reason}


def sign_bracket(matrix):
    """Try positive dyadic endpoints, independently of any algebraic model."""
    def field(x):
        return sum(col[0] * x**a for (a,), col in matrix.items())

    lo = Fraction(1, 2**32)
    left = field(lo)
    for j in range(-31, 33):
        hi = Fraction(2)**j
        right = field(hi)
        if left * right <= 0:
            return lo, hi
        lo, left = hi, right
    return None


def render(data, results, witness, matrix):
    """Replay the identity against the actual reaction sums using Lean's ring tactic."""
    n = data["numSpecies"]
    out, expand = lean_network(data, witness, "CRNT.Design.RealRatioCertificate")

    feasible = bool(witness and all(isinstance(x, str) for x in witness))
    if (not feasible and n == 1 and not results[0].get("exclude")
            and (bounds := sign_bracket(matrix))):
        lo, hi = bounds
        out.append(f"""theorem feasible : RatioClosure.RealCertificate.Feasible N rates := by
  apply RatioClosure.RealCertificate.bracket N rates ({lo}) ({hi})
  · norm_num
  · norm_num
  · simp only [field]
    norm_num [{expand}]
""")
        feasible = True

    def mono(e):
        return " * ".join(f"{'x' if j < n else 'z'} {j % n} ^ {k}"
                          for j, k in enumerate(e) if k) or "1"

    if not any("terms" in r for r in results):
        raise ValueError("no certificate found within search limits")
    for i, result in enumerate(results):
        if "terms" not in result:
            out.append(f"-- Query {i} unresolved.\n")
            continue
        parts = defaultdict(list)
        used = set()
        for t in result["terms"]:
            expr = f"({t['coefficient']} : ℝ) * ({mono(t['shift'])})"
            if t["kind"] == "balance":
                j = t["index"]
                used.add(j)
                expr += f" * h{j}"
            elif t["kind"] == "square":
                base = " + ".join(f"({c} : ℝ) * ({mono(e)})" for e, c in t["base"])
                expr += f" * ({base}) ^ 2"
            parts[t["kind"]].append(expr)
        p = " + ".join(parts["positive"])
        r = " + ".join(parts["square"]) or "0"
        exclude_state = result.get("exclude")
        if exclude_state:
            out.append("""theorem infeasible : ¬ RatioClosure.RealCertificate.Feasible N rates := by
  rintro ⟨x,hx,hs⟩
  apply one_ne_zero (α := ℝ)""")
        else:
            a, b = result["numerator"], result["denominator"]
            out.append(f"""theorem cross_{i} (x z : Concentration (Fin {n})) (hx : x.Positive)
    (hz : z.Positive) (hs : N.IsMassActionSteadyState rates x)
    (ht : N.IsMassActionSteadyState rates z) :
    {mono(a+b)} = {mono(b+a)} := by""")
        for j in range(n):
            out.append(f"  have px{j} := hx {j}")
            if not exclude_state:
                out.append(f"  have pz{j} := hz {j}")
        for j in sorted(used):
            out.append(f"  have h{j} := {'hs' if j < n else 'ht'} {j % n}")
            out.append(f"  simp only [field] at h{j}\n  norm_num [{expand}] at h{j}")
        out.append(f"  apply RatioClosure.RealCertificate.weighted {result['power']} (p := {p}) (r := {r})")
        out.append("  · positivity\n  · positivity")
        combo = " + ".join(parts["balance"])
        out.append(f"  · linear_combination -({combo})\n" if combo else "  · ring\n")
        if feasible:
            aa = "![" + ", ".join(map(str, a)) + "]"
            bb = "![" + ", ".join(map(str, b)) + "]"
            args = "Complex.massActionMonomial, mul_assoc, mul_comm, mul_left_comm"
            if n > 1:
                args += ", Fin.prod_univ_succ"
            out.append(f"""theorem fixed_{i} : RatioClosure.RealCertificate.Feasible N rates ∧
    RatioClosure.RealCertificate.Fixed N rates {aa} {bb} := by
  apply RatioClosure.RealCertificate.of_cross N rates _ _ feasible
  intro x z hx hz hs ht
  simpa [{args}] using cross_{i} x z hx hz hs ht
""")
    return "\n".join(out) + "\nend\nend GeneratedRatio\n"
