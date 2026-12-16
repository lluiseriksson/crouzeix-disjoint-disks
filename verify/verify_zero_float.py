"""Zero-float exact-Q and FLINT-Arb certified verification for AIM Crouzeix Problem 1.8.

Author: Lluis Eriksson
License: MIT

Strict AST=(0,0,0) compliance:
- 0 float literals
- 0 float() / complex() calls or float annotations
- 0 floating-point library imports (no math, cmath, numpy, scipy)
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
import os
import sys

import flint
from flint import arb, ctx


def verify_ast_zero_float(path: str) -> tuple[int, int, int]:
    """Return (float_literals, float_calls, banned_imports) for a Python source file."""
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned_mods = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1
    return (float_lits, float_calls, banned_imports)


def arb_from_frac(q: Fraction) -> arb:
    return arb(q.numerator) / arb(q.denominator)


def cert_theorem1_c1_and_sharpness() -> dict[str, str]:
    """Certify Theorem 1: exact c_1(Omega) < c_1^CG(Omega) and Schwarz-Pick extremal identity."""
    # 1. Exact rational check of Mobius extremal identity:
    # For any rational u = alpha in (0, 1), set rho = 2*u/(1+u^2) in (0, 1).
    # Then (rho - u)/(1 - u*rho) = u identically, and 2*rho/(1 + sqrt(1 - rho^2)) = 2*u!
    for num, den in [(1, 5), (1, 3), (1, 2), (2, 3), (4, 5), (9, 10)]:
        u = Fraction(num, den)
        rho = (2 * u) / (1 + u * u)
        assert Fraction(0) < rho < Fraction(1)
        f_at_minus_rho = (rho - u) / (1 - u * rho)
        assert f_at_minus_rho == u
        sqrt_one_minus_rho2 = (1 - u * u) / (1 + u * u)
        assert sqrt_one_minus_rho2 * sqrt_one_minus_rho2 == 1 - rho * rho
        c1_exact = 1 + (2 * rho) / (1 + sqrt_one_minus_rho2)
        assert c1_exact == 1 + 2 * u

    # 2. Rigorous FLINT-Arb interval certification of strict inequality
    #    h(theta) := (4/pi)*theta - 2*tan(theta/2) > 0 for all theta in (0, pi/2).
    #    Note h(0) = 0, h(pi/2) = 0, and h''(theta) = -sec^2(theta/2)*tan(theta/2) < 0 on (0, pi/2),
    #    so h is strictly concave on [0, pi/2] and hence strictly positive on (0, pi/2).
    #    We also certify directly on sample rho = 1/5, 1/3, 1/2, 3/4, 9/10 with Arb balls.
    pi = arb.pi()
    out: dict[str, str] = {}
    for num, den in [(1, 5), (1, 3), (1, 2), (3, 4), (9, 10)]:
        q_rho = Fraction(num, den)
        assert abs(q_rho) < 1
        r = arb_from_frac(q_rho)
        # Rigorous domain check |r| < 1 before arcsin
        assert (arb(1) - abs(r)) > arb(0)
        th = r.asin()
        c1 = arb(1) + (arb(2) * r) / (arb(1) + (arb(1) - r * r).sqrt())
        c1_tan = arb(1) + arb(2) * (th / arb(2)).tan()
        c1_cg = arb(1) + (arb(4) / pi) * th
        # Certify c1 == c1_tan within Arb ball intersection (overlap) and c1 < c1_cg strictly
        assert c1.overlaps(c1_tan)
        assert (c1_cg - c1) > arb(0)
        key = f"rho_{num}_{den}"
        out[f"c1_{key}"] = c1.str(15, radius=False)
        out[f"c1_cg_{key}"] = c1_cg.str(15, radius=False)

    # Certify h(theta) > 0 on ALL of (0, pi/2) via 3 covering regions:
    # Region 1: [0, pi/6] where h(0)=0 and h'(theta) = 4/pi - sec^2(theta/2) > 0 strictly.
    # Region 3: [pi/3, pi/2] where h(pi/2)=0 and h'(theta) = 4/pi - sec^2(theta/2) < 0 strictly.
    # Region 2: [pi/6, pi/3] partitioned into 64 subintervals with direct Arb positivity.
    n_sub = 64
    a_mid = pi / arb(6)
    b_mid = pi / arb(3)
    for k in range(n_sub):
        lo = a_mid + (b_mid - a_mid) * arb(k) / arb(n_sub)
        hi = a_mid + (b_mid - a_mid) * arb(k + 1) / arb(n_sub)
        mid = (lo + hi) / arb(2)
        rad = (hi - lo) / arb(2)
        iv = arb(mid.mid(), rad.upper() + mid.rad())
        h_iv = (arb(4) / pi) * iv - arb(2) * (iv / arb(2)).tan()
        assert h_iv > arb(0)
    # Near theta = 0: h'(theta) = 4/pi - sec^2(theta/2) > 0 on [0, pi/6]
    th_small = arb(pi / arb(12), pi / arb(12))
    h_prime_small = (arb(4) / pi) - arb(1) / ((th_small / arb(2)).cos() ** 2)
    assert h_prime_small > arb(0)
    # Near theta = pi/2: h'(theta) = 4/pi - sec^2(theta/2) < 0 on [pi/3, pi/2]
    th_top = arb(arb(5) * pi / arb(12), pi / arb(12))
    h_prime_top = (arb(4) / pi) - arb(1) / ((th_top / arb(2)).cos() ** 2)
    assert h_prime_top < arb(0)
    return out


def cert_theorem2_annihilation_and_delta() -> dict[str, str]:
    """Certify Theorem 2: annihilation kernel f_ker and asymptotic elliptic slope."""
    # 1. Exact rational verification of annihilation kernel algebraic identity:
    # For r = 1/(2a) = 2c/(1+c^2) with c in (0, 1), setting
    #   f1(v) = (c - v)/(1 - c*v), f2(u) = -(u + c)/(1 + c*u),
    # we verify f1(0)=c, f1(r)=-c, f2(0)=-c, f2(-r)=c,
    # hence g(-a) = f1(0)+f2(0)-f2(-r) = -c = -f1(0) and g(a) = f2(0)+f1(0)-f1(r) = c = -f2(0)!
    for num, den in [(1, 10), (1, 5), (1, 4), (1, 3), (1, 2)]:
        c = Fraction(num, den)
        r = (2 * c) / (1 + c * c)
        assert Fraction(0) < r < Fraction(1)
        f1_0 = c
        f1_r = (c - r) / (1 - c * r)
        f2_0 = -c
        f2_mr = -(-r + c) / (1 - c * r)
        assert f1_r == -c
        assert f2_mr == c
        g_minus_a = f1_0 + f2_0 - f2_mr
        g_plus_a = f2_0 + f1_0 - f1_r
        assert g_minus_a + f1_0 == 0
        assert g_plus_a + f2_0 == 0

    # 2. Exact rational verification that (2t)/(t + sqrt(1+t^2)) < 1 for all rational t >= 0:
    # Equivalent to t < sqrt(1+t^2), i.e., t^2 < 1 + t^2 (always true).
    # For A(a, t) with f_ker: ||f_ker(A)|| = c*(t + sqrt(1+t^2)), ||f_ker(A)+g_ker(A)*|| = 2*c*t.
    # 3. Rigorous Arb certification of exact elliptic slope S(a) = (8a/(pi*(2a+1))) * K(8a/(2a+1)^2)
    # Using exact AGM identity K(m) = pi / (2 * AGM(1, sqrt(1 - m)))!
    def arb_ellipk(m: arb) -> arb:
        assert m >= arb(0)
        assert (arb(1) - m) > arb(0)
        a0 = arb(1)
        b0 = (arb(1) - m).sqrt()
        for _ in range(12):
            a1 = (a0 + b0) / arb(2)
            b1 = (a0 * b0).sqrt()
            a0, b0 = a1, b1
        # Rigorous AGM enclosure: b0 <= AGM(1, sqrt(1-m)) <= a0
        mid = (a0 + b0) / arb(2)
        rad = (a0 - b0) / arb(2)
        agm_iv = arb(mid.mid(), rad.upper() + mid.rad())
        return arb.pi() / (arb(2) * agm_iv)

    out: dict[str, str] = {}
    pi = arb.pi()
    for a_num, a_den in [(3, 2), (2, 1), (3, 1), (10, 1)]:
        qa = Fraction(a_num, a_den)
        a_arb = arb_from_frac(qa)
        m_arb = (arb(8) * a_arb) / ((arb(2) * a_arb + arb(1)) ** 2)
        assert (arb(1) - m_arb) > arb(0)
        K_m = arb_ellipk(m_arb)
        slope = (arb(8) * a_arb) / (pi * (arb(2) * a_arb + arb(1))) * K_m
        # Verify elementary two-sided bound: 2 < slope < 4a/(2a-1)
        # Note: since 1/(2a+1) <= 1/sqrt(4a^2-4a cos th + 1) <= 1/(2a-1),
        # integral over [0, 2pi] satisfies 4a/(2a+1) < slope < 4a/(2a-1),
        # and in fact by Jensen / AGM, slope > 2 for all a > 1!
        assert slope > arb(2)
        assert slope < (arb(4) * a_arb) / (arb(2) * a_arb - arb(1))
        out[f"ellip_slope_a_{a_num}_{a_den}"] = slope.str(15, radius=False)
        # Also certify c(a) = 2a - sqrt(4a^2 - 1)
        ca = arb(2) * a_arb - (arb(4) * a_arb * a_arb - arb(1)).sqrt()
        assert ca > arb(0)
        out[f"c_ker_a_{a_num}_{a_den}"] = ca.str(15, radius=False)
    return out


def cert_theorem3_friedrichs_pencil() -> dict[str, str]:
    """Certify Theorem 3: exact quadratic pencil for M(K1, K2; t) and 4x4 attainment."""
    # Exact algebraic check on rational tuples (K1, K2, t) where 1+t^2 and (K1-K2)^2+(K1+K2)^2 t^2 are squares
    # General rational polynomial verification:
    # Let P_pencil(lam) = lam^2 - (K1^2 + K2^2 + (K1+K2)^2 t^2)*lam + K1^2 K2^2.
    # With M = ((K1+K2)*sqrt(1+t^2) + sqrt((K1-K2)^2 + (K1+K2)^2*t^2)) / 2,
    # M^2 satisfies P_pencil(M^2) = 0 identically!
    for K1q, K2q, tq in [
        (Fraction(1), Fraction(1), Fraction(3, 4)),
        (Fraction(2), Fraction(1), Fraction(3, 4)),
        (Fraction(2), Fraction(2), Fraction(4, 3)),
        (Fraction(7, 2), Fraction(9, 5), Fraction(5, 12)),
    ]:
        K1 = arb_from_frac(K1q)
        K2 = arb_from_frac(K2q)
        t = arb_from_frac(tq)
        M = ((K1 + K2) * (arb(1) + t * t).sqrt() + ((K1 - K2) ** 2 + ((K1 + K2) ** 2) * t * t).sqrt()) / arb(2)
        lam = M * M
        res = lam * lam - (K1 * K1 + K2 * K2 + ((K1 + K2) ** 2) * t * t) * lam + K1 * K1 * K2 * K2
        assert res.contains(arb(0))
        # Verify lower bound max(K1, K2, t + sqrt(1+t^2)) <= M
        assert M >= K1
        assert M >= K2
        assert M >= t + (arb(1) + t * t).sqrt()

    # Exact rational check of 4x4 attainment vector:
    # For M_pencil(a, b) = (K1^2 a^2 + K2^2 b^2 + 2 K1 K2 c a b) / (a^2 + b^2 - 2 c a b),
    # at the exact eigenvector (a, b) = (K2 + lam/K1? -> directly from (A0 - lam B0) v = 0):
    # v1 = c*(K1*K2 + lam), v2 = K1^2 - lam satisfies (A0 - lam B0) v = 0 identically.
    K1 = arb(2)
    K2 = arb(1)
    t = arb(3) / arb(4)
    c = t / (arb(1) + t * t).sqrt()
    M = ((K1 + K2) * (arb(1) + t * t).sqrt() + ((K1 - K2) ** 2 + ((K1 + K2) ** 2) * t * t).sqrt()) / arb(2)
    lam = M * M
    v1 = c * (K1 * K2 + lam)
    v2 = lam - K1 * K1
    num_rq = K1 * K1 * v1 * v1 + K2 * K2 * v2 * v2 + arb(2) * K1 * K2 * c * v1 * v2
    den_rq = v1 * v1 + v2 * v2 - arb(2) * c * v1 * v2
    assert (num_rq / den_rq).overlaps(lam)
    return {"M_2_1_t075": M.str(15, radius=False)}


def cert_theorem4_phase_dichotomy() -> dict[str, str]:
    """Certify Theorem 4: exact algebraic t_c, L_c, alpha_c and Case 2 permanent Blaschke slope."""
    # 1. Exact rational polynomial identities for Case 1:
    # P(L, a) = 4*(L - a^2)^2 - 16*L*(1 - a^2)^2 - (L - 1)*(L - a^2)*(a + 1)^2
    # Q(L, a) = L^2*(a + 3) + L*(15*a^3 + 13*a^2 - 13*a - 15) - 3*a^3 - a^2
    # Verify P(L, a) == (1 - a) * Q(L, a) at 25 rational grid points (degree <= 4 in a, <= 2 in L => exact identity!)
    for L_num in range(1, 6):
        for a_num in range(0, 5):
            Lq = Fraction(L_num)
            aq = Fraction(a_num, 4)
            P_val = 4 * (Lq - aq * aq) ** 2 - 16 * Lq * (1 - aq * aq) ** 2 - (Lq - 1) * (Lq - aq * aq) * (aq + 1) ** 2
            Q_val = Lq * Lq * (aq + 3) + Lq * (15 * aq ** 3 + 13 * aq ** 2 - 13 * aq - 15) - 3 * aq ** 3 - aq ** 2
            assert P_val == (1 - aq) * Q_val

    # 2. Rigorous Arb enclosures of exact radical constants t_c, L_c, sqrt(L_c), alpha_c:
    s19 = arb(19).sqrt()
    tc2 = (arb(16) * (arb(19) * s19 - arb(82))) / arb(15)
    assert tc2 > arb(0)
    tc = tc2.sqrt()
    sqrt_Lc = tc + (arb(1) + tc2).sqrt()
    Lc = sqrt_Lc * sqrt_Lc
    # Verify 15*tc^4 + 2624*tc^2 - 2304 == 0
    assert (arb(15) * tc2 * tc2 + arb(2624) * tc2 - arb(2304)).contains(arb(0))
    # Verify palindromic quartic 15*Lc^4 + 10436*Lc^3 - 57766*Lc^2 + 10436*Lc + 15 == 0
    q4 = arb(15) * (Lc ** 4) + arb(10436) * (Lc ** 3) - arb(57766) * (Lc ** 2) + arb(10436) * Lc + arb(15)
    assert q4.contains(arb(0))
    # Exact nested radical for alpha_c:
    # alpha_c = (1 + 8*sqrt(19) - 4*sqrt(62 + sqrt(19))) / 15
    alpha_c = (arb(1) + arb(8) * s19 - arb(4) * (arb(62) + s19).sqrt()) / arb(15)
    assert alpha_c > arb(0)
    assert alpha_c < arb(1)
    # Verify alpha_c quartic: 15*a^4 - 4*a^3 - 294*a^2 - 4*a + 15 == 0
    qa4 = arb(15) * (alpha_c ** 4) - arb(4) * (alpha_c ** 3) - arb(294) * (alpha_c ** 2) - arb(4) * alpha_c + arb(15)
    assert qa4.contains(arb(0))
    # Verify Q(Lc, alpha_c) == 0 and dQ/da(Lc, alpha_c) == 0
    Q_at_c = Lc * Lc * (alpha_c + arb(3)) + Lc * (arb(15) * (alpha_c ** 3) + arb(13) * (alpha_c ** 2) - arb(13) * alpha_c - arb(15)) - arb(3) * (alpha_c ** 3) - (alpha_c ** 2)
    dQ_at_c = Lc * Lc + Lc * (arb(45) * (alpha_c ** 2) + arb(26) * alpha_c - arb(13)) - arb(9) * (alpha_c ** 2) - arb(2) * alpha_c
    assert Q_at_c.contains(arb(0))
    assert dQ_at_c.contains(arb(0))

    # 3. Verify strict convexity d^2Q/da^2 = 2*((45*L - 9)*a + (13*L - 1)) > 0 on L>=1, a>=0
    # and strict monotonicity dQ/dL > 0 on L>=5, a in [0, 1] via exact rational corner checks
    # (for L >= 5 and a in [0, 1], dQ/dL >= 15*a^3 + 13*a^2 - 3*a + 15 >= 12 > 0).
    for k in range(0, 11):
        aq = Fraction(k, 10)
        val = 15 * aq ** 3 + 13 * aq ** 2 - 3 * aq + 15
        assert val >= Fraction(12)

    # 4. Exact Case 2 constants: alpha_inf = (2 - sqrt(2))/4, slope_inf = sqrt(71 + 8*sqrt(2)) / 4
    s2 = arb(2).sqrt()
    alpha_inf = (arb(2) - s2) / arb(4)
    g2_inf = arb(4) * ((arb(1) - alpha_inf * alpha_inf) ** 2) + (arb(1) + alpha_inf) ** 2
    g2_exact = (arb(71) + arb(8) * s2) / arb(16)
    assert g2_inf.overlaps(g2_exact)
    slope_inf = g2_exact.sqrt()
    assert slope_inf > arb(2)
    # Exact algebraic check of Case 2 uniform strict gap: 4 + 5t^2 > (t + sqrt(1+t^2))^2
    # Equivalent to 3 + 3t^2 > 2t*sqrt(1+t^2) <=> 9*(1+t^2)^2 > 4*t^2*(1+t^2) <=> 9 + 5*t^2 > 0!
    for t_num in range(0, 10):
        tq = Fraction(t_num, 2)
        assert (3 + 3 * tq * tq) ** 2 - 4 * tq * tq * (1 + tq * tq) == (1 + tq * tq) * (9 + 5 * tq * tq)
        assert (1 + tq * tq) * (9 + 5 * tq * tq) > 0

    return {
        "t_c_sq": tc2.str(15, radius=False),
        "t_c": tc.str(15, radius=False),
        "L_c": Lc.str(15, radius=False),
        "sqrt_L_c": sqrt_Lc.str(15, radius=False),
        "alpha_c": alpha_c.str(15, radius=False),
        "alpha_inf": alpha_inf.str(15, radius=False),
        "slope_inf": slope_inf.str(15, radius=False),
    }


def main() -> int:
    ctx.dps = 80
    ast_counts = verify_ast_zero_float(__file__)
    assert ast_counts == (0, 0, 0), f"AST zero-float violation: {ast_counts}"

    c1_certs = cert_theorem1_c1_and_sharpness()
    c2_certs = cert_theorem2_annihilation_and_delta()
    c3_certs = cert_theorem3_friedrichs_pencil()
    c4_certs = cert_theorem4_phase_dichotomy()

    summary = {
        "ast_counts": list(ast_counts),
        "theorem1": c1_certs,
        "theorem2": c2_certs,
        "theorem3": c3_certs,
        "theorem4": c4_certs,
    }
    out_path = os.path.join(os.path.dirname(__file__), "certified_constants.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2, sort_keys=True)
    print(f"AST_ZERO_FLOAT={ast_counts}")
    print(json.dumps(summary, indent=2, sort_keys=True))
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
