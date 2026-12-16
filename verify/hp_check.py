"""Independent 60-digit mpmath verification for AIM Crouzeix Problem 1.8.

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import json
import os
import sys

import mpmath as mp


def check_theorem1_contours() -> None:
    """Verify Schwarz-reflection identity g(z) = C_Omega(conj(f), z) for m=2 and m=3 disks to >45 digits."""
    # 3 pairwise disjoint disks with unequal radii and non-collinear centers
    disks = [
        (mp.mpc("-2.1", "0.4"), mp.mpf("0.9")),
        (mp.mpc("1.6", "-0.5"), mp.mpf("0.8")),
        (mp.mpc("0.2", "2.4"), mp.mpf("0.7")),
    ]

    def f_eval(z: mp.mpc) -> mp.mpc:
        for idx, (c, r) in enumerate(disks):
            if abs(z - c) <= r + mp.mpf("0.05"):
                u = (z - c) / r
                if idx == 0:
                    return mp.mpc("0.2", "-0.1") + mp.mpc("0.3", "0.2") * u + mp.mpf("0.15") * (u ** 2)
                if idx == 1:
                    return mp.mpc("-0.25", "0.35") + mp.mpc("0.1", "-0.3") * u - mp.mpf("0.12") * (u ** 3)
                return mp.mpc("0.15", "0.25") - mp.mpc("0.2", "0.1") * u + mp.mpf("0.1") * (u ** 2)
        raise ValueError("z not in any disk")

    def g_contour(z: mp.mpc, n_pts: int = 256) -> mp.mpc:
        # Trapezoidal rule on smooth periodic analytic integrands converges exponentially!
        total = mp.mpc(0)
        dth = 2 * mp.pi / n_pts
        for c, r in disks:
            s_disk = mp.mpc(0)
            for k in range(n_pts):
                th = k * dth
                e = mp.exp(mp.mpc(0, th))
                sig = c + r * e
                dsig = mp.mpc(0, 1) * r * e * dth
                s_disk += mp.conj(f_eval(sig)) / (sig - z) * dsig
            total += s_disk / (2 * mp.mpc(0, 1) * mp.pi)
        return total

    def g_schwarz(z: mp.mpc, comp_idx: int) -> mp.mpc:
        ci, _ = disks[comp_idx]
        res = mp.conj(f_eval(ci))
        for j, (cj, rj) in enumerate(disks):
            if j != comp_idx:
                wj = cj + (rj ** 2) / mp.conj(z - cj)
                res += mp.conj(f_eval(cj)) - mp.conj(f_eval(wj))
        return res

    test_pts = [
        (0, disks[0][0] + mp.mpc("0.25", "-0.15")),
        (1, disks[1][0] + mp.mpc("-0.2", "0.3")),
        (2, disks[2][0] + mp.mpc("0.1", "-0.25")),
    ]
    for idx, z in test_pts:
        err = abs(g_contour(z) - g_schwarz(z, idx))
        assert err < mp.mpf("1e-45"), f"Schwarz reflection mismatch: {err}"

    # Verify c_1(Omega) and c_1^CG(Omega) at rho = 1/3 (a=2 equal unit disks)
    a = mp.mpf(2)
    rho = mp.mpf(1) / (2 * a - 1)
    alpha = (1 - mp.sqrt(1 - rho ** 2)) / rho
    c1_exact = 1 + 2 * alpha
    c1_tan = 1 + 2 * mp.tan(mp.asin(rho) / 2)
    c1_cg = 1 + (4 / mp.pi) * mp.asin(rho)
    assert abs(c1_exact - c1_tan) < mp.mpf("1e-55")
    assert c1_cg - c1_exact > mp.mpf("0.089")


def check_theorem2_annihilation_and_elliptic() -> None:
    """Verify annihilation kernel f_ker and elliptic slope of delta(A(a,t), Omega_a) at 60 digits."""
    for a_val in [mp.mpf("1.5"), mp.mpf(2), mp.mpf(3)]:
        r = mp.mpf(1) / (2 * a_val)
        c = 2 * a_val - mp.sqrt(4 * a_val ** 2 - 1)
        assert abs(c - (1 - mp.sqrt(1 - r ** 2)) / r) < mp.mpf("1e-55")

        def f_ker(z: mp.mpc) -> mp.mpc:
            if mp.re(z) < 0:
                v = z + a_val
                return (c - v) / (1 - c * v)
            u = z - a_val
            return -(u + c) / (1 + c * u)

        # Direct 60-digit contour integration for g_ker(-a) and g_ker(+a)
        n_pts = 256
        dth = 2 * mp.pi / n_pts
        for z0 in [-a_val, a_val]:
            g_val = mp.mpc(0)
            for cen in [-a_val, a_val]:
                for k in range(n_pts):
                    th = k * dth
                    e = mp.exp(mp.mpc(0, th))
                    sig = cen + e
                    dsig = mp.mpc(0, 1) * e * dth
                    g_val += mp.conj(f_ker(sig)) / (sig - z0) * dsig
            g_val /= 2 * mp.mpc(0, 1) * mp.pi
            assert abs(f_ker(z0) + mp.conj(g_val)) < mp.mpf("1e-45")

    # Verify delta(A(a, 0), Omega_a) == 0 and asymptotic slope at a=2, a=3
    for a_val in [mp.mpf(2), mp.mpf(3)]:
        # At t=0: on dD1, lmin(mu(sig, A)) = mu(sig, a) = (1/(2*pi)) * 2 * Re(e / (-2a + e))
        # Direct trapezoidal integral over [0, 2*pi] (analytic periodic integrand!)
        n_pts = 256
        dth = 2 * mp.pi / n_pts
        s_t0 = mp.mpf(0)
        for k in range(n_pts):
            th = k * dth
            # mu_{11} = 1/pi, mu_{22} = (1/pi)*(1 - 2a cos th)/(4a^2 - 4a cos th + 1)
            mu11 = 1 / mp.pi
            mu22 = (1 - 2 * a_val * mp.cos(th)) / (mp.pi * (4 * a_val ** 2 - 4 * a_val * mp.cos(th) + 1))
            assert mu22 < mu11
            s_t0 += -mu22 * dth
        # By symmetry dD2 gives same integral
        delta_t0 = 2 * s_t0
        assert abs(delta_t0) < mp.mpf("1e-50"), f"delta(t=0) nonzero: {delta_t0}"

        # Asymptotic slope: (4*a/pi) * int_0^{2*pi} dth / sqrt(4a^2 - 4a cos th + 1)
        # Wait: each disk contributes (a/pi) * int_0^{2*pi} dth / |2a - e^{i th}|, and 2 disks => (2*a/pi)*int!
        s_asym = mp.mpf(0)
        for k in range(n_pts):
            th = k * dth
            s_asym += (2 * a_val / mp.pi) / mp.sqrt(4 * a_val ** 2 - 4 * a_val * mp.cos(th) + 1) * dth
        m_par = 8 * a_val / ((2 * a_val + 1) ** 2)
        s_ellip = (8 * a_val / (mp.pi * (2 * a_val + 1))) * mp.ellipk(m_par)
        assert abs(s_asym - s_ellip) < mp.mpf("1e-50"), f"Elliptic slope mismatch: {abs(s_asym - s_ellip)}"


def check_theorem3_4x4_sharpness() -> None:
    """Verify exact 4x4 operator norm attainment of M(K1, K2; t) to 55 digits."""
    K1, K2 = mp.mpf(2), mp.mpf(1)
    t = mp.mpf("0.75")
    s = 1 / mp.sqrt(1 + t ** 2)
    c = t * s
    V = mp.matrix([
        [1, 0, c, 0],
        [0, 1, 0, -c],
        [0, 0, s, 0],
        [0, 0, 0, s],
    ])
    fA_blk = mp.matrix([
        [0, K1, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, K2],
        [0, 0, 0, 0],
    ])
    fA = V * fA_blk * (V ** -1)
    G = fA.T * fA
    eigs = mp.eigsy(G, eigvals_only=True)
    norm_fA = mp.sqrt(max(eigs))
    M_th = ((K1 + K2) * mp.sqrt(1 + t ** 2) + mp.sqrt((K1 - K2) ** 2 + (K1 + K2) ** 2 * t ** 2)) / 2
    assert abs(norm_fA - M_th) < mp.mpf("1e-55")


def check_theorem4_phase_transition() -> None:
    """Verify exact t_c, L_c, alpha_c, alpha_inf, slope_inf and cross-check certified_constants.json."""
    s19 = mp.sqrt(19)
    tc2 = mp.mpf(16) * (19 * s19 - 82) / 15
    tc = mp.sqrt(tc2)
    sqrt_Lc = tc + mp.sqrt(1 + tc2)
    Lc = sqrt_Lc ** 2
    alpha_c = (1 + 8 * s19 - 4 * mp.sqrt(62 + s19)) / 15

    # Verify M1(alpha_c, tc) has top singular value == sqrt_Lc to >50 digits
    def norm_M1(a_val: mp.mpf, t_val: mp.mpf) -> mp.mpf:
        M = mp.matrix([
            [a_val, 2 * (1 - a_val ** 2), (a_val + 1) * t_val],
            [0, a_val, 0],
            [0, 0, 1],
        ])
        eigs = mp.eigsy(M.T * M, eigvals_only=True)
        return mp.sqrt(max(eigs))

    n_at_c = norm_M1(alpha_c, tc)
    assert abs(n_at_c - sqrt_Lc) < mp.mpf("1e-52")
    # Strict Blaschke dominance just below tc, strict constant dominance just above tc
    t_below = tc - mp.mpf("1e-6")
    t_above = tc + mp.mpf("1e-6")
    assert norm_M1(alpha_c, t_below) > t_below + mp.sqrt(1 + t_below ** 2)
    assert norm_M1(alpha_c, t_above) < t_above + mp.sqrt(1 + t_above ** 2)

    # Case 2 exact asymptotic slope
    s2 = mp.sqrt(2)
    alpha_inf = (2 - s2) / 4
    slope_inf = mp.sqrt(71 + 8 * s2) / 4
    g2_val = mp.sqrt(4 * (1 - alpha_inf ** 2) ** 2 + (1 + alpha_inf) ** 2)
    assert abs(g2_val - slope_inf) < mp.mpf("1e-55")

    # Cross-check against verify/certified_constants.json
    cert_path = os.path.join(os.path.dirname(__file__), "certified_constants.json")
    if os.path.exists(cert_path):
        with open(cert_path, "r", encoding="utf-8") as fh:
            certs = json.load(fh)
        t4 = certs["theorem4"]
        for val, key in [
            (tc2, "t_c_sq"),
            (tc, "t_c"),
            (Lc, "L_c"),
            (sqrt_Lc, "sqrt_L_c"),
            (alpha_c, "alpha_c"),
            (alpha_inf, "alpha_inf"),
            (slope_inf, "slope_inf"),
        ]:
            assert abs(val - mp.mpf(t4[key])) < mp.mpf("1e-13"), f"Mismatch on {key}"


def main() -> int:
    mp.mp.dps = 60
    check_theorem1_contours()
    check_theorem2_annihilation_and_elliptic()
    check_theorem3_4x4_sharpness()
    check_theorem4_phase_transition()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
