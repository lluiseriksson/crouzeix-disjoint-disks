"""
Adversarial and negative-control test suite for AIM Crouzeix Problem 1.8.

Author: Lluis Eriksson
License: MIT
Run: pytest -v -W error tests/test_adversarial.py
"""

from __future__ import annotations

import ast
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
VERIFY_ZERO_FLOAT = REPO_ROOT / "verify" / "verify_zero_float.py"
CERTIFIED_JSON = REPO_ROOT / "verify" / "certified_constants.json"


def _spec_norm(M: np.ndarray) -> float:
    return float(np.linalg.svd(M, compute_uv=False)[0])


def _schwarz_reflection_g(
    z: complex,
    disk_idx: int,
    centers: list[complex],
    radii: list[float],
    funcs: list,
) -> complex:
    """Exact g(z) = C_Omega(bar{f}, z) for z in D_{disk_idx}."""
    val = np.conj(funcs[disk_idx](centers[disk_idx]))
    for j, (cj, rj, fj) in enumerate(zip(centers, radii, funcs)):
        if j != disk_idx:
            z_ref = cj + (rj * rj) / np.conj(z - cj)
            val += np.conj(fj(cj)) - np.conj(fj(z_ref))
    return complex(val)


def _cauchy_bar_f_quad(
    z: complex,
    centers: list[complex],
    radii: list[float],
    funcs: list,
    n_quad: int = 256,
) -> complex:
    """Direct boundary integral (1/(2*pi*i)) sum_j int_{dD_j} bar{f_j(s)} / (s - z) ds."""
    thetas = np.linspace(0.0, 2.0 * np.pi, n_quad, endpoint=False)
    dtheta = 2.0 * np.pi / n_quad
    total = 0.0j
    for cj, rj, fj in zip(centers, radii, funcs):
        s = cj + rj * np.exp(1j * thetas)
        ds = 1j * rj * np.exp(1j * thetas) * dtheta
        fvals = np.array([fj(complex(si)) for si in s], dtype=np.complex128)
        total += np.sum(np.conj(fvals) / (s - z) * ds) / (2.0j * np.pi)
    return complex(total)


def _M1_real(alpha: float, t: float) -> np.ndarray:
    """Case 1 real Mobius matrix M_1(alpha, t) for f_1(z)=(alpha+u)/(1+alpha*u), f_2=-1."""
    return np.array(
        [
            [alpha, 2.0 * (1.0 - alpha * alpha), t * (alpha + 1.0)],
            [0.0, alpha, 0.0],
            [0.0, 0.0, -1.0],
        ],
        dtype=np.float64,
    )


def _M2_real(alpha: float, t: float) -> np.ndarray:
    """Case 2 real Mobius matrix M_2(alpha, t) for f_1(z)=(alpha+u)/(1+alpha*u), f_2=-1."""
    return np.array(
        [
            [alpha, 2.0 * (1.0 - alpha * alpha), 2.0 * t * (1.0 - alpha * alpha)],
            [0.0, alpha, t * (alpha + 1.0)],
            [0.0, 0.0, -1.0],
        ],
        dtype=np.float64,
    )


def _opt_alpha_norm(mat_fn, t: float, n_grid: int = 2001) -> tuple[float, float]:
    alphas = np.linspace(0.0, 1.0, n_grid)
    norms = np.array([_spec_norm(mat_fn(float(a), t)) for a in alphas])
    idx = int(np.argmax(norms))
    a_lo = max(0.0, float(alphas[max(0, idx - 2)]))
    a_hi = min(1.0, float(alphas[min(n_grid - 1, idx + 2)]))
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(70):
        x1 = a_hi - phi * (a_hi - a_lo)
        x2 = a_lo + phi * (a_hi - a_lo)
        if _spec_norm(mat_fn(x1, t)) < _spec_norm(mat_fn(x2, t)):
            a_lo = x1
        else:
            a_hi = x2
    a_star = 0.5 * (a_lo + a_hi)
    return a_star, _spec_norm(mat_fn(a_star, t))


# ---------------------------------------------------------------------------
# Layer (a) AST + certified JSON integrity
# ---------------------------------------------------------------------------


def test_zero_float_ast_is_strictly_0_0_0() -> None:
    tree = ast.parse(VERIFY_ZERO_FLOAT.read_text(encoding="utf-8"))
    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_imports = {"math", "cmath", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                float_imports += 1
    assert (float_literals, float_calls, float_imports) == (0, 0, 0)
    data = json.loads(CERTIFIED_JSON.read_text(encoding="utf-8"))
    assert data["ast_counts"] == [0, 0, 0]


# ---------------------------------------------------------------------------
# Theorem 1: Schwarz reflection, exact c_1(Omega), strict improvement, negative control
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("m", [2, 3, 4])
def test_theorem1_schwarz_reflection_multidisk(m: int) -> None:
    rng = np.random.default_rng(100 + m)
    angles = np.linspace(0.0, 2.0 * np.pi, m, endpoint=False)
    centers = [complex(4.0 * np.exp(1j * th) + 0.3 * j) for j, th in enumerate(angles)]
    radii = [0.6 + 0.15 * j for j in range(m)]
    # Verify strict pairwise disjointness
    for i in range(m):
        for j in range(i + 1, m):
            assert abs(centers[i] - centers[j]) > radii[i] + radii[j] + 0.5

    # Distinct analytic functions on each disk
    coeffs = [rng.normal(size=4) + 1j * rng.normal(size=4) for _ in range(m)]
    funcs = [
        (lambda z, cj=centers[j], rj=radii[j], c=coeffs[j]: sum(c[k] * ((z - cj) / rj) ** k for k in range(4)))
        for j in range(m)
    ]

    for i in range(m):
        for _ in range(5):
            r_in = 0.7 * radii[i] * rng.random()
            ang = 2.0 * np.pi * rng.random()
            z = centers[i] + r_in * np.exp(1j * ang)
            g_exact = _schwarz_reflection_g(z, i, centers, radii, funcs)
            g_quad = _cauchy_bar_f_quad(z, centers, radii, funcs)
            assert abs(g_exact - g_quad) < 1e-12


def test_theorem1_exact_c1_asymmetric_and_strict_cg_improvement() -> None:
    configs = [
        (0.0 + 0.0j, 1.0, 4.0 + 0.0j, 1.0),
        (0.0 + 0.0j, 0.5, 3.0 + 0.0j, 1.5),
        (-1.0 + 0.5j, 0.8, 2.5 - 0.7j, 1.2),
        (0.0 + 0.0j, 0.2, 1.25 + 0.0j, 0.9),
    ]
    for c1, r1, c2, r2 in configs:
        d = abs(c1 - c2)
        assert d > r1 + r2
        rho = max(r1, r2) / (d - min(r1, r2))
        c1_exact = 1.0 + 2.0 * rho / (1.0 + math.sqrt(1.0 - rho * rho))
        c1_cg = 1.0 + (4.0 / math.pi) * math.asin(rho)
        assert 1.0 < c1_exact < c1_cg < 3.0

        # Realize exact extremal value via piecewise constant + degree-1 Blaschke
        # Active disk is the smaller disk (where max_{z in dD_i} rho_j(z) is attained)
        u_opt = rho / (1.0 + math.sqrt(1.0 - rho * rho))
        dir_12 = (c2 - c1) / d
        if r2 >= r1:
            # Maximizer on dD_1 closest to c_2
            z_star = c1 + r1 * dir_12
            z_ref = c2 + (r2 * r2) / np.conj(z_star - c2)
            # f_1 = 1, f_2(z) = (u_opt - w)/(1 - u_opt*w) with w rotated so w(z_ref) = +rho
            rot = np.conj((z_ref - c2) / r2) / abs((z_ref - c2) / r2)
            f1 = lambda _z: 1.0 + 0.0j
            f2 = lambda z, rot=rot, c2=c2, r2=r2, u=u_opt: (u - (z - c2) / r2 * rot) / (1.0 - u * ((z - c2) / r2 * rot))
            g_val = _schwarz_reflection_g(z_star, 0, [c1, c2], [r1, r2], [f1, f2])
        else:
            z_star = c2 - r2 * dir_12
            z_ref = c1 + (r1 * r1) / np.conj(z_star - c1)
            rot = np.conj((z_ref - c1) / r1) / abs((z_ref - c1) / r1)
            f2 = lambda _z: 1.0 + 0.0j
            f1 = lambda z, rot=rot, c1=c1, r1=r1, u=u_opt: (u - (z - c1) / r1 * rot) / (1.0 - u * ((z - c1) / r1 * rot))
            g_val = _schwarz_reflection_g(z_star, 1, [c1, c2], [r1, r2], [f1, f2])
        assert abs(abs(g_val) - c1_exact) < 1e-12


def test_theorem1_negative_control_overlapping_disks_violate_reflection() -> None:
    # Overlapping disks: |c1 - c2| = 1.5 < r1 + r2 = 2.0
    c1, r1 = 0.0 + 0.0j, 1.0
    c2, r2 = 1.5 + 0.0j, 1.0
    # Point z in D_1 that lies inside D_2: reflection across dD_2 lands OUTSIDE D_2!
    z = 0.8 + 0.0j
    assert abs(z - c1) < r1
    z_ref = c2 + (r2 * r2) / np.conj(z - c2)
    assert abs(z_ref - c2) > r2  # Reflection escapes domain of holomorphy of f_2!


# ---------------------------------------------------------------------------
# Theorem 2: Annihilation kernel, transfer dominance, double-layer excess
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("a", [1.2, 1.5, 2.0, 3.0, 10.0])
def test_theorem2_annihilation_kernel_and_sub_unity_ratio(a: float) -> None:
    c = 2.0 * a - math.sqrt(4.0 * a * a - 1.0)
    f1 = lambda z: (c - (z + a)) / (1.0 - c * (z + a))
    f2 = lambda z: -((z - a) + c) / (1.0 + c * (z - a))

    # Check boundary unimodularity |f_j| = 1
    thetas = np.linspace(0.0, 2.0 * np.pi, 128, endpoint=False)
    for th in thetas:
        assert abs(abs(f1(-a + np.exp(1j * th))) - 1.0) < 1e-13
        assert abs(abs(f2(a + np.exp(1j * th))) - 1.0) < 1e-13

    # Check g_ker(-a) = -f_ker(-a) = -c and g_ker(a) = -f_ker(a) = c
    g_m = _schwarz_reflection_g(-a + 0j, 0, [-a + 0j, a + 0j], [1.0, 1.0], [f1, f2])
    g_p = _schwarz_reflection_g(a + 0j, 1, [-a + 0j, a + 0j], [1.0, 1.0], [f1, f2])
    assert abs(f1(-a) + g_m) < 1e-13
    assert abs(f2(a) + g_p) < 1e-13

    # For A(a, t) = [[-a, 2at], [0, a]], f_ker(A) = c * [[1, -2t], [0, -1]] and g_ker(A) = -f_ker(A)
    for t in [0.0, 0.25, 1.0, 5.0, 20.0]:
        fA = c * np.array([[1.0, -2.0 * t], [0.0, -1.0]])
        gA = -fA
        lhs = _spec_norm(fA + gA.conj().T)
        rhs = _spec_norm(fA)
        expected_ratio = (2.0 * t) / (t + math.sqrt(1.0 + t * t))
        assert abs(lhs / rhs - expected_ratio) < 1e-13
        if t == 0.0:
            assert lhs < 1e-15 and abs(rhs - c) < 1e-14
        else:
            assert lhs / rhs < 1.0


def test_theorem2_double_layer_excess_and_negative_delta_control() -> None:
    # Check delta(A(a, 0), Omega_a) = 0 and delta(A(a, t), Omega_a) > 0 for t > 0
    a = 2.0
    thetas = np.linspace(0.0, 2.0 * np.pi, 512, endpoint=False)
    dth = 2.0 * np.pi / 512

    def compute_delta(t: float) -> float:
        total_neg = 0.0
        for sgn in (-1.0, 1.0):
            s_arr = sgn * a + np.exp(1j * thetas)
            n_arr = np.exp(1j * thetas)  # outward unit normal
            for s, n in zip(s_arr, n_arr):
                # mu(s, A) = (1/(2*pi)) * (n*(sI - A)^{-1} + (n*(sI - A)^{-1})^*)
                d1 = s + a
                d2 = s - a
                inv_A = np.array([[1.0 / d1, (2.0 * a * t) / (d1 * d2)], [0.0, 1.0 / d2]], dtype=np.complex128)
                M = (n * inv_A + np.conj(n) * inv_A.conj().T) / (2.0 * np.pi)
                lam_min = float(np.linalg.eigvalsh(M)[0])
                total_neg += -lam_min * dth
        return total_neg

    assert abs(compute_delta(0.0)) < 1e-12
    assert compute_delta(0.5) > 0.1
    # Large-t asymptotic slope check: 2 + delta(A(a, t), Omega_a) = S(a)*t + O(1/t)
    slope_exact = float(
        (8.0 * a / (mp.pi * (2.0 * a + 1.0))) * mp.ellipk(8.0 * a / ((2.0 * a + 1.0) ** 2))
    )
    rho_t200 = (2.0 + compute_delta(200.0)) / 200.0
    assert rho_t200 > slope_exact  # Non-asymptotic strict lower bound 2 + delta > S(a)*t
    assert abs(rho_t200 - slope_exact) < 1e-4

    # Negative control: when delta < 0, 2 + delta < 1 + sqrt(1 + delta/2)
    delta_neg = -0.5
    assert (2.0 + delta_neg) < (1.0 + math.sqrt(1.0 + delta_neg / 2.0))


def test_theorem2_excess_separation_and_sign_threshold() -> None:
    a = 2.0
    c_a = 2.0 * a - math.sqrt(4.0 * a * a - 1.0)
    thetas = np.linspace(0.0, 2.0 * np.pi, 1024, endpoint=False)
    dth = 2.0 * np.pi / 1024

    def signed_and_minus(t: float) -> tuple[float, float]:
        signed = 0.0
        minus = 0.0
        for sgn in (-1.0, 1.0):
            for th in thetas:
                s = sgn * a + np.exp(1j * th)
                n = np.exp(1j * th)
                d1, d2 = s + a, s - a
                inv_A = np.array([[1.0 / d1, (2.0 * a * t) / (d1 * d2)], [0.0, 1.0 / d2]], dtype=np.complex128)
                M = (n * inv_A + np.conj(n) * inv_A.conj().T) / (2.0 * np.pi)
                lmin = float(np.linalg.eigvalsh(M)[0])
                signed += -lmin * dth
                if lmin < 0.0:
                    minus += -lmin * dth
        return signed, minus

    d_sig0, d_min0 = signed_and_minus(0.0)
    assert abs(d_sig0) < 1e-12
    assert abs(d_min0 - (4.0 / math.pi) * math.asin(1.0 / (2.0 * a))) < 1e-5
    assert 0.0 < 2.0 * c_a < d_min0

    # Above t_0(a) = sqrt(2a+1)/a, lambda_min <= 0 everywhere so delta_signed == delta_minus
    t0 = math.sqrt(2.0 * a + 1.0) / a
    d_sig_hi, d_min_hi = signed_and_minus(t0 + 0.05)
    assert abs(d_sig_hi - d_min_hi) < 1e-12


@pytest.mark.parametrize("K1,K2,t", [(2.0, 1.0, 0.75), (1.5, 2.5, 0.4), (2.0, 2.0, 1.25)])
def test_theorem3_exact_6x6_lower_bound_sharpness(K1: float, K2: float, t: float) -> None:
    # A_low = A_1 (+) A_2 (+) A_ang(theta) attains max(K_1, K_2, t + sqrt(1+t^2))
    a = 3.0
    rng = np.random.default_rng(777)
    target = max(K1, K2, t + math.sqrt(1.0 + t * t))
    max_seen = 0.0
    # Test extremal functions f_1 = (z+a), f_2 = (z-a), and f_0 = 1_{D1} - 1_{D2}
    for (w0_1, w1_1, w0_2, w1_2) in [
        (0.0, 1.0, 0.0, 1.0),
        (1.0, 0.0, -1.0, 0.0),
    ] + [
        (
            r1 := rng.uniform(0.0, 1.0),
            (1.0 - r1 * r1) * np.exp(1j * rng.uniform(0, 2 * np.pi)),
            r2 := rng.uniform(0.0, 1.0),
            (1.0 - r2 * r2) * np.exp(1j * rng.uniform(0, 2 * np.pi)),
        )
        for _ in range(30)
    ]:
        F1 = np.array([[w0_1, K1 * w1_1], [0.0, w0_1]], dtype=np.complex128)
        F2 = np.array([[w0_2, K2 * w1_2], [0.0, w0_2]], dtype=np.complex128)
        Fang = np.array([[w0_1, t * (w0_2 - w0_1)], [0.0, w0_2]], dtype=np.complex128)
        nrm = max(_spec_norm(F1), _spec_norm(F2), _spec_norm(Fang))
        assert nrm <= target + 1e-12
        max_seen = max(max_seen, nrm)
    assert abs(max_seen - target) < 1e-12


# ---------------------------------------------------------------------------
# Theorem 3: Friedrichs-angle sandwich, 4x4 sharpness, contractive rigidity, negative control
# ---------------------------------------------------------------------------


def _M_friedrichs(K1: float, K2: float, t: float) -> float:
    return 0.5 * (
        (K1 + K2) * math.sqrt(1.0 + t * t)
        + math.sqrt((K1 - K2) ** 2 + ((K1 + K2) ** 2) * t * t)
    )


@pytest.mark.parametrize(
    "K1,K2,t",
    [
        (1.0, 1.0, 0.5),
        (2.0, 1.0, 0.75),
        (2.0, 2.0, 1.25),
        (1.5, 3.0, 0.4),
        (3.5, 2.2, 2.0),
    ],
)
def test_theorem3_exact_4x4_sharpness(K1: float, K2: float, t: float) -> None:
    a = 3.0
    theta = math.atan2(1.0, t)
    c, s = math.cos(theta), math.sin(theta)
    V = np.array(
        [
            [1.0, 0.0, c, 0.0],
            [0.0, 1.0, 0.0, -c],
            [0.0, 0.0, s, 0.0],
            [0.0, 0.0, 0.0, s],
        ]
    )
    A1 = np.array([[-a, K1], [0.0, -a]])
    A2 = np.array([[a, K2], [0.0, a]])
    # f_1(z) = z + a (so f_1(A1) = [[0, K1], [0, 0]]), f_2(z) = z - a (so f_2(A2) = [[0, K2], [0, 0]])
    F1 = np.array([[0.0, K1], [0.0, 0.0]])
    F2 = np.array([[0.0, K2], [0.0, 0.0]])
    fA = V @ np.block([[F1, np.zeros((2, 2))], [np.zeros((2, 2)), F2]]) @ np.linalg.inv(V)
    assert abs(_spec_norm(fA) - _M_friedrichs(K1, K2, t)) < 1e-12


def test_theorem3_random_operators_obey_sandwich() -> None:
    rng = np.random.default_rng(2026)
    a = 4.0
    for _ in range(15):
        # Build random 4x4 operator with 2x2 blocks in D(-a, 1) and D(a, 1)
        K1 = float(rng.uniform(1.0, 2.0))
        K2 = float(rng.uniform(1.0, 2.0))
        A1 = np.array([[-a, K1], [0.0, -a]], dtype=np.complex128)
        A2 = np.array([[a, K2], [0.0, a]], dtype=np.complex128)
        # Random coupling matrix C between orthonormal bases of M1 and M1^perp
        C = rng.normal(scale=0.8, size=(2, 2)) + 1j * rng.normal(scale=0.8, size=(2, 2))
        t = _spec_norm(C)
        # Compute (I + C^*C)^{-1/2} via eigendecomposition
        evals, evecs = np.linalg.eigh(np.eye(2) + C.conj().T @ C)
        inv_sqrt = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.conj().T
        V = np.block([[np.eye(2), C @ inv_sqrt], [np.zeros((2, 2)), inv_sqrt]])
        Vinv = np.linalg.inv(V)
        M_upper = _M_friedrichs(K1, K2, t)

        # Test 20 random Schur functions on each disk (degree-1 Blaschke products)
        for _ in range(20):
            u1 = rng.uniform(0.0, 0.99) * np.exp(1j * rng.uniform(0, 2 * np.pi))
            u2 = rng.uniform(0.0, 0.99) * np.exp(1j * rng.uniform(0, 2 * np.pi))
            ph1 = np.exp(1j * rng.uniform(0, 2 * np.pi))
            ph2 = np.exp(1j * rng.uniform(0, 2 * np.pi))
            # f_j(A_j) for Mobius ph_j*(u_j + (z - c_j))/(1 + bar{u_j}*(z - c_j))
            # f_j(c_j) = ph_j*u_j, f_j'(c_j) = ph_j*(1 - |u_j|^2)
            F1 = ph1 * np.array([[u1, K1 * (1.0 - abs(u1) ** 2)], [0.0, u1]])
            F2 = ph2 * np.array([[u2, K2 * (1.0 - abs(u2) ** 2)], [0.0, u2]])
            fA = V @ np.block([[F1, np.zeros((2, 2))], [np.zeros((2, 2)), F2]]) @ Vinv
            assert _spec_norm(fA) <= M_upper + 1e-11


def test_theorem3_negative_control_coalescing_subspaces_blow_up() -> None:
    # As Friedrichs angle theta -> 0, t = cot(theta) -> inf and M(1, 1; t) = cot(theta/2) -> inf
    for theta in [1e-1, 1e-2, 1e-4]:
        t = 1.0 / math.tan(theta)
        M_val = _M_friedrichs(1.0, 1.0, t)
        assert abs(M_val - (t + math.sqrt(1.0 + t * t))) < 1e-10
        assert M_val > 2.0 / theta - 1.0


# ---------------------------------------------------------------------------
# Theorem 4: Entrywise domination, Case 1 phase transition, Case 2 dominance, negative control
# ---------------------------------------------------------------------------


def test_theorem4_entrywise_domination_over_complex_caratheodory_schur() -> None:
    rng = np.random.default_rng(88)
    for t in [0.3, 0.934711322151, 2.5]:
        for _ in range(300):
            r0 = float(rng.uniform(0.0, 1.0))
            w0 = r0 * np.exp(1j * rng.uniform(0, 2 * np.pi))
            w1 = float(rng.uniform(0.0, 1.0 - r0 * r0)) * np.exp(1j * rng.uniform(0, 2 * np.pi))
            w2 = float(rng.uniform(0.0, 1.0)) * np.exp(1j * rng.uniform(0, 2 * np.pi))

            M1_c = np.array(
                [
                    [w0, 2.0 * w1, t * (w0 - w2)],
                    [0.0, w0, 0.0],
                    [0.0, 0.0, w2],
                ],
                dtype=np.complex128,
            )
            M2_c = np.array(
                [
                    [w0, 2.0 * w1, 2.0 * t * w1],
                    [0.0, w0, t * (w0 - w2)],
                    [0.0, 0.0, w2],
                ],
                dtype=np.complex128,
            )
            assert _spec_norm(M1_c) <= _spec_norm(_M1_real(r0, t)) + 1e-12
            assert _spec_norm(M2_c) <= _spec_norm(_M2_real(r0, t)) + 1e-12


def test_theorem4_case1_phase_transition_and_case2_permanent_dominance() -> None:
    t_c = 4.0 * math.sqrt((19.0 * math.sqrt(19.0) - 82.0) / 15.0)
    alpha_c = (1.0 + 8.0 * math.sqrt(19.0) - 4.0 * math.sqrt(62.0 + math.sqrt(19.0))) / 15.0

    # Strictly below t_c: non-constant Blaschke strictly beats locally constant f_0
    t_below = t_c - 1e-3
    a_below, norm_below = _opt_alpha_norm(_M1_real, t_below)
    f0_below = t_below + math.sqrt(1.0 + t_below * t_below)
    assert 0.1 < a_below < 0.5
    assert norm_below > f0_below + 1e-5

    # At t_c: exact coexistence between alpha_c and alpha = 1
    f0_tc = t_c + math.sqrt(1.0 + t_c * t_c)
    assert abs(_spec_norm(_M1_real(alpha_c, t_c)) - f0_tc) < 1e-12

    # Strictly above t_c: locally constant f_0 (alpha = 1) is the unique global maximizer
    t_above = t_c + 1e-3
    f0_above = t_above + math.sqrt(1.0 + t_above * t_above)
    for a in np.linspace(0.0, 0.999, 1000):
        assert _spec_norm(_M1_real(float(a), t_above)) < f0_above

    # Case 2: non-constant Blaschke strictly beats f_0 for ALL t >= 0, asymptotic slope exact
    slope_inf = math.sqrt(71.0 + 8.0 * math.sqrt(2.0)) / 4.0
    alpha_inf = (2.0 - math.sqrt(2.0)) / 4.0
    for t in [0.0, 0.1, 0.5, 1.0, 2.0, 5.0, 20.0, 100.0]:
        a_star, norm_star = _opt_alpha_norm(_M2_real, t)
        f0_norm = t + math.sqrt(1.0 + t * t)
        assert a_star < 0.5
        assert norm_star > f0_norm + 0.1
    a_big, norm_big = _opt_alpha_norm(_M2_real, 2000.0)
    assert abs(norm_big / 2000.0 - slope_inf) < 1e-4
    assert abs(a_big - alpha_inf) < 1e-3


def test_theorem4_negative_control_schwarz_pick_violation() -> None:
    # Violating Schwarz-Pick |w_1| <= 1 - |w_0|^2 exceeds K(A^{(1)}(t), Omega_a)
    t = 1.5  # > t_c, so K(A^{(1)}(t), Omega_a) = t + sqrt(1 + t^2)
    K_true = t + math.sqrt(1.0 + t * t)
    # Illegal derivative w_1 = 1.5 > 1 - 0.5^2 = 0.75 at w_0 = 0.5
    M_illegal = np.array([[0.5, 2.0 * 1.5, 1.5 * t], [0.0, 0.5, 0.0], [0.0, 0.0, -1.0]])
    assert _spec_norm(M_illegal) > K_true + 0.2
