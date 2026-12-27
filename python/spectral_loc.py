#!/usr/bin/env python3
"""Pure-Python numerical verification suite for Classical Spectral Localization & Perturbation Theory.

Verifies Gershgorin (1931), Brauer (1947), Ostrowski (1951), Bauer-Fike (1960),
and Krylov-Bogoliubov / Weinstein normal residual enclosure bounds using exact
complex arithmetic (stdlib only, zero external dependencies).
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
import random
from typing import Sequence

Matrix = list[list[complex]]
Vector = list[complex]


def row_radius(A: Matrix, i: int) -> float:
    return sum(abs(A[i][j]) for j in range(len(A)) if j != i)


def col_radius(A: Matrix, i: int) -> float:
    return sum(abs(A[j][i]) for j in range(len(A)) if j != i)


def vec_inf_norm(v: Vector) -> float:
    return max((abs(x) for x in v), default=0.0)


def vec_l2_norm(v: Vector) -> float:
    return math.sqrt(sum(abs(x) ** 2 for x in v))


def mat_inf_norm(A: Matrix) -> float:
    return max((sum(abs(x) for x in row) for row in A), default=0.0)


def mat_mul_vec(A: Matrix, v: Vector) -> Vector:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_mul(A: Matrix, B: Matrix) -> Matrix:
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mat_add(A: Matrix, B: Matrix) -> Matrix:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_shift(A: Matrix, mu: complex) -> Matrix:
    n = len(A)
    return [[A[i][j] - (mu if i == j else 0j) for j in range(n)] for i in range(n)]


def mat_conj_transpose(A: Matrix) -> Matrix:
    n = len(A)
    m = len(A[0])
    return [[A[j][i].conjugate() for j in range(n)] for i in range(m)]


def mat_diagonal(d: Sequence[complex]) -> Matrix:
    n = len(d)
    return [[d[i] if i == j else 0j for j in range(n)] for i in range(n)]


def mat_inv(A: Matrix) -> Matrix:
    """Gauss-Jordan matrix inversion with partial pivoting over C."""
    n = len(A)
    aug = [list(A[i]) + [1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[pivot][col]) < 1e-14:
            raise ValueError("Matrix is singular or numerically rank-deficient")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col:
                f = aug[r][col]
                if f != 0j:
                    aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def qr_eigenvalues(A: Matrix, max_iter: int = 400, tol: float = 1e-12) -> list[complex]:
    """Compute eigenvalues of a small complex matrix via shifted QR / exact 2x2 formula."""
    n = len(A)
    if n == 1:
        return [A[0][0]]
    if n == 2:
        tr = A[0][0] + A[1][1]
        det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        disc = cmath.sqrt(tr * tr - 4 * det)
        return [(tr + disc) / 2, (tr - disc) / 2]

    # Deflating shifted QR algorithm (Wilkinson-style shift)
    H = [list(row) for row in A]
    eigs: list[complex] = []
    m = n
    for _ in range(max_iter * n):
        if m == 1:
            eigs.append(H[0][0])
            break
        if m == 2:
            tr = H[0][0] + H[1][1]
            det = H[0][0] * H[1][1] - H[0][1] * H[1][0]
            disc = cmath.sqrt(tr * tr - 4 * det)
            eigs.extend([(tr + disc) / 2, (tr - disc) / 2])
            break
        # Check deflation at bottom row
        off = sum(abs(H[m - 1][j]) for j in range(m - 1))
        if off < tol * (1.0 + abs(H[m - 1][m - 1])):
            eigs.append(H[m - 1][m - 1])
            H = [row[: m - 1] for row in H[: m - 1]]
            m -= 1
            continue
        # Shift by bottom-right 2x2 eigenvalue closer to H[m-1][m-1]
        a, b = H[m - 2][m - 2], H[m - 2][m - 1]
        c, d = H[m - 1][m - 2], H[m - 1][m - 1]
        tr = a + d
        det = a * d - b * c
        disc = cmath.sqrt(tr * tr - 4 * det)
        l1, l2 = (tr + disc) / 2, (tr - disc) / 2
        mu = l1 if abs(l1 - d) <= abs(l2 - d) else l2
        # Gram-Schmidt QR on H - mu I
        M = [[H[i][j] - (mu if i == j else 0j) for j in range(m)] for i in range(m)]
        Q = [[0j] * m for _ in range(m)]
        R = [[0j] * m for _ in range(m)]
        for j in range(m):
            v = [M[i][j] for i in range(m)]
            for k in range(j):
                r_kj = sum(Q[i][k].conjugate() * v[i] for i in range(m))
                R[k][j] = r_kj
                v = [v[i] - r_kj * Q[i][k] for i in range(m)]
            norm_v = vec_l2_norm(v)
            R[j][j] = complex(norm_v, 0.0)
            if norm_v > 1e-15:
                for i in range(m):
                    Q[i][j] = v[i] / norm_v
            else:
                Q[j][j] = 1.0 + 0j
        H_new = mat_mul(R, Q)
        for i in range(m):
            H_new[i][i] += mu
        H = H_new
    else:
        for i in range(m):
            eigs.append(H[i][i])
    return eigs


def check_gershgorin_row(A: Matrix, mu: complex, tol: float = 1e-9) -> bool:
    return any(abs(mu - A[i][i]) <= row_radius(A, i) + tol for i in range(len(A)))


def check_gershgorin_col(A: Matrix, mu: complex, tol: float = 1e-9) -> bool:
    return any(abs(mu - A[i][i]) <= col_radius(A, i) + tol for i in range(len(A)))


def check_brauer_oval(A: Matrix, mu: complex, tol: float = 1e-9) -> bool:
    n = len(A)
    for i in range(n):
        for j in range(n):
            if i != j:
                if abs(mu - A[i][i]) * abs(mu - A[j][j]) <= row_radius(A, i) * row_radius(A, j) + tol:
                    return True
    return False


def check_ostrowski(A: Matrix, mu: complex, alpha: float, tol: float = 1e-9) -> bool:
    n = len(A)
    for i in range(n):
        r = row_radius(A, i)
        c = col_radius(A, i)
        bound = (1.0 if alpha == 0.0 else r ** alpha) * (1.0 if alpha == 1.0 else c ** (1.0 - alpha))
        if abs(mu - A[i][i]) <= bound + tol:
            return True
    return False


def check_bauer_fike(V: Matrix, Vinv: Matrix, d: Sequence[complex], E: Matrix, mu: complex, tol: float = 1e-9) -> bool:
    kappa = mat_inf_norm(V) * mat_inf_norm(Vinv)
    bound = kappa * mat_inf_norm(E)
    return min(abs(mu - lam) for lam in d) <= bound + tol


def check_normal_residual(A: Matrix, d: Sequence[complex], x: Vector, mu: complex, tol: float = 1e-9) -> bool:
    res = mat_mul_vec(mat_sub_shift(A, mu), x)
    lhs = min(abs(mu - lam) for lam in d)
    rhs = vec_l2_norm(res) / vec_l2_norm(x)
    return lhs <= rhs + tol


def random_complex_matrix(rng: random.Random, n: int, scale: float = 2.0) -> Matrix:
    return [
        [complex(rng.uniform(-scale, scale), rng.uniform(-scale, scale)) for _ in range(n)]
        for _ in range(n)
    ]


def random_unitary_matrix(rng: random.Random, n: int) -> Matrix:
    M = random_complex_matrix(rng, n, scale=1.0)
    Q = [[0j] * n for _ in range(n)]
    for j in range(n):
        v = [M[i][j] for i in range(n)]
        for k in range(j):
            r = sum(Q[i][k].conjugate() * v[i] for i in range(n))
            v = [v[i] - r * Q[i][k] for i in range(n)]
        nv = vec_l2_norm(v)
        for i in range(n):
            Q[i][j] = v[i] / nv
    return Q


def run_benchmark(seed: int = 20261227, trials: int = 120) -> dict[str, object]:
    rng = random.Random(seed)
    alphas = [0.0, 0.25, 0.5, 0.75, 1.0]
    counts = {
        "matrices": 0,
        "eigenvalues_checked": 0,
        "gershgorin_row_pass": 0,
        "gershgorin_col_pass": 0,
        "brauer_pass": 0,
        "ostrowski_checks": 0,
        "ostrowski_pass": 0,
        "bauer_fike_checks": 0,
        "bauer_fike_pass": 0,
        "normal_residual_checks": 0,
        "normal_residual_pass": 0,
        "brauer_witness_verified": False,
    }

    # Verify constructive Brauer sharpness witness
    W: Matrix = [[0j, 1 + 0j], [2 + 0j, 10 + 0j]]
    z = 1 + 0j
    counts["brauer_witness_verified"] = (
        check_gershgorin_row(W, z, tol=0.0) and not check_brauer_oval(W, z, tol=0.0)
    )

    for t in range(trials):
        n = 2 + (t % 4)  # dimensions 2, 3, 4, 5
        A = random_complex_matrix(rng, n, scale=3.0)
        # Add mild diagonal separation so QR converges rapidly
        for i in range(n):
            A[i][i] += complex(4.0 * i, 0.5 * i)
        eigs = qr_eigenvalues(A)
        counts["matrices"] += 1
        for mu in eigs:
            counts["eigenvalues_checked"] += 1
            if check_gershgorin_row(A, mu):
                counts["gershgorin_row_pass"] += 1
            if check_gershgorin_col(A, mu):
                counts["gershgorin_col_pass"] += 1
            if check_brauer_oval(A, mu):
                counts["brauer_pass"] += 1
            for a in alphas:
                counts["ostrowski_checks"] += 1
                if check_ostrowski(A, mu, a):
                    counts["ostrowski_pass"] += 1

        # Bauer-Fike check
        V = random_complex_matrix(rng, n, scale=1.0)
        for i in range(n):
            V[i][i] += 3.0
        Vinv = mat_inv(V)
        d = [complex(rng.uniform(-5, 5), rng.uniform(-5, 5)) for _ in range(n)]
        A_diag = mat_mul(mat_mul(V, mat_diagonal(d)), Vinv)
        E = random_complex_matrix(rng, n, scale=0.25)
        for mu in qr_eigenvalues(mat_add(A_diag, E)):
            counts["bauer_fike_checks"] += 1
            if check_bauer_fike(V, Vinv, d, E, mu):
                counts["bauer_fike_pass"] += 1

        # Normal residual check
        U = random_unitary_matrix(rng, n)
        A_norm = mat_mul(mat_mul(U, mat_diagonal(d)), mat_conj_transpose(U))
        x = [complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(n)]
        shift = complex(rng.uniform(-5, 5), rng.uniform(-5, 5))
        counts["normal_residual_checks"] += 1
        if check_normal_residual(A_norm, d, x, shift):
            counts["normal_residual_pass"] += 1

    return counts


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify classical spectral localization theorems numerically.")
    parser.add_argument("--seed", type=int, default=20261227)
    parser.add_argument("--trials", type=int, default=120)
    parser.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = parser.parse_args()
    summary = run_benchmark(seed=args.seed, trials=args.trials)
    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        for k, v in summary.items():
            print(f"{k}: {v}")


if __name__ == "__main__":
    main()
