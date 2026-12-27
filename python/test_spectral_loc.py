"""Pytest numerical verification suite for SpectralLoc classical theorems."""

from __future__ import annotations

import random

from spectral_loc import (
    check_bauer_fike,
    check_brauer_oval,
    check_gershgorin_col,
    check_gershgorin_row,
    check_normal_residual,
    check_ostrowski,
    col_radius,
    mat_add,
    mat_conj_transpose,
    mat_diagonal,
    mat_inf_norm,
    mat_inv,
    mat_mul,
    mat_mul_vec,
    qr_eigenvalues,
    random_complex_matrix,
    random_unitary_matrix,
    row_radius,
    run_benchmark,
    vec_inf_norm,
    vec_l2_norm,
)


def test_operator_norm_properties() -> None:
    rng = random.Random(101)
    for n in (1, 2, 3, 4, 5):
        I = mat_diagonal([1 + 0j] * n)
        assert abs(mat_inf_norm(I) - 1.0) < 1e-12
        for _ in range(15):
            A = random_complex_matrix(rng, n)
            B = random_complex_matrix(rng, n)
            v = [complex(rng.uniform(-3, 3), rng.uniform(-3, 3)) for _ in range(n)]
            assert vec_inf_norm(mat_mul_vec(A, v)) <= mat_inf_norm(A) * vec_inf_norm(v) + 1e-12
            assert mat_inf_norm(mat_mul(A, B)) <= mat_inf_norm(A) * mat_inf_norm(B) + 1e-12
            assert mat_inf_norm(mat_add(A, B)) <= mat_inf_norm(A) + mat_inf_norm(B) + 1e-12


def test_gershgorin_and_spectral_radius() -> None:
    rng = random.Random(202)
    for n in (2, 3, 4, 5):
        for _ in range(25):
            A = random_complex_matrix(rng, n, scale=2.0)
            for i in range(n):
                A[i][i] += complex(3.5 * i, 0.25 * i)
            for mu in qr_eigenvalues(A):
                assert check_gershgorin_row(A, mu)
                assert check_gershgorin_col(A, mu)
                assert abs(mu) <= mat_inf_norm(A) + 1e-9


def test_brauer_oval_and_strict_sharpness_witness() -> None:
    # Constructive witness [[0, 1], [2, 10]] at z = 1
    W = [[0j, 1 + 0j], [2 + 0j, 10 + 0j]]
    z = 1 + 0j
    assert row_radius(W, 0) == 1.0
    assert row_radius(W, 1) == 2.0
    assert check_gershgorin_row(W, z, tol=0.0)
    assert not check_brauer_oval(W, z, tol=0.0)

    # Randomized verification
    rng = random.Random(303)
    for n in (2, 3, 4, 5):
        for _ in range(25):
            A = random_complex_matrix(rng, n, scale=2.0)
            for i in range(n):
                A[i][i] += complex(4.0 * i, 0.0)
            for mu in qr_eigenvalues(A):
                assert check_brauer_oval(A, mu)


def test_ostrowski_interpolation_grid() -> None:
    rng = random.Random(404)
    alphas = [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]
    for n in (2, 3, 4):
        for _ in range(25):
            A = random_complex_matrix(rng, n, scale=2.5)
            # Asymmetric scaling to highlight row vs column trade-off
            for i in range(n):
                for j in range(n):
                    if i < j:
                        A[i][j] *= 3.0
                    elif i > j:
                        A[i][j] *= 0.25
                A[i][i] += complex(5.0 * i, 0.0)
            for mu in qr_eigenvalues(A):
                for alpha in alphas:
                    assert check_ostrowski(A, mu, alpha)


def test_levy_desplanques_and_ostrowski_nonsingularity() -> None:
    # Strictly row-diagonally dominant matrix is invertible
    A = [
        [5 + 0j, 1 + 1j, -1 + 0j],
        [0.5 - 0.5j, -6 + 1j, 1 + 0j],
        [1 + 0j, 0.5 + 0.5j, 4 - 2j],
    ]
    for i in range(3):
        assert row_radius(A, i) < abs(A[i][i])
    Ainv = mat_inv(A)
    prod = mat_mul(A, Ainv)
    for i in range(3):
        for j in range(3):
            expected = 1 + 0j if i == j else 0j
            assert abs(prod[i][j] - expected) < 1e-11

    # Ostrowski-dominant matrix (neither row- nor col-dominant, but alpha=0.5 dominant)
    B = [
        [3 + 0j, 4 + 0j],
        [1 + 0j, 3 + 0j],
    ]
    assert row_radius(B, 0) > abs(B[0][0])  # 4 > 3 (fails row dominance)
    assert col_radius(B, 1) > abs(B[1][1])  # 4 > 3 (fails col dominance)
    for i in range(2):
        assert (row_radius(B, i) ** 0.5) * (col_radius(B, i) ** 0.5) < abs(B[i][i])  # 2 < 3
    Binv = mat_inv(B)
    assert abs(mat_mul(B, Binv)[0][0] - 1.0) < 1e-12


def test_bauer_fike_perturbation_bound() -> None:
    rng = random.Random(505)
    for n in (2, 3, 4, 5):
        for _ in range(25):
            V = random_complex_matrix(rng, n, scale=1.0)
            for i in range(n):
                V[i][i] += 3.5
            Vinv = mat_inv(V)
            d = [complex(rng.uniform(-4, 4), rng.uniform(-4, 4)) for _ in range(n)]
            A = mat_mul(mat_mul(V, mat_diagonal(d)), Vinv)
            E = random_complex_matrix(rng, n, scale=0.3)
            for mu in qr_eigenvalues(mat_add(A, E)):
                assert check_bauer_fike(V, Vinv, d, E, mu)


def test_normal_residual_enclosure() -> None:
    rng = random.Random(606)
    for n in (2, 3, 4, 5):
        for _ in range(25):
            U = random_unitary_matrix(rng, n)
            # Verify unitary isometry
            x = [complex(rng.uniform(-3, 3), rng.uniform(-3, 3)) for _ in range(n)]
            assert abs(vec_l2_norm(mat_mul_vec(U, x)) - vec_l2_norm(x)) < 1e-11
            d = [complex(rng.uniform(-6, 6), rng.uniform(-6, 6)) for _ in range(n)]
            A = mat_mul(mat_mul(U, mat_diagonal(d)), mat_conj_transpose(U))
            for _ in range(3):
                shift = complex(rng.uniform(-6, 6), rng.uniform(-6, 6))
                assert check_normal_residual(A, d, x, shift)


def test_full_benchmark_suite() -> None:
    res = run_benchmark(seed=20261227, trials=120)
    assert res["brauer_witness_verified"] is True
    assert res["matrices"] == 120
    assert res["eigenvalues_checked"] == 420
    assert res["gershgorin_row_pass"] == res["eigenvalues_checked"]
    assert res["gershgorin_col_pass"] == res["eigenvalues_checked"]
    assert res["brauer_pass"] == res["eigenvalues_checked"]
    assert res["ostrowski_pass"] == res["ostrowski_checks"]
    assert res["bauer_fike_pass"] == res["bauer_fike_checks"]
    assert res["normal_residual_pass"] == res["normal_residual_checks"]
