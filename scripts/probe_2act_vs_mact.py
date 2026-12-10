#!/usr/bin/env python3
"""Targeted search for:
(1) 2-act VOI>=0 vs general-m-act VOI<0 separation (k=3, k=4).
(2) Exact structure of the M-matrix Farkas cone:
    Is it equivalent to Blackwell dominance by a garbling / reflection / something else?
(3) Exact proof check for k=2 (binary partition -> shrinkage).
"""

from __future__ import annotations

import itertools
import numpy as np
from scipy.optimize import linprog
from explore_good_converse import (
    check_m_matrix_farkas,
    find_general_voi_violation,
    find_two_act_voi_violation,
)


def check_2act_all_subsets_exact(P: np.ndarray, ws: list[np.ndarray], Rs: list[np.ndarray]) -> tuple[bool, tuple[int, ...] | None, np.ndarray | None]:
    """Exact check: returns (passes_all_2act, failing_S, failing_d)."""
    has_2, val_2, d2, S2 = find_two_act_voi_violation(P, ws, Rs, eps_strict=1e-5)
    return (not has_2), S2, d2


def main() -> None:
    rng = np.random.default_rng(12345)

    # Search k=4, n=4 and k=4, n=3 for 2-act PASS but general-m FAIL!
    print("=== Searching k=3,4 (n=3,4) for 2-act PASS vs general-m FAIL ===")
    found = 0
    for n, k in [(3, 3), (3, 4), (4, 4)]:
        gap_cnt = 0
        non_shrink_cnt = 0
        first_gap = None
        for trial in range(1500):
            P = rng.dirichlet(np.ones(n))
            if k == n:
                ws = [np.eye(n)[i] * P[i] for i in range(n)]
            else:
                # k=4, n=3 doesn't partition 3 states into 4 nonempty cells; skip
                continue

            # Strategy: start from a valid rule (Bayesian or M-matrix), then perturb one R_j
            # into conv(other Rs) or slightly outside the M-matrix cone!
            mode = trial % 3
            if mode == 0:
                # Perturb R_1..R_k slightly from Bayesian
                Rs = []
                for i in range(k):
                    Pi = ws[i] / ws[i].sum()
                    noise = rng.dirichlet(np.ones(n))
                    alpha = rng.uniform(0.3, 0.95)
                    R = alpha * Pi + (1 - alpha) * noise
                    Rs.append(R)
            elif mode == 1:
                # Put R_0 strictly inside conv(R_1, ..., R_{k-1}) while R_1..R_{k-1} are near P_i
                Rs = []
                for i in range(k):
                    Pi = ws[i] / ws[i].sum()
                    t = rng.uniform(0.5, 1.0)
                    Rs.append(t * Pi + (1 - t) * P)
                # Replace Rs[0] by convex combo of Rs[1:] mixed slightly with P_0
                weights = rng.dirichlet(np.ones(k - 1))
                Rs[0] = sum(w * R for w, R in zip(weights, Rs[1:]))
            else:
                # Generate valid M-matrix rule, then perturb one row slightly
                L_off = rng.uniform(0, 0.3, size=(k, k))
                np.fill_diagonal(L_off, 0.0)
                gamma = rng.uniform(0, 0.5, size=k)
                # row sum of L = P(F_j) + gamma_j -> D_j = P(F_j) + gamma_j + sum_{l!=j} lam_{l,j}
                # Wait: need mu_j = D_j - sum_{l!=j} lam_{j,l} >= 0
                # Easier: pick mu > 0, lam >= 0, then W_j = (mu_j + sum_l lam_{j,l}) R_j - sum_l lam_{l,j} R_l
                # Just perturb a valid rule's R_0 slightly!
                Rs = [ws[i] / ws[i].sum() for i in range(k)]
                # Mix R_0 with R_1, R_2
                mix = rng.dirichlet(np.ones(k))
                Rs[0] = sum(m * R for m, R in zip(mix, Rs))
                Rs[1] = 0.6 * Rs[1] + 0.4 * Rs[2]

            ok_f, _ = check_m_matrix_farkas(P, ws, Rs)
            if ok_f:
                non_shrink_cnt += 1
            else:
                # Fails general-m! Check if it passes 2-act!
                passes_2, _, _ = check_2act_all_subsets_exact(P, ws, Rs)
                if passes_2:
                    gap_cnt += 1
                    if first_gap is None:
                        _, val_g, us_g = find_general_voi_violation(P, ws, Rs)
                        first_gap = (P, ws, Rs, val_g, us_g)

        print(f"n={n}, k={k}: farkas_ok={non_shrink_cnt}/1500, 2act_PASS_but_gen_FAIL={gap_cnt}")
        if first_gap is not None:
            found += 1
            P, ws, Rs, val_g, us_g = first_gap
            print("  FIRST GAP EXAMPLE:")
            print("  P  =", np.round(P, 6))
            for i, R in enumerate(Rs):
                print(f"  R{i} =", np.round(R, 6))
            print(f"  general-m min VOI = {val_g:.6g}")

    # Direct optimization: try to find a 2-act PASS + general-m FAIL on n=3, k=3 by grid search over R1, R2, R3!
    print("\n=== Fine grid search on n=3, k=3 around boundary of M-matrix cone ===")
    P = np.array([1/3, 1/3, 1/3])
    ws = [np.array([1/3, 0, 0]), np.array([0, 1/3, 0]), np.array([0, 0, 1/3])]
    # Fix R0 = (1, 0, 0), R2 = (0, 0, 1), vary R1 over simplex grid (step 1/20)
    # Wait: also fix R0 = (2/3, 1/3, 0), R2 = (0, 1/3, 2/3), vary R1 over simplex grid!
    for label, R0, R2 in [
        ("corners", np.array([1.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])),
        ("edges", np.array([2/3, 1/3, 0.0]), np.array([0.0, 1/3, 2/3])),
        ("interior", np.array([0.7, 0.2, 0.1]), np.array([0.1, 0.2, 0.7])),
        ("asym", np.array([0.8, 0.2, 0.0]), np.array([0.1, 0.1, 0.8])),
    ]:
        ok_pts = 0
        gap_pts = 0
        sample_gap = None
        N = 20
        for a in range(N + 1):
            for b in range(N + 1 - a):
                c = N - a - b
                R1 = np.array([a / N, b / N, c / N])
                Rs = [R0, R1, R2]
                ok_f, _ = check_m_matrix_farkas(P, ws, Rs)
                if ok_f:
                    ok_pts += 1
                else:
                    passes_2, _, _ = check_2act_all_subsets_exact(P, ws, Rs)
                    if passes_2:
                        gap_pts += 1
                        if sample_gap is None:
                            _, val_g, us_g = find_general_voi_violation(P, ws, Rs)
                            sample_gap = (R1, val_g, us_g)
        print(f"  {label:10s}: farkas_ok={ok_pts}/231, 2act_PASS_gen_FAIL={gap_pts}")
        if sample_gap is not None:
            R1, val_g, us_g = sample_gap
            print(f"    SAMPLE GAP: R1={R1}, gen_min_VOI={val_g:.6g}")
            for idx, u in enumerate(us_g):
                print(f"      u{idx}={np.round(u, 4)}")


if __name__ == "__main__":
    main()
