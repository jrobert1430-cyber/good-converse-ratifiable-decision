#!/usr/bin/env python3
"""Direct LP separation test: does W_all_m(R, P) == W_2act(R, P),
or is there a strict gap between 2-act VOI >= 0 and all-m-act VOI >= 0?!

For fixed (P, R_1, ..., R_r), we optimize random linear objectives over W_2act(R, P)
(exact Farkas characterization of 2-act VOI >= 0) and check if any vertex violates
the M-matrix Farkas cone W_all_m(R, P)!
"""

from __future__ import annotations

import itertools
import numpy as np
from scipy.optimize import linprog
from explore_good_converse import check_m_matrix_farkas, find_general_voi_violation, find_two_act_voi_violation


def get_realizable_subsets(Rs: list[np.ndarray], P: np.ndarray) -> list[tuple[int, ...]]:
    """Return all nonempty subsets S of 0..r-1 realizable by some d with <R_j, d> > 0 (j in S),
    <R_j, d> < 0 (j not in S), and <P, d> <= 0."""
    r = len(Rs)
    n = len(P)
    realizable = []
    for bits in itertools.product([0, 1], repeat=r):
        S = tuple(j for j, b in enumerate(bits) if b == 1)
        if not S:
            continue
        A_ub = []
        b_ub = []
        for j in range(r):
            if j in S:
                A_ub.append(-Rs[j])
                b_ub.append(-1e-3)
            else:
                A_ub.append(Rs[j])
                b_ub.append(-1e-3)
        A_ub.append(P)
        b_ub.append(0.0)
        res = linprog(np.zeros(n), A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(-1, 1), method="highs")
        if res.success:
            realizable.append(S)
    return realizable


def search_gap_for_fixed_R(P: np.ndarray, Rs: list[np.ndarray], n_dirs: int = 40, seed: int = 0):
    """Search W_2act(R, P) for a partition (w_1, ..., w_r) with disjoint supports (or general w_j >= 0, sum w_j = P)
    that passes ALL 2-act games yet fails general-m games!"""
    rng = np.random.default_rng(seed)
    r = len(Rs)
    n = len(P)
    realizable = get_realizable_subsets(Rs, P)

    # Variables: w_0..w_{r-1} (each len n, >= 0, sum_j w_j = P),
    # plus for each S in realizable: alpha_{S, j} >= 0 (j in 0..r-1), gamma_S >= 0
    # such that sum_{j in S} w_j = sum_{j in S} alpha_{S,j} R_j - sum_{j not in S} alpha_{S,j} R_j - gamma_S P.
    # Also enforce partition support if r == n: w_j[i] = 0 for i != j?
    # Wait: first allow general w_j >= 0 (which corresponds to a partition of a refined space Omega' of size r*n
    # where cell j has measure w_j!), AND also test diagonal w_j (exact partition of n states)!
    for mode in ["diagonal_partition", "general_measure"]:
        if mode == "diagonal_partition" and r != n:
            continue
        n_w = r * n
        per_S = r + 1
        total_vars = n_w + len(realizable) * per_S

        A_eq_rows = []
        b_eq_rows = []
        # sum_j w_j = P
        for coord in range(n):
            row = np.zeros(total_vars)
            for j in range(r):
                row[j * n + coord] = 1.0
            A_eq_rows.append(row)
            b_eq_rows.append(P[coord])

        if mode == "diagonal_partition":
            # Force w_j[coord] = 0 for coord != j (actually that uniquely fixes w_j = P[j] e_j!)
            # Wait: for diagonal_partition, w_j IS fixed! So no need to optimize over w.
            continue

        # For each realizable S:
        for s_idx, S in enumerate(realizable):
            base = n_w + s_idx * per_S
            S_set = set(S)
            for coord in range(n):
                row = np.zeros(total_vars)
                for j in S:
                    row[j * n + coord] = 1.0
                for j in range(r):
                    sign = -1.0 if j in S_set else +1.0
                    row[base + j] = sign * Rs[j][coord]
                row[base + r] = +P[coord]
                A_eq_rows.append(row)
                b_eq_rows.append(0.0)

        A_eq = np.array(A_eq_rows)
        b_eq = np.array(b_eq_rows)

        for d_idx in range(n_dirs):
            c = np.zeros(total_vars)
            c[:n_w] = rng.standard_normal(n_w)
            res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
            if not res.success:
                continue
            ws = [res.x[j * n : (j + 1) * n] for j in range(r)]
            # Drop zero w_j? No, keep all r.
            ok_f, _ = check_m_matrix_farkas(P, ws, Rs)
            if not ok_f:
                has_g, val_g, us_g = find_general_voi_violation(P, ws, Rs)
                has_2, val_2, d2, S2 = find_two_act_voi_violation(P, ws, Rs, eps_strict=1e-5)
                if has_g and not has_2:
                    return True, (P, ws, Rs, val_g, us_g)
    return False, None


def main() -> None:
    rng = np.random.default_rng(777)
    print("=== Testing W_2act(R, P) vs W_all_m(R, P) directly via vertex LP ===")
    for n, r, desc in [
        (3, 3, "n=3, r=3 general"),
        (3, 3, "n=3, r=3 collinear"),
        (3, 4, "n=3, r=4 (4th inside triangle)"),
        (4, 4, "n=4, r=4 general"),
    ]:
        found = 0
        sample = None
        for trial in range(50):
            P = rng.dirichlet(np.ones(n))
            if "collinear" in desc:
                R0 = rng.dirichlet(np.ones(n))
                R2 = rng.dirichlet(np.ones(n))
                R1 = 0.5 * R0 + 0.5 * R2
                Rs = [R0, R1, R2]
            elif "4th inside" in desc:
                Rs = [rng.dirichlet(np.ones(n)) for _ in range(3)]
                w = rng.dirichlet(np.ones(3))
                Rs.append(sum(wi * Ri for wi, Ri in zip(w, Rs)))
            else:
                Rs = [rng.dirichlet(np.ones(n)) for _ in range(r)]
            ok, data = search_gap_for_fixed_R(P, Rs, n_dirs=25, seed=trial)
            if ok:
                found += 1
                if sample is None:
                    sample = data
        print(f"{desc:32s}: gaps found = {found}/50")
        if sample is not None:
            P, ws, Rs, val_g, us_g = sample
            print("  *** STRICT 2-ACT vs ALL-M-ACT SEPARATION FOUND! ***")
            print("  P  =", np.round(P, 5))
            for j in range(len(Rs)):
                print(f"  w{j} = {np.round(ws[j], 5)}   R{j} = {np.round(Rs[j], 5)}")
            print(f"  general-m VOI = {val_g:.6g}")
            for j, u in enumerate(us_g):
                print(f"  u{j} = {np.round(u, 4)}")


if __name__ == "__main__":
    main()
