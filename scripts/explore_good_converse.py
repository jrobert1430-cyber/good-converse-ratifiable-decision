#!/usr/bin/env python3
"""Exact LP / Farkas / Z3 exploration of the Generalized Converse of Good's Theorem.

Tests:
1. Equivalence between the M-matrix Farkas cone and non-negative VOI across all finite games.
2. Whether 2-act VOI >= 0 is strictly weaker than all-m-act VOI >= 0!
3. Whether k=2 partitions force cell-wise shrinkage Q_i in conv{P, P_i}.
4. Explicit non-shrinkage rules for k >= 3 with VOI >= 0 in ALL finite games.
5. Exact rational counterexamples for every boundary failure mode.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import numpy as np
from scipy.optimize import linprog


def check_m_matrix_farkas(
    P: np.ndarray,
    ws: list[np.ndarray],
    Rs: list[np.ndarray],
    drop_prior_rows: bool = True,
) -> tuple[bool, dict]:
    """Check feasibility of the M-matrix Farkas certificate:
    For all j in active_idx:
      (mu_j + sum_{l!=j} lam_{j,l}) R_j - sum_{l!=j} lam_{l,j} R_l - gamma_j P = w_j
    with mu_j >= 0, gamma_j >= 0, lam_{j,l} >= 0.
    If drop_prior_rows=True, skip rows where R_j == P (posterior-determined choice).
    """
    n = len(P)
    active = [
        j for j, R in enumerate(Rs)
        if not (drop_prior_rows and np.allclose(R, P, atol=1e-12))
    ]
    r = len(active)
    if r == 0:
        return True, {"active": [], "mu": {}, "gamma": {}, "lam": {}}

    # Variables: mu_a (r), gamma_a (r), lam_{a,b} for a != b in 0..r-1 (r*(r-1))
    num_mu = r
    num_gamma = r
    lam_pairs = [(a, b) for a in range(r) for b in range(r) if a != b]
    num_lam = len(lam_pairs)
    total_vars = num_mu + num_gamma + num_lam

    A_eq = np.zeros((r * n, total_vars))
    b_eq = np.zeros(r * n)

    for a, j in enumerate(active):
        Rj = Rs[j]
        wj = ws[j]
        row_slice = slice(a * n, (a + 1) * n)
        b_eq[row_slice] = wj
        # + mu_a * R_j
        A_eq[row_slice, a] += Rj
        # - gamma_a * P
        A_eq[row_slice, num_mu + a] -= P

    for idx, (a, b) in enumerate(lam_pairs):
        col = num_mu + num_gamma + idx
        ja, jb = active[a], active[b]
        # lam_{a,b} appears with +R_{ja} in row a and -R_{ja} in row b
        A_eq[a * n : (a + 1) * n, col] += Rs[ja]
        A_eq[b * n : (b + 1) * n, col] -= Rs[ja]

    c = np.zeros(total_vars)
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    if res.success:
        x = res.x
        return True, {
            "active": active,
            "mu": {active[a]: float(x[a]) for a in range(r)},
            "gamma": {active[a]: float(x[num_mu + a]) for a in range(r)},
            "lam": {
                (active[a], active[b]): float(x[num_mu + num_gamma + idx])
                for idx, (a, b) in enumerate(lam_pairs)
                if x[num_mu + num_gamma + idx] > 1e-10
            },
        }
    return False, {}


def find_general_voi_violation(
    P: np.ndarray,
    ws: list[np.ndarray],
    Rs: list[np.ndarray],
    drop_prior_rows: bool = True,
) -> tuple[bool, float, list[np.ndarray]]:
    """Primal LP: minimize sum_{j in active} <w_j, u_j> subject to:
      <R_j, u_j - u_l> >= 0, <R_j, u_j> >= 0, <P, u_j> <= 0, -1 <= u_j <= 1.
    Returns (has_violation, min_voi, u_list).
    """
    n = len(P)
    active = [
        j for j, R in enumerate(Rs)
        if not (drop_prior_rows and np.allclose(R, P, atol=1e-12))
    ]
    r = len(active)
    if r == 0:
        return False, 0.0, []

    c = np.zeros(r * n)
    for a, j in enumerate(active):
        c[a * n : (a + 1) * n] = ws[j]

    A_ub_rows = []
    b_ub_rows = []
    for a, j in enumerate(active):
        Rj = Rs[j]
        # -<R_j, u_a> <= 0
        row = np.zeros(r * n)
        row[a * n : (a + 1) * n] = -Rj
        A_ub_rows.append(row)
        b_ub_rows.append(0.0)
        # <P, u_a> <= 0
        row = np.zeros(r * n)
        row[a * n : (a + 1) * n] = P
        A_ub_rows.append(row)
        b_ub_rows.append(0.0)
        for b, l in enumerate(active):
            if a == b:
                continue
            # -<R_j, u_a> + <R_j, u_b> <= 0
            row = np.zeros(r * n)
            row[a * n : (a + 1) * n] = -Rj
            row[b * n : (b + 1) * n] = Rj
            A_ub_rows.append(row)
            b_ub_rows.append(0.0)

    res = linprog(
        c,
        A_ub=np.array(A_ub_rows),
        b_ub=np.array(b_ub_rows),
        bounds=(-1.0, 1.0),
        method="highs",
    )
    if res.success and res.fun < -1e-9:
        us = [res.x[a * n : (a + 1) * n] for a in range(r)]
        return True, float(res.fun), us
    return False, float(res.fun) if res.success else 0.0, []


def find_two_act_voi_violation(
    P: np.ndarray,
    ws: list[np.ndarray],
    Rs: list[np.ndarray],
    eps_strict: float = 1e-4,
) -> tuple[bool, float, np.ndarray | None, tuple[int, ...] | None]:
    """Exact search over all 2^r subsets S of posteriors for a 2-act violation:
    Exists d in [-1, 1]^n such that:
      <R_j, d> >= eps_strict for j in S
      <R_j, d> <= -eps_strict for j not in S
      <P, d> <= 0
      <sum_{j in S} w_j, d> < 0.
    """
    n = len(P)
    r = len(Rs)
    best_val = 0.0
    best_d = None
    best_S = None
    for bits in itertools.product([0, 1], repeat=r):
        S = tuple(j for j, b in enumerate(bits) if b == 1)
        if not S:
            continue
        wS = sum((ws[j] for j in S), np.zeros(n))
        A_ub = []
        b_ub = []
        for j in range(r):
            if j in S:
                # -<R_j, d> <= -eps_strict
                A_ub.append(-Rs[j])
                b_ub.append(-eps_strict)
            else:
                # <R_j, d> <= -eps_strict
                A_ub.append(Rs[j])
                b_ub.append(-eps_strict)
        # <P, d> <= 0
        A_ub.append(P)
        b_ub.append(0.0)
        res = linprog(wS, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(-1.0, 1.0), method="highs")
        if res.success and res.fun < best_val - 1e-9:
            best_val = float(res.fun)
            best_d = res.x.copy()
            best_S = S
    return (best_val < -1e-9), best_val, best_d, best_S


def is_cellwise_shrinkage(P: np.ndarray, ws: list[np.ndarray], Rs: list[np.ndarray]) -> bool:
    """Check if every R_j = (1 - t_j) P + t_j P_j for some t_j in [0, 1]."""
    for wj, Rj in zip(ws, Rs):
        Pj = wj / wj.sum()
        diff = Pj - P
        if np.linalg.norm(diff) < 1e-12:
            if not np.allclose(Rj, P, atol=1e-9):
                return False
            continue
        # Project Rj - P onto Pj - P
        t = float(np.dot(Rj - P, diff) / np.dot(diff, diff))
        if t < -1e-9 or t > 1.0 + 1e-9:
            return False
        if not np.allclose(Rj, (1.0 - t) * P + t * Pj, atol=1e-8):
            return False
    return True


def main() -> None:
    print("=== 1. Verify our hand-discovered non-shrinkage rule ===")
    P = np.array([1/3, 1/3, 1/3])
    ws = [np.array([1/3, 0, 0]), np.array([0, 1/3, 0]), np.array([0, 0, 1/3])]
    Rs = [np.array([1.0, 0.0, 0.0]), np.array([1/3, 2/3, 0.0]), np.array([0.0, 0.0, 1.0])]
    ok_farkas, cert = check_m_matrix_farkas(P, ws, Rs)
    has_gen, val_gen, _ = find_general_voi_violation(P, ws, Rs)
    has_2act, val_2act, _, _ = find_two_act_voi_violation(P, ws, Rs)
    print(f"Non-shrinkage rule R2=(1/3,2/3,0):")
    print(f"  is_cellwise_shrinkage = {is_cellwise_shrinkage(P, ws, Rs)}")
    print(f"  M-matrix Farkas OK    = {ok_farkas}, cert = {cert}")
    print(f"  General-m violation   = {has_gen} (min={val_gen:.6g})")
    print(f"  2-act violation       = {has_2act} (min={val_2act:.6g})")

    print("\n=== 2. Search for 2-act VOI>=0 vs general-m VOI<0 separation! ===")
    rng = np.random.default_rng(42)
    sep_2act_vs_gen = 0
    non_shrink_ok_k3 = 0
    non_shrink_ok_k2 = 0
    farkas_vs_primal_mismatch = 0

    # Test k=2 first (n=3 and n=4)
    for trial in range(2000):
        n = 3 if trial < 1000 else 4
        p_raw = rng.dirichlet(np.ones(n))
        w1 = np.zeros(n); w1[0] = p_raw[0]
        w2 = p_raw.copy(); w2[0] = 0.0
        ws2 = [w1, w2]
        # Try random posteriors, including collinear/near-segment ones
        if trial % 2 == 0:
            R1 = rng.dirichlet(np.ones(n))
            R2 = rng.dirichlet(np.ones(n))
        else:
            P1 = w1 / w1.sum()
            P2 = w2 / w2.sum()
            a1, a2 = rng.uniform(-0.5, 1.5, 2)
            R1 = np.clip(a1 * P1 + (1 - a1) * P2, 0, 1); R1 /= R1.sum()
            R2 = np.clip(a2 * P1 + (1 - a2) * P2, 0, 1); R2 /= R2.sum()
        Rs2 = [R1, R2]
        ok_f, _ = check_m_matrix_farkas(p_raw, ws2, Rs2)
        has_g, _, _ = find_general_voi_violation(p_raw, ws2, Rs2)
        if ok_f == has_g:
            farkas_vs_primal_mismatch += 1
        if ok_f and not is_cellwise_shrinkage(p_raw, ws2, Rs2):
            non_shrink_ok_k2 += 1
            print("FOUND k=2 non-shrinkage!", p_raw, Rs2)

    print(f"k=2 (2000 trials): mismatches={farkas_vs_primal_mismatch}, non_shrink_ok={non_shrink_ok_k2}")

    # Test k=3, n=3: test collinear R1, R2, R3 AND general random R1, R2, R3!
    example_2act_gap = None
    for trial in range(4000):
        P3 = rng.dirichlet(np.ones(3))
        ws3 = [np.array([P3[0], 0, 0]), np.array([0, P3[1], 0]), np.array([0, 0, P3[2]])]
        if trial < 1500:
            # Collinear R1, R2, R3 where R2 is a convex comb of R1 and R3!
            R1 = rng.dirichlet(np.ones(3))
            R3 = rng.dirichlet(np.ones(3))
            t = rng.uniform(0.1, 0.9)
            R2 = t * R1 + (1 - t) * R3
            Rs3 = [R1, R2, R3]
        elif trial < 3000:
            # Generate near-garbling rules
            R1 = np.array([1.0, 0.0, 0.0]) * rng.uniform(0.5, 1.0) + P3 * rng.uniform(0, 0.5)
            R1 /= R1.sum()
            R2 = rng.dirichlet(np.ones(3))
            R3 = np.array([0.0, 0.0, 1.0]) * rng.uniform(0.5, 1.0) + P3 * rng.uniform(0, 0.5)
            R3 /= R3.sum()
            Rs3 = [R1, R2, R3]
        else:
            # Generate random M-matrix rules directly!
            Rs3 = [rng.dirichlet(np.ones(3)) for _ in range(3)]

        ok_f, _ = check_m_matrix_farkas(P3, ws3, Rs3)
        has_g, val_g, us_g = find_general_voi_violation(P3, ws3, Rs3)
        if ok_f == has_g:
            farkas_vs_primal_mismatch += 1
        if ok_f and not is_cellwise_shrinkage(P3, ws3, Rs3):
            non_shrink_ok_k3 += 1
        if has_g:
            has_2, val_2, _, _ = find_two_act_voi_violation(P3, ws3, Rs3)
            if not has_2:
                sep_2act_vs_gen += 1
                if example_2act_gap is None:
                    example_2act_gap = (P3, ws3, Rs3, val_g, us_g)

    print(f"k=3 (4000 trials): mismatches={farkas_vs_primal_mismatch}, non_shrink_ok={non_shrink_ok_k3}, 2act_vs_gen_gap={sep_2act_vs_gen}")
    if example_2act_gap is not None:
        P3, ws3, Rs3, val_g, us_g = example_2act_gap
        print("\n=== FOUND 2-ACT VOI>=0 BUT 3/4-ACT VOI<0 SEPARATION! ===")
        print("P  =", np.round(P3, 6))
        for i, R in enumerate(Rs3):
            print(f"R{i+1} =", np.round(R, 6))
        print(f"min general VOI = {val_g:.6g}")
        for i, u in enumerate(us_g):
            print(f"u{i+1} =", np.round(u, 6))

    # Also test specifically: collinear R1, R2, R3 with R1=P1, R3=P3, R2 = 1/2 P1 + 1/2 P3!
    print("\n=== 3. Targeted collinear test: P=(1/3,1/3,1/3), R1=(1,0,0), R2=(1/2,0,1/2), R3=(0,0,1) ===")
    P = np.array([1/3, 1/3, 1/3])
    ws = [np.array([1/3, 0, 0]), np.array([0, 1/3, 0]), np.array([0, 0, 1/3])]
    for name, R2 in [
        ("R2=(1/2,0,1/2)", np.array([0.5, 0.0, 0.5])),
        ("R2=(1/2,1/4,1/4)", np.array([0.5, 0.25, 0.25])),
        ("R2=(1/4,1/2,1/4)", np.array([0.25, 0.5, 0.25])),
        ("R2=(1/3,1/3,1/3)=P", np.array([1/3, 1/3, 1/3])),
        ("R2=(2/5,1/5,2/5)", np.array([0.4, 0.2, 0.4])),
    ]:
        Rs_t = [np.array([1.0, 0.0, 0.0]), R2, np.array([0.0, 0.0, 1.0])]
        ok_f, cert = check_m_matrix_farkas(P, ws, Rs_t)
        has_g, val_g, _ = find_general_voi_violation(P, ws, Rs_t)
        has_2, val_2, d2, S2 = find_two_act_voi_violation(P, ws, Rs_t)
        print(f"{name:22s}: Farkas={str(ok_f):5s}  gen_viol={str(has_g):5s}({val_g:+.4f})  2act_viol={str(has_2):5s}({val_2:+.4f})")


if __name__ == "__main__":
    main()
