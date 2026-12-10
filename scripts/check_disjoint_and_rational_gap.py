#!/usr/bin/env python3
"""Check whether a DETERMINISTIC PARTITION (disjoint cell supports w_j) can EVER
pass all 2-act games while failing a 3/4-act game (n=4, k=4 with coplanar/interior R_j,
and n=3, k=3 with collinear R_j), AND clean up the exact rational n=3, r=4 noisy-signal separation!
"""

from __future__ import annotations

from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from explore_good_converse import check_m_matrix_farkas, find_general_voi_violation, find_two_act_voi_violation


def test_disjoint_partition_gap() -> None:
    rng = np.random.default_rng(2026)

    # Test n=4, k=4 disjoint partition where R_3 is strictly inside conv(R_0, R_1, R_2)
    # Wait: for disjoint w_j = P[j] e_j, if R_3 is inside conv(R_0, R_1, R_2),
    # then R_0, R_1, R_2, R_3 lie in a 2D plane (rank 3).
    # Even better: optimize P > 0 for fixed coplanar R_0, R_1, R_2, R_3!
    print("=== Testing disjoint partition (n=4, k=4, w_j = P_j e_j) with coplanar R_0..R_3 ===")
    gaps = 0
    sample = None
    for trial in range(100):
        # Generate R_0, R_1, R_2 in Delta_3, and R_3 strictly inside their triangle
        R0 = rng.dirichlet(np.ones(4))
        R1 = rng.dirichlet(np.ones(4))
        R2 = rng.dirichlet(np.ones(4))
        c = rng.dirichlet(np.ones(3))
        R3 = c[0] * R0 + c[1] * R1 + c[2] * R2
        Rs = [R0, R1, R2, R3]

        # Try 30 random priors P (including near R_i combinations)
        for p_try in range(30):
            if p_try < 15:
                P = rng.dirichlet(np.ones(4))
            else:
                q = rng.dirichlet(np.ones(4))
                P = sum(qi * Ri for qi, Ri in zip(q, Rs))
            ws = [np.eye(4)[j] * P[j] for j in range(4)]
            ok_f, _ = check_m_matrix_farkas(P, ws, Rs)
            if not ok_f:
                has_2, _, _, _ = find_two_act_voi_violation(P, ws, Rs, eps_strict=1e-5)
                if not has_2:
                    has_g, val_g, us_g = find_general_voi_violation(P, ws, Rs)
                    if has_g:
                        gaps += 1
                        if sample is None:
                            sample = (P, ws, Rs, val_g, us_g)
                        break

    print(f"Disjoint partition n=4, k=4 coplanar: gaps={gaps}/100")
    if sample is not None:
        P, ws, Rs, val_g, us_g = sample
        print("  FOUND DISJOINT PARTITION 2-ACT vs GENERAL-M GAP!")
        print("  P =", np.round(P, 5))
        for j, R in enumerate(Rs):
            print(f"  R{j} =", np.round(R, 5))
        print(f"  gen VOI = {val_g:.6g}")

    # Wait: let's also do the EXACT vertex LP directly over P > 0 (so w_j = P[j] e_j IS a disjoint partition!)
    # Fix R_0, R_1, R_2, R_3 in Delta_3 (with R_3 inside conv(R_0,R_1,R_2) OR general)
    # and optimize over P in Delta_3 satisfying ALL 2-act Farkas constraints for disjoint w_j = P[j] e_j!
    print("\n=== Direct vertex LP over P in Delta_3 for DISJOINT partition w_j = P_j e_j (n=4, k=4) ===")
    # Note: for fixed R_0..R_3, the realizable subsets S depend on P via <P, d> <= 0!
    # Wait: if we just test all subsets S realizable WITHOUT <P, d> <= 0, wait: <P, d> <= 0 depends on P.
    # Instead, fix P = (1/4, 1/4, 1/4, 1/4) and search over R_0..R_3 near valid M-matrix rules!
    P = np.array([0.25, 0.25, 0.25, 0.25])
    ws = [np.eye(4)[j] * 0.25 for j in range(4)]
    gaps2 = 0
    for trial in range(1000):
        # Start from Bayesian R_0, R_1, R_2 mixed with R_3
        R0 = np.array([0.7, 0.1, 0.1, 0.1]) + rng.uniform(-0.08, 0.08, 4)
        R1 = np.array([0.1, 0.7, 0.1, 0.1]) + rng.uniform(-0.08, 0.08, 4)
        R2 = np.array([0.1, 0.1, 0.7, 0.1]) + rng.uniform(-0.08, 0.08, 4)
        R0 = np.clip(R0, 0.01, 1); R0 /= R0.sum()
        R1 = np.clip(R1, 0.01, 1); R1 /= R1.sum()
        R2 = np.clip(R2, 0.01, 1); R2 /= R2.sum()
        # R3 inside conv(R0, R1, R2) or perturbed slightly toward e_3
        c = rng.dirichlet(np.ones(3))
        eps = rng.uniform(0.0, 0.25)
        R3 = (1 - eps) * (c[0] * R0 + c[1] * R1 + c[2] * R2) + eps * np.array([0, 0, 0, 1.0])
        Rs = [R0, R1, R2, R3]
        ok_f, _ = check_m_matrix_farkas(P, ws, Rs)
        if not ok_f:
            has_2, _, _, _ = find_two_act_voi_violation(P, ws, Rs, eps_strict=1e-5)
            if not has_2:
                has_g, val_g, us_g = find_general_voi_violation(P, ws, Rs)
                if has_g:
                    gaps2 += 1
                    print(f"  FOUND at trial {trial}! val_g={val_g:.6g}")
                    for j, R in enumerate(Rs):
                        print(f"    R{j} = {np.round(R, 4)}")
                    break
    print(f"Targeted near-valid n=4, k=4 disjoint partition: gaps={gaps2}")


def construct_clean_rational_2act_vs_3act() -> None:
    """Construct a super clean, small-integer exact rational noisy-signal (n=3, r=4)
    example that passes ALL 2-act games (VOI >= 0 with exact rational Farkas certs for EVERY realizable S!)
    yet FAILS a concrete 4-act (or 3-act) game with strictly unique maximizers and VOI < 0!
    """
    print("\n=== Constructing clean rational n=3, r=4 noisy-signal 2-act vs 3/4-act separation ===")
    # Take symmetric triangle R0, R1, R2 in Delta_2 around center, and R3 strictly inside!
    # Wait: let's test symmetric R0=(2/3,1/6,1/6), R1=(1/6,2/3,1/6), R2=(1/6,1/6,2/3),
    # and R3 = (1/3, 1/3, 1/3)? No, if R3 == P then R3 is dropped!
    # So make P != R3! E.g. P = (1/2, 1/4, 1/4) and R3 = (1/3, 1/3, 1/3)!
    # Even better: test several clean rational (P, R0, R1, R2, R3) via vertex LP over W_2act!
    from test_2act_vs_mact_vertices import search_gap_for_fixed_R

    candidates = [
        (
            np.array([1/2, 1/4, 1/4]),
            [
                np.array([2/3, 1/6, 1/6]),
                np.array([1/6, 2/3, 1/6]),
                np.array([1/6, 1/6, 2/3]),
                np.array([1/3, 1/3, 1/3]),
            ],
        ),
        (
            np.array([1/3, 1/3, 1/3]),
            [
                np.array([3/5, 1/5, 1/5]),
                np.array([1/5, 3/5, 1/5]),
                np.array([1/5, 1/5, 3/5]),
                np.array([2/5, 3/10, 3/10]),
            ],
        ),
        (
            np.array([1/2, 1/4, 1/4]),
            [
                np.array([1.0, 0.0, 0.0]),
                np.array([0.0, 1.0, 0.0]),
                np.array([0.0, 0.0, 1.0]),
                np.array([1/3, 1/3, 1/3]),
            ],
        ),
    ]
    for idx, (P, Rs) in enumerate(candidates):
        ok, data = search_gap_for_fixed_R(P, Rs, n_dirs=60, seed=idx + 10)
        print(f"Candidate {idx}: gap={ok}")
        if ok:
            P_, ws_, Rs_, val_g, us_g = data
            print("  P  =", [str(Fraction(x).limit_denominator(100)) for x in P_])
            for j in range(len(Rs_)):
                print(f"  w{j} =", [str(Fraction(x).limit_denominator(100)) for x in ws_[j]],
                      f" R{j} =", [str(Fraction(x).limit_denominator(100)) for x in Rs_[j]])
            print(f"  gen VOI = {val_g:.6g}")
            for j, u in enumerate(us_g):
                print(f"  u{j} =", [str(Fraction(x).limit_denominator(50)) for x in u])


if __name__ == "__main__":
    test_disjoint_partition_gap()
    construct_clean_rational_2act_vs_3act()
