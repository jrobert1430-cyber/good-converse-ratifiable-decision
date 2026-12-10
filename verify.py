#!/usr/bin/env python3
"""Zero-dependency (pure Python stdlib) exact rational verifier & Lean 4.36.0 hygiene auditor
for `good-converse-ratifiable-decision` (`PHIL-04`).

Run:
    python3 verify.py
"""

from __future__ import annotations

from fractions import Fraction
import os
from pathlib import Path
import random
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "lean" / "GoodConverseDecision.lean"

EXPECTED_THEOREMS = [
    "GoodConverseDecision.m_matrix_farkas_implies_nonneg_voi",
    "GoodConverseDecision.shrinkage_implies_nonneg_voi",
    "GoodConverseDecision.certain_learning_m_matrix_forces_bayes",
    "GoodConverseDecision.certain_learning_non_bayesian_two_act_neg_voi",
    "GoodConverseDecision.binary_partition_m_matrix_collapses_to_shrinkage",
    "GoodConverseDecision.farkas_primal_strict_maximizer_perturbation",
    "GoodConverseDecision.non_shrinkage_partition_rule_universal_nonneg_voi",
    "GoodConverseDecision.two_act_vs_three_act_strict_separation",
    "GoodConverseDecision.good_converse_controls_and_boundary_failures",
    "GoodConverseDecision.newcomb_cdt_vs_edt_fdt_exact",
    "GoodConverseDecision.smoking_lesion_edt_dominance_violation",
    "GoodConverseDecision.death_in_damascus_unratifiability_and_equilibrium",
    "GoodConverseDecision.adversarial_offer_cdt_universal_money_pump",
    "GoodConverseDecision.psychopath_button_convex_unratifiability",
    "GoodConverseDecision.four_theory_pairwise_separation",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def dot(a: list[Fraction], b: list[Fraction]) -> Fraction:
    assert len(a) == len(b)
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def check_voi(
    P: list[Fraction],
    ws: list[list[Fraction]],
    Rs: list[list[Fraction]],
    U: list[list[Fraction]],
    strict_unique: bool = True,
) -> tuple[Fraction, int, list[int]]:
    """Evaluate exact rational VOI for utility matrix U (acts x states)."""
    p_vals = [dot(P, u) for u in U]
    max_p = max(p_vals)
    best_p_acts = [a for a, v in enumerate(p_vals) if v == max_p]
    if strict_unique:
        assert len(best_p_acts) == 1, f"Prior tie: {p_vals}"
    a0 = best_p_acts[0]

    cs: list[int] = []
    for j, R in enumerate(Rs):
        r_vals = [dot(R, u) for u in U]
        max_r = max(r_vals)
        best_r_acts = [a for a, v in enumerate(r_vals) if v == max_r]
        if strict_unique:
            assert len(best_r_acts) == 1, f"Posterior {j} tie: {r_vals}"
        cs.append(best_r_acts[0])

    val1 = sum((dot(ws[j], U[cs[j]]) for j in range(len(ws))), Fraction(0))
    val0 = p_vals[a0]
    return val1 - val0, a0, cs


def verify_pillar_a_exact() -> None:
    print("[1/4] Verifying Pillar A — M-Matrix Farkas Cone, Non-Shrinkage, & 2-Act vs 3-Act Separation")

    # 1. Non-shrinkage deterministic partition rule (n=3, k=3):
    P = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    ws = [
        [Fraction(1, 3), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 3), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 3)],
    ]
    Rs_nonshrink = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1, 3), Fraction(2, 3), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    # Verify exact M-matrix Farkas identity:
    # mu = (1/6, 1/2, 1/3), gamma = (0,0,0), lam(0,1) = 1/6
    mu = [Fraction(1, 6), Fraction(1, 2), Fraction(1, 3)]
    lam = {(0, 1): Fraction(1, 6)}
    for j in range(3):
        in_flow = [
            sum((lam.get((l, j), Fraction(0)) * Rs_nonshrink[l][i] for l in range(3)), Fraction(0))
            for i in range(3)
        ]
        out_coeff = mu[j] + sum((lam.get((j, l), Fraction(0)) for l in range(3)), Fraction(0))
        for i in range(3):
            assert ws[j][i] + in_flow[i] == out_coeff * Rs_nonshrink[j][i]
    # Prove Q_1 not in conv{P, P_1}: Q_1[0]=1/3 != Q_1[2]=0, whereas every (1-t)P + t P_1 has coord0 == coord2!
    assert Rs_nonshrink[1][0] != Rs_nonshrink[1][2]
    # Adversarial 500 random multi-act games (m in {2,3,4,5}) with exact Fraction arithmetic:
    rng = random.Random(20261210)
    neg_count = 0
    pos_count = 0
    for _ in range(500):
        m = rng.choice([2, 3, 4, 5])
        U = [[Fraction(rng.randint(-10, 10)) for _ in range(3)] for _ in range(m)]
        voi_val, _, _ = check_voi(P, ws, Rs_nonshrink, U, strict_unique=False)
        if voi_val < 0:
            neg_count += 1
        elif voi_val > 0:
            pos_count += 1
    assert neg_count == 0 and pos_count > 0, f"Unexpected non-shrinkage stress: neg={neg_count}, pos={pos_count}"
    print(f"  [OK] Non-shrinkage deterministic partition Q_1=(1/3,2/3,0): M-matrix exact, 0/500 negative VOI ({pos_count}/500 strictly > 0)")

    # 2. Exact rational 3-state, 4-signal 2-act vs 3-act separation!
    P4 = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    ws4 = [
        [Fraction(1, 11), Fraction(0), Fraction(1, 44)],
        [Fraction(0), Fraction(3, 11), Fraction(3, 44)],
        [Fraction(0), Fraction(2, 33), Fraction(8, 33)],
        [Fraction(8, 33), Fraction(0), Fraction(0)],
    ]
    Rs4 = [
        [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)],
        [Fraction(1, 5), Fraction(3, 5), Fraction(1, 5)],
        [Fraction(1, 5), Fraction(1, 5), Fraction(3, 5)],
        [Fraction(2, 5), Fraction(3, 10), Fraction(3, 10)],
    ]
    for i in range(3):
        assert sum(w[i] for w in ws4) == P4[i]

    # Exact rational Farkas certificates for ALL 15 nonempty subsets S of {0,1,2,3}:
    unreal_certs = {
        (3,): ([Fraction(1, 5), Fraction(0), Fraction(0), Fraction(4, 5)], Fraction(3, 5)),
        (2, 3): ([Fraction(1, 5), Fraction(0), Fraction(0), Fraction(4, 5)], Fraction(3, 5)),
        (1, 3): ([Fraction(1, 5), Fraction(0), Fraction(0), Fraction(4, 5)], Fraction(3, 5)),
        (1, 2, 3): ([Fraction(0), Fraction(1, 6), Fraction(1, 6), Fraction(2, 3)], Fraction(1)),
        (0, 1, 2): ([Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(1, 2)], Fraction(0)),
        (0, 1, 2, 3): ([Fraction(0), Fraction(1, 6), Fraction(1, 6), Fraction(2, 3)], Fraction(1)),
    }
    farkas_certs = {
        (0,): ([Fraction(15, 88), Fraction(5, 88), Fraction(0), Fraction(0)], Fraction(0)),
        (1,): ([Fraction(15, 88), Fraction(45, 88), Fraction(0), Fraction(0)], Fraction(0)),
        (2,): ([Fraction(5, 33), Fraction(0), Fraction(5, 11), Fraction(0)], Fraction(0)),
        (0, 1): ([Fraction(0), Fraction(5, 11), Fraction(0), Fraction(0)], Fraction(0)),
        (0, 2): ([Fraction(5, 66), Fraction(0), Fraction(45, 88), Fraction(0)], Fraction(15, 88)),
        (0, 3): ([Fraction(0), Fraction(5, 88), Fraction(0), Fraction(205, 66)], Fraction(237, 88)),
        (1, 2): ([Fraction(85, 264), Fraction(45, 88), Fraction(5, 11), Fraction(0)], Fraction(0)),
        (0, 1, 3): ([Fraction(20, 33), Fraction(5, 11), Fraction(0), Fraction(0)], Fraction(4, 11)),
        (0, 2, 3): ([Fraction(15, 22), Fraction(0), Fraction(45, 88), Fraction(0)], Fraction(47, 88)),
    }
    assert len(unreal_certs) + len(farkas_certs) == 15
    assert set(unreal_certs).isdisjoint(farkas_certs)

    for S, (cs, g) in unreal_certs.items():
        S_set = set(S)
        assert all(c >= 0 for c in cs) and g >= 0 and sum(cs) == 1
        assert any(cs[j] > 0 for j in S_set), f"Degenerate unrealizability cert (no positive weight on S) for {S}"
        for i in range(3):
            lhs = sum(((cs[j] if j in S_set else -cs[j]) * Rs4[j][i] for j in range(4)), Fraction(0)) - g * P4[i]
            assert lhs == 0, f"Unrealizability cert failed for S={S}, i={i}: {lhs}"

    for S, (as_, g) in farkas_certs.items():
        assert all(a >= 0 for a in as_) and g >= 0
        S_set = set(S)
        for i in range(3):
            wS_i = sum((ws4[j][i] for j in S), Fraction(0))
            rhs = sum(((as_[j] if j in S_set else -as_[j]) * Rs4[j][i] for j in range(4)), Fraction(0)) - g * P4[i]
            assert wS_i == rhs, f"Farkas cert failed for S={S}, i={i}: {wS_i} != {rhs}"

    # Verify strict 3-act counterexample:
    U_3act = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(8), Fraction(2), Fraction(-13)],
        [Fraction(5), Fraction(-10), Fraction(2)],
    ]
    voi_3act, a0_3, cs_3 = check_voi(P4, ws4, Rs4, U_3act, strict_unique=True)
    assert a0_3 == 0 and cs_3 == [1, 1, 2, 0] and voi_3act == Fraction(-1, 33) and voi_3act < 0
    print(f"  [OK] 2-act vs 3-act separation: ALL 15/15 2-act subsets certified (9 Farkas + 6 unrealizable); 3-act strict VOI = {voi_3act}")


def verify_controls_and_boundaries() -> None:
    print("[2/4] Verifying Control Objects & Boundary Failure Modes")
    P = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    ws = [
        [Fraction(1, 3), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1, 3), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 3)],
    ]
    U_pos = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(5), Fraction(-3), Fraction(-3)],
    ]

    # C1: Bayesian (theta = 1)
    Rs_bayes = [[Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]]
    v_b, _, _ = check_voi(P, ws, Rs_bayes, U_pos, strict_unique=True)
    assert v_b == Fraction(5, 3)

    # C2: No-update (theta = 0): posterior-consistent = 0; adversarial cell-dependent tie-break = -2/3 < 0
    U_tie = [[Fraction(0), Fraction(0), Fraction(0)], [Fraction(1), Fraction(-2), Fraction(1)]]
    assert dot(P, U_tie[0]) == dot(P, U_tie[1]) == 0
    v_tie_adv = dot(ws[0], U_tie[0]) + dot(ws[1], U_tie[1]) + dot(ws[2], U_tie[0]) - Fraction(0)
    assert v_tie_adv == Fraction(-2, 3)

    # C3: Linear shrinkage (theta = 1/2)
    Rs_half = [
        [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)],
        [Fraction(1, 6), Fraction(2, 3), Fraction(1, 6)],
        [Fraction(1, 6), Fraction(1, 6), Fraction(2, 3)],
    ]
    v_h, _, _ = check_voi(P, ws, Rs_half, U_pos, strict_unique=True)
    assert v_h == Fraction(5, 3)

    # F1: Genuine IN-SIMPLEX over-extrapolation (theta = 3/2 on binary noisy signal)
    P2 = [Fraction(1, 2), Fraction(1, 2)]
    ws2 = [[Fraction(3, 8), Fraction(1, 8)], [Fraction(1, 8), Fraction(3, 8)]]
    P2_cond = [[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 4), Fraction(3, 4)]]
    Rs_over = [[Fraction(7, 8), Fraction(1, 8)], [Fraction(1, 8), Fraction(7, 8)]]
    for j in range(2):
        assert sum(Rs_over[j]) == 1 and all(x > 0 for x in Rs_over[j])
        for i in range(2):
            assert Rs_over[j][i] == Fraction(3, 2) * P2_cond[j][i] - Fraction(1, 2) * P2[i]
    U_over = [[Fraction(0), Fraction(0)], [Fraction(2), Fraction(-7)]]
    v_over, a0_o, cs_o = check_voi(P2, ws2, Rs_over, U_over, strict_unique=True)
    assert a0_o == 0 and cs_o == [1, 0] and v_over == Fraction(-1, 8)

    # F2: Evidence reversal (theta = -1/2 on E_0 -> Q_0 = (0, 1/2, 1/2))
    Rs_rev = [
        [Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    U_rev = [[Fraction(0), Fraction(0), Fraction(0)], [Fraction(-5), Fraction(1), Fraction(1)]]
    v_rev, _, _ = check_voi(P, ws, Rs_rev, U_rev, strict_unique=True)
    assert v_rev == Fraction(-1, 1)

    # F3: Off-ray cross-cell distortion Q_1 = (2/5, 1/5, 2/5)
    Rs_off = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(2, 5), Fraction(1, 5), Fraction(2, 5)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    U_off = [[Fraction(0), Fraction(0), Fraction(0)], [Fraction(2), Fraction(-5), Fraction(2)]]
    v_off, _, _ = check_voi(P, ws, Rs_off, U_off, strict_unique=True)
    assert v_off == Fraction(-1, 3)

    print(
        f"  [OK] Controls: Bayes={v_b}, NoUpdate(adv-tie)={v_tie_adv}, Shrink(1/2)={v_h}; "
        f"Failures: Over(3/2)={v_over}, Rev(-1/2)={v_rev}, OffRay={v_off}"
    )


def verify_pillar_b_exact() -> None:
    print("[3/4] Verifying Pillar B — EDT / CDT / Ratifiability / FDT Frontier")

    # 1. Newcomb (M=1000, B=1, q=9/10)
    M, B, q = Fraction(1000), Fraction(1), Fraction(9, 10)
    v_edt_1, v_edt_2 = q * M, (1 - q) * M + B
    assert v_edt_1 == 900 and v_edt_2 == 101 and (v_edt_1 - v_edt_2) == 799

    # 2. Smoking Lesion (s=1, c=10, q1=9/10, q0=1/10)
    s, c, q1, q0 = Fraction(1), Fraction(10), Fraction(9, 10), Fraction(1, 10)
    assert q1 * (s - c) + (1 - q1) * s == Fraction(-8) < Fraction(-1) == q0 * (-c)

    # 3. Death in Damascus (q=9/10)
    q_d = Fraction(9, 10)
    assert 1 - q_d < q_d  # Neither pure act ratifiable
    x_star = Fraction(1, 2)
    pD = q_d * x_star + (1 - q_d) * (1 - x_star)
    assert pD == Fraction(1, 2) and (1 - pD) == pD

    # 4. Adversarial Offer (Oesterheld-Conitzer 2021: W=3, C=1, q=3/4)
    W, C, q_ao = Fraction(3), Fraction(1), Fraction(3, 4)
    assert W > 2 * C and (1 - q_ao) * W - C == Fraction(-1, 4) < 0
    # Exhaustive rational simplex grid check (denominator 20)
    for a in range(21):
        for b in range(21 - a):
            y0, y1, y2 = Fraction(a, 20), Fraction(b, 20), Fraction(20 - a - b, 20)
            v1 = (y0 + y2) * W - C
            v2 = (y0 + y1) * W - C
            assert max(v1, v2) >= Fraction(1, 2) > 0
    # Opt-out Dutch book with fee 1/5
    eps = Fraction(1, 5)
    assert Fraction(-1, 4) < -eps < 0

    # 5. Psychopath Button (Egan 2007: g=10, L=100, p1=9/10, p0=1/25, x=1/100)
    g, L, p1, p0, x = Fraction(10), Fraction(100), Fraction(9, 10), Fraction(1, 25), Fraction(1, 100)
    tau = g / (g + L)
    p_prior = x * p1 + (1 - x) * p0
    assert p0 < p_prior < tau < p1

    print("  [OK] All 5 canonical predictor games (Newcomb deficit=799, Smoking Lesion, Death in Damascus x*=1/2, Adversarial Offer loss=-1/4 & opt-out=-1/5, Psychopath Button) verified exactly!")


def verify_lean_hygiene() -> None:
    print("[4/4] Auditing Lean 4.36.0 (`Init`-only, -DwarningAsError=true, #print axioms)")
    src = LEAN_FILE.read_text(encoding="utf-8")

    # Strip comments before scanning for forbidden tokens
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_comments = re.sub(r"--[^\n]*", "", no_block)

    for tok in ["sorry", "admit", "native_decide", "unsafe", "implemented_by", "partial", "import Mathlib"]:
        assert re.search(rf"\b{re.escape(tok)}\b", no_comments) is None, f"Forbidden token `{tok}` found in {LEAN_FILE}"
    assert re.search(r"^\s*axiom\b", no_comments, flags=re.M) is None, f"Custom `axiom` declaration found in {LEAN_FILE}"

    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.36.0"
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise SystemExit(f"Lean compilation failed with code {proc.returncode}")

    out = proc.stdout
    # Parse multiline `#print axioms` output
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flags=re.S)
    found: dict[str, set[str]] = {}
    for m in pattern.finditer(out):
        name = m.group(1).strip()
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        found[name] = set(ax_list)

    for thm in EXPECTED_THEOREMS:
        assert thm in found, f"Missing `#print axioms` output for {thm}"
        extra = found[thm] - ALLOWED_AXIOMS
        assert not extra, f"Unexpected axioms {extra} for {thm}"

    print(f"  [OK] Lean 4.36.0 strict build PASSED (0 warnings, 0 sorry, 0 custom axiom, 0 native_decide)")
    print(f"  [OK] All {len(EXPECTED_THEOREMS)} main theorems verified with axioms ⊆ {sorted(ALLOWED_AXIOMS)}")


def main() -> None:
    verify_pillar_a_exact()
    verify_controls_and_boundaries()
    verify_pillar_b_exact()
    verify_lean_hygiene()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
