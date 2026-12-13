# Generalized Converse of Good's Theorem & EDT/CDT/Ratifiability/FDT Exploitability Frontier

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25070924.svg)](https://doi.org/10.5281/zenodo.25070924)
[![GitHub Pages](https://img.shields.io/badge/GitHub%20Pages-Live%20Summary-38bdf8?logo=github)](https://jrobert1430-cyber.github.io/good-converse-ratifiable-decision/)

> [!IMPORTANT]
> **Plain-English Bottom Line:** Outside certain learning, avoiding negative Value of Information (`VOI ≥ 0`) across all finite decision problems does **not** force Bayesian conditionalization—and passing every binary 2-act bet is **not** enough once 3 or more acts are available (`VOI = -1/33` in `Theorem 7`). The exact universal boundary is the **$M$-matrix Farkas cone** (`15` kernel-checked `Init`-only Lean 4.36.0 theorems, `0 sorry`), paired with a complete payoff-derived separation of **CDT, Ratifiable CDT, EDT, and FDT** across all `C(4, 2) = 6` pairs.

![Overview](figures/overview.svg)

Standalone, machine-checked (`Init`-only Lean 4.36.0 + zero-dependency exact rational Python verifier) formalization of two foundational problems in Bayesian decision theory (`PHIL-04`):

1. **Pillar A — Exact Generalized Converse of Good's Theorem Outside Certain Learning:**
   - Consider a finite state space $\Omega$, strictly positive prior $P \in \Delta^\circ(\Omega)$, and an arbitrary finite signal experiment (or deterministic partition $\mathcal{E} = \{E_1, \dots, E_k\}$ with $w_i = P|_{E_i}$ as a special case) with joint state-signal measures $w_1, \dots, w_r \in \mathbb{R}_{\ge 0}^n$ summing to $\sum_{j=1}^r w_j = P$, paired with an arbitrary (possibly non-certain / soft / miscalibrated) learning rule assigning reported posteriors $Q_i \in \Delta(\Omega)$.
   - **Tie-Breaking & Posterior-Determined Choice Assumption:** Collapsing cells/signals with identical reported posteriors ($Q_{i_1} = Q_{i_2} = R_j$) and excluding inactive signals ($R_j = P$) relies on **posterior-determined choice** ($Q_{i_1} = Q_{i_2} \implies c(i_1) = c(i_2)$ and $Q_i = P \implies c(i) = a_0$). As `Theorem 8 (C2b)` certifies, cell-dependent tie-breaking produces strictly negative VOI (`-2/3`) even for the zero-update rule $Q_i = P$. Whenever all active reported posteriors $\{R_j\}_{j \in J}$ are pairwise distinct and distinct from $P$, `Theorem 1` holds under **arbitrary** tie-breaking, and `Theorem 5`'s counterexamples have **strictly unique** maximizers at $P$ and every $R_j$.
   - **Main Characterization (`Theorems 1, 3a–b, 4, 5`):** Cell-wise convex shrinkage $Q_i \in \mathrm{conv}\{P, P(\cdot \mid E_i)\}$ is **necessary and sufficient for binary partitions / binary experiments ($r = 2$, `Theorem 4`, with the trivial inactive-cell case $R_j = P$ already lying at $\theta_j = 0 \in \mathrm{conv}\{P, P_j\}$)**, and collapses to **exact Bayesian conditionalization under certain learning ($Q_i(E_i) = 1$, `Theorem 3a`/`3b`)**, **BUT is strictly too narrow for $k \ge 3$**.
   - The **exact** universal characterization across all finite act sets $m \ge 1$ is the **$M$-matrix / Coarsened-Dominated-Garbling Farkas Cone**: after collapsing cells with identical posteriors into $\{R_1, \dots, R_r\}$ with aggregated measures $w_j = \sum_{i: Q_i = R_j} P|_{E_i}$ and setting $J = \{j : R_j \neq P\}$, there exist $\mu_j, \gamma_j, \lambda_{j,\ell} \ge 0$ such that for all $j \in J$:

$$
w_j + \gamma_j P + \sum_{\ell \in J \setminus \{j\}} \lambda_{\ell, j} R_\ell = \Big(\mu_j + \sum_{\ell \in J \setminus \{j\}} \lambda_{j, \ell}\Big) R_j.
$$

   - **Formal Proof Scope (Honest Disclosure of the Classical Farkas Bridge):** Inside `Init`-only Lean 4.36.0 (`lean/GoodConverseDecision.lean`), we kernel-check: (i) universal sufficiency of `MMatrixCert` across all finite `n, r, m` (`Theorem 1`), (ii) certain-learning Bayes collapse (`Theorem 3a`) and a direct constructive 2-act called-off quadratic converse (`Theorem 3b`), (iii) exact `r = 2` shrinkage collapse for all `n` (`Theorem 4`), and (iv) constructive Brier quadratic perturbation turning **any** weak primal violation `u` into a strictly-unique-maximizer `(r + 1)`-act game with `VOI < 0` (`Theorem 5`). The single dual-to-primal step (`¬∃ MMatrixCert ⇒ ∃ weak primal witness u`) is standard finite-dimensional Farkas's Lemma over $\mathbb{Q}$, invoked classically and corroborated across `6,000+` exact LP/Z3 checks (`scripts/explore_good_converse.py`, `scripts/verify_exact_pillars.py`) rather than re-proved from scratch in `Init`-only Lean.
   - **Strict Anti-Vacuity Non-Shrinkage Witness (`Theorem 6`):** On $n = 3$ states, uniform $P = (1/3, 1/3, 1/3)$, discrete partition $E_i = \{\omega_i\}$, the deterministic rule $Q_0 = (1,0,0), Q_1 = (1/3, 2/3, 0), Q_2 = (0,0,1)$ lies **strictly outside** cell-wise shrinkage ($Q_1 \notin \mathrm{conv}\{P, P_1\}$), yet admits an exact $M$-matrix certificate $(\mu = (1/6, 1/2, 1/3), \lambda_{0,1} = 1/6)$ guaranteeing $\mathrm{VOI} \ge 0$ in **every** finite decision problem $U$ (and strictly positive $\mathrm{VOI} > 0$ on concrete games; `0/500` negative and `403/500` strictly positive in exact rational stress tests).
   - **2-Act vs. 3-Act Strict Separation (`Theorem 7`):** On $n = 3$ states with $r = 4$ noisy signals ($P = (1/3,1/3,1/3)$, $R_0=(3/5,1/5,1/5)$, $R_1=(1/5,3/5,1/5)$, $R_2=(1/5,1/5,3/5)$, $R_3=(2/5,3/10,3/10)$ strictly inside $\mathrm{conv}(R_0,R_1,R_2)$, $w_0=(1/11,0,1/44)$, $w_1=(0,3/11,3/44)$, $w_2=(0,2/33,8/33)$, $w_3=(8/33,0,0)$):
     - **Every** 2-act decision problem $d \in \mathbb{Z}^3$ has $\mathrm{VOI}_P(\Upsilon, d) \ge 0$ (certified via exact Farkas / unrealizability proofs on all $15$ nonempty subsets $S \subseteq \{0,1,2,3\}$: `9` Farkas certificates + `6` unrealizability proofs).
     - Yet the 3-act game $a_0 = (0,0,0)$, $a_1 = (8, 2, -13)$, $a_2 = (5, -10, 2)$ has **strictly unique** optimal acts at $P$ and every $R_j$, and exact $\mathrm{VOI} = -1/33 < 0$! Thus testing 2-act problems alone is **strictly insufficient** outside certain learning.
   - **Genuine In-Simplex Boundary Failure Witnesses (`Theorem 8`):** Certifies Bayesian ($\theta = 1$, `VOI = 5/3` on $U_{\text{pos}}$), no-update ($\theta = 0$, posterior-consistent `0` vs. cell-dependent tie-break `-2/3`), interior shrinkage ($\theta = 1/2$, `VOI = 5/3` on $U_{\text{pos}}$), **genuine in-simplex over-extrapolation** ($\theta = 3/2$ on binary noisy signal $P=(1/2,1/2), P_0=(3/4,1/4), Q_0=(7/8,1/8) \in \Delta^\circ_1$, strict 2-act `VOI = -1/8 < 0`), in-simplex evidence reversal ($\theta = -1/2$, `VOI = -1`), and in-simplex off-ray distortion ($Q_1=(2/5,1/5,2/5)$, `VOI = -1/3`).

2. **Pillar B — EDT / CDT / Ratifiability / FDT Separation & Exploitability Frontier:**
   - Fully parametric, exact-integer formal proofs of the feasibility and exploitability thresholds across 5 canonical predictor games:
     - **Newcomb's Problem** (`Theorem 9`): CDT strictly two-boxes for every belief $p$ and suffers exact deficit $(2q - 1)M - B > 0$ whenever $(2q - 1)M > B$ (canonical `M=1000, B=1, q=9/10` gives deficit `799`).
     - **Medical Newcomb / Smoking Lesion** (`Theorem 10`): CDT and FDT obey strict statewise dominance (`Smoke`); EDT violates strict dominance iff $(q_1 - q_0)c > s$.
     - **Death in Damascus** (Gibbard & Harper 1978, `Theorem 11`): for all $q > 1/2$, zero pure acts are ratifiable (explicitly evaluated at $x = D$ and $x = 0$), $x^* = 1/2$ is the unique deliberational equilibrium, and CDT is strictly anti-monotonic on both sides.
     - **Adversarial Offer** (Oesterheld & Conitzer 2021, `Theorem 12`): whenever $(1-q)W < C < W/2$, CDT **universally buys** for **every** simplex belief $(y_0, y_1, y_2)$, suffers strict expected loss $(1-q)W - C < 0$ (`-1/4` at `W=3, C=1, q=3/4`), has **zero pure ratifiable acts**, and faces a strict sure-loss opt-out Dutch book ($-\varepsilon < 0$ for $0 < \varepsilon < C - (1-q)W$, e.g. `-1/5`), while EDT and FDT refuse ($0$ loss).
     - **Psychopath Button** (Egan 2007, `Theorem 13`): Egan's stipulation implies $p_0 < g/(g+L) < p_1$ by convexity, leaving zero pure ratifiable acts.
     - **Master Payoff-Derived 6-Pair Separation** (`Theorem 14`): defines `cdtPrescribes`, `edtPrescribes`, `ratifiableCdtPrescribes`, and `fdtPrescribes` directly from the payoff equations of Newcomb, Smoking Lesion, and Adversarial Offer, and proves all $\binom{4}{2} = 6$ pairwise inequalities directly by invoking Theorems 9, 10, and 12 (zero hardcoded verdict lookup tables).

---

## Philosophical Explication (In Words)

1. **Epistemic Conservation vs. Strategic Non-Harmfulness (Good 1967; Brown 1976; Huttegger 2014):**
   Good's theorem is often read as a pragmatic vindication of Bayesian conditionalization: looking before you leap is never expected to hurt *if* you conditionalize, and conversely—one might hope—only conditionalizers never fear free information. Our formalization pinpoints exactly where that converse succeeds and where it breaks. Under **certain learning** ($Q_E(E) = 1$), the agent assigns probability $1$ to the observed cell, sealing off cross-cell trade-offs; any distortion of conditional odds within $E$ is immediately exposed by a two-act called-off quadratic bet (`Theorem 3b`), so non-harmfulness uniquely forces Bayesian conditionalization (`Theorem 3a`). Once certainty is relaxed, however, **pragmatic non-harmfulness is strictly weaker than epistemic accuracy (and strictly weaker than diachronic Dutch-book immunity)**. On a binary partition ($r = 2$), the space of non-harmful updating rules expands precisely to **prior-anchored convex shrinkage** (`Theorem 4`): under-reacting toward the prior $P$ merely dampens the agent's willingness to deviate from the prior-optimal act without ever inducing a harmful deviation, whereas over-extrapolating beyond Bayes ($\theta > 1$) or reversing evidence ($\theta < 0$) creates strictly negative value of information (`Theorem 8`). Starting at $k \ge 3$ cells, a genuinely richer structural phenomenon emerges: **cross-signal coarsened garbling** (`Theorem 1`, `Theorem 6`). An agent can systematically distort posterior $Q_1$ off the prior-Bayes ray toward another cell's posterior $Q_0$—violating both conditionalization and cell-wise shrinkage—yet remain guaranteed never to lose expected utility in *any* finite decision problem, because her deterministic rule pointwise dominates a randomized Blackwell garbling of the true experiment.

2. **The Binary-Decision Blind Spot (`Theorem 7`):**
   Both Savage's binary-bet methodology and much of formal epistemology (following the two-act called-off bet proofs of Good's converse and Dutch-book arguments) implicitly treat pairwise binary choices as a universal testbed for decision-theoretic coherence. `Theorem 7` proves that for soft/noisy evidence, **binary decision problems have a strict blind spot**. Geometrically, a two-act problem slices the belief simplex with a single hyperplane, so any posterior $R_3$ lying strictly inside the convex hull of $\{R_0, R_1, R_2\}$ can never be separated from all three simultaneously by two acts. Introducing a third act replaces a single hyperplane with a three-region Voronoi partition whose central wedge traps $R_3$ on the prior-optimal act $a_0$ while $R_0, R_1, R_2$ all migrate to $a_1$ or $a_2$—turning an updating rule that passes *every* two-act bet into a strict utility loser ($\mathrm{VOI} = -1/33 < 0$). Non-harmfulness across general multi-act decision problems therefore requires global multi-act incentive compatibility (the full $M$-matrix cone), not merely pairwise binary calibration.

3. **Act-Level Causal Myopia vs. Policy-Level Commitment (Gibbard & Harper 1978; Egan 2007; Gallow 2020; Oesterheld & Conitzer 2021):**
   Across predictor-sensitive environments, the four major decision theories—orthodox Causal Decision Theory (CDT), Evidential Decision Theory (EDT), Jeffrey–Harper Pure-Ratifiable CDT, and Functional Decision Theory (FDT)—come apart along three orthogonal fault lines (`Theorems 9–14`):
   - *Evidential news-management vs. causal dominance* separates EDT from CDT/FDT in the **Smoking Lesion** (`Theorem 10`): EDT treats an act as diagnostic news of a causally exogenous bad state and therefore chooses a strictly statewise-dominated act, whereas both CDT and FDT obey dominance.
   - *Act-level causal intervention vs. algorithm-level functional intervention* separates CDT (and Ratifiable CDT) from FDT (and EDT) in **Newcomb's Problem** (`Theorem 9`): holding the predictor's past prediction causally fixed makes two-boxing uniquely dominant and ratifiable, yet leaves CDT systematically poorer by $(2q - 1)M - B$.
   - *Local deliberational fixed points vs. universal causal exploitability* separates CDT from Pure-Ratifiable CDT—and condemns both—in **Death in Damascus** (`Theorem 11`), **Psychopath Button** (`Theorem 13`), and Oesterheld & Conitzer's **Adversarial Offer** (`Theorem 12`). In the Adversarial Offer, causal myopia is not merely sub-optimal relative to a predictor; it is **universally money-pumped** across *every* coherent belief on the simplex while admitting *zero* pure ratifiable equilibria. Only policy-level functional pre-commitment (FDT) simultaneously respects exogenous causal dominance (`Smoke`), captures predictor-correlated value (`OneBox`), and refuses adversarial exploitation (`Refuse`).

---

## Assumptions, Verification & How to Challenge / Reproduce

### Quick Verification

```bash
# 1. Pure stdlib Python exact rational + Lean 4.36.0 strict hygiene audit (zero third-party deps)
python3 verify.py

# 2. Standalone Init-only Lean 4.36.0 kernel check directly
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true lean/GoodConverseDecision.lean

# 3. Optional Z3 exact rational (QF_LRA) Farkas & Pillar B verifier (requires z3-solver, numpy, scipy)
python3 scripts/verify_exact_pillars.py
```

All 15 main theorems compile with `0 warnings`, `0 sorry`, `0 custom axiom`, `0 native_decide`, and `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`.

### Key Assumptions & Falsification / Audit Hooks

- **Posterior-Determined Choice (`Theorem 1`, `Theorem 8 C2b`):** Collapsing identical reported posteriors ($Q_{i_1} = Q_{i_2}$) and pinning inactive signals ($Q_i = P$) to $a_0$ requires choice to depend only on the reported posterior. Relaxing this allows cell-dependent tie-breaking to yield `VOI = -2/3` even with zero updating (`Theorem 8 C2b`). Whenever all active posteriors are pairwise distinct and distinct from $P$, `Theorem 1` holds for **arbitrary** tie-breaking.
- **Classical Finite-Dimensional Farkas Bridge:** `Theorem 5` proves constructively in Lean that *any* weak primal violation $u$ lifts via a Brier perturbation to a strict-unique-maximizer `(r+1)`-act counterexample with `VOI < 0`. The dual-to-primal step (`¬∃ MMatrixCert ⇒ ∃ weak primal witness u`) invokes classical finite-dimensional Farkas's Lemma over $\mathbb{Q}$, independently checked across `6,000+` exact LP/Z3 queries (`scripts/explore_good_converse.py`, `scripts/verify_exact_pillars.py`).
- **How to Challenge / Audit:**
  1. Inspect `verify.py`'s `verify_lean_hygiene()` regex and `#print axioms` audit to verify zero `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `axiom`, or `Mathlib` imports.
  2. Test alternative tie-breaking or custom confusion matrices $(P, w, R)$ against the exact rational `Fraction` checks in `verify.py` and the Z3 `QF_LRA` Farkas solver in `scripts/verify_exact_pillars.py` (`z3_find_exact_farkas_for_2act_subset`).
  3. Inspect `four_theory_pairwise_separation` (`lean/GoodConverseDecision.lean`) to verify that `cdtPrescribes`, `edtPrescribes`, `ratifiableCdtPrescribes`, and `fdtPrescribes` are derived directly from the payoff functions of Games `0–2` via Theorems 9, 10, and 12.

---

## Repository Layout

| Path | Role |
|---|---|
| `lean/GoodConverseDecision.lean` | Standalone `Init`-only Lean 4.36.0 formalization (15 theorems + `#print axioms`) |
| `verify.py` | Zero-dependency pure-stdlib exact `Fraction` verifier & Lean 4.36.0 hygiene auditor |
| `figures/overview.svg` | High-contrast summary diagram of Pillar A & Pillar B formal results |
| `docs/index.html` | Static GitHub Pages summary site (`docs/overview.svg` mirror) |
| `scripts/explore_good_converse.py` | LP/Farkas discovery sweep (`k=2`, `k=3`, non-shrinkage cone) |
| `scripts/probe_2act_vs_mact.py` | Fine simplex grid & targeted 2-act vs. general-$m$-act probe |
| `scripts/test_2act_vs_mact_vertices.py` | Direct vertex LP separation over $\mathcal{W}_{\text{2-act}}(R, P)$ vs. $\mathcal{W}_{\text{all-m}}(R, P)$ |
| `scripts/check_disjoint_and_rational_gap.py` | Disjoint-partition check + rational `n=3, r=4` separation search |
| `scripts/verify_exact_pillars.py` | Exact Z3 `QF_LRA` Farkas certificate generator & Pillar B SMT verifier |

---

## Practical Significance

- **Multi-Act Calibration Auditing:** For any soft/noisy classifier or probability estimator driving 3 or more decision actions, passing binary 2-act calibration tests does not guarantee non-negative Value of Information (`Theorem 7`: `-1/33 < 0`). Auditing empirical confusion matrices against the exact $M$-matrix Farkas cone (`Theorem 1`) certifies universal non-harmfulness across all finite decision problems—and catches non-shrinkage garblings that are genuinely safe (`Theorem 6`).
- **Policy-Level Commitment & Deterministic Tie-Breaking:** `Theorem 8 (C2b)` shows that cell-dependent tie-breaking breaks non-negative VOI even under zero updating, while `Theorem 12` proves that policy-level commitment outperforms myopic causal re-optimization whenever predictors or evaluators track the decision policy.

---

## Literature Context (Gate 0A Scoop Audit)

- **Good (1967)**, "On the Principle of Total Evidence", *BJPS* 17(4): 319–321.
- **Brown (1976)**, "Conditionalization and Expected Utility", *Philosophy of Science* 43(3): 415–419 (optimal updating plans under conditionalization; does not give the $M$-matrix cone or 2-act vs. 3-act separation outside certain learning).
- **Huttegger (2014)**, "Learning Experiences and the Value of Knowledge", *Philosophical Studies* 171: 279–288 (reflection-type sufficient condition; does not characterize the full non-certain $M$-matrix Farkas cone).
- **Gibbard & Harper (1978)**, "Counterfactuals and Two Kinds of Expected Utility" (Death in Damascus).
- **Egan (2007)**, "Some Counterexamples to Causal Decision Theory", *Phil. Rev.* 116(1): 93–114 (Murder Lesion, Psychopath Button).
- **Gallow (2020, 2024)**, "The Causal Decision Theorist's Guide to Managing the News", *J. Phil.* 117(3): 117–149.
- **Oesterheld & Conitzer (2021)**, "Extracting Money from Causal Decision Theorists", *Phil. Quarterly* 71(4): pqaa086 (Adversarial Offer).
- **Bell, Linsefors, Oesterheld & Skalse (2021)**, "Reinforcement Learning in Newcomblike Environments", *NeurIPS 34* (NDPs & strong ratifiability).
