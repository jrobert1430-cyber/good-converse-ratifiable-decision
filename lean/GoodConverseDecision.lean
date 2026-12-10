/-!
# Generalized Converse of Good's Theorem & EDT/CDT/Ratifiability/FDT Exploitability Frontier

Standalone `Init`-only Lean 4.36.0 formalization (`0 sorry`, `0 custom axiom`, `0 native_decide`).

## Pillar A — Exact Generalized Converse of Good's Theorem (Outside Certain Learning)
1. `m_matrix_farkas_implies_nonneg_voi`: Universal sufficiency of the M-matrix / coarsened-dominated-garbling
   Farkas cone across ALL finite state spaces `Fin n`, signal/cell counts `Fin r`, and act counts `Fin m`.
2. `shrinkage_implies_nonneg_voi`: General cell-wise convex shrinkage `Q_j ∈ conv{P, P_j}` corollary.
3. `certain_learning_m_matrix_forces_bayes` & `certain_learning_non_bayesian_two_act_neg_voi`:
   Exact collapse under certain learning (`Q_i(E_i) = 1`) recovering and strengthening the 2-act converse.
4. `binary_partition_m_matrix_collapses_to_shrinkage`: Exact collapse of the M-matrix cone to cell-wise
   convex shrinkage for EVERY binary partition / binary signal (`r = 2`, arbitrary `n`).
5. `farkas_primal_strict_maximizer_perturbation`: Constructive Brier quadratic perturbation turning ANY
   weak primal Farkas failure witness into a strictly-unique-maximizer `(r+1)`-act game with `VOI < 0`
   (independent of tie-breaking).
6. `non_shrinkage_partition_rule_universal_nonneg_voi`: Anti-vacuity theorem proving that for `n = 3, k = 3`
   there exist deterministic partition rules strictly outside cell-wise shrinkage with `VOI ≥ 0` on ALL
   finite decision problems (and `VOI > 0` on a concrete game).
7. `two_act_vs_three_act_strict_separation`: Exact 3-state, 4-signal separation proving `VOI ≥ 0` on ALL
   2-act decision problems (`∀ d : Fin 3 → Int`) yet `VOI < 0` on a strictly-unique-maximizer 3-act game.
8. `good_converse_controls_and_boundary_failures`: Exact witnesses for Bayesian (`θ = 1`), no-update
   (`θ = 0`, posterior-determined vs cell-dependent tie-break), interior shrinkage (`θ = 1/2`),
   over-extrapolation (`θ = 3/2`), evidence reversal (`θ = -1/2`), and off-ray distortion.

## Pillar B — EDT / CDT / Ratifiability / FDT Separation & Exploitability Frontier
9. `newcomb_cdt_vs_edt_fdt_exact` (Parameterized Newcomb)
10. `smoking_lesion_edt_dominance_violation` (Parameterized Medical Newcomb / Smoking Lesion)
11. `death_in_damascus_unratifiability_and_equilibrium` (Gibbard–Harper 1978)
12. `adversarial_offer_cdt_universal_money_pump` (Oesterheld–Conitzer 2021)
13. `psychopath_button_convex_unratifiability` (Egan 2007)
14. `four_theory_pairwise_separation` (Master 6-pair separation theorem across CDT, EDT, Ratifiable CDT, FDT)
-/

namespace GoodConverseDecision

/-! ## Section 0: Init-Only Finite Sum & Inner Product Library -/

def finSum : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)

theorem finSum_zero {k : Nat} : finSum (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    omega

theorem finSum_add {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_sub {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_smul {k : Nat} (c : Int) (f : Fin k → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_nonneg {k : Nat} {f : Fin k → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    omega

theorem finSum_pos_of_nonneg_exists_pos {k : Nat} {f : Fin k → Int}
    (hnn : ∀ i, 0 ≤ f i) (hex : ∃ i, 0 < f i) : 0 < finSum f := by
  induction k with
  | zero =>
    rcases hex with ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum]
    have h1 : 0 ≤ finSum (fun i : Fin k => f i.castSucc) := finSum_nonneg (fun i => hnn i.castSucc)
    have h2 : 0 ≤ f (Fin.last k) := hnn (Fin.last k)
    rcases hex with ⟨idx, hidx⟩
    refine Fin.lastCases ?_ ?_ idx hidx
    · intro hlast; omega
    · intro j hj
      have hpos := ih (fun i => hnn i.castSucc) ⟨j, hj⟩
      omega

theorem finSum_swap {r s : Nat} (f : Fin r → Fin s → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction r with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ r ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_delta {k : Nat} (idx : Fin k) (f : Fin k → Int)
    (hf : ∀ l, l ≠ idx → f l = 0) : finSum f = f idx := by
  induction k with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ idx hf
    · intro hf'
      have hleft : finSum (fun i : Fin k => f i.castSucc) = 0 := by
        have hcongr : finSum (fun i : Fin k => f i.castSucc) = finSum (fun _ : Fin k => (0 : Int)) :=
          finSum_congr (fun i => hf' i.castSucc (fun h => by
            have hv : i.val = k := congrArg Fin.val h
            have hilt := i.isLt
            omega))
        rw [hcongr, finSum_zero]
      omega
    · intro j0 hf'
      have hlast : f (Fin.last k) = 0 := hf' (Fin.last k) (fun h => by
        have hv : k = j0.val := congrArg Fin.val h
        have hjlt := j0.isLt
        omega)
      have hrec := ih j0 (fun i => f i.castSucc) (fun i hne =>
        hf' i.castSucc (fun h => hne (Fin.ext (by
          have hv : i.castSucc.val = j0.castSucc.val := congrArg Fin.val h
          exact hv))))
      omega

def dot {n : Nat} (a b : Fin n → Int) : Int :=
  finSum (fun i => a i * b i)

theorem dot_comm {n : Nat} (a b : Fin n → Int) : dot a b = dot b a :=
  finSum_congr (fun i => Int.mul_comm (a i) (b i))

theorem dot_add_left {n : Nat} (a b c : Fin n → Int) :
    dot (fun i => a i + b i) c = dot a c + dot b c := by
  unfold dot
  rw [← finSum_add]
  exact finSum_congr (fun i => Int.add_mul (a i) (b i) (c i))

theorem dot_sub_left {n : Nat} (a b c : Fin n → Int) :
    dot (fun i => a i - b i) c = dot a c - dot b c := by
  unfold dot
  rw [← finSum_sub]
  exact finSum_congr (fun i => Int.sub_mul (a i) (b i) (c i))

theorem dot_add_right {n : Nat} (a b c : Fin n → Int) :
    dot a (fun i => b i + c i) = dot a b + dot a c := by
  unfold dot
  rw [← finSum_add]
  exact finSum_congr (fun i => Int.mul_add (a i) (b i) (c i))

theorem dot_sub_right {n : Nat} (a b c : Fin n → Int) :
    dot a (fun i => b i - c i) = dot a b - dot a c := by
  unfold dot
  rw [← finSum_sub]
  exact finSum_congr (fun i => Int.mul_sub (a i) (b i) (c i))

theorem dot_smul_left {n : Nat} (k : Int) (a b : Fin n → Int) :
    dot (fun i => k * a i) b = k * dot a b := by
  unfold dot
  rw [← finSum_smul]
  exact finSum_congr (fun i => Int.mul_assoc k (a i) (b i))

theorem dot_smul_right {n : Nat} (k : Int) (a b : Fin n → Int) :
    dot a (fun i => k * b i) = k * dot a b := by
  unfold dot
  rw [← finSum_smul]
  exact finSum_congr (fun i => by rw [← Int.mul_assoc, Int.mul_comm (a i) k, Int.mul_assoc])

theorem dot_zero_right {n : Nat} (a : Fin n → Int) :
    dot a (fun _ => 0) = 0 := by
  unfold dot
  have h : (fun i => a i * (0 : Int)) = (fun _ => 0) := funext (fun i => Int.mul_zero (a i))
  rw [h]
  exact finSum_zero

theorem dot_const_right {n : Nat} (a : Fin n → Int) (c : Int) :
    dot a (fun _ => c) = c * finSum a := by
  unfold dot
  rw [← finSum_smul]
  exact finSum_congr (fun i => Int.mul_comm (a i) c)

theorem dot_congr_left {n : Nat} {a b : Fin n → Int} (c : Fin n → Int) (h : ∀ i, a i = b i) :
    dot a c = dot b c :=
  finSum_congr (fun i => by rw [h i])

theorem dot_finSum_left {r n : Nat} (f : Fin r → Fin n → Int) (b : Fin n → Int) :
    dot (fun ω => finSum (fun j => f j ω)) b = finSum (fun j => dot (f j) b) := by
  unfold dot
  have h1 : finSum (fun ω => finSum (fun j => f j ω) * b ω) =
            finSum (fun ω => finSum (fun j => f j ω * b ω)) := by
    apply finSum_congr
    intro ω
    have hmul : finSum (fun j => f j ω) * b ω = b ω * finSum (fun j => f j ω) := Int.mul_comm _ _
    rw [hmul, ← finSum_smul]
    exact finSum_congr (fun j => Int.mul_comm _ _)
  rw [h1, finSum_swap]

def normSq {n : Nat} (a : Fin n → Int) : Int :=
  dot a a

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  have hnn := sq_nonneg_int x
  have hne : x * x ≠ 0 := by
    intro h0
    cases Int.mul_eq_zero.mp h0 with
    | inl h => exact hx h
    | inr h => exact hx h
  omega

theorem normSq_diff_pos {n : Nat} {a b : Fin n → Int} (h : ∃ ω, a ω ≠ b ω) :
    0 < normSq (fun ω => a ω - b ω) := by
  unfold normSq dot
  apply finSum_pos_of_nonneg_exists_pos
  · intro ω; exact sq_nonneg_int (a ω - b ω)
  · rcases h with ⟨ω, hω⟩
    exact ⟨ω, sq_pos_of_ne_zero (a ω - b ω) (by omega)⟩

/-! ## Section 1: Pillar A — Exact M-Matrix Farkas Characterization of Non-Negative VOI -/

/-- Ex-ante Value of Information (exact integer-scaled) for a learning rule with joint cell/signal
    measures `w : Fin r → Fin n → Int`, prior `P : Fin n → Int`, utility matrix `U : Fin m → Fin n → Int`,
    prior choice `a0`, and signal choices `c`. -/
def voi {n r m : Nat} (P : Fin n → Int) (w : Fin r → Fin n → Int)
    (U : Fin m → Fin n → Int) (a0 : Fin m) (c : Fin r → Fin m) : Int :=
  finSum (fun j => dot (w j) (U (c j))) - dot P (U a0)

/-- Exact M-matrix / coarsened-dominated-garbling Farkas certificate for `(P, w, R)`
    on active signals (`active j = false` means `R_j = P`, sharing the prior choice `a0`). -/
structure MMatrixCert (n r : Nat) (P : Fin n → Int) (w R : Fin r → Fin n → Int)
    (active : Fin r → Bool) where
  mu : Fin r → Int
  gamma : Fin r → Int
  lam : Fin r → Fin r → Int
  mu_nonneg : ∀ j, 0 ≤ mu j
  gamma_nonneg : ∀ j, 0 ≤ gamma j
  lam_nonneg : ∀ j l, 0 ≤ lam j l
  lam_inactive_left : ∀ j l, active j = false → lam j l = 0
  lam_inactive_right : ∀ j l, active l = false → lam j l = 0
  eq_active : ∀ j, active j = true → ∀ ω,
    w j ω + gamma j * P ω + finSum (fun l => lam l j * R l ω) =
      (mu j + finSum (fun l => lam j l)) * R j ω

theorem voi_eq_sum_centered {n r m : Nat} (P : Fin n → Int) (w : Fin r → Fin n → Int)
    (hw : ∀ ω, finSum (fun j => w j ω) = P ω)
    (U : Fin m → Fin n → Int) (a0 : Fin m) (c : Fin r → Fin m) :
    voi P w U a0 c = finSum (fun j => dot (w j) (fun ω => U (c j) ω - U a0 ω)) := by
  unfold voi
  have hP : dot P (U a0) = finSum (fun j => dot (w j) (U a0)) := by
    rw [← dot_finSum_left]
    exact dot_congr_left (U a0) (fun ω => (hw ω).symm)
  rw [hP, ← finSum_sub]
  exact finSum_congr (fun j => (dot_sub_right (w j) (U (c j)) (U a0)).symm)

/-- **Theorem 1 (General Sufficiency of the M-Matrix Farkas Cone — ALL `n, r, m`):**
    Any learning rule admitting an `MMatrixCert` guarantees `VOI ≥ 0` across ALL finite act sets
    `Fin m`, ALL utility matrices `U`, ALL prior-optimal acts `a0`, and ALL posterior-determined
    optimal choices `c`. -/
theorem m_matrix_farkas_implies_nonneg_voi {n r m : Nat}
    (P : Fin n → Int) (w R : Fin r → Fin n → Int) (active : Fin r → Bool)
    (hw : ∀ ω, finSum (fun j => w j ω) = P ω)
    (cert : MMatrixCert n r P w R active)
    (U : Fin m → Fin n → Int) (a0 : Fin m) (c : Fin r → Fin m)
    (hPriorOpt : ∀ a, dot P (U a) ≤ dot P (U a0))
    (hPostOpt : ∀ j a, dot (R j) (U a) ≤ dot (R j) (U (c j)))
    (hInactive : ∀ j, active j = false → c j = a0) :
    0 ≤ voi P w U a0 c := by
  rw [voi_eq_sum_centered P w hw U a0 c]
  let v : Fin r → Fin n → Int := fun j ω => U (c j) ω - U a0 ω
  have hterm : ∀ j,
      dot (w j) (v j) =
        (if active j = true then
          cert.mu j * dot (R j) (v j)
          + finSum (fun l => cert.lam j l * dot (R j) (v j))
          - finSum (fun l => cert.lam l j * dot (R l) (v j))
          - cert.gamma j * dot P (v j)
        else 0) := by
    intro j
    cases hact : active j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcj : c j = a0 := hInactive j hact
      have hv0 : ∀ ω, v j ω = 0 := fun ω => by simp [v, hcj]
      have : dot (w j) (v j) = dot (w j) (fun _ => 0) :=
        finSum_congr (fun ω => by rw [hv0 ω])
      rw [this, dot_zero_right]
    · simp only [↓reduceIte]
      have heq := cert.eq_active j hact
      have hdot :
          dot (fun ω => w j ω + cert.gamma j * P ω + finSum (fun l => cert.lam l j * R l ω)) (v j) =
          dot (fun ω => (cert.mu j + finSum (fun l => cert.lam j l)) * R j ω) (v j) :=
        dot_congr_left (v j) heq
      rw [dot_add_left, dot_add_left, dot_smul_left, dot_finSum_left, dot_smul_left] at hdot
      have hsumL : finSum (fun l => dot (fun ω => cert.lam l j * R l ω) (v j)) =
                   finSum (fun l => cert.lam l j * dot (R l) (v j)) :=
        finSum_congr (fun l => dot_smul_left (cert.lam l j) (R l) (v j))
      have hsumR : (cert.mu j + finSum (fun l => cert.lam j l)) * dot (R j) (v j) =
                   cert.mu j * dot (R j) (v j) + finSum (fun l => cert.lam j l * dot (R j) (v j)) := by
        rw [Int.add_mul]
        congr 1
        have hcomm : finSum (fun l => cert.lam j l) * dot (R j) (v j) =
                     dot (R j) (v j) * finSum (fun l => cert.lam j l) := Int.mul_comm _ _
        rw [hcomm, ← finSum_smul]
        exact finSum_congr (fun l => Int.mul_comm _ _)
      rw [hsumL, hsumR] at hdot
      omega
  have hsum_eq :
      finSum (fun j => dot (w j) (v j)) =
        finSum (fun j => if active j = true then cert.mu j * dot (R j) (v j) else 0)
        + finSum (fun j => if active j = true then cert.gamma j * (-dot P (v j)) else 0)
        + finSum (fun j => finSum (fun l => cert.lam j l * dot (R j) (fun ω => v j ω - v l ω))) := by
    have hsplit : ∀ j,
        (if active j = true then
          cert.mu j * dot (R j) (v j)
          + finSum (fun l => cert.lam j l * dot (R j) (v j))
          - finSum (fun l => cert.lam l j * dot (R l) (v j))
          - cert.gamma j * dot P (v j)
        else 0) =
        (if active j = true then cert.mu j * dot (R j) (v j) else 0)
        + (if active j = true then cert.gamma j * (-dot P (v j)) else 0)
        + finSum (fun l => cert.lam j l * dot (R j) (v j))
        - finSum (fun l => cert.lam l j * dot (R l) (v j)) := by
      intro j
      cases hact : active j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : finSum (fun l => cert.lam j l * dot (R j) (v j)) = 0 := by
          rw [← finSum_zero (k := r)]
          exact finSum_congr (fun l => by rw [cert.lam_inactive_left j l hact, Int.zero_mul])
        have h2 : finSum (fun l => cert.lam l j * dot (R l) (v j)) = 0 := by
          rw [← finSum_zero (k := r)]
          exact finSum_congr (fun l => by rw [cert.lam_inactive_right l j hact, Int.zero_mul])
        omega
      · simp only [↓reduceIte]
        have hneg : cert.gamma j * (-dot P (v j)) = -(cert.gamma j * dot P (v j)) := Int.mul_neg _ _
        omega
    rw [finSum_congr (fun j => by rw [hterm j, hsplit j])]
    rw [finSum_sub, finSum_add, finSum_add]
    have hdouble :
        finSum (fun j => finSum (fun l => cert.lam j l * dot (R j) (v j)))
        - finSum (fun j => finSum (fun l => cert.lam l j * dot (R l) (v j))) =
        finSum (fun j => finSum (fun l => cert.lam j l * dot (R j) (fun ω => v j ω - v l ω))) := by
      rw [finSum_swap (f := fun j l => cert.lam l j * dot (R l) (v j))]
      rw [← finSum_sub]
      apply finSum_congr
      intro j
      rw [← finSum_sub]
      apply finSum_congr
      intro l
      have hsub : dot (R j) (fun ω => v j ω - v l ω) = dot (R j) (v j) - dot (R j) (v l) :=
        dot_sub_right (R j) (v j) (v l)
      rw [hsub, Int.mul_sub]
    omega
  rw [hsum_eq]
  have hA : 0 ≤ finSum (fun j => if active j = true then cert.mu j * dot (R j) (v j) else 0) := by
    apply finSum_nonneg
    intro j
    cases active j
    · simp
    · simp only [↓reduceIte]
      have h1 := cert.mu_nonneg j
      have h2 : 0 ≤ dot (R j) (v j) := by
        have hopt := hPostOpt j a0
        have hsub : dot (R j) (v j) = dot (R j) (U (c j)) - dot (R j) (U a0) := dot_sub_right _ _ _
        omega
      exact Int.mul_nonneg h1 h2
  have hB : 0 ≤ finSum (fun j => if active j = true then cert.gamma j * (-dot P (v j)) else 0) := by
    apply finSum_nonneg
    intro j
    cases active j
    · simp
    · simp only [↓reduceIte]
      have h1 := cert.gamma_nonneg j
      have h2 : 0 ≤ -dot P (v j) := by
        have hopt := hPriorOpt (c j)
        have hsub : dot P (v j) = dot P (U (c j)) - dot P (U a0) := dot_sub_right _ _ _
        omega
      exact Int.mul_nonneg h1 h2
  have hC : 0 ≤ finSum (fun j => finSum (fun l => cert.lam j l * dot (R j) (fun ω => v j ω - v l ω))) := by
    apply finSum_nonneg
    intro j
    apply finSum_nonneg
    intro l
    have h1 := cert.lam_nonneg j l
    have h2 : 0 ≤ dot (R j) (fun ω => v j ω - v l ω) := by
      have hopt := hPostOpt j (c l)
      have hveq : (fun ω => v j ω - v l ω) = (fun ω => U (c j) ω - U (c l) ω) :=
        funext (fun ω => by dsimp [v]; omega)
      rw [hveq, dot_sub_right]
      omega
    exact Int.mul_nonneg h1 h2
  omega

/-- **Corollary 2 (General Cell-Wise Shrinkage Sufficiency — ALL `n, r, m`):**
    If every active cell satisfies `w_j + γ_j P = μ_j R_j` (`μ_j ≥ 0, γ_j ≥ 0`), then `VOI ≥ 0`
    for EVERY finite decision problem `U`. -/
theorem shrinkage_implies_nonneg_voi {n r m : Nat}
    (P : Fin n → Int) (w R : Fin r → Fin n → Int) (active : Fin r → Bool)
    (hw : ∀ ω, finSum (fun j => w j ω) = P ω)
    (mu gamma : Fin r → Int)
    (hmu : ∀ j, 0 ≤ mu j) (hgamma : ∀ j, 0 ≤ gamma j)
    (hshrink : ∀ j, active j = true → ∀ ω, w j ω + gamma j * P ω = mu j * R j ω)
    (U : Fin m → Fin n → Int) (a0 : Fin m) (c : Fin r → Fin m)
    (hPriorOpt : ∀ a, dot P (U a) ≤ dot P (U a0))
    (hPostOpt : ∀ j a, dot (R j) (U a) ≤ dot (R j) (U (c j)))
    (hInactive : ∀ j, active j = false → c j = a0) :
    0 ≤ voi P w U a0 c := by
  let cert : MMatrixCert n r P w R active := {
    mu := mu
    gamma := gamma
    lam := fun _ _ => 0
    mu_nonneg := hmu
    gamma_nonneg := hgamma
    lam_nonneg := fun _ _ => by omega
    lam_inactive_left := fun _ _ _ => rfl
    lam_inactive_right := fun _ _ _ => rfl
    eq_active := fun j hact ω => by
      have hz1 : finSum (fun l : Fin r => (0 : Int) * R l ω) = 0 :=
        (finSum_congr (fun l => Int.zero_mul (R l ω))).trans finSum_zero
      have hz2 : finSum (fun _ : Fin r => (0 : Int)) = 0 := finSum_zero
      rw [hz1, hz2]
      simp only [Int.add_zero]
      exact hshrink j hact ω
  }
  exact m_matrix_farkas_implies_nonneg_voi P w R active hw cert U a0 c hPriorOpt hPostOpt hInactive

/-! ## Section 2: Pillar A — Collapse Under Certain Learning & Binary Partitions (`r = 2`) -/

/-- **Theorem 3a (Certain-Learning Collapse of the M-Matrix Cone — ALL `n, r`):**
    Under certain learning on a disjoint partition (`R_j` supported on cell `j`, `P > 0`, and
    every cell strictly proper), ANY M-matrix certificate forces `w_j = c_j * R_j`
    (exact Bayesian conditionalization). -/
theorem certain_learning_m_matrix_forces_bayes {n r : Nat}
    (P : Fin n → Int) (w R : Fin r → Fin n → Int)
    (hPpos : ∀ ω, 0 < P ω)
    (hDisjoint : ∀ j1 j2 ω, j1 ≠ j2 → w j1 ω = 0 ∨ w j2 ω = 0)
    (hCertain : ∀ j ω, w j ω = 0 → R j ω = 0)
    (hRnonneg : ∀ j ω, 0 ≤ R j ω)
    (hCellOutside : ∀ j, ∃ ω, w j ω = 0)
    (cert : MMatrixCert n r P w R (fun _ => true)) :
    ∀ j ω, w j ω = (cert.mu j + finSum (fun l => cert.lam j l) - cert.lam j j) * R j ω := by
  intro j
  rcases hCellOutside j with ⟨ω0, hω0⟩
  have hEq0 := cert.eq_active j rfl ω0
  have hR0 : R j ω0 = 0 := hCertain j ω0 hω0
  rw [hω0, hR0, Int.mul_zero] at hEq0
  have hSum0Nonneg : 0 ≤ finSum (fun l => cert.lam l j * R l ω0) :=
    finSum_nonneg (fun l => Int.mul_nonneg (cert.lam_nonneg l j) (hRnonneg l ω0))
  have hGammaPNonneg : 0 ≤ cert.gamma j * P ω0 :=
    Int.mul_nonneg (cert.gamma_nonneg j) (by have := hPpos ω0; omega)
  have hGammaPZero : cert.gamma j * P ω0 = 0 := by omega
  have hGammaZero : cert.gamma j = 0 := by
    have hpos := hPpos ω0
    cases Int.mul_eq_zero.mp hGammaPZero with
    | inl h => exact h
    | inr h => omega
  intro ω
  by_cases hzero : w j ω = 0
  · rw [hzero, hCertain j ω hzero, Int.mul_zero]
  · have hEq := cert.eq_active j rfl ω
    rw [hGammaZero, Int.zero_mul] at hEq
    have hOtherZero : ∀ l, l ≠ j → cert.lam l j * R l ω = 0 := by
      intro l hne
      cases hDisjoint j l ω hne.symm with
      | inl h => exact absurd h hzero
      | inr hwl => rw [hCertain l ω hwl, Int.mul_zero]
    have hSumEq : finSum (fun l => cert.lam l j * R l ω) = cert.lam j j * R j ω :=
      finSum_delta j (fun l => cert.lam l j * R l ω) hOtherZero
    rw [hSumEq] at hEq
    rw [Int.sub_mul]
    omega

/-- **Theorem 3b (Direct Constructive 2-Act Converse Under Certain Learning — ALL `n`):**
    For ANY finite state space `Fin n`, cell `E`, event `A`, prior `P`, and posterior `Q`
    supported on `E` (`Q(E) = 1`, `P(E) > 0`, `Q(E) > 0`, `Q(A | E) ≠ P(A | E)`):
    the explicit 2-act called-off quadratic bet `(uP, uQ)` has:
    (1) `uP` strictly optimal under `P`,
    (2) `uQ` strictly optimal under `Q`,
    (3) both acts identically `0` outside `E`, and
    (4) exact negative Value of Information `-pE * (pA * qE - qA * pE)^2 < 0`. -/
theorem certain_learning_non_bayesian_two_act_neg_voi {n : Nat}
    (P Q : Fin n → Int) (E A : Fin n → Bool)
    (pE pA qE qA : Int)
    (hpE_def : pE = finSum (fun ω => if E ω then P ω else 0))
    (hpA_def : pA = finSum (fun ω => if E ω && A ω then P ω else 0))
    (hqE_def : qE = finSum (fun ω => if E ω then Q ω else 0))
    (hqA_def : qA = finSum (fun ω => if E ω && A ω then Q ω else 0))
    (hpE_pos : 0 < pE) (hqE_pos : 0 < qE)
    (hDiff : pA * qE ≠ qA * pE) :
    let uP : Fin n → Int := fun ω =>
      if E ω then -(((if A ω then pE * qE else 0) - pA * qE) * ((if A ω then pE * qE else 0) - pA * qE)) else 0
    let uQ : Fin n → Int := fun ω =>
      if E ω then -(((if A ω then pE * qE else 0) - qA * pE) * ((if A ω then pE * qE else 0) - qA * pE)) else 0
    dot P uQ < dot P uP ∧
    dot Q uP < dot Q uQ ∧
    dot (fun ω => if E ω then P ω else 0) uQ - dot (fun ω => if E ω then P ω else 0) uP =
      -(pE * ((pA * qE - qA * pE) * (pA * qE - qA * pE))) ∧
    dot (fun ω => if E ω then P ω else 0) uQ - dot (fun ω => if E ω then P ω else 0) uP < 0 := by
  have hquad : ∀ (μ : Fin n → Int) (μE μA D x y : Int),
      μE = finSum (fun ω => if E ω then μ ω else 0) →
      μA = finSum (fun ω => if E ω && A ω then μ ω else 0) →
      dot μ (fun ω => if E ω then -(((if A ω then D else 0) - x) * ((if A ω then D else 0) - x)) else 0) -
      dot μ (fun ω => if E ω then -(((if A ω then D else 0) - y) * ((if A ω then D else 0) - y)) else 0) =
      (x - y) * (2 * D * μA - (x + y) * μE) := by
    intro μ μE μA D x y hμE hμA
    rw [← dot_sub_right]
    unfold dot
    have hpt : ∀ ω,
        μ ω * ((if E ω then -(((if A ω then D else 0) - x) * ((if A ω then D else 0) - x)) else 0) -
               (if E ω then -(((if A ω then D else 0) - y) * ((if A ω then D else 0) - y)) else 0)) =
        (x - y) * (2 * D * (if E ω && A ω then μ ω else 0) - (x + y) * (if E ω then μ ω else 0)) := by
      intro ω
      cases hE : E ω
      · simp
      · cases hA : A ω <;> simp <;> grind
    rw [finSum_congr hpt, finSum_smul, finSum_sub, finSum_smul, finSum_smul, ← hμA, ← hμE]
  have hRestrict : ∀ (μ : Fin n → Int) (f : Fin n → Int),
      (∀ ω, E ω = false → f ω = 0) →
      dot (fun ω => if E ω then μ ω else 0) f = dot μ f := by
    intro μ f hf
    unfold dot
    apply finSum_congr
    intro ω
    cases hE : E ω
    · simp [hE, hf ω hE]
    · simp [hE]
  intro uP uQ
  have hPdiff : dot P uQ - dot P uP = -(pE * ((pA * qE - qA * pE) * (pA * qE - qA * pE))) := by
    have h := hquad P pE pA (pE * qE) (qA * pE) (pA * qE) hpE_def hpA_def
    grind
  have hQdiff : dot Q uQ - dot Q uP = qE * ((pA * qE - qA * pE) * (pA * qE - qA * pE)) := by
    have h := hquad Q qE qA (pE * qE) (qA * pE) (pA * qE) hqE_def hqA_def
    grind
  have hSqPos : 0 < (pA * qE - qA * pE) * (pA * qE - qA * pE) :=
    sq_pos_of_ne_zero (pA * qE - qA * pE) (by omega)
  have hPneg : 0 < pE * ((pA * qE - qA * pE) * (pA * qE - qA * pE)) := Int.mul_pos hpE_pos hSqPos
  have hQpos : 0 < qE * ((pA * qE - qA * pE) * (pA * qE - qA * pE)) := Int.mul_pos hqE_pos hSqPos
  have hR1 : dot (fun ω => if E ω then P ω else 0) uQ = dot P uQ :=
    hRestrict P uQ (fun ω hE => by simp [uQ, hE])
  have hR2 : dot (fun ω => if E ω then P ω else 0) uP = dot P uP :=
    hRestrict P uP (fun ω hE => by simp [uP, hE])
  refine ⟨by omega, by omega, by rw [hR1, hR2]; exact hPdiff, by rw [hR1, hR2]; omega⟩

/-- **Theorem 4 (Exact Binary-Partition Collapse — `r = 2`, ALL `n`):**
    For EVERY binary partition / binary signal (`r = 2`, arbitrary `n : Nat`) with
    `w 0 ω + w 1 ω = P ω` and positive cell masses, ANY active M-matrix Farkas certificate
    FORCES both `R 0` and `R 1` into the exact cell-wise convex shrinkage segments
    `conv{P, P_0}` and `conv{P, P_1}`! -/
theorem binary_partition_m_matrix_collapses_to_shrinkage {n : Nat}
    (P : Fin n → Int) (w R : Fin 2 → Fin n → Int) (D : Int)
    (hw : ∀ ω, w 0 ω + w 1 ω = P ω)
    (hp0 : 0 < finSum (w 0)) (hp1 : 0 < finSum (w 1))
    (hDpos : 0 < D) (hRsum : ∀ j : Fin 2, finSum (R j) = D)
    (cert : MMatrixCert n 2 P w R (fun _ => true)) :
    ∃ (det α0 β0 α1 β1 : Int),
      0 < det ∧ 0 ≤ α0 ∧ 0 ≤ β0 ∧ 0 ≤ α1 ∧ 0 ≤ β1 ∧
      (∀ ω, det * R 0 ω = α0 * w 0 ω + β0 * P ω) ∧
      (∀ ω, det * R 1 ω = α1 * w 1 ω + β1 * P ω) := by
  let a0 := cert.mu 0 + cert.lam 0 1
  let a1 := cert.mu 1 + cert.lam 1 0
  let b01 := cert.lam 0 1
  let b10 := cert.lam 1 0
  let g0 := cert.gamma 0
  let g1 := cert.gamma 1
  let det := a0 * a1 - b01 * b10
  have hEq0 : ∀ ω, w 0 ω + g0 * P ω + b10 * R 1 ω = a0 * R 0 ω := by
    intro ω
    have h := cert.eq_active 0 rfl ω
    simp only [finSum, Fin.castSucc, Fin.last] at h
    grind
  have hEq1 : ∀ ω, w 1 ω + g1 * P ω + b01 * R 0 ω = a1 * R 1 ω := by
    intro ω
    have h := cert.eq_active 1 rfl ω
    simp only [finSum, Fin.castSucc, Fin.last] at h
    grind
  have hSumP : finSum P = finSum (w 0) + finSum (w 1) := by
    rw [← finSum_add]
    exact finSum_congr (fun ω => (hw ω).symm)
  have hSum0 : finSum (w 0) + g0 * finSum P + b10 * D = a0 * D := by
    have h := finSum_congr hEq0
    rw [finSum_add, finSum_add, finSum_smul, finSum_smul, finSum_smul, hRsum 0, hRsum 1] at h
    exact h
  have hSum1 : finSum (w 1) + g1 * finSum P + b01 * D = a1 * D := by
    have h := finSum_congr hEq1
    rw [finSum_add, finSum_add, finSum_smul, finSum_smul, finSum_smul, hRsum 0, hRsum 1] at h
    exact h
  have hmu0 : 0 ≤ cert.mu 0 := cert.mu_nonneg 0
  have hmu1 : 0 ≤ cert.mu 1 := cert.mu_nonneg 1
  have hb01 : 0 ≤ b01 := cert.lam_nonneg 0 1
  have hb10 : 0 ≤ b10 := cert.lam_nonneg 1 0
  have hg0 : 0 ≤ g0 := cert.gamma_nonneg 0
  have hg1 : 0 ≤ g1 := cert.gamma_nonneg 1
  have hMuSumPos : 0 < cert.mu 0 + cert.mu 1 := by
    have hgP : 0 ≤ (g0 + g1) * finSum P := Int.mul_nonneg (by omega) (by omega)
    have htot : (cert.mu 0 + cert.mu 1) * D = finSum P + (g0 + g1) * finSum P := by grind
    by_cases h : 0 < cert.mu 0 + cert.mu 1
    · exact h
    · have hzero : cert.mu 0 + cert.mu 1 = 0 := by omega
      rw [hzero, Int.zero_mul] at htot
      omega
  have hDetPos : 0 < det := by
    have ha0Pos : 0 < a0 := by
      have hpos : 0 < a0 * D := by
        have h1 : 0 ≤ g0 * finSum P := Int.mul_nonneg hg0 (by omega)
        have h2 : 0 ≤ b10 * D := Int.mul_nonneg hb10 (by omega)
        omega
      by_cases h : 0 < a0
      · exact h
      · have : a0 * D ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    have ha1Pos : 0 < a1 := by
      have hpos : 0 < a1 * D := by
        have h1 : 0 ≤ g1 * finSum P := Int.mul_nonneg hg1 (by omega)
        have h2 : 0 ≤ b01 * D := Int.mul_nonneg hb01 (by omega)
        omega
      by_cases h : 0 < a1
      · exact h
      · have : a1 * D ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    by_cases h0 : 0 < cert.mu 0
    · have h1 : 0 < cert.mu 0 * a1 := Int.mul_pos h0 ha1Pos
      have h2 : 0 ≤ cert.mu 1 * b01 := Int.mul_nonneg hmu1 hb01
      have : det = cert.mu 0 * a1 + cert.mu 1 * b01 := by grind
      omega
    · have h1 : 0 < cert.mu 1 := by omega
      have h2 : 0 < cert.mu 1 * a0 := Int.mul_pos h1 ha0Pos
      have h3 : 0 ≤ cert.mu 0 * b10 := Int.mul_nonneg hmu0 hb10
      have : det = cert.mu 1 * a0 + cert.mu 0 * b10 := by grind
      omega
  refine ⟨det, cert.mu 1, b10 + a1 * g0 + b10 * g1, cert.mu 0, b01 + a0 * g1 + b01 * g0,
    hDetPos, hmu1, ?_, hmu0, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ a1 * g0 := Int.mul_nonneg (by omega) hg0
    have h2 : 0 ≤ b10 * g1 := Int.mul_nonneg hb10 hg1
    omega
  · have h1 : 0 ≤ a0 * g1 := Int.mul_nonneg (by omega) hg1
    have h2 : 0 ≤ b01 * g0 := Int.mul_nonneg hb01 hg0
    omega
  · intro ω
    have e0 := hEq0 ω
    have e1 := hEq1 ω
    have ew := hw ω
    grind
  · intro ω
    have e0 := hEq0 ω
    have e1 := hEq1 ω
    have ew := hw ω
    grind

/-! ## Section 3: Pillar A — Constructive Brier Perturbation (Strict-Maximizer Necessity, ALL `n, r`) -/

/-- **Theorem 5 (Constructive Strict-Maximizer Perturbation from Any Weak Primal Witness — ALL `n, r`):**
    Given ANY weak primal Farkas failure witness `u : Fin r → Fin n → Int` (`⟨R j, u j - u l⟩ ≥ 0`,
    `⟨R j, u j⟩ ≥ 0`, `⟨P, u j⟩ ≤ 0`, `∑ j, ⟨w j, u j⟩ < 0`) where `P` and `R_0, ..., R_{r-1}` are
    pairwise distinct with common positive total mass `D > 0`, the explicit Brier quadratic
    perturbation `u'_j = M * u_j + (q_j - q_P)` yields a strictly-unique-maximizer `(r+1)`-act
    decision problem (with `u'_0 = 0`) whose exact Value of Information is STRICTLY NEGATIVE
    under EVERY tie-breaking rule! -/
theorem farkas_primal_strict_maximizer_perturbation {n r : Nat}
    (P : Fin n → Int) (w R : Fin r → Fin n → Int) (D : Int)
    (hDpos : 0 < D)
    (hPsum : finSum P = D)
    (hRsum : ∀ j, finSum (R j) = D)
    (hRdistinct : ∀ j l, j ≠ l → ∃ ω, R j ω ≠ R l ω)
    (hRneP : ∀ j, ∃ ω, R j ω ≠ P ω)
    (u : Fin r → Fin n → Int)
    (hIC : ∀ j l, dot (R j) (u l) ≤ dot (R j) (u j))
    (hIR : ∀ j, 0 ≤ dot (R j) (u j))
    (hPrior : ∀ j, dot P (u j) ≤ 0)
    (hNeg : finSum (fun j => dot (w j) (u j)) < 0) :
    ∃ (M : Int) (u' : Fin r → Fin n → Int),
      0 < M ∧
      (∀ j, dot P (u' j) < 0) ∧
      (∀ j, 0 < dot (R j) (u' j)) ∧
      (∀ j l, j ≠ l → dot (R j) (u' l) < dot (R j) (u' j)) ∧
      finSum (fun j => dot (w j) (u' j)) < 0 := by
  let q : (Fin n → Int) → (Fin n → Int) := fun Y ω => 2 * D * Y ω - normSq Y
  let b : Fin r → Fin n → Int := fun j ω => q (R j) ω - q P ω
  -- Core Brier identity: for any X, Y with finSum X = D:
  -- dot X (q X - q Y) = D * normSq (X - Y)
  have hbrier : ∀ (X Y : Fin n → Int), finSum X = D →
      dot X (fun ω => q X ω - q Y ω) = D * normSq (fun ω => X ω - Y ω) := by
    intro X Y hX
    have hpt : (fun ω => q X ω - q Y ω) = (fun ω => 2 * D * (X ω - Y ω) + (normSq Y - normSq X)) :=
      funext (fun ω => by dsimp [q]; grind)
    rw [hpt, dot_add_right, dot_smul_right, dot_sub_right, dot_const_right, hX]
    -- Expand normSq (X - Y) = normSq X - 2 * dot X Y + normSq Y
    have hns : normSq (fun ω => X ω - Y ω) = normSq X - 2 * dot X Y + normSq Y := by
      unfold normSq
      rw [dot_sub_right, dot_sub_left, dot_sub_left, dot_comm Y X]
      omega
    rw [hns]
    unfold normSq
    grind
  let S_b : Int := finSum (fun j => dot (w j) (b j))
  -- Choose M = max 1 (S_b + 1) so M > 0 and M * (-1) + S_b < 0!
  let M : Int := if 0 < S_b then S_b + 1 else 1
  have hMpos : 0 < M := by dsimp [M]; split <;> omega
  let u' : Fin r → Fin n → Int := fun j ω => M * u j ω + b j ω
  refine ⟨M, u', hMpos, ?_, ?_, ?_, ?_⟩
  · -- (1) ∀ j, dot P (u' j) < 0
    intro j
    have hlin : dot P (u' j) = M * dot P (u j) + dot P (b j) := by
      dsimp [u']
      rw [dot_add_right, dot_smul_right]
    have hnegb : dot P (b j) = -(D * normSq (fun ω => P ω - R j ω)) := by
      have h := hbrier P (R j) hPsum
      have h1 : dot P (b j) = dot P (q (R j)) - dot P (q P) := dot_sub_right P (q (R j)) (q P)
      have h2 : dot P (fun ω => q P ω - q (R j) ω) = dot P (q P) - dot P (q (R j)) :=
        dot_sub_right P (q P) (q (R j))
      omega
    have hne : ∃ ω, P ω ≠ R j ω := by
      rcases hRneP j with ⟨ω, hω⟩
      exact ⟨ω, Ne.symm hω⟩
    have hpos : 0 < D * normSq (fun ω => P ω - R j ω) := Int.mul_pos hDpos (normSq_diff_pos hne)
    have hMu : M * dot P (u j) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (hPrior j)
    omega
  · -- (2) ∀ j, 0 < dot (R j) (u' j)
    intro j
    have hlin : dot (R j) (u' j) = M * dot (R j) (u j) + dot (R j) (b j) := by
      dsimp [u']
      rw [dot_add_right, dot_smul_right]
    have hposb : dot (R j) (b j) = D * normSq (fun ω => R j ω - P ω) :=
      hbrier (R j) P (hRsum j)
    have hpos : 0 < D * normSq (fun ω => R j ω - P ω) := Int.mul_pos hDpos (normSq_diff_pos (hRneP j))
    have hMu : 0 ≤ M * dot (R j) (u j) := Int.mul_nonneg (by omega) (hIR j)
    omega
  · -- (3) ∀ j ≠ l, dot (R j) (u' l) < dot (R j) (u' j)
    intro j l hne
    have hdiff : dot (R j) (u' j) - dot (R j) (u' l) =
                 M * (dot (R j) (u j) - dot (R j) (u l)) + dot (R j) (fun ω => q (R j) ω - q (R l) ω) := by
      have hj1 : dot (R j) (u' j) = M * dot (R j) (u j) + (dot (R j) (q (R j)) - dot (R j) (q P)) := by
        dsimp [u', b]
        rw [dot_add_right, dot_smul_right, dot_sub_right (R j) (q (R j)) (q P)]
      have hl1 : dot (R j) (u' l) = M * dot (R j) (u l) + (dot (R j) (q (R l)) - dot (R j) (q P)) := by
        dsimp [u', b]
        rw [dot_add_right, dot_smul_right, dot_sub_right (R j) (q (R l)) (q P)]
      have hqjl : dot (R j) (fun ω => q (R j) ω - q (R l) ω) = dot (R j) (q (R j)) - dot (R j) (q (R l)) :=
        dot_sub_right (R j) (q (R j)) (q (R l))
      rw [hj1, hl1, hqjl, Int.mul_sub]
      omega
    have hposb : dot (R j) (fun ω => q (R j) ω - q (R l) ω) = D * normSq (fun ω => R j ω - R l ω) :=
      hbrier (R j) (R l) (hRsum j)
    have hpos : 0 < D * normSq (fun ω => R j ω - R l ω) :=
      Int.mul_pos hDpos (normSq_diff_pos (hRdistinct j l hne))
    have hMu : 0 ≤ M * (dot (R j) (u j) - dot (R j) (u l)) :=
      Int.mul_nonneg (by omega) (by have := hIC j l; omega)
    omega
  · -- (4) Total VOI < 0
    have hsum : finSum (fun j => dot (w j) (u' j)) =
                M * finSum (fun j => dot (w j) (u j)) + S_b := by
      have hpt : ∀ j, dot (w j) (u' j) = M * dot (w j) (u j) + dot (w j) (b j) := by
        intro j
        dsimp [u']
        rw [dot_add_right, dot_smul_right]
      rw [finSum_congr hpt, finSum_add, finSum_smul]
    have hMuLe : M * finSum (fun j => dot (w j) (u j)) ≤ -M := by
      have h1 : finSum (fun j => dot (w j) (u j)) ≤ -1 := by omega
      have h2 : M * finSum (fun j => dot (w j) (u j)) ≤ M * (-1) :=
        Int.mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : M * (-1) = -M := by grind
      omega
    rw [hsum]
    have hMgt : S_b < M := by dsimp [M]; split <;> omega
    omega

/-! ## Section 4: Pillar A — Strict Anti-Vacuity Non-Shrinkage Rule & 2-Act vs 3-Act Separation -/

/-- Helper constructor for 3-element vectors `Fin 3 → α`. -/
def vec3 {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Helper constructor for 4-element vectors `Fin 4 → α`. -/
def vec4 {α : Type} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

theorem dot3_eq (a b : Fin 3 → Int) :
    dot a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  have h0 : (Fin.last 0).castSucc.castSucc = (0 : Fin 3) := rfl
  have h1 : (Fin.last 1).castSucc = (1 : Fin 3) := rfl
  have h2 : Fin.last 2 = (2 : Fin 3) := rfl
  simp only [dot, finSum, h0, h1, h2]
  omega

theorem finSum4_eq (f : Fin 4 → Int) :
    finSum f = f 0 + f 1 + f 2 + f 3 := by
  have h0 : (Fin.last 0).castSucc.castSucc.castSucc = (0 : Fin 4) := rfl
  have h1 : (Fin.last 1).castSucc.castSucc = (1 : Fin 4) := rfl
  have h2 : (Fin.last 2).castSucc = (2 : Fin 4) := rfl
  have h3 : Fin.last 3 = (3 : Fin 4) := rfl
  simp only [finSum, h0, h1, h2, h3]
  omega

/-- **Theorem 6 (Strict Non-Shrinkage Partition Rule With Universal `VOI ≥ 0` — `n = 3, k = 3`):**
    On 3 states with uniform prior `P = (1/3, 1/3, 1/3)` (scaled by 6: `(2, 2, 2)`) and discrete
    partition `E_i = {ω_i}`, the deterministic learning rule
      `Q_0 = (1, 0, 0)`, `Q_1 = (1/3, 2/3, 0)`, `Q_2 = (0, 0, 1)` (scaled by 3: `(3,0,0), (1,2,0), (0,0,3)`):
    (1) is STRICTLY OUTSIDE cell-wise shrinkage (`Q_1 ∉ conv{P, P_1}`: no `α, β` with `Q_1 = α P_1 + β P`),
    (2) guarantees `VOI ≥ 0` for EVERY finite act count `m` and EVERY utility matrix `U : Fin m → Fin 3 → Int`,
    (3) achieves STRICTLY POSITIVE `VOI > 0` on a concrete game (anti-vacuity!). -/
theorem non_shrinkage_partition_rule_universal_nonneg_voi :
    let P : Fin 3 → Int := vec3 2 2 2
    let w : Fin 3 → Fin 3 → Int := fun j =>
      match j with
      | ⟨0, _⟩ => vec3 2 0 0
      | ⟨1, _⟩ => vec3 0 2 0
      | ⟨2, _⟩ => vec3 0 0 2
    let R : Fin 3 → Fin 3 → Int := fun j =>
      match j with
      | ⟨0, _⟩ => vec3 3 0 0
      | ⟨1, _⟩ => vec3 1 2 0
      | ⟨2, _⟩ => vec3 0 0 3
    -- (1) Q_1 is NOT a linear combination of P_1 = (0, 3, 0) and P = (2, 2, 2)!
    (¬ ∃ α β s : Int, 0 < s ∧ ∀ ω, s * R 1 ω = α * w 1 ω + β * P ω) ∧
    -- (2) Universal non-negative VOI across ALL finite act sets m and ALL utility matrices U!
    (∀ (m : Nat) (U : Fin m → Fin 3 → Int) (a0 : Fin m) (c : Fin 3 → Fin m),
      (∀ a, dot P (U a) ≤ dot P (U a0)) →
      (∀ j a, dot (R j) (U a) ≤ dot (R j) (U (c j))) →
      0 ≤ voi P w U a0 c) ∧
    -- (3) Anti-vacuity: concrete 2-act game with strictly unique maximizers and VOI > 0!
    (let U : Fin 2 → Fin 3 → Int := fun a => if a.val = 0 then vec3 0 0 0 else vec3 5 (-3) (-3)
     dot P (U 1) < dot P (U 0) ∧
     dot (R 0) (U 0) < dot (R 0) (U 1) ∧
     dot (R 1) (U 1) < dot (R 1) (U 0) ∧
     dot (R 2) (U 1) < dot (R 2) (U 0) ∧
     0 < voi P w U (0 : Fin 2) (fun j => if j.val = 0 then (1 : Fin 2) else (0 : Fin 2))) := by
  intro P w R
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Prove R 1 = (1, 2, 0) cannot equal (α w1 + β P)/s for s > 0:
    -- Coord 0 gives s = 2β; Coord 2 gives 0 = 2β -> β = 0 -> s = 0, contradiction!
    rintro ⟨α, β, s, hspos, heq⟩
    have h0 := heq 0
    have h2 := heq 2
    simp only [R, w, P, vec3] at h0 h2
    omega
  · -- (2) Exact integer M-matrix certificate for P3 = 3*P, w3 = 3*w (mu = (1, 3, 2), lam(0,1) = 1, gamma = 0)
    intro m U a0 c hPrior hPost
    let P3 : Fin 3 → Int := fun ω => 3 * P ω
    let w3 : Fin 3 → Fin 3 → Int := fun j ω => 3 * w j ω
    have hw3 : ∀ ω, finSum (fun j => w3 j ω) = P3 ω :=
      fin3_forall (by decide) (by decide) (by decide)
    let cert : MMatrixCert 3 3 P3 w3 R (fun _ => true) := {
      mu := vec3 1 3 2
      gamma := vec3 0 0 0
      lam := fun j l => if j.val = 0 ∧ l.val = 1 then 1 else 0
      mu_nonneg := fin3_forall (by decide) (by decide) (by decide)
      gamma_nonneg := fin3_forall (by decide) (by decide) (by decide)
      lam_nonneg := fun j l => by
        match j, l with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp
      lam_inactive_left := fun _ _ h => by cases h
      lam_inactive_right := fun _ _ h => by cases h
      eq_active := fun j _ ω => by
        match j, ω with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
          simp [finSum, P3, w3, P, w, R, vec3]
    }
    have hPrior3 : ∀ a, dot P3 (U a) ≤ dot P3 (U a0) := by
      intro a
      have h1 : dot P3 (U a) = 3 * dot P (U a) := dot_smul_left 3 P (U a)
      have h2 : dot P3 (U a0) = 3 * dot P (U a0) := dot_smul_left 3 P (U a0)
      have hle := hPrior a
      omega
    have hVoi3 : 0 ≤ voi P3 w3 U a0 c :=
      m_matrix_farkas_implies_nonneg_voi P3 w3 R (fun _ => true) hw3 cert U a0 c hPrior3 hPost (fun _ h => by cases h)
    have hScale : voi P3 w3 U a0 c = 3 * voi P w U a0 c := by
      unfold voi
      have h1 : finSum (fun j => dot (w3 j) (U (c j))) = 3 * finSum (fun j => dot (w j) (U (c j))) := by
        rw [← finSum_smul]
        exact finSum_congr (fun j => dot_smul_left 3 (w j) (U (c j)))
      have h2 : dot P3 (U a0) = 3 * dot P (U a0) := dot_smul_left 3 P (U a0)
      omega
    omega
  · -- (3) Anti-vacuity concrete game
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Theorem 7 (Strict Separation Between 2-Act `VOI ≥ 0` and 3-Act `VOI < 0`):**
    On 3 states with uniform prior `P = (1/3, 1/3, 1/3)` (scaled by 132: `(44, 44, 44)`) and 4
    signals with exact joint measures
      `w0 = (12, 0, 3)`, `w1 = (0, 36, 9)`, `w2 = (0, 8, 32)`, `w3 = (32, 0, 0)` (summing to `P`),
    and reported posteriors (scaled by 10):
      `R0 = (6, 2, 2)`, `R1 = (2, 6, 2)`, `R2 = (2, 2, 6)`, `R3 = (4, 3, 3)`:
    (1) **Universal 2-Act Non-Negativity:** For EVERY 2-act payoff difference `d : Fin 3 → Int`,
        `voi_2act(d) ≥ 0` (under standard choice `pick act 1 iff ⟨Q, d⟩ > 0`, with ZERO tie-breaking caveats!).
    (2) **Strict 3-Act Failure:** On the explicit 3-act integer game `a0 = (0,0,0), a1 = (8, 2, -13), a2 = (5, -10, 2)`:
        `P` strictly uniquely prefers `a0`; `R0, R1` strictly uniquely prefer `a1`; `R2` strictly uniquely
        prefers `a2`; `R3` strictly uniquely prefers `a0`; and exact `VOI = -4 < 0` (i.e. `-1/33 < 0`)! -/
theorem two_act_vs_three_act_strict_separation :
    let P : Fin 3 → Int := vec3 44 44 44
    let w : Fin 4 → Fin 3 → Int := vec4 (vec3 12 0 3) (vec3 0 36 9) (vec3 0 8 32) (vec3 32 0 0)
    let R : Fin 4 → Fin 3 → Int := vec4 (vec3 6 2 2) (vec3 2 6 2) (vec3 2 2 6) (vec3 4 3 3)
    -- Joint signal measures sum to P:
    (∀ ω, finSum (fun j => w j ω) = P ω) ∧
    -- (1) ALL 2-act decision problems d : Fin 3 → Int have VOI ≥ 0!
    (∀ d : Fin 3 → Int,
      let pick (Q : Fin 3 → Int) : Int := if 0 < dot Q d then 1 else 0
      0 ≤ finSum (fun j => pick (R j) * dot (w j) d) - pick P * dot P d) ∧
    -- (2) Concrete 3-act game with STRICTLY UNIQUE maximizers at P and all R_j, yet VOI = -4 < 0!
    (let U : Fin 3 → Fin 3 → Int := vec3 (vec3 0 0 0) (vec3 8 2 (-13)) (vec3 5 (-10) 2)
     dot P (U 1) < dot P (U 0) ∧ dot P (U 2) < dot P (U 0) ∧
     dot (R 0) (U 0) < dot (R 0) (U 1) ∧ dot (R 0) (U 2) < dot (R 0) (U 1) ∧
     dot (R 1) (U 0) < dot (R 1) (U 1) ∧ dot (R 1) (U 2) < dot (R 1) (U 1) ∧
     dot (R 2) (U 0) < dot (R 2) (U 2) ∧ dot (R 2) (U 1) < dot (R 2) (U 2) ∧
     dot (R 3) (U 1) < dot (R 3) (U 0) ∧ dot (R 3) (U 2) < dot (R 3) (U 0) ∧
     voi P w U 0 (vec4 1 1 2 0) = -4 ∧
     voi P w U 0 (vec4 1 1 2 0) < 0) := by
  intro P w R
  refine ⟨?_, ?_, ?_⟩
  · exact fin3_forall (by decide) (by decide) (by decide)
  · -- (1) Exhaustive 16 × 2 sign-split closed completely by `omega` (exact Presburger Farkas)!
    intro d
    let d0 := d 0; let d1 := d 1; let d2 := d 2
    have hP : dot P d = 44 * d0 + 44 * d1 + 44 * d2 := by
      rw [dot3_eq]; simp only [P, vec3, d0, d1, d2]
    have hw0 : dot (w 0) d = 12 * d0 + 3 * d2 := by
      rw [dot3_eq]; simp only [w, vec4, vec3, d0, d2]; omega
    have hw1 : dot (w 1) d = 36 * d1 + 9 * d2 := by
      rw [dot3_eq]; simp only [w, vec4, vec3, d1, d2]; omega
    have hw2 : dot (w 2) d = 8 * d1 + 32 * d2 := by
      rw [dot3_eq]; simp only [w, vec4, vec3, d1, d2]; omega
    have hw3 : dot (w 3) d = 32 * d0 := by
      rw [dot3_eq]; simp only [w, vec4, vec3, d0]; omega
    have hr0 : dot (R 0) d = 6 * d0 + 2 * d1 + 2 * d2 := by
      rw [dot3_eq]; simp only [R, vec4, vec3, d0, d1, d2]
    have hr1 : dot (R 1) d = 2 * d0 + 6 * d1 + 2 * d2 := by
      rw [dot3_eq]; simp only [R, vec4, vec3, d0, d1, d2]
    have hr2 : dot (R 2) d = 2 * d0 + 2 * d1 + 6 * d2 := by
      rw [dot3_eq]; simp only [R, vec4, vec3, d0, d1, d2]
    have hr3 : dot (R 3) d = 4 * d0 + 3 * d1 + 3 * d2 := by
      rw [dot3_eq]; simp only [R, vec4, vec3, d0, d1, d2]
    intro pick
    rw [finSum4_eq]
    dsimp only [pick]
    rw [hP, hw0, hw1, hw2, hw3, hr0, hr1, hr2, hr3]
    split <;> split <;> split <;> split <;> split <;> omega
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 5: Pillar A — Control Objects & Boundary Counterexamples -/

/-- Helper constructor for 2-element vectors `Fin 2 → α`. -/
def vec2 {α : Type} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- **Theorem 8 (Control Objects & Genuine In-Simplex Boundary Failure Witnesses):**
    (C1) Bayesian conditionalization (`θ = 1`): universal `VOI ≥ 0` on 3-state partition `P = (1/3,1/3,1/3)`.
    (C2) No-update rule (`θ = 0`, `Q_j = P`): `VOI = 0` identically under posterior-determined choice,
         yet strictly negative `VOI = -4 < 0` (i.e. `-2/3 < 0`) under cell-dependent adversarial tie-breaking.
    (C3) Interior shrinkage (`θ = 1/2`, `Q_j = (1/2) P + (1/2) P_j`): universal `VOI ≥ 0` and concrete `VOI > 0`.
    (F1) Genuine IN-SIMPLEX over-extrapolation (`θ = 3/2`, `Q_j ∈ Δ°(Ω)`): on binary noisy signal
         `P = (1/2, 1/2)`, `P_0 = (3/4, 1/4)`, `P_1 = (1/4, 3/4)`, `Q_0 = (7/8, 1/8) ∈ Δ°_1`,
         `Q_1 = (1/8, 7/8) ∈ Δ°_1`, exact 2-act strict-maximizer game `U_1 = (2, -7)` has `VOI = -1/8 < 0`.
    (F2) In-simplex evidence reversal (`θ = -1/2`, `Q_0 = (0, 1/2, 1/2) ∈ Δ_2`): strict-maximizer `VOI < 0`.
    (F3) In-simplex off-ray distortion (`Q_1 = (2/5, 1/5, 2/5) ∈ Δ_2`): strict-maximizer `VOI < 0`. -/
theorem good_converse_controls_and_boundary_failures :
    let P : Fin 3 → Int := vec3 2 2 2
    let w : Fin 3 → Fin 3 → Int := vec3 (vec3 2 0 0) (vec3 0 2 0) (vec3 0 0 2)
    -- (C1) Bayesian (θ = 1): universal VOI ≥ 0
    (∀ (m : Nat) (U : Fin m → Fin 3 → Int) (a0 : Fin m) (c : Fin 3 → Fin m),
      (∀ a, dot P (U a) ≤ dot P (U a0)) →
      (∀ j a, dot (w j) (U a) ≤ dot (w j) (U (c j))) →
      0 ≤ voi P w U a0 c) ∧
    -- (C2a) No-update (θ = 0): VOI = 0 identically when c j = a0
    (∀ (m : Nat) (U : Fin m → Fin 3 → Int) (a0 : Fin m),
      voi P w U a0 (fun _ => a0) = 0) ∧
    -- (C2b) No-update cell-dependent adversarial tie-break yields VOI < 0
    (let U_tie : Fin 2 → Fin 3 → Int := fun a => if a.val = 0 then vec3 0 0 0 else vec3 1 (-2) 1
     dot P (U_tie 0) = dot P (U_tie 1) ∧
     voi P w U_tie 0 (vec3 0 1 0) = -4 ∧ voi P w U_tie 0 (vec3 0 1 0) < 0) ∧
    -- (C3) Interior shrinkage (θ = 1/2): Q_j = (1/2) P + (1/2) P_j (scaled: (4,1,1), (1,4,1), (1,1,4))
    (let R_half : Fin 3 → Fin 3 → Int := vec3 (vec3 4 1 1) (vec3 1 4 1) (vec3 1 1 4)
     (∀ (m : Nat) (U : Fin m → Fin 3 → Int) (a0 : Fin m) (c : Fin 3 → Fin m),
       (∀ a, dot P (U a) ≤ dot P (U a0)) →
       (∀ j a, dot (R_half j) (U a) ≤ dot (R_half j) (U (c j))) →
       0 ≤ voi P w U a0 c) ∧
     (let U_pos : Fin 2 → Fin 3 → Int := fun a => if a.val = 0 then vec3 0 0 0 else vec3 5 (-3) (-3)
      dot P (U_pos 1) < dot P (U_pos 0) ∧
      dot (R_half 0) (U_pos 0) < dot (R_half 0) (U_pos 1) ∧
      dot (R_half 1) (U_pos 1) < dot (R_half 1) (U_pos 0) ∧
      dot (R_half 2) (U_pos 1) < dot (R_half 2) (U_pos 0) ∧
      0 < voi P w U_pos 0 (vec3 1 0 0))) ∧
    -- (F1) Genuine IN-SIMPLEX over-extrapolation (θ = 3/2 on binary noisy signal):
    --      P2 = (4, 4)/8, w2_0 = (3, 1)/8 (P_0 = (6,2)/8), w2_1 = (1, 3)/8 (P_1 = (2,6)/8),
    --      Q_0 = (3/2) P_0 - (1/2) P2 = (7, 1)/8 ∈ Δ°_1, Q_1 = (1, 7)/8 ∈ Δ°_1!
    (let P2 : Fin 2 → Int := vec2 4 4
     let w2 : Fin 2 → Fin 2 → Int := vec2 (vec2 3 1) (vec2 1 3)
     let R_over : Fin 2 → Fin 2 → Int := vec2 (vec2 7 1) (vec2 1 7)
     let U_over : Fin 2 → Fin 2 → Int := vec2 (vec2 0 0) (vec2 2 (-7))
     -- Verify strict interior simplex membership & exact θ = 3/2 affine formula:
     (∀ ω, w2 0 ω + w2 1 ω = P2 ω) ∧
     (∀ j ω, 0 < R_over j ω) ∧
     (∀ j, finSum (R_over j) = 8) ∧
     (∀ j ω, 2 * R_over j ω = 3 * (2 * w2 j ω) - P2 ω) ∧
     -- Strict unique maximizers at P2, R_over 0, R_over 1, and VOI = -1 < 0 (i.e. -1/8):
     dot P2 (U_over 1) < dot P2 (U_over 0) ∧
     dot (R_over 0) (U_over 0) < dot (R_over 0) (U_over 1) ∧
     dot (R_over 1) (U_over 1) < dot (R_over 1) (U_over 0) ∧
     voi P2 w2 U_over 0 (vec2 1 0) = -1 ∧
     voi P2 w2 U_over 0 (vec2 1 0) < 0) ∧
    -- (F2) In-simplex evidence reversal (θ = -1/2 on E_0: Q_0 = (0, 1/2, 1/2) ∈ Δ_2, Q_1=P_1, Q_2=P_2)
    (let R_rev : Fin 3 → Fin 3 → Int := vec3 (vec3 0 3 3) (vec3 0 6 0) (vec3 0 0 6)
     let U_rev : Fin 2 → Fin 3 → Int := fun a => if a.val = 0 then vec3 0 0 0 else vec3 (-5) 1 1
     dot P (U_rev 1) < dot P (U_rev 0) ∧
     dot (R_rev 0) (U_rev 0) < dot (R_rev 0) (U_rev 1) ∧
     dot (R_rev 1) (U_rev 0) < dot (R_rev 1) (U_rev 1) ∧
     dot (R_rev 2) (U_rev 0) < dot (R_rev 2) (U_rev 1) ∧
     voi P w U_rev 0 (vec3 1 1 1) < 0) ∧
    -- (F3) In-simplex off-ray distortion (Q_0 = P_0, Q_1 = (2/5, 1/5, 2/5) ∈ Δ_2, Q_2 = P_2)
    (let R_off : Fin 3 → Fin 3 → Int := vec3 (vec3 5 0 0) (vec3 2 1 2) (vec3 0 0 5)
     let U_off : Fin 2 → Fin 3 → Int := fun a => if a.val = 0 then vec3 0 0 0 else vec3 2 (-5) 2
     dot P (U_off 1) < dot P (U_off 0) ∧
     dot (R_off 0) (U_off 0) < dot (R_off 0) (U_off 1) ∧
     dot (R_off 1) (U_off 0) < dot (R_off 1) (U_off 1) ∧
     dot (R_off 2) (U_off 0) < dot (R_off 2) (U_off 1) ∧
     voi P w U_off 0 (vec3 1 1 1) < 0) := by
  intro P w
  have hw : ∀ ω, finSum (fun j => w j ω) = P ω :=
    fin3_forall (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (C1) Bayesian: shrinkage with mu = 1, gamma = 0
    intro m U a0 c hPrior hPost
    exact shrinkage_implies_nonneg_voi P w w (fun _ => true) hw
      (fun _ => 1) (fun _ => 0) (fun _ => by omega) (fun _ => by omega)
      (fun j _ ω => by
        match j, ω with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp only [w, P, vec3]; omega)
      U a0 c hPrior hPost (fun _ h => by cases h)
  · -- (C2a) No-update
    intro m U a0
    rw [voi_eq_sum_centered P w hw U a0 (fun _ => a0)]
    rw [← finSum_zero (k := 3)]
    apply finSum_congr
    intro j
    have h0 : (fun ω => U a0 ω - U a0 ω) = (fun _ => 0) := funext (fun ω => by omega)
    rw [h0, dot_zero_right]
  · -- (C2b) No-update cell-dependent tie-break
    refine ⟨by decide, by decide, by decide⟩
  · -- (C3) Shrinkage θ = 1/2: 3 * w_j + 1 * P = 2 * R_half_j
    intro R_half
    refine ⟨?_, ?_⟩
    · intro m U a0 c hPrior hPost
      rw [voi_eq_sum_centered P w hw U a0 c]
      have hcell : ∀ j : Fin 3, 0 ≤ 3 * dot (w j) (fun ω => U (c j) ω - U a0 ω) := by
        intro j
        have hEq : ∀ ω, 3 * w j ω + P ω = 2 * R_half j ω := by
          intro ω
          match j, ω with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
          | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
          | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => simp only [w, P, R_half, vec3]; omega
        let v : Fin 3 → Int := fun ω => U (c j) ω - U a0 ω
        have hdot := dot_congr_left v hEq
        rw [dot_add_left, dot_smul_left, dot_smul_left] at hdot
        have h1 : 0 ≤ dot (R_half j) v := by
          have := hPost j a0
          rw [dot_sub_right]; omega
        have h2 : dot P v ≤ 0 := by
          have := hPrior (c j)
          rw [dot_sub_right]; omega
        show 0 ≤ 3 * dot (w j) v
        omega
      have htot : 0 ≤ finSum (fun j => 3 * dot (w j) (fun ω => U (c j) ω - U a0 ω)) :=
        finSum_nonneg hcell
      rw [finSum_smul] at htot
      omega
    · refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · -- (F1) Genuine in-simplex over-extrapolation θ = 3/2
    refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
    · intro ω; match ω with | ⟨0, _⟩ | ⟨1, _⟩ => simp [vec2]
    · intro j ω; match j, ω with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [vec2]
    · intro j; match j with | ⟨0, _⟩ | ⟨1, _⟩ => simp [finSum, vec2]
    · intro j ω; match j, ω with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp [vec2]
  · -- (F2) Evidence reversal θ = -1/2
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · -- (F3) Off-ray distortion
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 6: Pillar B — Parameterized EDT / CDT / Ratifiability / FDT Frontier -/

/-- **Theorem 9 (Parameterized Newcomb's Problem):**
    For ANY positive prize `M > 0`, transparent box `B > 0`, denominator `D > 0`,
    predictor accuracy `q ∈ [0, D]`, and causal belief `p ∈ [0, D]`:
    (1) CDT strictly prefers `TwoBox` over `OneBox` for EVERY belief `p` (gap `D * B > 0`),
        and `TwoBox` is the unique ratifiable act.
    (2) EDT and FDT strictly prefer `OneBox` iff `(2 * q - D) * M > D * B`.
    (3) In the regime `(2 * q - D) * M > D * B`, CDT suffers a strict expected payoff deficit
        `(2 * q - D) * M - D * B > 0` relative to FDT/EDT. -/
theorem newcomb_cdt_vs_edt_fdt_exact (M B D q p : Int)
    (hD : 0 < D) (hB : 0 < B) :
    let vCDT_1 := p * M
    let vCDT_2 := p * M + D * B
    let vEDT_1 := q * M
    let vEDT_2 := (D - q) * M + D * B
    -- (1) CDT strictly dominates to TwoBox for every belief p
    (vCDT_2 - vCDT_1 = D * B ∧ vCDT_1 < vCDT_2) ∧
    -- (2) Ratifiability: TwoBox is ratifiable, OneBox is NOT ratifiable
    (q * M < q * M + D * B ∧ (D - q) * M < (D - q) * M + D * B) ∧
    -- (3) EDT/FDT OneBox threshold & exact CDT payoff deficit
    ((vEDT_1 > vEDT_2 ↔ (2 * q - D) * M > D * B) ∧
     (vEDT_1 - vEDT_2 = (2 * q - D) * M - D * B)) := by
  have hDB : 0 < D * B := Int.mul_pos hD hB
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by grind, by grind⟩⟩

/-- **Theorem 10 (Parameterized Medical Newcomb / Smoking Lesion):**
    For ANY smoking pleasure `s > 0`, cancer cost `c > 0`, denominator `D > 0`,
    exogenous lesion probability `pL`, and evidential correlations `q1, q0`:
    (1) `Smoke` strictly statewise dominates `Abstain` by `s > 0`.
    (2) Both CDT and FDT strictly prefer `Smoke` (gap `D * s > 0`), and `Smoke` is uniquely ratifiable.
    (3) EDT strictly prefers the DOMINATED act `Abstain` iff `(q1 - q0) * c > D * s`! -/
theorem smoking_lesion_edt_dominance_violation (s c D q1 q0 pL : Int)
    (hD : 0 < D) (hs : 0 < s) :
    let vCDT_sm := pL * (s - c) + (D - pL) * s
    let vCDT_ab := pL * (-c)
    let vEDT_sm := q1 * (s - c) + (D - q1) * s
    let vEDT_ab := q0 * (-c)
    -- (1) Strict statewise dominance in both Lesion and NoLesion states
    (-c < s - c ∧ (0 : Int) < s) ∧
    -- (2) CDT and FDT strictly prefer Smoke for EVERY belief pL (and Smoke is uniquely ratifiable)
    (vCDT_sm - vCDT_ab = D * s ∧ vCDT_ab < vCDT_sm) ∧
    -- (3) EDT violates strict statewise dominance iff (q1 - q0) * c > D * s
    (vEDT_sm < vEDT_ab ↔ (q1 - q0) * c > D * s) := by
  have hDs : 0 < D * s := Int.mul_pos hD hs
  refine ⟨⟨by omega, by omega⟩, ⟨by grind, by grind⟩, by grind⟩

/-- **Theorem 11 (Parameterized Death in Damascus — Gibbard & Harper 1978):**
    For ANY denominator `D > 0`, predictor accuracy `q` with `D < 2 * q` (i.e. `q > 1/2`),
    and act credence `x ∈ [0, D]` for staying in Damascus:
    (1) ZERO pure acts are ratifiable: evaluating `vCDT` at `x = D` (committed to Damascus) yields
        `vCDT_D(D) < vCDT_A(D)`, and at `x = 0` (committed to Aleppo) yields `vCDT_A(0) < vCDT_D(0)`.
    (2) Unique mixed deliberational equilibrium: `V_CDT(D, x) = V_CDT(A, x) ↔ 2 * x = D` (`x = 1/2`).
    (3) Deliberational instability (anti-monotonicity): leaning toward Aleppo (`2 * x < D`) makes
        Damascus strictly better, while leaning toward Damascus (`D < 2 * x`) makes Aleppo strictly better. -/
theorem death_in_damascus_unratifiability_and_equilibrium (D q x : Int)
    (hD : 0 < D) (hq : D < 2 * q) :
    -- Scaled by D^2: P(DeathAtD | x) = q*x + (D-q)*(D-x)
    let pDeathD (t : Int) := q * t + (D - q) * (D - t)
    let vCDT_D (t : Int) := D * D - pDeathD t
    let vCDT_A (t : Int) := pDeathD t
    -- (1) Neither pure act is ratifiable (explicitly evaluated at x = D and x = 0)
    (vCDT_D D < vCDT_A D ∧ vCDT_A 0 < vCDT_D 0) ∧
    -- (2) Exact difference identity: vCDT_A(x) - vCDT_D(x) = (2*q - D) * (2*x - D)
    (vCDT_A x - vCDT_D x = (2 * q - D) * (2 * x - D)) ∧
    -- (3) Unique equilibrium at 2*x = D, and strict anti-monotonic instability on both sides
    ((vCDT_D x = vCDT_A x ↔ 2 * x = D) ∧
     (2 * x < D → vCDT_A x < vCDT_D x) ∧
     (D < 2 * x → vCDT_D x < vCDT_A x)) := by
  have hdiff : (q * x + (D - q) * (D - x)) - (D * D - (q * x + (D - q) * (D - x))) =
               (2 * q - D) * (2 * x - D) := by grind
  have hqpos : 0 < 2 * q - D := by omega
  have hDqPos : 0 < D * (2 * q - D) := Int.mul_pos hD hqpos
  dsimp only
  refine ⟨⟨by grind, by grind⟩, hdiff, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      have hzero : (2 * q - D) * (2 * x - D) = 0 := by omega
      cases Int.mul_eq_zero.mp hzero with
      | inl h => omega
      | inr h => omega
    · intro hx
      have hzero : (2 * q - D) * (2 * x - D) = 0 := by rw [show 2 * x - D = 0 by omega, Int.mul_zero]
      omega
  · intro hlt
    have hneg : (2 * q - D) * (2 * x - D) < 0 := by
      have h1 : 0 < (2 * q - D) * (D - 2 * x) := Int.mul_pos hqpos (by omega)
      grind
    omega
  · intro hgt
    have hpos : 0 < (2 * q - D) * (2 * x - D) := Int.mul_pos hqpos (by omega)
    omega

/-- **Theorem 12 (Parameterized Adversarial Offer — Oesterheld & Conitzer 2021):**
    Two boxes priced `C > 0`, prize `W > 2 * C`, denominator `D > 0`, predictor accuracy `q`
    with `D < 2 * q` and `(D - q) * W < D * C`, and ANY causal belief `(y0, y1, y2)` on the
    simplex (`y0, y1, y2 ≥ 0`, `y0 + y1 + y2 = D`):
    (1) **Universal CDT Buying:** `V_CDT(BuyB1) > 0 ∨ V_CDT(BuyB2) > 0` for EVERY prior `(y0, y1, y2)`!
    (2) **Strict Money-Pump Loss:** Every buying act has negative true expected value `(D - q) * W - D * C < 0`,
        whereas EDT and FDT refuse and guarantee `0`.
    (3) **Zero Pure Ratifiable Acts:** Neither `Refuse`, `BuyB1`, nor `BuyB2` is ratifiable!
    (4) **Sure-Loss Opt-Out Dutch Book:** Any opt-out fee `ε` with `0 < D * ε < D * C - (D - q) * W`
        is strictly preferred by CDT to facing the offer, guaranteeing sure loss `-ε < 0`! -/
theorem adversarial_offer_cdt_universal_money_pump (W C D q y0 y1 y2 ε : Int)
    (hD : 0 < D) (hW2C : 2 * C < W)
    (hqHalf : D < 2 * q) (hLoss : (D - q) * W < D * C)
    (hy0 : 0 ≤ y0) (hySum : y0 + y1 + y2 = D)
    (hEpsPos : 0 < ε) (hEpsSmall : D * ε < D * C - (D - q) * W) :
    let vCDT_B1 := (y0 + y2) * W - D * C
    let vCDT_B2 := (y0 + y1) * W - D * C
    let vTrue_Buy := (D - q) * W - D * C
    -- (1) Universal CDT buying (sum > 0 forces at least one strictly positive box)
    (0 < vCDT_B1 + vCDT_B2 ∧ (0 < vCDT_B1 ∨ 0 < vCDT_B2)) ∧
    -- (2) Strict expected loss from buying vs 0 for EDT/FDT Refuse
    (vTrue_Buy < 0) ∧
    -- (3) Zero pure ratifiable acts (Refuse beaten by BuyB1; BuyB1 & BuyB2 beaten by Refuse)
    (0 < q * W - D * C ∧ vTrue_Buy < 0) ∧
    -- (4) Sure-loss opt-out Dutch book: paying ε > 0 beats vTrue_Buy, yet loses ε < 0 vs Refuse!
    (vTrue_Buy < -(D * ε) ∧ -(D * ε) < 0) := by
  have hWpos : 0 < W := by
    by_cases h : 0 < W
    · exact h
    · have hmul : 2 * ((D - q) * W) < 2 * (D * C) := by omega
      have hmul2 : D * (2 * C) < D * W := Int.mul_lt_mul_of_pos_left hW2C hD
      have hcomb : (2 * q - D) * W > 0 := by grind
      have hqpos : 0 < 2 * q - D := by omega
      have hnonpos : (2 * q - D) * W ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hSumPos : 0 < ((y0 + y2) * W - D * C) + ((y0 + y1) * W - D * C) := by
    have hy0W : 0 ≤ y0 * W := Int.mul_nonneg hy0 (by omega)
    have hDW : 0 < D * (W - 2 * C) := Int.mul_pos hD (by omega)
    have hid : ((y0 + y2) * W - D * C) + ((y0 + y1) * W - D * C) = D * (W - 2 * C) + y0 * W := by grind
    omega
  have hEither : 0 < (y0 + y2) * W - D * C ∨ 0 < (y0 + y1) * W - D * C := by omega
  have hRefuseUnrat : 0 < q * W - D * C := by
    have h1 : D * W < 2 * (q * W) := by
      have := Int.mul_lt_mul_of_pos_right hqHalf hWpos
      grind
    have h2 : 2 * (D * C) < D * W := by
      have := Int.mul_lt_mul_of_pos_left hW2C hD
      grind
    omega
  have hDeps : 0 < D * ε := Int.mul_pos hD hEpsPos
  refine ⟨⟨hSumPos, hEither⟩, by omega, ⟨hRefuseUnrat, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **Theorem 13 (Parameterized Psychopath Button — Egan 2007 Convex-Hull Unratifiability):**
    With utility `g > 0` (press & not psychopath), `-L < 0` (press & psychopath), `0` (refrain),
    act credence `x ∈ (0, D)`, and conditional credences `p1 = P(Ψ | Press)`, `p0 = P(Ψ | ¬Press)`:
    Under Egan's stipulation `P_prior < g/(g+L) < p1`:
    (1) Naive CDT at initial credence strictly presses;
    (2) EDT strictly refrains;
    (3) `p0 < g/(g+L)` AUTOMATICALLY follows by convexity, so NEITHER pure act is ratifiable! -/
theorem psychopath_button_convex_unratifiability (g L D x p0 p1 : Int)
    (hg : 0 < g) (hL : 0 < L) (hxPos : 0 < x) (hxLt : x < D)
    (hPriorBelow : (x * p1 + (D - x) * p0) * (g + L) < D * D * g)
    (hPressAbove : D * g < p1 * (g + L)) :
    -- (1) Naive CDT presses: V_CDT(Press) > 0
    (0 < D * D * g - (x * p1 + (D - x) * p0) * (g + L)) ∧
    -- (2) EDT refrains: V_EDT(Press) < 0
    (D * g - p1 * (g + L) < 0) ∧
    -- (3) Neither Press nor Refrain is ratifiable: p0 < g/(g+L) < p1!
    (p0 * (g + L) < D * g ∧ D * g < p1 * (g + L)) := by
  have hDxPos : 0 < D - x := by omega
  have h1 : x * (D * g) < x * (p1 * (g + L)) := Int.mul_lt_mul_of_pos_left hPressAbove hxPos
  have h2 : (D - x) * (p0 * (g + L)) < (D - x) * (D * g) := by grind
  have hp0Lt : p0 * (g + L) < D * g := by
    by_cases h : p0 * (g + L) < D * g
    · exact h
    · have hmul : (D - x) * (D * g) ≤ (D - x) * (p0 * (g + L)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  have _ : 0 < g + L := by omega
  refine ⟨by omega, by omega, ⟨hp0Lt, hPressAbove⟩⟩

/-! ## Section 7: Master 4-Theory Pairwise Separation Theorem (Payoff-Derived) -/

/-- Canonical Newcomb payoffs (`M=1000, B=1, D=10, q=9`, `0 = OneBox`, `1 = TwoBox`). -/
def newcombCDTPayoff (p : Int) (a : Fin 2) : Int :=
  if a.val = 0 then p * 1000 else p * 1000 + 10 * 1

def newcombEDTFDTPayoff (a : Fin 2) : Int :=
  if a.val = 0 then 9 * 1000 else (10 - 9) * 1000 + 10 * 1

/-- Canonical Smoking Lesion payoffs (`s=1, c=10, D=10, q1=9, q0=1`, `0 = Smoke`, `1 = Abstain`). -/
def smokingCDTFDTPayoff (pL : Int) (a : Fin 2) : Int :=
  if a.val = 0 then pL * (1 - 10) + (10 - pL) * 1 else pL * (-10)

def smokingEDTPayoff (a : Fin 2) : Int :=
  if a.val = 0 then 9 * (1 - 10) + (10 - 9) * 1 else 1 * (-10)

/-- Canonical Adversarial Offer payoffs (`W=15, C=5, D=4, q=3`, equivalent to `W=3, C=1, q=3/4`
    with opt-out fee `ε = 1`, i.e., `1/5` of box price; `0 = Refuse`, `1 = Buy`). -/
def advOfferCDTBuysAt (y0 y1 y2 : Int) : Prop :=
  0 < (y0 + y2) * 15 - 4 * 5 ∨ 0 < (y0 + y1) * 15 - 4 * 5

def advOfferEDTFDTPayoff (a : Fin 2) : Int :=
  if a.val = 0 then 0 else (4 - 3) * 15 - 4 * 5

/-- Payoff-derived prescription predicate for **CDT** across Games `0` (Newcomb),
    `1` (Smoking Lesion), and `2` (Adversarial Offer). -/
def cdtPrescribes : Fin 3 → Fin 2 → Prop
  | ⟨0, _⟩, a => ∀ p : Int, ∀ b : Fin 2, newcombCDTPayoff p b ≤ newcombCDTPayoff p a
  | ⟨1, _⟩, a => ∀ pL : Int, ∀ b : Fin 2, smokingCDTFDTPayoff pL b ≤ smokingCDTFDTPayoff pL a
  | ⟨2, _⟩, a =>
      (a.val = 1 ∧ ∀ y0 y1 y2 : Int, 0 ≤ y0 → y0 + y1 + y2 = 4 → advOfferCDTBuysAt y0 y1 y2) ∨
      (a.val = 0 ∧ ∃ y0 y1 y2 : Int, 0 ≤ y0 ∧ y0 + y1 + y2 = 4 ∧ ¬ advOfferCDTBuysAt y0 y1 y2)

/-- Payoff-derived prescription predicate for **EDT** across Games `0..2`. -/
def edtPrescribes : Fin 3 → Fin 2 → Prop
  | ⟨0, _⟩, a => ∀ b : Fin 2, newcombEDTFDTPayoff b ≤ newcombEDTFDTPayoff a
  | ⟨1, _⟩, a => ∀ b : Fin 2, smokingEDTPayoff b ≤ smokingEDTPayoff a
  | ⟨2, _⟩, a => ∀ b : Fin 2, advOfferEDTFDTPayoff b ≤ advOfferEDTFDTPayoff a

/-- Payoff-derived pure-ratifiability predicate for **Ratifiable CDT** across Games `0..2`:
    an act `a` is ratifiable iff it remains causally optimal given the conditional belief induced by `a`. -/
def ratifiableCdtPrescribes : Fin 3 → Fin 2 → Prop
  | ⟨0, _⟩, a =>
      let pCond := if a.val = 0 then (9 : Int) else 1
      ∀ b : Fin 2, newcombCDTPayoff pCond b ≤ newcombCDTPayoff pCond a
  | ⟨1, _⟩, a =>
      let pCond := if a.val = 0 then (9 : Int) else 1
      ∀ b : Fin 2, smokingCDTFDTPayoff pCond b ≤ smokingCDTFDTPayoff pCond a
  | ⟨2, _⟩, a =>
      if a.val = 0 then ((3 : Int) * 15 - 4 * 5 ≤ 0) else (0 ≤ ((4 : Int) - 3) * 15 - 4 * 5)

/-- Payoff-derived prescription predicate for **FDT** across Games `0..2`:
    intervenes on the decision algorithm's output (matching `newcombEDTFDTPayoff` in Newcomb,
    `smokingCDTFDTPayoff` on the causally/logically exogenous lesion, and `advOfferEDTFDTPayoff`
    on Adversarial Offer). -/
def fdtPrescribes : Fin 3 → Fin 2 → Prop
  | ⟨0, _⟩, a => ∀ b : Fin 2, newcombEDTFDTPayoff b ≤ newcombEDTFDTPayoff a
  | ⟨1, _⟩, a => ∀ pL : Int, ∀ b : Fin 2, smokingCDTFDTPayoff pL b ≤ smokingCDTFDTPayoff pL a
  | ⟨2, _⟩, a => ∀ b : Fin 2, advOfferEDTFDTPayoff b ≤ advOfferEDTFDTPayoff a

/-- **Theorem 14 (Master 6-Pair Separation Theorem — Derived Directly from Theorems 9, 10, and 12):**
    Calling `newcomb_cdt_vs_edt_fdt_exact` (Thm 9), `smoking_lesion_edt_dominance_violation` (Thm 10),
    and `adversarial_offer_cdt_universal_money_pump` (Thm 12) directly certifies:
    (1) On Newcomb (`0`): CDT & Ratifiable-CDT prescribe `TwoBox (1)`, while EDT & FDT prescribe `OneBox (0)` (and reject `TwoBox`).
    (2) On Smoking Lesion (`1`): CDT, Ratifiable-CDT, & FDT prescribe `Smoke (0)`, while EDT prescribes `Abstain (1)` (and rejects `Smoke`).
    (3) On Adversarial Offer (`2`): CDT universally prescribes `Buy (1)`, EDT & FDT prescribe `Refuse (0)`, and Ratifiable-CDT has ZERO pure solutions (`∀ a, ¬ratifiableCdtPrescribes 2 a`).
    (4) All `C(4, 2) = 6` pairs among `{CDT, EDT, Pure-Ratifiable-CDT, FDT}` are strictly distinct! -/
theorem four_theory_pairwise_separation :
    -- (1) Game 0 (Newcomb): derived from Theorem 9
    (cdtPrescribes 0 1 ∧ ratifiableCdtPrescribes 0 1 ∧ edtPrescribes 0 0 ∧ fdtPrescribes 0 0 ∧
     ¬ edtPrescribes 0 1 ∧ ¬ fdtPrescribes 0 1) ∧
    -- (2) Game 1 (Smoking Lesion): derived from Theorem 10
    (cdtPrescribes 1 0 ∧ ratifiableCdtPrescribes 1 0 ∧ fdtPrescribes 1 0 ∧ edtPrescribes 1 1 ∧
     ¬ edtPrescribes 1 0) ∧
    -- (3) Game 2 (Adversarial Offer): derived from Theorem 12
    (cdtPrescribes 2 1 ∧ edtPrescribes 2 0 ∧ fdtPrescribes 2 0 ∧
     ∀ a : Fin 2, ¬ ratifiableCdtPrescribes 2 a) ∧
    -- (4) All 6 pairwise inequalities between the payoff-derived theory predicates:
    cdtPrescribes ≠ edtPrescribes ∧
    cdtPrescribes ≠ ratifiableCdtPrescribes ∧
    cdtPrescribes ≠ fdtPrescribes ∧
    edtPrescribes ≠ ratifiableCdtPrescribes ∧
    edtPrescribes ≠ fdtPrescribes ∧
    ratifiableCdtPrescribes ≠ fdtPrescribes := by
  -- Derive Game 0 (Newcomb) directly from Theorem 9!
  have hNewcombCdt : cdtPrescribes 0 1 := by
    intro p b
    have hThm9 := newcomb_cdt_vs_edt_fdt_exact 1000 1 10 9 p (by decide) (by decide)
    have hLt := hThm9.1.2
    match b with
    | ⟨0, _⟩ => simp only [newcombCDTPayoff]; omega
    | ⟨1, _⟩ => simp only [newcombCDTPayoff]; omega
  have hNewcombRat : ratifiableCdtPrescribes 0 1 := by
    intro b
    have hThm9 := newcomb_cdt_vs_edt_fdt_exact 1000 1 10 9 1 (by decide) (by decide)
    have hRat := hThm9.2.1.2
    match b with
    | ⟨0, _⟩ => simp only [newcombCDTPayoff]; omega
    | ⟨1, _⟩ => simp only [newcombCDTPayoff]; omega
  have hNewcombEdtLt : newcombEDTFDTPayoff 1 < newcombEDTFDTPayoff 0 := by
    have hThm9 := newcomb_cdt_vs_edt_fdt_exact 1000 1 10 9 0 (by decide) (by decide)
    have hIff := hThm9.2.2.1
    have hCond : (2 * (9 : Int) - 10) * 1000 > 10 * 1 := by decide
    have hGt := hIff.mpr hCond
    simp only [newcombEDTFDTPayoff]; omega
  have hNewcombEdt0 : edtPrescribes 0 0 := by
    intro b
    match b with
    | ⟨0, _⟩ => exact Int.le_refl _
    | ⟨1, _⟩ => exact Int.le_of_lt hNewcombEdtLt
  have hNewcombNotEdt1 : ¬ edtPrescribes 0 1 := by
    intro h; have hle := h 0; omega
  have hNewcombFdt0 : fdtPrescribes 0 0 := hNewcombEdt0
  have hNewcombNotFdt1 : ¬ fdtPrescribes 0 1 := hNewcombNotEdt1
  -- Derive Game 1 (Smoking Lesion) directly from Theorem 10!
  have hSmokeCdt : cdtPrescribes 1 0 := by
    intro pL b
    have hThm10 := smoking_lesion_edt_dominance_violation 1 10 10 9 1 pL (by decide) (by decide)
    have hLt := hThm10.2.1.2
    match b with
    | ⟨0, _⟩ => simp only [smokingCDTFDTPayoff]; omega
    | ⟨1, _⟩ => simp only [smokingCDTFDTPayoff]; omega
  have hSmokeFdt : fdtPrescribes 1 0 := hSmokeCdt
  have hSmokeRat : ratifiableCdtPrescribes 1 0 := fun b => hSmokeCdt 9 b
  have hSmokeEdtLt : smokingEDTPayoff 0 < smokingEDTPayoff 1 := by
    have hThm10 := smoking_lesion_edt_dominance_violation 1 10 10 9 1 0 (by decide) (by decide)
    have hIff := hThm10.2.2
    have hCond : ((9 : Int) - 1) * 10 > 10 * 1 := by decide
    have hLt := hIff.mpr hCond
    simp only [smokingEDTPayoff]; omega
  have hSmokeEdt1 : edtPrescribes 1 1 := by
    intro b
    match b with
    | ⟨0, _⟩ => exact Int.le_of_lt hSmokeEdtLt
    | ⟨1, _⟩ => exact Int.le_refl _
  have hSmokeNotEdt0 : ¬ edtPrescribes 1 0 := by
    intro h; have hle := h 1; omega
  -- Derive Game 2 (Adversarial Offer) directly from Theorem 12!
  have hAdvCdt : cdtPrescribes 2 1 := by
    left
    refine ⟨rfl, fun y0 y1 y2 hy0 hySum => ?_⟩
    have hThm12 := adversarial_offer_cdt_universal_money_pump 15 5 4 3 y0 y1 y2 1
      (by decide) (by decide) (by decide) (by decide) hy0 hySum (by decide) (by decide)
    exact hThm12.1.2
  have hAdvLoss : advOfferEDTFDTPayoff 1 < advOfferEDTFDTPayoff 0 := by
    have hThm12 := adversarial_offer_cdt_universal_money_pump 15 5 4 3 4 0 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL := hThm12.2.1
    simp only [advOfferEDTFDTPayoff]; omega
  have hAdvEdt0 : edtPrescribes 2 0 := by
    intro b
    match b with
    | ⟨0, _⟩ => exact Int.le_refl _
    | ⟨1, _⟩ => exact Int.le_of_lt hAdvLoss
  have hAdvFdt0 : fdtPrescribes 2 0 := hAdvEdt0
  have hAdvNoRat : ∀ a : Fin 2, ¬ ratifiableCdtPrescribes 2 a := by
    have hThm12 := adversarial_offer_cdt_universal_money_pump 15 5 4 3 4 0 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hRefuseUnrat : 0 < (3 : Int) * 15 - 4 * 5 := hThm12.2.2.1.1
    have hBuyUnrat : ((4 : Int) - 3) * 15 - 4 * 5 < 0 := hThm12.2.2.1.2
    intro a
    match a with
    | ⟨0, _⟩ => intro h; change (3 : Int) * 15 - 4 * 5 ≤ 0 at h; omega
    | ⟨1, _⟩ => intro h; change 0 ≤ ((4 : Int) - 3) * 15 - 4 * 5 at h; omega
  refine ⟨⟨hNewcombCdt, hNewcombRat, hNewcombEdt0, hNewcombFdt0, hNewcombNotEdt1, hNewcombNotFdt1⟩,
          ⟨hSmokeCdt, hSmokeRat, hSmokeFdt, hSmokeEdt1, hSmokeNotEdt0⟩,
          ⟨hAdvCdt, hAdvEdt0, hAdvFdt0, hAdvNoRat⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- CDT ≠ EDT (separated on Newcomb Game 0, act 1)
    intro h; exact hNewcombNotEdt1 (congrFun (congrFun h 0) 1 ▸ hNewcombCdt)
  · -- CDT ≠ Ratifiable-CDT (separated on Adversarial Offer Game 2, act 1)
    intro h; exact hAdvNoRat 1 (congrFun (congrFun h 2) 1 ▸ hAdvCdt)
  · -- CDT ≠ FDT (separated on Newcomb Game 0, act 1)
    intro h; exact hNewcombNotFdt1 (congrFun (congrFun h 0) 1 ▸ hNewcombCdt)
  · -- EDT ≠ Ratifiable-CDT (separated on Newcomb Game 0, act 1)
    intro h; exact hNewcombNotEdt1 ((congrFun (congrFun h 0) 1).symm ▸ hNewcombRat)
  · -- EDT ≠ FDT (separated on Smoking Lesion Game 1, act 0)
    intro h; exact hSmokeNotEdt0 ((congrFun (congrFun h 1) 0).symm ▸ hSmokeFdt)
  · -- Ratifiable-CDT ≠ FDT (separated on Newcomb Game 0, act 1)
    intro h; exact hNewcombNotFdt1 (congrFun (congrFun h 0) 1 ▸ hNewcombRat)

/-! ## Section 8: Mandatory `#print axioms` Audit for Every Main Theorem -/

#print axioms m_matrix_farkas_implies_nonneg_voi
#print axioms shrinkage_implies_nonneg_voi
#print axioms certain_learning_m_matrix_forces_bayes
#print axioms certain_learning_non_bayesian_two_act_neg_voi
#print axioms binary_partition_m_matrix_collapses_to_shrinkage
#print axioms farkas_primal_strict_maximizer_perturbation
#print axioms non_shrinkage_partition_rule_universal_nonneg_voi
#print axioms two_act_vs_three_act_strict_separation
#print axioms good_converse_controls_and_boundary_failures
#print axioms newcomb_cdt_vs_edt_fdt_exact
#print axioms smoking_lesion_edt_dominance_violation
#print axioms death_in_damascus_unratifiability_and_equilibrium
#print axioms adversarial_offer_cdt_universal_money_pump
#print axioms psychopath_button_convex_unratifiability
#print axioms four_theory_pairwise_separation

end GoodConverseDecision
