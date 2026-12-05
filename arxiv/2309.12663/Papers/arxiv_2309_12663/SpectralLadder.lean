module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Aryampilly, Muthukumar Balasundaram,
   Aamir Rashid, "Quantization of Length in Spaces with Position-Dependent Noncommutativity",
   arXiv:2309.12663 (v1), https://arxiv.org/abs/2309.12663, DOI:
   https://doi.org/10.1142/S021988782450244X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Papers.arxiv_2309_12663.ThreeDimLadders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Ladder and Eigenvalues of the 3D Length-Square Operator

Formalizes Section 4 of Aryampilly, Balasundaram, and Rashid (2023),
*Quantization of Length in Spaces with Position-Dependent Noncommutativity* (`arXiv:2309.12663v1`).

## Main declarations

* `Papers.arxiv_2309_12663.gLadder`, `Papers.arxiv_2309_12663.h1SqDiff`,
  `Papers.arxiv_2309_12663.h2SqDiff`, `Papers.arxiv_2309_12663.gGroundFormula`,
  `Papers.arxiv_2309_12663.lengthSqEigval`:
  closed-form ladder coefficients, ground-state $\hat{b}$-eigenvalue, and $\hat{L}^2$ eigenvalues.
* `Papers.arxiv_2309_12663.lengthSqEigval_nonneg`: unconditional nonnegativity of
  `lengthSqEigval` for $B \ne 0$ and $\bar{n} \le n \le \tilde{n}$.
* `Papers.arxiv_2309_12663.lengthSqEigval_ground_lt_base_iff`,
  `Papers.arxiv_2309_12663.lengthSqEigval_ground_ge_base_of_le`,
  `Papers.arxiv_2309_12663.lengthSqEigval_ground_ge_base_of_sharp`:
  comparison of the ground-state eigenvalue with $3\theta^2/B^2$ and the sharp threshold
  $\theta / B^2 \le \sqrt{3}/4$.
* `Papers.arxiv_2309_12663.exists_groundState_of_theta_pos`,
  `Papers.arxiv_2309_12663.exists_groundState_of_B_ne_zero`,
  `Papers.arxiv_2309_12663.exists_topState_of_B_ne_zero`:
  constructive termination of downward and upward ladder chains.
* `Papers.arxiv_2309_12663.norm_sq_h2_eq_norm_sq_h1_add`,
  `Papers.arxiv_2309_12663.h2_eq_star_h1_succ`,
  `Papers.arxiv_2309_12663.g_eq_gLadder`,
  `Papers.arxiv_2309_12663.norm_sq_h1_h2_eq_diffs`,
  `Papers.arxiv_2309_12663.lengthSq3_state_eq`:
  operator derivations of Eqs. `(h1)`–`(len-sq-final)` on normalized eigenstates.

## Source correspondence

* Equations `(h1)` through `(ntilde-nbar)` of
  `Quantization_of_length.tex`.

## Formalization Notes

* Section 4 lines 423–425 claim that $\hat{L}^2 \ge 0$ forces $\theta / B^2 \le 1/(4\sqrt{3})$ and
  that the minimum eigenvalue of $\hat{L}^2$ is always $3\theta^2/B^2$; see
  `Papers.arxiv_2309_12663.Errata` for the counterexample at $\theta = B = 1, m = 1$ and the
  sharp threshold $\theta / B^2 \le \sqrt{3}/4$.
-/

public section

namespace Papers.arxiv_2309_12663

section ScalarSpectralFormulas

/-- Shifted $\hat{b}$-eigenvalue sequence $g(\bar{n} + p) = g(\bar{n}) - p \sqrt{3} B$
(Eqs. `(g(n+m))` and `(g(n)-2)`). -/
noncomputable def gLadder (g0 B : ℝ) (p : ℤ) : ℝ :=
  g0 - (p : ℝ) * √3 * B

lemma gLadder_def (g0 B : ℝ) (p : ℤ) : gLadder g0 B p = g0 - (p : ℝ) * √3 * B := by
  unfold gLadder; rfl

@[simp]
lemma gLadder_zero (g0 B : ℝ) : gLadder g0 B 0 = g0 := by
  simp [gLadder_def]

/-- Squared lowering norm coefficient $|h_1(\bar{n} + m)|^2$ for $m \in \mathbb{N}$
(Eq. `(h1(n+m))`). -/
noncomputable def h1SqFormula (θ B g0 : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * (3 * √3 * θ + √3 * B * (g0 - (((m : ℝ) - 1) / 2) * √3 * B))

lemma h1SqFormula_def (θ B g0 : ℝ) (m : ℕ) :
    h1SqFormula θ B g0 m =
      (m : ℝ) * (3 * √3 * θ + √3 * B * (g0 - (((m : ℝ) - 1) / 2) * √3 * B)) := by
  unfold h1SqFormula; rfl

@[simp]
lemma h1SqFormula_zero (θ B g0 : ℝ) : h1SqFormula θ B g0 0 = 0 := by
  simp [h1SqFormula_def]

lemma h1SqFormula_one (θ B g0 : ℝ) : h1SqFormula θ B g0 1 = 3 * √3 * θ + √3 * B * g0 := by
  simp [h1SqFormula_def]

lemma h1SqFormula_two (θ B g0 : ℝ) :
    h1SqFormula θ B g0 2 = 2 * (3 * √3 * θ + √3 * B * g0) - 3 * B ^ 2 := by
  rw [h1SqFormula_def]
  push_cast
  have hsq : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  nlinarith [hsq]

lemma h1SqFormula_succ (θ B g0 : ℝ) (m : ℕ) :
    h1SqFormula θ B g0 (m + 1) =
      h1SqFormula θ B g0 m + 3 * √3 * θ + √3 * B * gLadder g0 B m := by
  rw [h1SqFormula_def, h1SqFormula_def, gLadder_def]
  push_cast
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- Squared lowering norm coefficient $|h_1(n)|^2$ expressed via $n$ and $\bar{n}$
(Eq. `(h1(n))`). -/
noncomputable def h1SqDiff (θ B g0 : ℝ) (n nBar : ℤ) : ℝ :=
  ((n - nBar : ℤ) : ℝ) *
    (3 * √3 * θ + √3 * B * (g0 - ((((n - nBar : ℤ) : ℝ) - 1) / 2) * √3 * B))

lemma h1SqDiff_def (θ B g0 : ℝ) (n nBar : ℤ) :
    h1SqDiff θ B g0 n nBar =
      ((n - nBar : ℤ) : ℝ) *
        (3 * √3 * θ + √3 * B * (g0 - ((((n - nBar : ℤ) : ℝ) - 1) / 2) * √3 * B)) := by
  unfold h1SqDiff; rfl

@[simp]
lemma h1SqDiff_self (θ B g0 : ℝ) (nBar : ℤ) : h1SqDiff θ B g0 nBar nBar = 0 := by
  simp [h1SqDiff_def]

lemma h1SqDiff_of_add_nat (θ B g0 : ℝ) (nBar : ℤ) (m : ℕ) :
    h1SqDiff θ B g0 (nBar + m) nBar = h1SqFormula θ B g0 m := by
  simp [h1SqDiff_def, h1SqFormula_def]

/-- Squared raising norm coefficient $|h_2(n)|^2$ expressed via $n$ and $\bar{n}$
(Eq. `(h2(n))`). -/
noncomputable def h2SqDiff (θ B g0 : ℝ) (n nBar : ℤ) : ℝ :=
  ((n - nBar + 1 : ℤ) : ℝ) *
    (3 * √3 * θ + √3 * B * (g0 - (((n - nBar : ℤ) : ℝ) / 2) * √3 * B))

lemma h2SqDiff_def (θ B g0 : ℝ) (n nBar : ℤ) :
    h2SqDiff θ B g0 n nBar =
      ((n - nBar + 1 : ℤ) : ℝ) *
        (3 * √3 * θ + √3 * B * (g0 - (((n - nBar : ℤ) : ℝ) / 2) * √3 * B)) := by
  unfold h2SqDiff; rfl

lemma h2SqDiff_eq_h1SqDiff_add_one (θ B g0 : ℝ) (n nBar : ℤ) :
    h2SqDiff θ B g0 n nBar = h1SqDiff θ B g0 (n + 1) nBar := by
  rw [h2SqDiff_def, h1SqDiff_def]
  push_cast
  ring

lemma h2SqDiff_eq_h1SqDiff_step (θ B g0 : ℝ) (n nBar : ℤ) :
    h2SqDiff θ B g0 n nBar =
      h1SqDiff θ B g0 n nBar + 3 * √3 * θ + √3 * B * gLadder g0 B (n - nBar) := by
  rw [h2SqDiff_def, h1SqDiff_def, gLadder_def]
  push_cast
  have hsq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- Ground-state $\hat{b}$-eigenvalue formula
$g(\bar{n}) = \frac{\tilde{n} - \bar{n}}{2}\sqrt{3} B - \frac{3\theta}{B}$
(Eq. `(g(n-bar))`). -/
noncomputable def gGroundFormula (θ B : ℝ) (nTilde nBar : ℤ) : ℝ :=
  ((nTilde - nBar : ℤ) : ℝ) / 2 * √3 * B - 3 * θ / B

lemma gGroundFormula_def (θ B : ℝ) (nTilde nBar : ℤ) :
    gGroundFormula θ B nTilde nBar = ((nTilde - nBar : ℤ) : ℝ) / 2 * √3 * B - 3 * θ / B := by
  unfold gGroundFormula; rfl

/-- Characterization of $g(\bar{n})$ from the top-state vanishing condition $|h_2(\tilde{n})|^2 = 0$
when $\tilde{n} \ge \bar{n}$ and $B \ne 0$ (Eq. `(g(n-bar))`). -/
theorem h2SqDiff_eq_zero_iff_gGround {θ B g0 : ℝ} (hB : B ≠ 0) {nTilde nBar : ℤ}
    (hle : nBar ≤ nTilde) :
    h2SqDiff θ B g0 nTilde nBar = 0 ↔ g0 = gGroundFormula θ B nTilde nBar := by
  rw [h2SqDiff_def, gGroundFormula_def]
  have hpos : (0 : ℝ) < ((nTilde - nBar + 1 : ℤ) : ℝ) := by
    have h1 : (0 : ℤ) < nTilde - nBar + 1 := by omega
    exact_mod_cast h1
  have hsq : √3 ≠ 0 := by positivity
  rw [mul_eq_zero]
  constructor
  · intro h
    rcases h with h0 | h1
    · linarith
    · have hfac : √3 * (3 * θ + B * (g0 - ((nTilde - nBar : ℤ) : ℝ) / 2 * √3 * B)) = 0 := by
        calc
          √3 * (3 * θ + B * (g0 - ((nTilde - nBar : ℤ) : ℝ) / 2 * √3 * B))
              = 3 * √3 * θ + √3 * B * (g0 - ((nTilde - nBar : ℤ) : ℝ) / 2 * √3 * B) := by ring
          _ = 0 := h1
      have h2 := (mul_eq_zero.mp hfac).resolve_left hsq
      field_simp at h2 ⊢
      linarith
  · intro hg
    right
    rw [hg]
    field_simp
    ring

/-- Closed form of $|h_1(n)|^2$ upon substituting `gGroundFormula θ B nTilde nBar`. -/
theorem h1SqDiff_of_gGround {θ B : ℝ} (hB : B ≠ 0) (nTilde nBar n : ℤ) :
    h1SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar =
      ((n - nBar : ℤ) : ℝ) * ((nTilde - n + 1 : ℤ) : ℝ) * (3 * B ^ 2 / 2) := by
  rw [h1SqDiff_def, gGroundFormula_def]
  push_cast
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [h3]
  ring

/-- Closed form of $|h_2(n)|^2$ upon substituting `gGroundFormula θ B nTilde nBar`. -/
theorem h2SqDiff_of_gGround {θ B : ℝ} (hB : B ≠ 0) (nTilde nBar n : ℤ) :
    h2SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar =
      ((n - nBar + 1 : ℤ) : ℝ) * ((nTilde - n : ℤ) : ℝ) * (3 * B ^ 2 / 2) := by
  rw [h2SqDiff_def, gGroundFormula_def]
  push_cast
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [h3]
  ring

theorem h1SqDiff_nonneg_of_gGround {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar n : ℤ}
    (hn1 : nBar ≤ n) (hn2 : n ≤ nTilde) :
    0 ≤ h1SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar := by
  rw [h1SqDiff_of_gGround hB]
  have ha : (0 : ℝ) ≤ ((n - nBar : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n - nBar)
  have hb : (0 : ℝ) ≤ ((nTilde - n + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ nTilde - n + 1)
  positivity

theorem h2SqDiff_nonneg_of_gGround {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar n : ℤ}
    (hn1 : nBar ≤ n) (hn2 : n ≤ nTilde) :
    0 ≤ h2SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar := by
  rw [h2SqDiff_of_gGround hB]
  have ha : (0 : ℝ) ≤ ((n - nBar + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) ≤ n - nBar + 1)
  have hb : (0 : ℝ) ≤ ((nTilde - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ nTilde - n)
  positivity

/-- Nonnegativity of $|h_2(n)|^2$ enforces $n \le \tilde{n}$ when $B \ne 0$ and $n \ge \bar{n}$
(cf. line 374 of the source). -/
theorem h2SqDiff_nonneg_imp_le {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar n : ℤ}
    (hn : nBar ≤ n) (hnonneg : 0 ≤ h2SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar) :
    n ≤ nTilde := by
  rw [h2SqDiff_of_gGround hB] at hnonneg
  have ha : (0 : ℝ) < ((n - nBar + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < n - nBar + 1)
  have hb : (0 : ℝ) < 3 * B ^ 2 / 2 := by positivity
  have hc : (0 : ℝ) ≤ ((nTilde - n : ℤ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hneg : ((n - nBar + 1 : ℤ) : ℝ) * ((nTilde - n : ℤ) : ℝ) * (3 * B ^ 2 / 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hlt) hb
    linarith
  have hzc : (0 : ℤ) ≤ nTilde - n := by exact_mod_cast hc
  omega

/-- Intermediate eigenvalue expression of $\hat{L}^2$ in terms of $g(\bar{n})$ (Eq. `(lensq-op3)`).
-/
noncomputable def lengthSqEigvalAux (θ B g0 : ℝ) (n nBar : ℤ) : ℝ :=
  (1 / 3) * (((2 * (n - nBar : ℤ) + 1 : ℤ) : ℝ) * 3 * √3 * θ + √3 * B * g0 + g0 ^ 2)

lemma lengthSqEigvalAux_def (θ B g0 : ℝ) (n nBar : ℤ) :
    lengthSqEigvalAux θ B g0 n nBar =
      (1 / 3) * (((2 * (n - nBar : ℤ) + 1 : ℤ) : ℝ) * 3 * √3 * θ + √3 * B * g0 + g0 ^ 2) := by
  unfold lengthSqEigvalAux; rfl

/-- Derivation of Eq. `(lensq-op3)` from Eq. `(lensq-op2)`. -/
theorem lengthSqEigvalAux_eq (θ B g0 : ℝ) (n nBar : ℤ) :
    (1 / 3) * (2 * h1SqDiff θ B g0 n nBar + 3 * √3 * θ + √3 * B * gLadder g0 B (n - nBar) +
        (gLadder g0 B (n - nBar)) ^ 2) =
      lengthSqEigvalAux θ B g0 n nBar := by
  rw [h1SqDiff_def, gLadder_def, lengthSqEigvalAux_def]
  push_cast
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

/-- Closed-form eigenvalue of $\hat{L}^2$ on $|\tilde{n}, \bar{n}, n\rangle$:
$(2n - \tilde{n} - \bar{n})\sqrt{3}\theta + \frac{B^2}{4}(\tilde{n}-\bar{n})(\tilde{n}-\bar{n}+2)
  + \frac{3\theta^2}{B^2}$ (Eq. `(len-sq-final)`). -/
noncomputable def lengthSqEigval (θ B : ℝ) (nTilde nBar n : ℤ) : ℝ :=
  ((2 * n - nTilde - nBar : ℤ) : ℝ) * √3 * θ +
    (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) * ((nTilde - nBar + 2 : ℤ) : ℝ) +
    3 * θ ^ 2 / B ^ 2

lemma lengthSqEigval_def (θ B : ℝ) (nTilde nBar n : ℤ) :
    lengthSqEigval θ B nTilde nBar n =
      ((2 * n - nTilde - nBar : ℤ) : ℝ) * √3 * θ +
        (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) * ((nTilde - nBar + 2 : ℤ) : ℝ) +
        3 * θ ^ 2 / B ^ 2 := by
  unfold lengthSqEigval; rfl

/-- Substituting `gGroundFormula` into `lengthSqEigvalAux` gives `lengthSqEigval`
(Eq. `(len-sq-final)` from Eq. `(lensq-op3)`). -/
theorem lengthSqEigvalAux_of_gGround {θ B : ℝ} (hB : B ≠ 0) (nTilde nBar n : ℤ) :
    lengthSqEigvalAux θ B (gGroundFormula θ B nTilde nBar) n nBar =
      lengthSqEigval θ B nTilde nBar n := by
  rw [lengthSqEigvalAux_def, gGroundFormula_def, lengthSqEigval_def]
  push_cast
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [h3]
  ring

/-- Sum-of-squares decomposition:
$\mathrm{lengthSqEigval} = \frac{1}{3}(|h_1(n)|^2 + |h_2(n)|^2 + g(n)^2)$. -/
theorem lengthSqEigval_eq_sum_squares {θ B : ℝ} (hB : B ≠ 0) (nTilde nBar n : ℤ) :
    lengthSqEigval θ B nTilde nBar n =
      (1 / 3) * (h1SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar +
        h2SqDiff θ B (gGroundFormula θ B nTilde nBar) n nBar +
        (gLadder (gGroundFormula θ B nTilde nBar) B (n - nBar)) ^ 2) := by
  rw [← lengthSqEigvalAux_of_gGround hB, ← lengthSqEigvalAux_eq, h2SqDiff_eq_h1SqDiff_step]
  ring

/-- Unconditional nonnegativity of `lengthSqEigval` whenever $B \ne 0$ and
$\bar{n} \le n \le \tilde{n}$ (for arbitrary real $\theta$). -/
theorem lengthSqEigval_nonneg {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar n : ℤ}
    (hn1 : nBar ≤ n) (hn2 : n ≤ nTilde) :
    0 ≤ lengthSqEigval θ B nTilde nBar n := by
  rw [lengthSqEigval_eq_sum_squares hB]
  have hh1 := @h1SqDiff_nonneg_of_gGround θ B hB nTilde nBar n hn1 hn2
  have hh2 := @h2SqDiff_nonneg_of_gGround θ B hB nTilde nBar n hn1 hn2
  have hsq : 0 ≤ (gLadder (gGroundFormula θ B nTilde nBar) B (n - nBar)) ^ 2 := sq_nonneg _
  linarith

/-- At $\theta = 0$, Eq. `(len-sq-final)` reduces to $B^2 l (l + 1)$ with
$l = (\tilde{n} - \bar{n}) / 2$ (line 403 of the source). -/
theorem lengthSqEigval_theta_zero (B : ℝ) (nTilde nBar n : ℤ) :
    lengthSqEigval 0 B nTilde nBar n =
      B ^ 2 * (((nTilde - nBar : ℤ) : ℝ) / 2) * ((((nTilde - nBar : ℤ) : ℝ) / 2) + 1) := by
  rw [lengthSqEigval_def]
  push_cast
  ring

/-- For $\theta \ge 0$, the minimum over $n \ge \bar{n}$ occurs at $n = \bar{n}$
(Eq. `(len-sq-final2)`). -/
theorem lengthSqEigval_min_over_n {θ : ℝ} (hθ : 0 ≤ θ) (B : ℝ) (nTilde : ℤ)
    {nBar n : ℤ} (hn : nBar ≤ n) :
    lengthSqEigval θ B nTilde nBar nBar ≤ lengthSqEigval θ B nTilde nBar n := by
  rw [lengthSqEigval_def, lengthSqEigval_def]
  have h1 : (nBar : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 ≤ √3 * θ := mul_nonneg (Real.sqrt_nonneg 3) hθ
  push_cast
  nlinarith [h1, h2]

theorem lengthSqEigval_ground_self (θ B : ℝ) (nBar : ℤ) :
    lengthSqEigval θ B nBar nBar nBar = 3 * θ ^ 2 / B ^ 2 := by
  rw [lengthSqEigval_def]
  push_cast
  ring

/-- Ground-state eigenvalue is strictly below $3\theta^2/B^2$ iff
$0 < \tilde{n} - \bar{n} < \frac{4\sqrt{3}\theta}{B^2} - 2$ (Eq. `(ntilde-nbar)`). -/
theorem lengthSqEigval_ground_lt_base_iff {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar : ℤ}
    (hle : nBar ≤ nTilde) :
    lengthSqEigval θ B nTilde nBar nBar < 3 * θ ^ 2 / B ^ 2 ↔
      nBar < nTilde ∧ (nTilde : ℝ) < (nBar : ℝ) + (4 * √3 * θ / B ^ 2 - 2) := by
  rw [lengthSqEigval_def]
  have hdiff :
      ((2 * nBar - nTilde - nBar : ℤ) : ℝ) * √3 * θ +
          (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) * ((nTilde - nBar + 2 : ℤ) : ℝ) +
          3 * θ ^ 2 / B ^ 2 - 3 * θ ^ 2 / B ^ 2 =
        (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) *
          (((nTilde - nBar : ℤ) : ℝ) - (4 * √3 * θ / B ^ 2 - 2)) := by
    push_cast
    field_simp
    ring
  have hBpos : 0 < B ^ 2 / 4 := by positivity
  rw [← sub_lt_zero, hdiff]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hm : (0 : ℝ) < ((nTilde - nBar : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) < nTilde - nBar)
    have hp : 0 < (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) := mul_pos hBpos hm
    rw [mul_neg_iff]
    constructor
    · intro h
      rcases h with ⟨_, hlt2⟩ | ⟨hneg, _⟩
      · refine ⟨hlt, ?_⟩
        push_cast at hlt2
        linarith
      · linarith
    · intro ⟨_, hlt2⟩
      left
      refine ⟨hp, ?_⟩
      push_cast
      linarith

/-- Line 421 sufficiency condition: if $\theta / B^2 \le 1 / (2\sqrt{3})$ and
$\bar{n} \le \tilde{n}$, then $3\theta^2/B^2 \le \hat{L}^2_{\min}$. -/
theorem lengthSqEigval_ground_ge_base_of_le {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar : ℤ}
    (hle : nBar ≤ nTilde) (hcond : θ / B ^ 2 ≤ 1 / (2 * √3)) :
    3 * θ ^ 2 / B ^ 2 ≤ lengthSqEigval θ B nTilde nBar nBar := by
  by_contra hlt
  push Not at hlt
  have ⟨hlt1, hlt2⟩ := (lengthSqEigval_ground_lt_base_iff hB hle).mp hlt
  have h1 : (nBar : ℝ) + 1 ≤ (nTilde : ℝ) := by exact_mod_cast hlt1
  have hsqrtpos : (0 : ℝ) < √3 := by positivity
  have hmul : 4 * √3 * θ / B ^ 2 ≤ 4 * √3 * (1 / (2 * √3)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcond (by positivity)
  have hcancel : 4 * √3 * (1 / (2 * √3)) = 2 := by
    field_simp
    norm_num
  linarith

/-- Sharp integer threshold: since $\tilde{n} - \bar{n} \ge 1$ whenever $\tilde{n} > \bar{n}$,
$\theta / B^2 \le \sqrt{3}/4$ already ensures $3\theta^2/B^2 \le \hat{L}^2_{\min}$. -/
theorem lengthSqEigval_ground_ge_base_of_sharp {θ B : ℝ} (hB : B ≠ 0) {nTilde nBar : ℤ}
    (hle : nBar ≤ nTilde) (hcond : θ / B ^ 2 ≤ √3 / 4) :
    3 * θ ^ 2 / B ^ 2 ≤ lengthSqEigval θ B nTilde nBar nBar := by
  by_contra hlt
  push Not at hlt
  have ⟨hlt1, hlt2⟩ := (lengthSqEigval_ground_lt_base_iff hB hle).mp hlt
  have h1 : (nBar : ℝ) + 1 ≤ (nTilde : ℝ) := by exact_mod_cast hlt1
  have h3sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hmul : 4 * √3 * θ / B ^ 2 ≤ 4 * √3 * (√3 / 4) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcond (by positivity)
  have hcancel : 4 * √3 * (√3 / 4) = 3 := by
    calc
      4 * √3 * (√3 / 4) = √3 ^ 2 := by ring
      _ = 3 := h3sq
  linarith

end ScalarSpectralFormulas

section InnerProductOperators

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Adjoint relation $\langle \hat{a}_- u, v \rangle = \langle u, \hat{a}_+ v \rangle$ for
symmetric coordinate operators `x : Fin 3 → Module.End ℂ H`. -/
theorem inner_aMinusOp {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) (u v : H) :
    ⟪aMinusOp δ₁ x u, v⟫_ℂ = ⟪u, aPlusOp δ₁ x v⟫_ℂ := by
  rw [aMinusOp_def, aPlusOp_def]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alphaPlusVec_apply, hx i u v]

/-- Adjoint relation $\langle \hat{a}_+ u, v \rangle = \langle u, \hat{a}_- v \rangle$. -/
theorem inner_aPlusOp {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) (u v : H) :
    ⟪aPlusOp δ₁ x u, v⟫_ℂ = ⟪u, aMinusOp δ₁ x v⟫_ℂ := by
  rw [← inner_conj_symm (aPlusOp δ₁ x u) v, ← inner_aMinusOp hx δ₁ v u, inner_conj_symm]

/-- Symmetry of $\hat{b}$ on `H`. -/
theorem isSymmetric_bOp {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric) :
    (bOp x).IsSymmetric := by
  rw [bOp_def]
  exact ((hx 0).sub (hx 1)).add (hx 2)

/-- Symmetry of $\hat{L}^2$ on `H`. -/
theorem isSymmetric_lengthSq3 {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric) :
    (lengthSq3 x).IsSymmetric := by
  rw [lengthSq3_def]
  refine LinearMap.isSymmetric_sum Finset.univ fun i _ ↦ ?_
  intro u v
  change ⟪x i (x i u), v⟫_ℂ = ⟪u, x i (x i v)⟫_ℂ
  rw [hx i (x i u) v, hx i u (x i v)]

/-- Symmetry of the number operator $\hat{a}_+ \hat{a}_-$ on `H`. -/
theorem isSymmetric_numberOp {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) : (aPlusOp δ₁ x * aMinusOp δ₁ x).IsSymmetric := by
  intro u v
  change ⟪aPlusOp δ₁ x (aMinusOp δ₁ x u), v⟫_ℂ = ⟪u, aPlusOp δ₁ x (aMinusOp δ₁ x v)⟫_ℂ
  rw [inner_aPlusOp hx, inner_aMinusOp hx]

private lemma inner_self_eq_ofReal_norm_sq (u : H) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Nonnegativity $\langle \psi, \hat{L}^2 \psi \rangle \ge 0$ for symmetric coordinates. -/
theorem inner_lengthSq3_nonneg {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (ψ : H) : 0 ≤ Complex.re ⟪ψ, lengthSq3 x ψ⟫_ℂ := by
  rw [lengthSq3_def, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_apply_eq_comp, ← hx i ψ (x i ψ), inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  positivity

/-- Identity $3 \mathrm{Re}\langle \psi, \hat{L}^2 \psi \rangle =
\|\hat{a}_- \psi\|^2 + \|\hat{a}_+ \psi\|^2 + \|\hat{b}\psi\|^2$. -/
theorem three_inner_lengthSq3_eq {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) (ψ : H) :
    3 * Complex.re ⟪ψ, lengthSq3 x ψ⟫_ℂ =
      ‖aMinusOp δ₁ x ψ‖ ^ 2 + ‖aPlusOp δ₁ x ψ‖ ^ 2 + ‖bOp x ψ‖ ^ 2 := by
  have h3 := congrArg (fun T : Module.End ℂ H ↦ ⟪ψ, T ψ⟫_ℂ) (three_mul_lengthSq3_eq (x := x) δ₁)
  simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, inner_smul_right,
    inner_add_right] at h3
  have h1 : ⟪ψ, aPlusOp δ₁ x (aMinusOp δ₁ x ψ)⟫_ℂ = ⟪aMinusOp δ₁ x ψ, aMinusOp δ₁ x ψ⟫_ℂ := by
    rw [← inner_aMinusOp hx]
  have h2 : ⟪ψ, aMinusOp δ₁ x (aPlusOp δ₁ x ψ)⟫_ℂ = ⟪aPlusOp δ₁ x ψ, aPlusOp δ₁ x ψ⟫_ℂ := by
    rw [← inner_aPlusOp hx]
  have hb : ⟪ψ, bOp x (bOp x ψ)⟫_ℂ = ⟪bOp x ψ, bOp x ψ⟫_ℂ := by
    rw [← isSymmetric_bOp hx ψ (bOp x ψ)]
  rw [h1, h2, hb, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
    inner_self_eq_ofReal_norm_sq] at h3
  have hre := congrArg Complex.re h3
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  exact hre

/-- Norm-square relation from `comm_aMinusOp_aPlusOp` on an eigenstate of $\hat{b}$:
$\|\hat{a}_+\psi\|^2 = \|\hat{a}_-\psi\|^2 + (3\sqrt{3}\theta + \sqrt{3}Bg)\|\psi\|^2$. -/
theorem norm_sq_aPlusOp_eq {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x)
    (δ₁ : ℝ) {ψ : H} {g : ℝ} (hb : bOp x ψ = (g : ℂ) • ψ) :
    ‖aPlusOp δ₁ x ψ‖ ^ 2 = ‖aMinusOp δ₁ x ψ‖ ^ 2 + (3 * √3 * θ + √3 * B * g) * ‖ψ‖ ^ 2 := by
  have hcom := comm_aMinusOp_aPlusOp hcomm δ₁
  rw [Ring.lie_def] at hcom
  have hap : aMinusOp δ₁ x * aPlusOp δ₁ x =
      aPlusOp δ₁ x * aMinusOp δ₁ x +
        (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : Module.End ℂ H) + (B : ℂ) • bOp x) :=
    sub_eq_iff_eq_add'.mp hcom
  have hinner := congrArg (fun T : Module.End ℂ H ↦ ⟪ψ, T ψ⟫_ℂ) hap
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    inner_add_right, inner_smul_right, hb] at hinner
  have h1 : ⟪ψ, aMinusOp δ₁ x (aPlusOp δ₁ x ψ)⟫_ℂ = ⟪aPlusOp δ₁ x ψ, aPlusOp δ₁ x ψ⟫_ℂ := by
    rw [← inner_aPlusOp hx]
  have h2 : ⟪ψ, aPlusOp δ₁ x (aMinusOp δ₁ x ψ)⟫_ℂ = ⟪aMinusOp δ₁ x ψ, aMinusOp δ₁ x ψ⟫_ℂ := by
    rw [← inner_aMinusOp hx]
  rw [h1, h2, inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
    inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  nlinarith

/-- Action of $\hat{b}$ on $\hat{a}_- \psi$: shifts eigenvalue by $+\sqrt{3} B$. -/
theorem bOp_aMinusOp_eigen {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {g : ℝ}
    (hb : bOp x ψ = (g : ℂ) • ψ) :
    bOp x (aMinusOp δ₁ x ψ) = ((g + √3 * B : ℝ) : ℂ) • aMinusOp δ₁ x ψ := by
  have h := congrArg (fun T : Module.End ℂ H ↦ T ψ) (comm_bOp_aMinusOp hcomm δ₁)
  rw [Ring.lie_def] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hb, map_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, Complex.ofReal_add]
  module

/-- Action of $\hat{b}$ on $\hat{a}_+ \psi$: shifts eigenvalue by $-\sqrt{3} B$. -/
theorem bOp_aPlusOp_eigen {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {g : ℝ}
    (hb : bOp x ψ = (g : ℂ) • ψ) :
    bOp x (aPlusOp δ₁ x ψ) = ((g - √3 * B : ℝ) : ℂ) • aPlusOp δ₁ x ψ := by
  have h := congrArg (fun T : Module.End ℂ H ↦ T ψ) (comm_bOp_aPlusOp hcomm δ₁)
  rw [Ring.lie_def] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hb, map_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, Complex.ofReal_sub]
  module

/-- Action of $\hat{L}^2$ on $\hat{a}_- \psi$: lowers eigenvalue by $2\sqrt{3}\theta$. -/
theorem lengthSq3_aMinusOp_eigen {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {E : ℝ}
    (hL : lengthSq3 x ψ = (E : ℂ) • ψ) :
    lengthSq3 x (aMinusOp δ₁ x ψ) = ((E - 2 * √3 * θ : ℝ) : ℂ) • aMinusOp δ₁ x ψ := by
  have h := congrArg (fun T : Module.End ℂ H ↦ T ψ) (comm_lengthSq3_aMinusOp hcomm δ₁)
  rw [Ring.lie_def] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hL, map_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  push_cast
  module

/-- Action of $\hat{L}^2$ on $\hat{a}_+ \psi$: raises eigenvalue by $2\sqrt{3}\theta$. -/
theorem lengthSq3_aPlusOp_eigen {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {E : ℝ}
    (hL : lengthSq3 x ψ = (E : ℂ) • ψ) :
    lengthSq3 x (aPlusOp δ₁ x ψ) = ((E + 2 * √3 * θ : ℝ) : ℂ) • aPlusOp δ₁ x ψ := by
  have h := congrArg (fun T : Module.End ℂ H ↦ T ψ) (comm_lengthSq3_aPlusOp hcomm δ₁)
  rw [Ring.lie_def] at h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hL, map_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  push_cast
  module

private lemma bOp_pow_aMinusOp {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {g : ℝ}
    (hb : bOp x ψ = (g : ℂ) • ψ) (k : ℕ) :
    bOp x ((aMinusOp δ₁ x ^ k) ψ) = ((g + (k : ℝ) * √3 * B : ℝ) : ℂ) • (aMinusOp δ₁ x ^ k) ψ := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, bOp_aMinusOp_eigen hcomm δ₁ ih]
    congr 2
    push_cast
    ring

private lemma bOp_pow_aPlusOp {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {g : ℝ}
    (hb : bOp x ψ = (g : ℂ) • ψ) (k : ℕ) :
    bOp x ((aPlusOp δ₁ x ^ k) ψ) = ((g - (k : ℝ) * √3 * B : ℝ) : ℂ) • (aPlusOp δ₁ x ^ k) ψ := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, bOp_aPlusOp_eigen hcomm δ₁ ih]
    congr 2
    push_cast
    ring

private lemma lengthSq3_pow_aMinusOp {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {E : ℝ}
    (hL : lengthSq3 x ψ = (E : ℂ) • ψ) (k : ℕ) :
    lengthSq3 x ((aMinusOp δ₁ x ^ k) ψ) =
      ((E - (k : ℝ) * 2 * √3 * θ : ℝ) : ℂ) • (aMinusOp δ₁ x ^ k) ψ := by
  induction k with
  | zero => simpa using hL
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lengthSq3_aMinusOp_eigen hcomm δ₁ ih]
    congr 2
    push_cast
    ring

private lemma lengthSq3_pow_aPlusOp {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {ψ : H} {E : ℝ}
    (hL : lengthSq3 x ψ = (E : ℂ) • ψ) (k : ℕ) :
    lengthSq3 x ((aPlusOp δ₁ x ^ k) ψ) =
      ((E + (k : ℝ) * 2 * √3 * θ : ℝ) : ℂ) • (aPlusOp δ₁ x ^ k) ψ := by
  induction k with
  | zero => simpa using hL
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lengthSq3_aPlusOp_eigen hcomm δ₁ ih]
    congr 2
    push_cast
    ring

private lemma exists_vanishing_iter {T : Module.End ℂ H} {ψ : H} (hψ : ψ ≠ 0)
    (hkill : ∃ N : ℕ, (T ^ N) ψ = 0) :
    ∃ k : ℕ, (T ^ k) ψ ≠ 0 ∧ T ((T ^ k) ψ) = 0 := by
  classical
  let N := Nat.find hkill
  have hN : (T ^ N) ψ = 0 := Nat.find_spec hkill
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero, one_apply_eq_self] at hN
    exact hψ hN
  refine ⟨N - 1, ?_, ?_⟩
  · exact Nat.find_min hkill (Nat.sub_lt hNpos zero_lt_one)
  · rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hNpos]
    exact hN

/-- Constructive ground-state termination for $\theta > 0$ using $\hat{L}^2 \ge 0$
(line 298 of the source). -/
theorem exists_groundState_of_theta_pos {θ B : ℝ} (hθ : 0 < θ) {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ)
    {ψ : H} (hψ : ψ ≠ 0) {E : ℝ} (hL : lengthSq3 x ψ = (E : ℂ) • ψ) :
    ∃ k : ℕ, (aMinusOp δ₁ x ^ k) ψ ≠ 0 ∧ aMinusOp δ₁ x ((aMinusOp δ₁ x ^ k) ψ) = 0 := by
  refine exists_vanishing_iter hψ ?_
  have hstep : 0 < 2 * √3 * θ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (E / (2 * √3 * θ))
  refine ⟨N, ?_⟩
  by_contra hne
  have hposnorm : 0 < ‖(aMinusOp δ₁ x ^ N) ψ‖ ^ 2 := by positivity
  have hnonneg := inner_lengthSq3_nonneg hx ((aMinusOp δ₁ x ^ N) ψ)
  rw [lengthSq3_pow_aMinusOp hcomm δ₁ hL N, inner_smul_right,
    inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re] at hnonneg
  have hlt : E - (N : ℝ) * 2 * √3 * θ < 0 := by
    have hmul := (div_lt_iff₀ hstep).mp hN
    linarith
  have hneg : (E - (N : ℝ) * 2 * √3 * θ) * ‖(aMinusOp δ₁ x ^ N) ψ‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hlt hposnorm
  linarith

/-- Constructive ground-state termination for any $B \ne 0$ and arbitrary real $\theta$ via
$3\langle \psi, \hat{L}^2\psi\rangle \ge \|\hat{b}\psi\|^2$. -/
theorem exists_groundState_of_B_ne_zero {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ)
    {ψ : H} (hψ : ψ ≠ 0) {E g : ℝ} (hL : lengthSq3 x ψ = (E : ℂ) • ψ)
    (hb : bOp x ψ = (g : ℂ) • ψ) :
    ∃ k : ℕ, (aMinusOp δ₁ x ^ k) ψ ≠ 0 ∧ aMinusOp δ₁ x ((aMinusOp δ₁ x ^ k) ψ) = 0 := by
  refine exists_vanishing_iter hψ ?_
  have h3B : 0 < 3 * B ^ 2 := by positivity
  let C : ℝ := g ^ 2 + 3 * |E|
  let D : ℝ := 2 * |g| * √3 * |B| + 6 * √3 * |θ|
  obtain ⟨N, hN⟩ := exists_nat_gt ((D + C + 1) / (3 * B ^ 2))
  refine ⟨N, ?_⟩
  by_contra hne
  have hposnorm : 0 < ‖(aMinusOp δ₁ x ^ N) ψ‖ ^ 2 := by positivity
  have h3 := three_inner_lengthSq3_eq hx δ₁ ((aMinusOp δ₁ x ^ N) ψ)
  have hble : ‖bOp x ((aMinusOp δ₁ x ^ N) ψ)‖ ^ 2 ≤
      3 * Complex.re ⟪(aMinusOp δ₁ x ^ N) ψ, lengthSq3 x ((aMinusOp δ₁ x ^ N) ψ)⟫_ℂ := by
    linarith [sq_nonneg ‖aMinusOp δ₁ x ((aMinusOp δ₁ x ^ N) ψ)‖,
      sq_nonneg ‖aPlusOp δ₁ x ((aMinusOp δ₁ x ^ N) ψ)‖]
  rw [bOp_pow_aMinusOp hcomm δ₁ hb N, lengthSq3_pow_aMinusOp hcomm δ₁ hL N,
    inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    at hble
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow] at hble
  have hquad : (g + (N : ℝ) * √3 * B) ^ 2 ≤ 3 * (E - (N : ℝ) * 2 * √3 * θ) := by
    nlinarith [hble, hposnorm]
  have h3sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hgb : -(g * B) ≤ |g| * |B| := by rw [← abs_mul]; exact neg_le_abs _
  have hterm1 : -(2 * g * B * √3 * (N : ℝ)) ≤ 2 * |g| * √3 * |B| * (N : ℝ) := by
    have hnonneg : 0 ≤ 2 * √3 * (N : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hgb hnonneg]
  have hterm2 : -(6 * √3 * θ * (N : ℝ)) ≤ 6 * √3 * |θ| * (N : ℝ) := by
    have hth : -θ ≤ |θ| := neg_le_abs θ
    have hnonneg : 0 ≤ 6 * √3 * (N : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hth hnonneg]
  have hNge1 : 1 ≤ (N : ℝ) := by
    have hgt : 0 < (D + C + 1) / (3 * B ^ 2) := by positivity
    exact_mod_cast (by
      have hceil : (0 : ℝ) < (N : ℝ) := hgt.trans hN
      have hNat : 0 < N := by exact_mod_cast hceil
      omega : 1 ≤ N)
  have hbound : (N : ℝ) * (3 * B ^ 2 * (N : ℝ)) ≤ (N : ℝ) * D + C := by
    calc
      (N : ℝ) * (3 * B ^ 2 * (N : ℝ))
          = (N : ℝ) ^ 2 * √3 ^ 2 * B ^ 2 := by rw [h3sq]; ring
      _ = (g + (N : ℝ) * √3 * B) ^ 2 - g ^ 2 - 2 * g * B * √3 * (N : ℝ) := by ring
      _ ≤ 3 * (E - (N : ℝ) * 2 * √3 * θ) - 0 + (-(2 * g * B * √3 * (N : ℝ))) := by
            linarith [hquad, sq_nonneg g]
      _ = 3 * E + (-(2 * g * B * √3 * (N : ℝ))) + (-(6 * √3 * θ * (N : ℝ))) := by ring
      _ ≤ 3 * |E| + 2 * |g| * √3 * |B| * (N : ℝ) + 6 * √3 * |θ| * (N : ℝ) := by
            linarith [le_abs_self E, hterm1, hterm2]
      _ ≤ (N : ℝ) * D + C := by
            have hle : g ^ 2 ≥ 0 := sq_nonneg g
            dsimp [D, C]
            linarith [mul_add (N : ℝ) (2 * |g| * √3 * |B|) (6 * √3 * |θ|)]
  have hC : C ≤ (N : ℝ) * C := le_mul_of_one_le_left (by positivity) hNge1
  have hdiv : 3 * B ^ 2 * (N : ℝ) ≤ D + C := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    nlinarith [hbound, hC, hNpos]
  have hcontra : D + C + 1 < 3 * B ^ 2 * (N : ℝ) := by
    have hmul := (div_lt_iff₀ h3B).mp hN
    linarith
  linarith

/-- Constructive top-state termination for any $B \ne 0$ and arbitrary real $\theta$. -/
theorem exists_topState_of_B_ne_zero {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ)
    {ψ : H} (hψ : ψ ≠ 0) {E g : ℝ} (hL : lengthSq3 x ψ = (E : ℂ) • ψ)
    (hb : bOp x ψ = (g : ℂ) • ψ) :
    ∃ k : ℕ, (aPlusOp δ₁ x ^ k) ψ ≠ 0 ∧ aPlusOp δ₁ x ((aPlusOp δ₁ x ^ k) ψ) = 0 := by
  refine exists_vanishing_iter hψ ?_
  have h3B : 0 < 3 * B ^ 2 := by positivity
  let C : ℝ := g ^ 2 + 3 * |E|
  let D : ℝ := 2 * |g| * √3 * |B| + 6 * √3 * |θ|
  obtain ⟨N, hN⟩ := exists_nat_gt ((D + C + 1) / (3 * B ^ 2))
  refine ⟨N, ?_⟩
  by_contra hne
  have hposnorm : 0 < ‖(aPlusOp δ₁ x ^ N) ψ‖ ^ 2 := by positivity
  have h3 := three_inner_lengthSq3_eq hx δ₁ ((aPlusOp δ₁ x ^ N) ψ)
  have hble : ‖bOp x ((aPlusOp δ₁ x ^ N) ψ)‖ ^ 2 ≤
      3 * Complex.re ⟪(aPlusOp δ₁ x ^ N) ψ, lengthSq3 x ((aPlusOp δ₁ x ^ N) ψ)⟫_ℂ := by
    linarith [sq_nonneg ‖aMinusOp δ₁ x ((aPlusOp δ₁ x ^ N) ψ)‖,
      sq_nonneg ‖aPlusOp δ₁ x ((aPlusOp δ₁ x ^ N) ψ)‖]
  rw [bOp_pow_aPlusOp hcomm δ₁ hb N, lengthSq3_pow_aPlusOp hcomm δ₁ hL N,
    inner_smul_right, inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    at hble
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow] at hble
  have hquad : (g - (N : ℝ) * √3 * B) ^ 2 ≤ 3 * (E + (N : ℝ) * 2 * √3 * θ) := by
    nlinarith [hble, hposnorm]
  have h3sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hgb : g * B ≤ |g| * |B| := by rw [← abs_mul]; exact le_abs_self _
  have hterm1 : 2 * g * B * √3 * (N : ℝ) ≤ 2 * |g| * √3 * |B| * (N : ℝ) := by
    have hnonneg : 0 ≤ 2 * √3 * (N : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hgb hnonneg]
  have hterm2 : 6 * √3 * θ * (N : ℝ) ≤ 6 * √3 * |θ| * (N : ℝ) := by
    have hth : θ ≤ |θ| := le_abs_self θ
    have hnonneg : 0 ≤ 6 * √3 * (N : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hth hnonneg]
  have hNge1 : 1 ≤ (N : ℝ) := by
    have hgt : 0 < (D + C + 1) / (3 * B ^ 2) := by positivity
    exact_mod_cast (by
      have hceil : (0 : ℝ) < (N : ℝ) := hgt.trans hN
      have hNat : 0 < N := by exact_mod_cast hceil
      omega : 1 ≤ N)
  have hbound : (N : ℝ) * (3 * B ^ 2 * (N : ℝ)) ≤ (N : ℝ) * D + C := by
    calc
      (N : ℝ) * (3 * B ^ 2 * (N : ℝ))
          = (N : ℝ) ^ 2 * √3 ^ 2 * B ^ 2 := by rw [h3sq]; ring
      _ = (g - (N : ℝ) * √3 * B) ^ 2 - g ^ 2 + 2 * g * B * √3 * (N : ℝ) := by ring
      _ ≤ 3 * (E + (N : ℝ) * 2 * √3 * θ) - 0 + 2 * g * B * √3 * (N : ℝ) := by
            linarith [hquad, sq_nonneg g]
      _ = 3 * E + 2 * g * B * √3 * (N : ℝ) + 6 * √3 * θ * (N : ℝ) := by ring
      _ ≤ 3 * |E| + 2 * |g| * √3 * |B| * (N : ℝ) + 6 * √3 * |θ| * (N : ℝ) := by
            linarith [le_abs_self E, hterm1, hterm2]
      _ ≤ (N : ℝ) * D + C := by
            have hle : g ^ 2 ≥ 0 := sq_nonneg g
            dsimp [D, C]
            linarith [mul_add (N : ℝ) (2 * |g| * √3 * |B|) (6 * √3 * |θ|)]
  have hC : C ≤ (N : ℝ) * C := le_mul_of_one_le_left (by positivity) hNge1
  have hdiv : 3 * B ^ 2 * (N : ℝ) ≤ D + C := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    nlinarith [hbound, hC, hNpos]
  have hcontra : D + C + 1 < 3 * B ^ 2 * (N : ℝ) := by
    have hmul := (div_lt_iff₀ h3B).mp hN
    linarith
  linarith

/-- Bridge from self-adjoint continuous linear operators `H →L[ℂ] H` to symmetric linear maps. -/
theorem isSymmetric_toLinearMap_of_isSelfAdjoint [CompleteSpace H] {x : Fin 3 → (H →L[ℂ] H)}
    (hx : ∀ i, IsSelfAdjoint (x i)) :
    ∀ i, ((x i : H →ₗ[ℂ] H)).IsSymmetric :=
  fun i ↦ (hx i).isSymmetric

/-- Bridge preserving `Has3DPositionDepCommutator` when forgetting continuity `H →L[ℂ] H` to
`Module.End ℂ H`. -/
theorem has3DPositionDepCommutator_toLinearMap {θ B : ℝ} {x : Fin 3 → (H →L[ℂ] H)}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    Has3DPositionDepCommutator θ B (fun i ↦ (x i : H →ₗ[ℂ] H)) := by
  rw [has3DPositionDepCommutator_def] at hcomm ⊢
  intro i j
  have h := congrArg (fun T : H →L[ℂ] H ↦ (T : H →ₗ[ℂ] H)) (hcomm i j)
  simpa [Ring.lie_def] using h

end InnerProductOperators

section IndexedLadderChain

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Equation `(h1-sq)`: $\langle n | \hat{a}_+ \hat{a}_- | n \rangle = |h_1(n)|^2$. -/
theorem inner_numberOp_state_eq {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) {state : ℤ → H} (hnorm : ∀ n, ‖state n‖ = 1) {h1 : ℤ → ℂ}
    {n : ℤ} (hstep : aMinusOp δ₁ x (state n) = h1 n • state (n - 1)) :
    ⟪state n, (aPlusOp δ₁ x * aMinusOp δ₁ x) (state n)⟫_ℂ = ((‖h1 n‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, ← inner_aMinusOp hx, hstep, inner_smul_left, inner_smul_right,
    inner_self_eq_ofReal_norm_sq, hnorm (n - 1), show ((1 ^ 2 : ℝ) : ℂ) = 1 by norm_num, mul_one,
    mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- Equation `(h2-sq)`: $\langle n | \hat{a}_- \hat{a}_+ | n \rangle = |h_2(n)|^2$. -/
theorem inner_antiNumberOp_state_eq {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) {state : ℤ → H} (hnorm : ∀ n, ‖state n‖ = 1) {h2 : ℤ → ℂ}
    {n : ℤ} (hstep : aPlusOp δ₁ x (state n) = h2 n • state (n + 1)) :
    ⟪state n, (aMinusOp δ₁ x * aPlusOp δ₁ x) (state n)⟫_ℂ = ((‖h2 n‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_apply_eq_comp, ← inner_aPlusOp hx, hstep, inner_smul_left, inner_smul_right,
    inner_self_eq_ofReal_norm_sq, hnorm (n + 1), show ((1 ^ 2 : ℝ) : ℂ) = 1 by norm_num, mul_one,
    mul_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- Equation `(h2-h1)`: $|h_2(n)|^2 = |h_1(n)|^2 + 3\sqrt{3}\theta + \sqrt{3} B g(n)$. -/
theorem norm_sq_h2_eq_norm_sq_h1_add {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ)
    {state : ℤ → H} (hnorm : ∀ n, ‖state n‖ = 1) {h1 h2 : ℤ → ℂ} {g : ℤ → ℝ} {n : ℤ}
    (hs1 : aMinusOp δ₁ x (state n) = h1 n • state (n - 1))
    (hs2 : aPlusOp δ₁ x (state n) = h2 n • state (n + 1))
    (hsb : bOp x (state n) = (g n : ℂ) • state n) :
    ‖h2 n‖ ^ 2 = ‖h1 n‖ ^ 2 + 3 * √3 * θ + √3 * B * g n := by
  have h := norm_sq_aPlusOp_eq hx hcomm δ₁ hsb
  rw [hs1, hs2, norm_smul, norm_smul, hnorm (n - 1), hnorm (n + 1), hnorm n] at h
  simpa [add_assoc] using h

/-- Conjugate relation $h_2(n) = h_1(n + 1)^*$ and Eq. `(h2-h1(n+1))`:
$|h_2(n)|^2 = |h_1(n + 1)|^2$. -/
theorem h2_eq_star_h1_succ {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (δ₁ : ℝ) {state : ℤ → H} (hnorm : ∀ n, ‖state n‖ = 1) {h1 h2 : ℤ → ℂ} {n : ℤ}
    (hs1 : aMinusOp δ₁ x (state (n + 1)) = h1 (n + 1) • state n)
    (hs2 : aPlusOp δ₁ x (state n) = h2 n • state (n + 1)) :
    h2 n = star (h1 (n + 1)) ∧ ‖h2 n‖ ^ 2 = ‖h1 (n + 1)‖ ^ 2 := by
  have h : ⟪state (n + 1), aPlusOp δ₁ x (state n)⟫_ℂ =
      ⟪aMinusOp δ₁ x (state (n + 1)), state n⟫_ℂ := (inner_aMinusOp hx δ₁ _ _).symm
  rw [hs2, hs1, inner_smul_right, inner_smul_left] at h
  simp_rw [inner_self_eq_ofReal_norm_sq, hnorm] at h
  simp only [one_pow, Complex.ofReal_one, mul_one, starRingEnd_apply] at h
  refine ⟨h, ?_⟩
  rw [h, norm_star]

/-- Stepping Eq. `(g(n+m))` for $p = 1$: when $h_2(n) \ne 0$, $g(n + 1) = g(n) - \sqrt{3} B$. -/
theorem g_succ_eq {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {state : ℤ → H}
    (hnorm : ∀ n, ‖state n‖ = 1) {h2 : ℤ → ℂ} {g : ℤ → ℝ} {n : ℤ}
    (hs2 : aPlusOp δ₁ x (state n) = h2 n • state (n + 1)) (h2ne : h2 n ≠ 0)
    (hsb0 : bOp x (state n) = (g n : ℂ) • state n)
    (hsb1 : bOp x (state (n + 1)) = (g (n + 1) : ℂ) • state (n + 1)) :
    g (n + 1) = g n - √3 * B := by
  have hnonzero : state (n + 1) ≠ 0 := by
    intro h0
    have h1 := hnorm (n + 1)
    rw [h0, norm_zero] at h1
    norm_num at h1
  have heig := bOp_aPlusOp_eigen hcomm δ₁ hsb0
  rw [hs2, map_smul, hsb1, smul_comm (h2 n)] at heig
  have hdiff : (h2 n * ((g (n + 1) : ℂ) - ((g n - √3 * B : ℝ) : ℂ))) • state (n + 1) = 0 := by
    have hsub : ((g (n + 1) : ℂ) • h2 n • state (n + 1)) -
        (((g n - √3 * B : ℝ) : ℂ) • h2 n • state (n + 1)) = 0 := sub_eq_zero.mpr heig
    rw [← hsub, Complex.ofReal_sub]
    module
  rcases smul_eq_zero.mp hdiff with hcoef | h0
  · rcases mul_eq_zero.mp hcoef with hzero | hsub
    · exact absurd hzero h2ne
    · exact Complex.ofReal_injective (sub_eq_zero.mp hsub)
  · exact absurd h0 hnonzero

/-- Linear formula Eq. `(g(n)-2)` across a valid ladder interval $[nBar, nTilde]$. -/
theorem g_eq_gLadder {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {state : ℤ → H}
    (hnorm : ∀ n, ‖state n‖ = 1) {h2 : ℤ → ℂ} {g : ℤ → ℝ} {nBar nTilde : ℤ}
    (hs2 : ∀ n, nBar ≤ n → n ≤ nTilde → aPlusOp δ₁ x (state n) = h2 n • state (n + 1))
    (hsb : ∀ n, nBar ≤ n → n ≤ nTilde → bOp x (state n) = (g n : ℂ) • state n)
    (hh2 : ∀ n, nBar ≤ n → n < nTilde → h2 n ≠ 0) :
    ∀ n, nBar ≤ n → n ≤ nTilde → g n = gLadder (g nBar) B (n - nBar) := by
  intro n hn1 hn2
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn1)
  have hn : n = nBar + k := by omega
  subst hn
  clear hk hn1
  induction k with
  | zero => simp [gLadder_def]
  | succ k ih =>
    have hsucc : nBar + ↑(k + 1) = nBar + (k : ℤ) + 1 := by push_cast; ring
    have hk1 : nBar + (k : ℤ) ≤ nTilde := by omega
    have hklt : nBar + (k : ℤ) < nTilde := by omega
    have hstep := g_succ_eq hcomm δ₁ hnorm (hs2 (nBar + k) (by omega) hk1)
      (hh2 (nBar + k) (by omega) hklt) (hsb (nBar + k) (by omega) hk1)
      (hsb (nBar + k + 1) (by omega) (by omega))
    have ih' := ih hk1
    rw [hsucc, hstep, ih', gLadder_def, gLadder_def]
    push_cast
    ring

/-- Derivation of Eq. `(h1(n))` and Eq. `(h2(n))` across a valid ladder interval $[nBar, nTilde]$
with ground-state vanishing $\hat{a}_- |\bar{n}\rangle = 0$. -/
theorem norm_sq_h1_h2_eq_diffs {θ B : ℝ} {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ)
    {state : ℤ → H} (hnorm : ∀ n, ‖state n‖ = 1) {h1 h2 : ℤ → ℂ} {g : ℤ → ℝ}
    {nBar nTilde : ℤ}
    (hs1 : ∀ n, nBar ≤ n → n ≤ nTilde → aMinusOp δ₁ x (state n) = h1 n • state (n - 1))
    (hs2 : ∀ n, nBar ≤ n → n ≤ nTilde → aPlusOp δ₁ x (state n) = h2 n • state (n + 1))
    (hsb : ∀ n, nBar ≤ n → n ≤ nTilde → bOp x (state n) = (g n : ℂ) • state n)
    (hh2 : ∀ n, nBar ≤ n → n < nTilde → h2 n ≠ 0) (hbot : h1 nBar = 0) :
    ∀ n, nBar ≤ n → n ≤ nTilde →
      ‖h1 n‖ ^ 2 = h1SqDiff θ B (g nBar) n nBar ∧
        ‖h2 n‖ ^ 2 = h2SqDiff θ B (g nBar) n nBar := by
  have hg := g_eq_gLadder hcomm δ₁ hnorm hs2 hsb hh2
  have hind : ∀ k : ℕ, nBar + k ≤ nTilde →
      ‖h1 (nBar + k)‖ ^ 2 = h1SqFormula θ B (g nBar) k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hbot]
    | succ k ih =>
      intro hk
      have hsucc : nBar + ↑(k + 1) = nBar + (k : ℤ) + 1 := by push_cast; ring
      have hk1 : nBar + (k : ℤ) ≤ nTilde := by omega
      have hs1_succ : aMinusOp δ₁ x (state (nBar + (k : ℤ) + 1)) =
          h1 (nBar + (k : ℤ) + 1) • state (nBar + (k : ℤ)) := by
        have htmp := hs1 (nBar + (k : ℤ) + 1) (by omega) (by omega)
        simpa only [add_sub_cancel_right] using htmp
      have hlink := (h2_eq_star_h1_succ hx δ₁ hnorm hs1_succ (hs2 (nBar + k) (by omega) hk1)).2
      have hstep := norm_sq_h2_eq_norm_sq_h1_add hx hcomm δ₁ hnorm
        (hs1 (nBar + k) (by omega) hk1) (hs2 (nBar + k) (by omega) hk1)
        (hsb (nBar + k) (by omega) hk1)
      have hgk := hg (nBar + k) (by omega) hk1
      rw [hsucc, ← hlink, hstep, ih hk1, hgk,
        show nBar + (k : ℤ) - nBar = (k : ℤ) by ring, h1SqFormula_succ]
  intro n hn1 hn2
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn1)
  have hn : n = nBar + k := by omega
  subst hn
  have h1val : ‖h1 (nBar + k)‖ ^ 2 = h1SqDiff θ B (g nBar) (nBar + k) nBar := by
    rw [hind k hn2, h1SqDiff_of_add_nat]
  have h2val : ‖h2 (nBar + k)‖ ^ 2 = h2SqDiff θ B (g nBar) (nBar + k) nBar := by
    rw [norm_sq_h2_eq_norm_sq_h1_add hx hcomm δ₁ hnorm
      (hs1 (nBar + k) hn1 hn2) (hs2 (nBar + k) hn1 hn2) (hsb (nBar + k) hn1 hn2),
      h1val, hg (nBar + k) hn1 hn2, h2SqDiff_eq_h1SqDiff_step]
  exact ⟨h1val, h2val⟩

/-- Full Section 4 theorem: given a normalized ladder chain on $[\bar{n}, \tilde{n}]$ with
$\hat{a}_- |\bar{n}\rangle = 0$ and $\hat{a}_+ |\tilde{n}\rangle = 0$ and $B \ne 0$,
$g(\bar{n}) = \frac{\tilde{n} - \bar{n}}{2}\sqrt{3} B - \frac{3\theta}{B}$ (Eq. `(g(n-bar))`) and
$\hat{L}^2 |\tilde{n},\bar{n},n\rangle = \text{lengthSqEigval}\,\theta\,B\,\tilde{n}\,\bar{n}\,n\,
  |\tilde{n},\bar{n},n\rangle$ (Eq. `(len-sq-final)`). -/
theorem lengthSq3_state_eq {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → Module.End ℂ H}
    (hx : ∀ i, (x i).IsSymmetric) (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ)
    {state : ℤ → H} (hnorm : ∀ n, ‖state n‖ = 1) {h1 h2 : ℤ → ℂ} {g : ℤ → ℝ}
    {nBar nTilde : ℤ} (hle : nBar ≤ nTilde)
    (hs1 : ∀ n, nBar ≤ n → n ≤ nTilde → aMinusOp δ₁ x (state n) = h1 n • state (n - 1))
    (hs2 : ∀ n, nBar ≤ n → n ≤ nTilde → aPlusOp δ₁ x (state n) = h2 n • state (n + 1))
    (hsb : ∀ n, nBar ≤ n → n ≤ nTilde → bOp x (state n) = (g n : ℂ) • state n)
    (hh2 : ∀ n, nBar ≤ n → n < nTilde → h2 n ≠ 0)
    (hbot : h1 nBar = 0) (htop : h2 nTilde = 0) :
    g nBar = gGroundFormula θ B nTilde nBar ∧
      ∀ n, nBar ≤ n → n ≤ nTilde →
        lengthSq3 x (state n) = (lengthSqEigval θ B nTilde nBar n : ℂ) • state n := by
  have hdiffs := norm_sq_h1_h2_eq_diffs hx hcomm δ₁ hnorm hs1 hs2 hsb hh2 hbot
  have htopsq : h2SqDiff θ B (g nBar) nTilde nBar = 0 := by
    have := (hdiffs nTilde hle le_rfl).2
    rw [htop, norm_zero, zero_pow (by norm_num)] at this
    exact this.symm
  have hg0 : g nBar = gGroundFormula θ B nTilde nBar :=
    (h2SqDiff_eq_zero_iff_gGround hB hle).mp htopsq
  refine ⟨hg0, fun n hn1 hn2 ↦ ?_⟩
  have hg := g_eq_gLadder hcomm δ₁ hnorm hs2 hsb hh2 n hn1 hn2
  have hh1n := (hdiffs n hn1 hn2).1
  have hnum : (aPlusOp δ₁ x * aMinusOp δ₁ x) (state n) = ((‖h1 n‖ ^ 2 : ℝ) : ℂ) • state n := by
    rw [mul_apply_eq_comp, hs1 n hn1 hn2, map_smul]
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · simp [hbot]
    · have hprev : nBar ≤ n - 1 := by omega
      have hprevle : n - 1 ≤ nTilde := by omega
      have hs1_n : aMinusOp δ₁ x (state ((n - 1) + 1)) = h1 ((n - 1) + 1) • state (n - 1) := by
        simpa only [sub_add_cancel] using hs1 n hn1 hn2
      have h2prev := (h2_eq_star_h1_succ hx δ₁ hnorm hs1_n (hs2 (n - 1) hprev hprevle)).1
      have hstep2 := hs2 (n - 1) hprev hprevle
      rw [sub_add_cancel] at hstep2 h2prev
      rw [hstep2, smul_smul, h2prev]
      rw [show h1 n * star (h1 n) = ((‖h1 n‖ ^ 2 : ℝ) : ℂ) by
        rw [← starRingEnd_apply, Complex.mul_conj', Complex.ofReal_pow]]
  have hbb : (bOp x * bOp x) (state n) = ((g n ^ 2 : ℝ) : ℂ) • state n := by
    rw [mul_apply_eq_comp, hsb n hn1 hn2, map_smul, hsb n hn1 hn2, smul_smul]
    push_cast
    ring_nf
  have hL := congrArg (fun T : Module.End ℂ H ↦ T (state n)) (lengthSq3_eq_ladder hcomm δ₁)
  simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, hsb n hn1 hn2, hnum,
    hbb] at hL
  have heig : lengthSqEigval θ B nTilde nBar n =
      (1 / 3 : ℝ) * (2 * ‖h1 n‖ ^ 2 + 3 * √3 * θ + √3 * B * g n + g n ^ 2) := by
    rw [← lengthSqEigvalAux_of_gGround hB, ← lengthSqEigvalAux_eq, ← hg0, hh1n, hg]
  rw [hL, heig]
  push_cast
  module

end IndexedLadderChain

end Papers.arxiv_2309_12663
