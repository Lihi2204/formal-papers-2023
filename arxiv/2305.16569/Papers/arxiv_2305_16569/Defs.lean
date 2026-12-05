module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongmin Lee, Ernest K. Ryu, "Accelerating
   Value Iteration with Anchoring", arXiv:2305.16569 (v1), https://arxiv.org/abs/2305.16569v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Anchored Value Iteration: Sequences, Coefficient Identities, and Operator Machinery

Scalar anchor sequences, closed-form product and residual bounds, Taylor expansions as
$\epsilon = 1 - \gamma \to 0$, rate comparisons with standard Value Iteration (VI) and the
complexity lower bound, and abstract iteration sequences for Anchored Value Iteration (`Anc-VI`),
Approximate `Anc-VI`, and reverse-indexed linear operator compositions for Lee and Ryu
(arXiv:2305.16569v1).

## Main declarations

- `Papers.arxiv_2305_16569.ancBeta`, `Papers.arxiv_2305_16569.ancProd`,
  `Papers.arxiv_2305_16569.ancCoeff`: anchor sequence $\beta_k = 1 / \sum_{i=0}^k \gamma^{-2i}$,
  backward convex products $\prod_{j=i}^k (1 - \beta_j)$, and telescoping coefficients
  $\beta_i - \beta_{i-1}(1 - \beta_i)$, with exact closed forms for $0 < \gamma < 1$ and
  $\gamma = 1$.
- `Papers.arxiv_2305_16569.rateCoeff₁`, `Papers.arxiv_2305_16569.rateCoeff₁_def`,
  `Papers.arxiv_2305_16569.rateCoeff₂`, `Papers.arxiv_2305_16569.rateCoeff₂_def`,
  `Papers.arxiv_2305_16569.apxErrCoeff`: theoretical Bellman-error rate coefficients and
  approximate-evaluation error coefficient, exact sum evaluations, Taylor $O(\epsilon^2)$
  expansions, rate comparisons against standard VI (plus $k = 0$ counterexample to strictness),
  and factor-$4$ optimality comparisons.
- `Papers.arxiv_2305_16569.ancVI`, `Papers.arxiv_2305_16569.apxAncVI`,
  `Papers.arxiv_2305_16569.apxVI`: Anchored VI, Approximate Anc-VI, and Approximate VI iterates,
  plus the general distance-to-solution contraction bound (`norm_ancVI_sub_fixedPoint_le`).
- `Papers.arxiv_2305_16569.revCompLM`: reverse-indexed linear operator products
  $\prod_{l=k}^i L_l = L_k \circ \cdots \circ L_i$ with norm and cone-preservation bounds.

## Source correspondence

- `AnchoredVI.tex` (`arXiv:2305.16569v1`):
  - Eq. `(eq:anc-vi)` (`L249–L252`): `ancBeta`, `ancVI`.
  - `thm::Anc-VIE` (`L270–L289`) Taylor & rate comparisons (`L291–L298`, `L945–L946`):
    `rateCoeff₁`, `rateCoeff₂`, `rateCoeff₁_taylor`, `rateCoeff₂_taylor`, `rateCoeff₁_le_vi`,
    `rateCoeff₁_lt_vi`, `rateCoeff₁_zero_eq_vi`, `not_rateCoeff₁_lt_vi_at_zero`, `rateCoeff₂_lt_vi`.
  - Distance-to-solution comparison (`L427–L431`): `distCoeff`, `norm_ancVI_sub_fixedPoint_le`,
    `rateCoeff₁_div_one_sub_eq`.
  - Factor-$4$ comparison (`L584–L589`): `lowerBoundCoeff`, `lowerBoundCoeff_le_rateCoeff₂`,
    `rateCoeff₂_le_four_mul_lowerBound`.
  - Eq. `(eq:Apx-Anc-VI)`, `(eq:Apx-VI)` (`L627–L644`): `apxAncVI`, `apxVI`, `apxErrCoeff`.

## Formalization notes

- Inline strict inequality comparison (`AnchoredVI.tex:293`): the paper states
  `rateCoeff₁ γ k < γ^k (1 + γ)` for $\gamma \ge 1/2$ across `thm::Anc-VIE` ($k = 0, 1, \dots$).
  At $k = 0$, equality `1 + γ = 1 + γ` holds (`rateCoeff₁_zero_eq_vi`, disproved for strictness at
  `k = 0, γ = 1/2` by `not_rateCoeff₁_lt_vi_at_zero`); strict inequality holds for all $k \ge 1$
  (`rateCoeff₁_lt_vi`).
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2305_16569

/-! ### Anchor Sequence, Products, and Closed-Form Identities -/

/-- The Anchored Value Iteration anchor sequence $\beta_k(\gamma) = 1 / \sum_{i=0}^k \gamma^{-2i}$.
At $k = 0$, $\beta_0 = 1$; at $\gamma = 1$, $\beta_k = 1 / (k + 1)$. -/
def ancBeta (γ : ℝ) (k : ℕ) : ℝ :=
  1 / ∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i

lemma ancBeta_def (γ : ℝ) (k : ℕ) :
    ancBeta γ k = 1 / ∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i := by
  simp [ancBeta]

/-- At step $k = 0$, `ancBeta γ 0 = 1` for every real $\gamma$. -/
@[simp, grind =]
lemma ancBeta_zero (γ : ℝ) : ancBeta γ 0 = 1 := by
  simp [ancBeta]

/-- At $\gamma = 1$, `ancBeta 1 k = 1 / (k + 1)`. -/
@[simp]
lemma ancBeta_one_discount (k : ℕ) : ancBeta 1 k = 1 / ((k : ℝ) + 1) := by
  simp [ancBeta]

private lemma zpow_neg_two_nonneg (γ : ℝ) : 0 ≤ γ ^ (-2 : ℤ) := by
  rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  positivity

private lemma sum_zpow_neg_two_ge_one (γ : ℝ) (k : ℕ) :
    1 ≤ ∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i := by
  have hmem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hnonneg : ∀ i ∈ Finset.range (k + 1), 0 ≤ (γ ^ (-2 : ℤ)) ^ i := fun i _ ↦
    pow_nonneg (zpow_neg_two_nonneg γ) i
  simpa using Finset.single_le_sum hnonneg hmem

/-- `ancBeta γ k` is strictly positive for all $\gamma \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
lemma ancBeta_pos (γ : ℝ) (k : ℕ) : 0 < ancBeta γ k :=
  one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (sum_zpow_neg_two_ge_one γ k))

/-- `ancBeta γ k ≤ 1` for all $\gamma \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
lemma ancBeta_le_one (γ : ℝ) (k : ℕ) : ancBeta γ k ≤ 1 :=
  div_le_one_of_le₀ (sum_zpow_neg_two_ge_one γ k)
    (lt_of_lt_of_le zero_lt_one (sum_zpow_neg_two_ge_one γ k)).le

/-- For $\gamma \neq 0$, `ancBeta γ (k + 1) < 1`. -/
lemma ancBeta_succ_lt_one {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) : ancBeta γ (k + 1) < 1 := by
  rw [ancBeta_def, div_lt_one (lt_of_lt_of_le zero_lt_one (sum_zpow_neg_two_ge_one γ (k + 1)))]
  have h01 : ∑ i ∈ Finset.range 2, (γ ^ (-2 : ℤ)) ^ i ≤
      ∑ i ∈ Finset.range (k + 2), (γ ^ (-2 : ℤ)) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ ↦ pow_nonneg (zpow_neg_two_nonneg γ) i
  have h2 : 1 < ∑ i ∈ Finset.range 2, (γ ^ (-2 : ℤ)) ^ i := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    have hpos : 0 < γ ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
      exact inv_pos.mpr (sq_pos_of_ne_zero hγ)
    linarith
  exact h2.trans_le h01

/-- The anchor sequence $k \mapsto \beta_k(\gamma)$ is nonincreasing. -/
lemma ancBeta_antitone (γ : ℝ) : Antitone (ancBeta γ) := by
  intro m n hmn
  rw [ancBeta_def, ancBeta_def]
  exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (sum_zpow_neg_two_ge_one γ m))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun i _ _ ↦ pow_nonneg (zpow_neg_two_nonneg γ) i)

lemma ancBeta_succ_le (γ : ℝ) (k : ℕ) : ancBeta γ (k + 1) ≤ ancBeta γ k :=
  ancBeta_antitone γ (Nat.le_succ k)

lemma one_sub_ancBeta_nonneg (γ : ℝ) (k : ℕ) : 0 ≤ 1 - ancBeta γ k :=
  sub_nonneg.mpr (ancBeta_le_one γ k)

lemma one_sub_ancBeta_pos {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) : 0 < 1 - ancBeta γ (k + 1) :=
  sub_pos.mpr (ancBeta_succ_lt_one hγ k)

private lemma sum_zpow_neg_two_eq {γ : ℝ} (hγ₀ : γ ≠ 0) (hγ₁ : γ ^ 2 ≠ 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i) * (γ ^ (2 * k) * (1 - γ ^ 2)) =
      1 - γ ^ (2 * (k + 1)) := by
  have hinv : γ ^ (-2 : ℤ) ≠ 1 := by
    intro h
    apply hγ₁
    have hsq : γ ^ (2 : ℕ) = (γ ^ (-2 : ℤ))⁻¹ := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_inv]
    rw [hsq, h, inv_one]
  have hgeom := geom_sum_mul (γ ^ (-2 : ℤ)) (k + 1)
  have h1 : γ ^ (-2 : ℤ) - 1 = (1 - γ ^ 2) / γ ^ 2 := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hγ₀]
  have h2 : (γ ^ (-2 : ℤ)) ^ (k + 1) - 1 = (1 - γ ^ (2 * (k + 1))) / γ ^ (2 * (k + 1)) := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
    have hpow : γ ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ hγ₀
    field_simp [hpow]
  have hsum : ∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i =
      (1 - γ ^ (2 * (k + 1))) / (γ ^ (2 * k) * (1 - γ ^ 2)) := by
    have hsub : γ ^ (-2 : ℤ) - 1 ≠ 0 := sub_ne_zero.mpr hinv
    have heq := eq_div_of_mul_eq hsub hgeom
    rw [heq, h1, h2]
    have hsub2 : 1 - γ ^ 2 ≠ 0 := sub_ne_zero.mpr hγ₁.symm
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    field_simp [hγ₀, hsub2]
  rw [hsum]
  have hden : γ ^ (2 * k) * (1 - γ ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hγ₀) (sub_ne_zero.mpr hγ₁.symm)
  field_simp [hden]

/-- Closed-form formula $\beta_k(\gamma) = \frac{\gamma^{2k}(1 - \gamma^2)}{1 - \gamma^{2k+2}}$
valid for $0 < \gamma < 1$ (and whenever $\gamma \neq 0$, $\gamma^2 \neq 1$). -/
lemma ancBeta_eq_closed {γ : ℝ} (hγ₀ : γ ≠ 0) (hγ₁ : γ ^ 2 ≠ 1) (k : ℕ) :
    ancBeta γ k = γ ^ (2 * k) * (1 - γ ^ 2) / (1 - γ ^ (2 * (k + 1))) := by
  have hden_ne : 1 - γ ^ (2 * (k + 1)) ≠ 0 := by
    intro h
    have h0 := sum_zpow_neg_two_eq hγ₀ hγ₁ k
    rw [h] at h0
    rcases mul_eq_zero.mp h0 with hs | hm
    · have := sum_zpow_neg_two_ge_one γ k; linarith
    · rcases mul_eq_zero.mp hm with hp | hg
      · exact pow_ne_zero _ hγ₀ hp
      · exact hγ₁ (by linarith)
  rw [ancBeta_def, div_eq_div_iff
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (sum_zpow_neg_two_ge_one γ k))) hden_ne, one_mul]
  exact (sum_zpow_neg_two_eq hγ₀ hγ₁ k).symm.trans (mul_comm _ _)

/-- Closed-form ratio
$1 - \beta_{k+1} = \frac{\gamma^{-2} S_k}{S_{k+1}}$ via sums. -/
private lemma one_sub_ancBeta_succ_eq_sum_ratio (γ : ℝ) (k : ℕ) :
    1 - ancBeta γ (k + 1) =
      γ ^ (-2 : ℤ) * (∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i) /
        (∑ i ∈ Finset.range (k + 2), (γ ^ (-2 : ℤ)) ^ i) := by
  have hpos : 0 < ∑ i ∈ Finset.range (k + 2), (γ ^ (-2 : ℤ)) ^ i :=
    lt_of_lt_of_le zero_lt_one (sum_zpow_neg_two_ge_one γ (k + 1))
  have hsplit : ∑ i ∈ Finset.range (k + 2), (γ ^ (-2 : ℤ)) ^ i =
      1 + γ ^ (-2 : ℤ) * ∑ i ∈ Finset.range (k + 1), (γ ^ (-2 : ℤ)) ^ i := by
    rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    simp_rw [pow_succ']
    ring
  rw [ancBeta_def, one_sub_div hpos.ne', hsplit, add_sub_cancel_left]

/-- Backward convex product $\Pi_{j=i}^k (1 - \beta_j)$, equal to $1$ when $k < i$. -/
def ancProd (γ : ℝ) (i k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc i k, (1 - ancBeta γ j)

lemma ancProd_def (γ : ℝ) (i k : ℕ) :
    ancProd γ i k = ∏ j ∈ Finset.Icc i k, (1 - ancBeta γ j) := by
  simp [ancProd]

@[simp, grind =]
lemma ancProd_of_lt {γ : ℝ} {i k : ℕ} (h : k < i) : ancProd γ i k = 1 := by
  simp [ancProd, Finset.Icc_eq_empty (not_le.mpr h)]

lemma ancProd_self (γ : ℝ) (k : ℕ) : ancProd γ k k = 1 - ancBeta γ k := by
  simp [ancProd]

lemma ancProd_succ (γ : ℝ) {i k : ℕ} (hik : i ≤ k + 1) :
    ancProd γ i (k + 1) = (1 - ancBeta γ (k + 1)) * ancProd γ i k := by
  rw [ancProd_def, ancProd_def]
  rw [show Finset.Icc i (k + 1) = insert (k + 1) (Finset.Icc i k) from by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega]
  rw [Finset.prod_insert (by simp)]

lemma ancProd_nonneg (γ : ℝ) (i k : ℕ) : 0 ≤ ancProd γ i k :=
  Finset.prod_nonneg fun j _ ↦ one_sub_ancBeta_nonneg γ j

lemma ancProd_le_one (γ : ℝ) (i k : ℕ) : ancProd γ i k ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ one_sub_ancBeta_nonneg γ j) fun j _ ↦
    sub_le_self 1 (ancBeta_pos γ j).le

/-- Closed form $\prod_{j=i+1}^k (1 - \beta_j) = \frac{1 - \gamma^{2(i+1)}}{1 - \gamma^{2(k+1)}}$
for $0 < \gamma < 1$ and $i \le k$. -/
lemma ancProd_succ_eq_closed {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {i k : ℕ} (hik : i ≤ k) :
    ancProd γ (i + 1) k = (1 - γ ^ (2 * (i + 1))) / (1 - γ ^ (2 * (k + 1))) := by
  have hγsq : γ ^ 2 ≠ 1 := by nlinarith
  have hk_ne : ∀ m : ℕ, 1 - γ ^ (2 * (m + 1)) ≠ 0 := fun m ↦ by
    have hlt : γ ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  induction k, hik using Nat.le_induction with
  | base =>
    rw [ancProd_of_lt (Nat.lt_succ_self i), div_self (hk_ne i)]
  | succ m hm ih =>
    rw [ancProd_succ γ (by omega), ih]
    have h1m : 1 - ancBeta γ (m + 1) =
        (1 - γ ^ (2 * (m + 1))) / (1 - γ ^ (2 * (m + 2))) := by
      rw [ancBeta_eq_closed hγ₀.ne' hγsq (m + 1)]
      have hne := hk_ne (m + 1)
      have heq : 1 - γ ^ (2 * (m + 1)) * (1 - γ ^ 2) / (1 - γ ^ (2 * (m + 2))) =
          ((1 - γ ^ (2 * (m + 2))) - γ ^ (2 * (m + 1)) * (1 - γ ^ 2)) /
            (1 - γ ^ (2 * (m + 2))) := by
        field_simp [hne]
      rw [heq]
      congr 1
      rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]
      ring
    rw [h1m]
    have hm1 := hk_ne m
    have hm2 := hk_ne (m + 1)
    field_simp [hm1, hm2]

/-- Closed form $\prod_{j=i}^k (1 - \beta_j) = \frac{1 - \gamma^{2i}}{1 - \gamma^{2(k+1)}}$
for $0 < \gamma < 1$ and $1 \le i \le k + 1$. -/
lemma ancProd_eq_closed {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {i k : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k + 1) :
    ancProd γ i k = (1 - γ ^ (2 * i)) / (1 - γ ^ (2 * (k + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact ancProd_succ_eq_closed hγ₀ hγ₁ (by omega)

/-- At $\gamma = 1$, $\prod_{j=i+1}^k (1 - \beta_j) = \frac{i + 1}{k + 1}$ for $i \le k$. -/
lemma ancProd_one_discount {i k : ℕ} (hik : i ≤ k) :
    ancProd 1 (i + 1) k = ((i : ℝ) + 1) / ((k : ℝ) + 1) := by
  induction k, hik using Nat.le_induction with
  | base =>
    rw [ancProd_of_lt (Nat.lt_succ_self i), div_self (by positivity)]
  | succ m hm ih =>
    rw [ancProd_succ 1 (by omega), ih, ancBeta_one_discount]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hm1, hm2]
    ring

/-- The telescoping step difference coefficient $\beta_i - \beta_{i-1}(1 - \beta_i)$. -/
def ancCoeff (γ : ℝ) (i : ℕ) : ℝ :=
  ancBeta γ i - ancBeta γ (i - 1) * (1 - ancBeta γ i)

lemma ancCoeff_def (γ : ℝ) (i : ℕ) :
    ancCoeff γ i = ancBeta γ i - ancBeta γ (i - 1) * (1 - ancBeta γ i) := by
  simp [ancCoeff]

/-- At $\gamma = 1$, `ancCoeff 1 i = 0` for all $i \ge 1$. -/
@[simp]
lemma ancCoeff_one_discount {i : ℕ} (hi : 1 ≤ i) : ancCoeff 1 i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [ancCoeff_def, show m + 1 - 1 = m by omega, ancBeta_one_discount, ancBeta_one_discount]
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- For $0 < \gamma \le 1$ and $i \ge 1$, `ancCoeff γ i ≤ 0`. -/
lemma ancCoeff_nonpos {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    ancCoeff γ i ≤ 0 := by
  rcases eq_or_lt_of_le hγ₁ with rfl | hlt
  · simp [hi]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [ancCoeff_def, show m + 1 - 1 = m by omega]
    have hγsq : γ ^ 2 ≠ 1 := by nlinarith
    rw [ancBeta_eq_closed hγ₀.ne' hγsq (m + 1), ancBeta_eq_closed hγ₀.ne' hγsq m]
    have hm1 : 1 - γ ^ (2 * (m + 1)) ≠ 0 := by
      have : γ ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hγ₀.le hlt (by omega)
      linarith
    have hm2 : 1 - γ ^ (2 * (m + 2)) ≠ 0 := by
      have : γ ^ (2 * (m + 2)) < 1 := pow_lt_one₀ hγ₀.le hlt (by omega)
      linarith
    have hpos : 0 < 1 - γ ^ (2 * (m + 2)) := by
      have : γ ^ (2 * (m + 2)) < 1 := pow_lt_one₀ hγ₀.le hlt (by omega)
      linarith
    have hnum : γ ^ (2 * (m + 1)) * (1 - γ ^ 2) / (1 - γ ^ (2 * (m + 2))) -
        γ ^ (2 * m) * (1 - γ ^ 2) / (1 - γ ^ (2 * (m + 1))) *
          (1 - γ ^ (2 * (m + 1)) * (1 - γ ^ 2) / (1 - γ ^ (2 * (m + 2)))) =
        -(γ ^ (2 * m) * (1 - γ ^ 2) ^ 2) / (1 - γ ^ (2 * (m + 2))) := by
      have h1m : 1 - γ ^ (2 * (m + 1)) * (1 - γ ^ 2) / (1 - γ ^ (2 * (m + 2))) =
          (1 - γ ^ (2 * (m + 1))) / (1 - γ ^ (2 * (m + 2))) := by
        field_simp [hm2]
        rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]
        ring
      rw [h1m]
      field_simp [hm1, hm2]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    rw [hnum]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hpos.le

/-- Closed form of `(ancCoeff γ i) * (ancProd γ (i + 1) k)` for $0 < \gamma < 1$ and
$1 \le i \le k$. -/
lemma ancCoeff_mul_ancProd_closed {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {i k : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) :
    ancCoeff γ i * ancProd γ (i + 1) k =
      -(γ ^ (2 * (i - 1)) * (1 - γ ^ 2) ^ 2 / (1 - γ ^ (2 * (k + 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [ancCoeff_def, show m + 1 - 1 = m by omega, ancProd_succ_eq_closed hγ₀ hγ₁ hik]
  have hγsq : γ ^ 2 ≠ 1 := by nlinarith
  rw [ancBeta_eq_closed hγ₀.ne' hγsq (m + 1), ancBeta_eq_closed hγ₀.ne' hγsq m]
  have hm1 : 1 - γ ^ (2 * (m + 1)) ≠ 0 := by
    have : γ ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hm2 : 1 - γ ^ (2 * (m + 2)) ≠ 0 := by
    have : γ ^ (2 * (m + 2)) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hk1 : 1 - γ ^ (2 * (k + 1)) ≠ 0 := by
    have : γ ^ (2 * (k + 1)) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have h1m : 1 - γ ^ (2 * (m + 1)) * (1 - γ ^ 2) / (1 - γ ^ (2 * (m + 2))) =
      (1 - γ ^ (2 * (m + 1))) / (1 - γ ^ (2 * (m + 2))) := by
    field_simp [hm2]
    rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]
    ring
  rw [h1m]
  field_simp [hm1, hm2, hk1]
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
  ring

/-! ### Convergence Rate Coefficients, Taylor Expansions, and Comparisons -/

/-- First rate coefficient
$\frac{(\gamma^{-1}-\gamma)(1+2\gamma-\gamma^{k+1})}{(\gamma^{k+1})^{-1}-\gamma^{k+1}}$
for Bellman consistency and optimality (`thm::Anc-VIE`, `thm::Anc-VIC`). -/
def rateCoeff₁ (γ : ℝ) (k : ℕ) : ℝ :=
  (γ⁻¹ - γ) * (1 + 2 * γ - γ ^ (k + 1)) / ((γ ^ (k + 1))⁻¹ - γ ^ (k + 1))

/-- Second rate coefficient
$\frac{(\gamma^{-1}-\gamma)(1+\gamma-\gamma^{k+1})}{(\gamma^{k+1})^{-1}-\gamma^{k+1}}$
for Bellman consistency and optimality (`thm::Anc-VIE`, `thm::Anc-VIC`) under monotone
initialization. -/
def rateCoeff₂ (γ : ℝ) (k : ℕ) : ℝ :=
  (γ⁻¹ - γ) * (1 + γ - γ ^ (k + 1)) / ((γ ^ (k + 1))⁻¹ - γ ^ (k + 1))

/-- Distance-to-solution comparison coefficient
$\gamma^k \frac{(1+\gamma)(1+2\gamma-\gamma^{k+1})}{1-\gamma^{2k+2}}$. -/
def distCoeff (γ : ℝ) (k : ℕ) : ℝ :=
  γ ^ k * ((1 + γ) * (1 + 2 * γ - γ ^ (k + 1))) / (1 - γ ^ (2 * k + 2))

/-- Complexity lower-bound coefficient $\frac{\gamma^k}{\sum_{i=0}^k \gamma^i}$. -/
def lowerBoundCoeff (γ : ℝ) (k : ℕ) : ℝ :=
  γ ^ k / ∑ i ∈ Finset.range (k + 1), γ ^ i

/-- Approximate-VI error coefficient
$\frac{1+\gamma}{1+\gamma^{k+1}} \frac{1-\gamma^k}{1-\gamma}$. -/
def apxErrCoeff (γ : ℝ) (k : ℕ) : ℝ :=
  (1 + γ) / (1 + γ ^ (k + 1)) * ((1 - γ ^ k) / (1 - γ))

lemma rateCoeff₁_def (γ : ℝ) (k : ℕ) : rateCoeff₁ γ k =
    (γ⁻¹ - γ) * (1 + 2 * γ - γ ^ (k + 1)) / ((γ ^ (k + 1))⁻¹ - γ ^ (k + 1)) := by
  simp [rateCoeff₁]

lemma rateCoeff₂_def (γ : ℝ) (k : ℕ) : rateCoeff₂ γ k =
    (γ⁻¹ - γ) * (1 + γ - γ ^ (k + 1)) / ((γ ^ (k + 1))⁻¹ - γ ^ (k + 1)) := by
  simp [rateCoeff₂]

lemma distCoeff_def (γ : ℝ) (k : ℕ) : distCoeff γ k =
    γ ^ k * ((1 + γ) * (1 + 2 * γ - γ ^ (k + 1))) / (1 - γ ^ (2 * k + 2)) := by
  simp [distCoeff]

lemma lowerBoundCoeff_def (γ : ℝ) (k : ℕ) :
    lowerBoundCoeff γ k = γ ^ k / ∑ i ∈ Finset.range (k + 1), γ ^ i := by
  simp [lowerBoundCoeff]

lemma apxErrCoeff_def (γ : ℝ) (k : ℕ) :
    apxErrCoeff γ k = (1 + γ) / (1 + γ ^ (k + 1)) * ((1 - γ ^ k) / (1 - γ)) := by
  simp [apxErrCoeff]

/-- Simplified positive-denominator form of `rateCoeff₁ γ k` for $\gamma \neq 0$,
$\gamma^{k+1} \neq \pm 1$. -/
lemma rateCoeff₁_eq_mul_div {γ : ℝ} (hγ₀ : γ ≠ 0) {k : ℕ} (hk1 : 1 - γ ^ (2 * k + 2) ≠ 0) :
    rateCoeff₁ γ k =
      γ ^ k * ((1 - γ ^ 2) * (1 + 2 * γ - γ ^ (k + 1))) / (1 - γ ^ (2 * k + 2)) := by
  rw [rateCoeff₁_def]
  have hpow : γ ^ (k + 1) ≠ 0 := pow_ne_zero _ hγ₀
  have hden : (γ ^ (k + 1))⁻¹ - γ ^ (k + 1) ≠ 0 := by
    intro h
    apply hk1
    have h1 : 1 - (γ ^ (k + 1)) ^ 2 = 0 := by
      have : (γ ^ (k + 1))⁻¹ - γ ^ (k + 1) = (1 - (γ ^ (k + 1)) ^ 2) / γ ^ (k + 1) := by
        field_simp [hpow]
      rw [this, div_eq_zero_iff] at h
      exact h.resolve_right hpow
    rw [show 2 * k + 2 = (k + 1) * 2 by omega, pow_mul, sq]
    simpa [sq] using h1
  rw [div_eq_div_iff hden hk1]
  have h1 : γ⁻¹ - γ = (1 - γ ^ 2) / γ := by field_simp [hγ₀]
  have h2 : (γ ^ (k + 1))⁻¹ - γ ^ (k + 1) = (1 - γ ^ (2 * k + 2)) / γ ^ (k + 1) := by
    rw [show 2 * k + 2 = (k + 1) * 2 by omega, pow_mul]
    field_simp [hpow]
  rw [h1, h2, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff hγ₀ hpow,
    pow_succ]
  ring

/-- Simplified positive-denominator form of `rateCoeff₂ γ k` for $\gamma \neq 0$,
$\gamma^{k+1} \neq \pm 1$. -/
lemma rateCoeff₂_eq_mul_div {γ : ℝ} (hγ₀ : γ ≠ 0) {k : ℕ} (hk1 : 1 - γ ^ (2 * k + 2) ≠ 0) :
    rateCoeff₂ γ k =
      γ ^ k * ((1 - γ ^ 2) * (1 + γ - γ ^ (k + 1))) / (1 - γ ^ (2 * k + 2)) := by
  rw [rateCoeff₂_def]
  have hpow : γ ^ (k + 1) ≠ 0 := pow_ne_zero _ hγ₀
  have hden : (γ ^ (k + 1))⁻¹ - γ ^ (k + 1) ≠ 0 := by
    intro h
    apply hk1
    have h1 : 1 - (γ ^ (k + 1)) ^ 2 = 0 := by
      have : (γ ^ (k + 1))⁻¹ - γ ^ (k + 1) = (1 - (γ ^ (k + 1)) ^ 2) / γ ^ (k + 1) := by
        field_simp [hpow]
      rw [this, div_eq_zero_iff] at h
      exact h.resolve_right hpow
    rw [show 2 * k + 2 = (k + 1) * 2 by omega, pow_mul, sq]
    simpa [sq] using h1
  rw [div_eq_div_iff hden hk1]
  have h1 : γ⁻¹ - γ = (1 - γ ^ 2) / γ := by field_simp [hγ₀]
  have h2 : (γ ^ (k + 1))⁻¹ - γ ^ (k + 1) = (1 - γ ^ (2 * k + 2)) / γ ^ (k + 1) := by
    rw [show 2 * k + 2 = (k + 1) * 2 by omega, pow_mul]
    field_simp [hpow]
  rw [h1, h2, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff hγ₀ hpow,
    pow_succ]
  ring

lemma rateCoeff₁_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (k : ℕ) : 0 ≤ rateCoeff₁ γ k := by
  rcases eq_or_lt_of_le hγ₀ with rfl | hpos
  · simp [rateCoeff₁]
  · have hden : 1 - γ ^ (2 * k + 2) ≠ 0 := by
      have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀ hγ₁ (by omega)
      linarith
    rw [rateCoeff₁_eq_mul_div hpos.ne' hden]
    have h1 : 0 ≤ 1 - γ ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 + 2 * γ - γ ^ (k + 1) := by
      have : γ ^ (k + 1) ≤ 1 := pow_le_one₀ hγ₀ hγ₁.le
      linarith
    have h3 : 0 < 1 - γ ^ (2 * k + 2) := by
      have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀ hγ₁ (by omega)
      linarith
    positivity

lemma rateCoeff₂_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (k : ℕ) : 0 ≤ rateCoeff₂ γ k := by
  rcases eq_or_lt_of_le hγ₀ with rfl | hpos
  · simp [rateCoeff₂]
  · have hden : 1 - γ ^ (2 * k + 2) ≠ 0 := by
      have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀ hγ₁ (by omega)
      linarith
    rw [rateCoeff₂_eq_mul_div hpos.ne' hden]
    have h1 : 0 ≤ 1 - γ ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 + γ - γ ^ (k + 1) := by
      have : γ ^ (k + 1) ≤ 1 := pow_le_one₀ hγ₀ hγ₁.le
      linarith
    have h3 : 0 < 1 - γ ^ (2 * k + 2) := by
      have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀ hγ₁ (by omega)
      linarith
    positivity

/-- Exact identity evaluating the second-rate coefficient sum in `AnchoredVI.tex:936`
for $0 < \gamma < 1$. -/
lemma rateCoeff₂_eq_sum {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) +
      ancBeta γ k = rateCoeff₂ γ k := by
  have hγsq : γ ^ 2 ≠ 1 := by nlinarith
  have hk_ne : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1) =
        γ ^ k * (1 - γ ^ 2) ^ 2 / (1 - γ ^ (2 * k + 2)) * γ ^ (i - 1) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [abs_of_nonpos (ancCoeff_nonpos hγ₀ hγ₁.le hi.1), neg_mul,
      ancCoeff_mul_ancProd_closed hγ₀ hγ₁ hi.1 hi.2, neg_neg]
    have hexp1 : 2 * (i - 1) + (k - i + 1) = k + (i - 1) := by omega
    rw [div_mul_eq_mul_div, mul_right_comm _ ((1 - γ ^ 2) ^ 2), ← pow_add, hexp1,
      pow_add, show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_idx : ∑ i ∈ Finset.Icc 1 k, γ ^ (i - 1) = ∑ j ∈ Finset.range k, γ ^ j := by
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega,
        by simp⟩)
      (fun _ _ ↦ rfl)
  have hgeom : (∑ j ∈ Finset.range k, γ ^ j) * (1 - γ) = 1 - γ ^ k := by
    have := geom_sum_mul γ k
    linarith
  have hsub1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [hsum_idx, show ∑ j ∈ Finset.range k, γ ^ j = (1 - γ ^ k) / (1 - γ) from
    eq_div_of_mul_eq hsub1 hgeom]
  rw [ancBeta_eq_closed hγ₀.ne' hγsq k, rateCoeff₂_eq_mul_div hγ₀.ne' hk_ne]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  have hfac : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
  rw [hfac]
  field_simp [hsub1, hk_ne]
  rw [show 2 * k = k + k by omega, pow_add]
  ring

/-- Exact identity evaluating the first-rate coefficient sum in `AnchoredVI.tex:853`
for $0 < \gamma < 1$. -/
lemma rateCoeff₁_eq_sum {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, |ancCoeff γ i| * ancProd γ (i + 1) k * γ ^ (k - i + 1)) +
      ancBeta γ k + γ ^ (k + 1) * ancProd γ 1 k = rateCoeff₁ γ k := by
  have hk_ne : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  rw [rateCoeff₂_eq_sum hγ₀ hγ₁ k, rateCoeff₂_eq_mul_div hγ₀.ne' hk_ne,
    rateCoeff₁_eq_mul_div hγ₀.ne' hk_ne,
    ancProd_eq_closed hγ₀ hγ₁ (by omega) (by omega),
    show 2 * 1 = 2 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  rw [show γ ^ (k + 1) * ((1 - γ ^ 2) / (1 - γ ^ (2 * k + 2))) =
    γ ^ k * (γ * (1 - γ ^ 2)) / (1 - γ ^ (2 * k + 2)) by rw [pow_succ]; ring]
  field_simp [hk_ne]
  ring

/-- Exact closed form for the approximate-VI error sum
$\sum_{i=1}^k \Pi_{j=i}^k (1 - \beta_j) \gamma^{k-i}$ multiplied by $1 + \gamma$. -/
lemma apxErrCoeff_eq_sum {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    (1 + γ) * ∑ i ∈ Finset.Icc 1 k, ancProd γ i k * γ ^ (k - i) = apxErrCoeff γ k := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have h1p : 1 + γ ^ (k + 1) ≠ 0 := by positivity
  have hk_ne : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      ancProd γ i k * γ ^ (k - i) =
        (γ ^ (k - i) - γ ^ (k + i)) / (1 - γ ^ (2 * k + 2)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [ancProd_eq_closed hγ₀ hγ₁ hi.1 (by omega), show 2 * (k + 1) = 2 * k + 2 by omega]
    have hexp : 2 * i + (k - i) = k + i := by omega
    rw [div_mul_eq_mul_div, sub_mul, one_mul, ← pow_add, hexp]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hsum_sub : ∑ i ∈ Finset.Icc 1 k, (γ ^ (k - i) - γ ^ (k + i)) =
      ∑ i ∈ Finset.Icc 1 k, γ ^ (k - i) - ∑ i ∈ Finset.Icc 1 k, γ ^ (k + i) :=
    Finset.sum_sub_distrib _ _
  have hleft : ∑ i ∈ Finset.Icc 1 k, γ ^ (k - i) = ∑ j ∈ Finset.range k, γ ^ j := by
    refine Finset.sum_bij (fun i _ ↦ k - i)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨k - j, by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega,
        by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  have hright : ∑ i ∈ Finset.Icc 1 k, γ ^ (k + i) =
      γ ^ (k + 1) * ∑ j ∈ Finset.range k, γ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega,
        by simp⟩)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [← pow_add, show k + 1 + (i - 1) = k + i by omega])
  have hgeom : (∑ j ∈ Finset.range k, γ ^ j) * (1 - γ) = 1 - γ ^ k := by
    have := geom_sum_mul γ k
    linarith
  rw [hsum_sub, hleft, hright, show ∑ j ∈ Finset.range k, γ ^ j = (1 - γ ^ k) / (1 - γ) from
    eq_div_of_mul_eq h1γ hgeom]
  rw [apxErrCoeff_def]
  have hfac : 1 - γ ^ (2 * k + 2) = (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) := by
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]
    ring
  have hsubk1 : 1 - γ ^ (k + 1) ≠ 0 := by
    have : γ ^ (k + 1) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  rw [hfac]
  field_simp [h1γ, h1p, hsubk1]

/-- Sharpness and monotonicity helper for `lem::Apx-Anc-VI-2` (`AnchoredVI.tex:1770, 1781`):
$\max\{\gamma^{k+1} \Pi_{j=1}^k(1-\beta_j), \beta_k\} = \gamma^{k+1}\Pi_{j=1}^k(1-\beta_j)
\le \mathrm{rateCoeff}_2(\gamma, k)$ for $0 < \gamma < 1$ and $k \ge 1$. -/
lemma max_tail_ancBeta_le_rateCoeff₂ {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {k : ℕ} (hk : 1 ≤ k) :
    max (γ ^ (k + 1) * ancProd γ 1 k) (ancBeta γ k) ≤ rateCoeff₂ γ k := by
  have hγsq : γ ^ 2 ≠ 1 := by nlinarith
  have hk_ne : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hpos_den : 0 < 1 - γ ^ (2 * k + 2) := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hpos_1g2 : 0 ≤ 1 - γ ^ 2 := by nlinarith
  have h1 : γ ^ (k + 1) * ancProd γ 1 k =
      γ ^ (k + 1) * (1 - γ ^ 2) / (1 - γ ^ (2 * k + 2)) := by
    rw [ancProd_eq_closed hγ₀ hγ₁ (by omega) (by omega), show 2 * 1 = 2 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    ring
  have h2 : ancBeta γ k = γ ^ (2 * k) * (1 - γ ^ 2) / (1 - γ ^ (2 * k + 2)) := by
    rw [ancBeta_eq_closed hγ₀.ne' hγsq k, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hle_beta : ancBeta γ k ≤ γ ^ (k + 1) * ancProd γ 1 k := by
    rw [h1, h2]
    refine div_le_div_of_nonneg_right ?_ hpos_den.le
    refine mul_le_mul_of_nonneg_right ?_ hpos_1g2
    exact pow_le_pow_of_le_one hγ₀.le hγ₁.le (by omega)
  rw [max_eq_left hle_beta, h1, rateCoeff₂_eq_mul_div hγ₀.ne' hk_ne]
  refine div_le_div_of_nonneg_right ?_ hpos_den.le
  have hnum : γ ^ (k + 1) * (1 - γ ^ 2) = γ ^ k * (1 - γ ^ 2) * γ := by
    rw [pow_succ]; ring
  rw [hnum]
  have hle_coeff : γ ≤ 1 + γ - γ ^ (k + 1) := by
    have : γ ^ (k + 1) ≤ 1 := pow_le_one₀ hγ₀.le hγ₁.le
    linarith
  calc γ ^ k * (1 - γ ^ 2) * γ ≤ γ ^ k * (1 - γ ^ 2) * (1 + γ - γ ^ (k + 1)) := by
        gcongr
    _ = γ ^ k * ((1 - γ ^ 2) * (1 + γ - γ ^ (k + 1))) := by ring

/-! ### Taylor $O(\epsilon^2)$ Expansions (`thm::Anc-VIE`) -/

private lemma isBigO_one_of_forall_abs_le {h : ℝ → ℝ} (C : ℝ)
    (hb : ∀ ε : ℝ, |ε| ≤ 1 → |h ε| ≤ C) :
    h =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε
  have habs : |ε| ≤ 1 := by
    have hlt := Metric.mem_ball.mp hε
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  simpa [Real.norm_eq_abs] using hb ε habs

private lemma pow_one_sub_sub_linear_isBigO (m : ℕ) :
    (fun ε : ℝ ↦ (1 - ε) ^ m - (1 - (m : ℝ) * ε)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, sub_self]
    exact isBigO_zero _ _
  | succ m ih =>
    have hlin : (fun ε : ℝ ↦ (1 - ε) ^ (m + 1) - (1 - ((m + 1 : ℕ) : ℝ) * ε)) =
        fun ε : ℝ ↦ ((1 - ε) ^ m - (1 - (m : ℝ) * ε)) * (1 - ε) + (m : ℝ) * ε ^ 2 := by
      ext ε
      push_cast
      rw [pow_succ]
      ring
    rw [hlin]
    have h1s : (fun ε : ℝ ↦ 1 - ε) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_one_of_forall_abs_le 2 fun ε hε ↦
        abs_le.mpr ⟨by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2],
          by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2]⟩
    have hmul : (fun ε : ℝ ↦ ((1 - ε) ^ m - (1 - (m : ℝ) * ε)) * (1 - ε)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) := by
      simpa using ih.mul h1s
    exact hmul.add ((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left (m : ℝ))

private lemma pow_one_sub_sub_quad_isBigO (m : ℕ) :
    (fun ε : ℝ ↦
      (1 - ε) ^ m - (1 - (m : ℝ) * ε + (m : ℝ) * ((m : ℝ) - 1) / 2 * ε ^ 2)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 3) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, zero_div, add_zero, sub_self]
    exact isBigO_zero _ _
  | succ m ih =>
    have hlin : (fun ε : ℝ ↦ (1 - ε) ^ (m + 1) -
        (1 - ((m + 1 : ℕ) : ℝ) * ε +
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2 * ε ^ 2)) =
        fun ε : ℝ ↦ ((1 - ε) ^ m - (1 - (m : ℝ) * ε +
          (m : ℝ) * ((m : ℝ) - 1) / 2 * ε ^ 2)) * (1 - ε) -
          (m : ℝ) * ((m : ℝ) - 1) / 2 * ε ^ 3 := by
      ext ε
      push_cast
      rw [pow_succ]
      ring
    rw [hlin]
    have h1s : (fun ε : ℝ ↦ 1 - ε) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_one_of_forall_abs_le 2 fun ε hε ↦
        abs_le.mpr ⟨by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2],
          by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2]⟩
    have hmul : (fun ε : ℝ ↦ ((1 - ε) ^ m - (1 - (m : ℝ) * ε +
        (m : ℝ) * ((m : ℝ) - 1) / 2 * ε ^ 2)) * (1 - ε)) =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
      simpa using ih.mul h1s
    exact hmul.sub ((isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝 0)).const_mul_left
      ((m : ℝ) * ((m : ℝ) - 1) / 2))

private lemma div_one_sub_pow_isBigO_one (m : ℕ) (hm : 1 ≤ m) :
    (fun ε : ℝ ↦ ε / (1 - (1 - ε) ^ m)) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  have hball : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), dist ε 0 < 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  filter_upwards [hball, self_mem_nhdsWithin] with ε hε hne
  have hne' : ε ≠ 0 := hne
  have habs : |ε| ≤ 1 := by
    rw [Real.dist_eq, sub_zero] at hε
    exact hε.le
  have hnn : 0 ≤ 1 - ε := by linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
  have hgeom : (1 - ε) ^ m - 1 = (∑ i ∈ Finset.range m, (1 - ε) ^ i) * (1 - ε - 1) :=
    (geom_sum_mul (1 - ε) m).symm
  have hfac : 1 - (1 - ε) ^ m = ε * ∑ i ∈ Finset.range m, (1 - ε) ^ i := by
    linarith [hgeom]
  have hge1 : 1 ≤ ∑ i ∈ Finset.range m, (1 - ε) ^ i := by
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    simpa using Finset.single_le_sum (fun i _ ↦ pow_nonneg hnn i) h0
  rw [hfac, show ε / (ε * ∑ i ∈ Finset.range m, (1 - ε) ^ i) =
    1 / ∑ i ∈ Finset.range m, (1 - ε) ^ i by field_simp [hne']]
  rw [Real.norm_eq_abs, abs_div, abs_one, Real.norm_of_nonneg (by positivity)]
  rw [one_mul, abs_of_pos (by linarith)]
  exact div_le_one_of_le₀ hge1 (by linarith)

private lemma eventually_mem_punctured_half :
    ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), ε ≠ 0 ∧ |ε| < 1 / 2 := by
  have hball : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), dist ε 0 < 1 / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with ε hε hne
  rw [Real.dist_eq, sub_zero] at hε
  exact ⟨hne, hε⟩

private lemma rateCoeff_taylor_common (k : ℕ) (c a b c₀ c₁ : ℝ)
    {C : ℝ → ℝ}
    (hC : C =ᶠ[𝓝[≠] (0 : ℝ)]
      fun ε ↦ ((1 - ε) ^ k * (1 - (1 - ε) ^ 2) * (1 + c * (1 - ε) - (1 - ε) ^ (k + 1)) -
        (a + b * ε) * (1 - (1 - ε) ^ (2 * k + 2))) / (1 - (1 - ε) ^ (2 * k + 2)))
    (hpoly : ∀ ε : ℝ,
      (1 - (k : ℝ) * ε) * (2 - ε) * (c + ((k : ℝ) + 1 - c) * ε) * ε -
        (a + b * ε) * ((2 * (k : ℝ) + 2) * ε -
          (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2) = (c₀ + c₁ * ε) * ε ^ 3) :
    C =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
  let num : ℝ → ℝ := fun ε ↦
    (1 - ε) ^ k * (1 - (1 - ε) ^ 2) * (1 + c * (1 - ε) - (1 - ε) ^ (k + 1)) -
      (a + b * ε) * (1 - (1 - ε) ^ (2 * k + 2))
  have h_num : num =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
    let P1 : ℝ → ℝ := fun ε ↦ 1 - (k : ℝ) * ε
    let Q1 : ℝ → ℝ := fun ε ↦ (1 - ε) ^ k
    let Q2 : ℝ → ℝ := fun ε ↦ 1 + c * (1 - ε) - (1 - ε) ^ (k + 1)
    let Q3 : ℝ → ℝ := fun ε ↦ 1 - (1 - ε) ^ (2 * k + 2)
    have hQ1 : (fun ε ↦ Q1 ε - P1 ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
      pow_one_sub_sub_linear_isBigO k
    have hQ2 : (fun ε ↦ Q2 ε - (c + ((k : ℝ) + 1 - c) * ε)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
      have hsub := (pow_one_sub_sub_linear_isBigO (k + 1)).neg_left
      refine hsub.congr' (Eventually.of_forall fun ε ↦ ?_) (EventuallyEq.refl _ _)
      simp only [Q2]; push_cast; ring
    have hQ3 : (fun ε ↦ Q3 ε - ((2 * (k : ℝ) + 2) * ε -
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
      have hsub := (pow_one_sub_sub_quad_isBigO (2 * k + 2)).neg_left
      refine hsub.congr' (Eventually.of_forall fun ε ↦ ?_) (EventuallyEq.refl _ _)
      simp only [Q3]; push_cast; ring
    have hsplit : num = fun ε ↦
        ((Q1 ε - P1 ε) * (2 - ε) * Q2 ε * ε +
          P1 ε * (2 - ε) * (Q2 ε - (c + ((k : ℝ) + 1 - c) * ε)) * ε) -
          (a + b * ε) * (Q3 ε - ((2 * (k : ℝ) + 2) * ε -
            (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2)) +
          (P1 ε * (2 - ε) * (c + ((k : ℝ) + 1 - c) * ε) * ε -
            (a + b * ε) * ((2 * (k : ℝ) + 2) * ε -
              (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2)) := by
      ext ε; dsimp only [num, P1, Q1, Q2, Q3]; ring
    rw [hsplit]
    have h1 : (fun ε : ℝ ↦ (Q1 ε - P1 ε) * (2 - ε) * Q2 ε * ε) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3) := by
      have hc2 : (fun ε : ℝ ↦ (2 - ε) * Q2 ε) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
        refine isBigO_one_of_forall_abs_le (3 * (1 + |c| * 2 + (2 : ℝ) ^ (k + 1))) fun ε hε ↦ ?_
        have h1e : |1 - ε| ≤ 2 :=
          abs_le.mpr ⟨by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2],
            by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2]⟩
        have h2e : |2 - ε| ≤ 3 :=
          abs_le.mpr ⟨by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2],
            by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2]⟩
        have hpow : |(1 - ε) ^ (k + 1)| ≤ (2 : ℝ) ^ (k + 1) := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1e _
        have hq2 : |Q2 ε| ≤ 1 + |c| * 2 + (2 : ℝ) ^ (k + 1) := by
          dsimp only [Q2]
          calc |1 + c * (1 - ε) - (1 - ε) ^ (k + 1)|
              ≤ |1 + c * (1 - ε)| + |(1 - ε) ^ (k + 1)| := abs_sub _ _
            _ ≤ (|1| + |c * (1 - ε)|) + |(1 - ε) ^ (k + 1)| := add_le_add_left (abs_add_le _ _) _
            _ ≤ 1 + |c| * 2 + (2 : ℝ) ^ (k + 1) := by
                rw [abs_one, abs_mul]
                gcongr
        rw [abs_mul]
        exact mul_le_mul h2e hq2 (abs_nonneg _) (by norm_num)
      have hmul := (hQ1.mul hc2).mul (isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0))
      exact hmul.congr (fun ε ↦ by ring) (fun ε ↦ by ring)
    have h2 : (fun ε : ℝ ↦ P1 ε * (2 - ε) * (Q2 ε - (c + ((k : ℝ) + 1 - c) * ε)) * ε) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3) := by
      have hc1 : (fun ε : ℝ ↦ P1 ε * (2 - ε)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
        refine isBigO_one_of_forall_abs_le ((1 + (k : ℝ)) * 3) fun ε hε ↦ ?_
        have hp : |P1 ε| ≤ 1 + (k : ℝ) := by
          dsimp only [P1]
          calc |1 - (k : ℝ) * ε| ≤ |1| + |(k : ℝ) * ε| := abs_sub _ _
            _ = 1 + (k : ℝ) * |ε| := by rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            _ ≤ 1 + (k : ℝ) := by nlinarith [(abs_le.mp hε).1, (abs_le.mp hε).2]
        have h2e : |2 - ε| ≤ 3 :=
          abs_le.mpr ⟨by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2],
            by linarith [(abs_le.mp hε).1, (abs_le.mp hε).2]⟩
        rw [abs_mul]
        exact mul_le_mul hp h2e (abs_nonneg _) (by positivity)
      have hmul := (hc1.mul hQ2).mul (isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0))
      exact hmul.congr (fun ε ↦ by ring) (fun ε ↦ by ring)
    have h3 : (fun ε : ℝ ↦ (a + b * ε) * (Q3 ε - ((2 * (k : ℝ) + 2) * ε -
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2))) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3) := by
      have hca : (fun ε : ℝ ↦ a + b * ε) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_one_of_forall_abs_le (|a| + |b|) fun ε hε ↦ by
          calc |a + b * ε| ≤ |a| + |b * ε| := abs_add_le _ _
            _ = |a| + |b| * |ε| := by rw [abs_mul]
            _ ≤ |a| + |b| := by nlinarith [abs_nonneg b, (abs_le.mp hε).1, (abs_le.mp hε).2]
      simpa using hca.mul hQ3
    have h4 : (fun ε : ℝ ↦ P1 ε * (2 - ε) * (c + ((k : ℝ) + 1 - c) * ε) * ε -
        (a + b * ε) * ((2 * (k : ℝ) + 2) * ε -
          (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3) := by
      have hfn : (fun ε : ℝ ↦ P1 ε * (2 - ε) * (c + ((k : ℝ) + 1 - c) * ε) * ε -
          (a + b * ε) * ((2 * (k : ℝ) + 2) * ε -
            (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) / 2 * ε ^ 2)) =
          fun ε : ℝ ↦ (c₀ + c₁ * ε) * ε ^ 3 :=
        funext fun ε ↦ by dsimp only [P1]; exact hpoly ε
      rw [hfn]
      have hlin : (fun ε : ℝ ↦ c₀ + c₁ * ε) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_one_of_forall_abs_le (|c₀| + |c₁|) fun ε hε ↦ by
          calc |c₀ + c₁ * ε| ≤ |c₀| + |c₁ * ε| := abs_add_le _ _
            _ = |c₀| + |c₁| * |ε| := by rw [abs_mul]
            _ ≤ |c₀| + |c₁| := by nlinarith [abs_nonneg c₁, (abs_le.mp hε).1, (abs_le.mp hε).2]
      simpa using hlin.mul (isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝 0))
    exact ((h1.add h2).sub h3).add h4
  have hnum_ne : num =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 3) := h_num.mono nhdsWithin_le_nhds
  have heq : (fun ε : ℝ ↦ num ε / (1 - (1 - ε) ^ (2 * k + 2))) =ᶠ[𝓝[≠] 0]
      (fun ε : ℝ ↦ (num ε / ε) * (ε / (1 - (1 - ε) ^ (2 * k + 2)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    field_simp [hε']
  have hq : (fun ε : ℝ ↦ num ε / ε) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hdiv : (fun ε : ℝ ↦ num ε / ε) =O[𝓝[≠] 0] (fun ε : ℝ ↦ ε ^ 3 * ε⁻¹) := by
      simpa only [div_eq_mul_inv] using hnum_ne.mul (isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _)
    refine hdiv.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    field_simp [hε']
  have hratio : (fun ε : ℝ ↦ num ε / (1 - (1 - ε) ^ (2 * k + 2))) =O[𝓝[≠] 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
    refine ((hq.mul (div_one_sub_pow_isBigO_one (2 * k + 2) (by omega))).congr'
      (EventuallyEq.refl _ _) (Eventually.of_forall fun ε ↦ mul_one _)).congr'
      heq.symm (EventuallyEq.refl _ _)
  exact hratio.congr' hC.symm (EventuallyEq.refl _ _)

/-- First-rate Taylor expansion for `thm::Anc-VIE` (`AnchoredVI.tex:275, 945`) as
$\epsilon = 1 - \gamma \to 0$. -/
lemma rateCoeff₁_taylor (k : ℕ) :
    (fun ε : ℝ ↦ rateCoeff₁ (1 - ε) k -
      (2 / ((k : ℝ) + 1) + ((k : ℝ) - 1) / ((k : ℝ) + 1) * ε)) =O[𝓝[≠] 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  refine rateCoeff_taylor_common k 2 (2 / ((k : ℝ) + 1)) (((k : ℝ) - 1) / ((k : ℝ) + 1))
    (2 * (k : ℝ)) ((k : ℝ) ^ 2 - (k : ℝ)) ?_ fun ε ↦ ?_
  · filter_upwards [eventually_mem_punctured_half] with ε ⟨hε₀, hεh⟩
    have hγ₀ : 1 - ε ≠ 0 := by linarith [abs_lt.mp hεh]
    have hγpos : 0 < 1 - ε := by linarith [abs_lt.mp hεh]
    have hγne : 1 - ε ≠ 1 := by intro h; exact hε₀ (by linarith)
    have hk_ne : 1 - (1 - ε) ^ (2 * k + 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hγne with hlt | hgt
      · have : (1 - ε) ^ (2 * k + 2) < 1 := pow_lt_one₀ hγpos.le hlt (by omega)
        linarith
      · have : 1 < (1 - ε) ^ (2 * k + 2) := one_lt_pow₀ hgt (by omega)
        linarith
    rw [rateCoeff₁_eq_mul_div hγ₀ hk_ne]
    field_simp [hk_ne]
  · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring

/-- Second-rate Taylor expansion for `thm::Anc-VIE` (`AnchoredVI.tex:283, 946`) as
$\epsilon = 1 - \gamma \to 0$. -/
lemma rateCoeff₂_taylor (k : ℕ) :
    (fun ε : ℝ ↦ rateCoeff₂ (1 - ε) k -
      (1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) * ε)) =O[𝓝[≠] 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  refine rateCoeff_taylor_common k 1 (1 / ((k : ℝ) + 1)) ((k : ℝ) / ((k : ℝ) + 1))
    (k : ℝ) ((k : ℝ) ^ 2) ?_ fun ε ↦ ?_
  · filter_upwards [eventually_mem_punctured_half] with ε ⟨hε₀, hεh⟩
    have hγ₀ : 1 - ε ≠ 0 := by linarith [abs_lt.mp hεh]
    have hγpos : 0 < 1 - ε := by linarith [abs_lt.mp hεh]
    have hγne : 1 - ε ≠ 1 := by intro h; exact hε₀ (by linarith)
    have hk_ne : 1 - (1 - ε) ^ (2 * k + 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hγne with hlt | hgt
      · have : (1 - ε) ^ (2 * k + 2) < 1 := pow_lt_one₀ hγpos.le hlt (by omega)
        linarith
      · have : 1 < (1 - ε) ^ (2 * k + 2) := one_lt_pow₀ hgt (by omega)
        linarith
    rw [rateCoeff₂_eq_mul_div hγ₀ hk_ne]
    field_simp [hk_ne]
  · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring

/-! ### Rate Comparisons, Factor-4 Optimality, and Distance-to-Solution Bounds -/

/-- At step $k = 0$, `rateCoeff₁ γ 0` equals the standard VI bound $\gamma^0 (1 + \gamma)$. -/
lemma rateCoeff₁_zero_eq_vi {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    rateCoeff₁ γ 0 = γ ^ 0 * (1 + γ) := by
  have hden : 1 - γ ^ (2 * 0 + 2) ≠ 0 := by simp; nlinarith
  rw [rateCoeff₁_eq_mul_div hγ₀.ne' hden]
  have h1g : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have h1p : 1 + γ ≠ 0 := by linarith
  rw [show 1 - γ ^ (2 * 0 + 2) = (1 - γ) * (1 + γ) by ring]
  simp only [pow_zero, one_mul, zero_add, pow_one]
  field_simp [h1g, h1p]
  ring

/-- Counterexample witnessing that strict inequality `rateCoeff₁ γ k < γ^k (1 + γ)`
claimed at `AnchoredVI.tex:293` fails at $k = 0$ and $\gamma = 1 / 2$. -/
theorem not_rateCoeff₁_lt_vi_at_zero :
    ¬ rateCoeff₁ (1 / 2) 0 < (1 / 2 : ℝ) ^ 0 * (1 + 1 / 2) := by
  rw [rateCoeff₁_zero_eq_vi (by norm_num) (by norm_num)]
  exact lt_irrefl _

/-- For $\gamma \ge 1/2$ and $0 < \gamma < 1$, `rateCoeff₁ γ k ≤ γ^k * (1 + γ)` for all $k$. -/
lemma rateCoeff₁_le_vi {γ : ℝ} (hγ₀ : 1 / 2 ≤ γ) (hγ₁ : γ < 1) (k : ℕ) :
    rateCoeff₁ γ k ≤ γ ^ k * (1 + γ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk
  · rw [← h0, rateCoeff₁_zero_eq_vi (by linarith) hγ₁]
  · have hpos : 0 < γ := by linarith
    have hden : 0 < 1 - γ ^ (2 * k + 2) := by
      have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hpos.le hγ₁ (by omega)
      linarith
    rw [rateCoeff₁_eq_mul_div hpos.ne' hden.ne', div_le_iff₀ hden]
    have hpoly : 0 ≤ (1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ) := by
      have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
      refine mul_nonneg h1g.le ?_
      have hsplit : ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i =
          γ ^ 2 + ∑ i ∈ Finset.Ico 3 (2 * k + 2), γ ^ i := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have hhalf : ∑ i ∈ Finset.Ico 3 (2 * k + 2), (1 / 2 : ℝ) ^ i =
          1 / 4 - (1 / 2 : ℝ) ^ (2 * k + 1) := by
        have hgeom := geom_sum_Ico' (show (1 / 2 : ℝ) ≠ 1 by norm_num) (show 3 ≤ 2 * k + 2 by omega)
        rw [hgeom]
        norm_num
        ring
      have hmon_sum : ∑ i ∈ Finset.Ico 3 (2 * k + 2), (1 / 2 : ℝ) ^ i ≤
          ∑ i ∈ Finset.Ico 3 (2 * k + 2), γ ^ i :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by norm_num) hγ₀ i
      have hmon_pow : (1 / 2 : ℝ) ^ (k + 1) ≤ γ ^ (k + 1) :=
        pow_le_pow_left₀ (by norm_num) hγ₀ (k + 1)
      have htail : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hsq : 0 ≤ γ ^ 2 - γ + 1 / 4 := by nlinarith
      linarith
    have hid : γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2)) -
        γ ^ k * ((1 - γ ^ 2) * (1 + 2 * γ - γ ^ (k + 1))) =
        γ ^ k * (1 + γ) *
          ((1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ)) := by
      have hsum_all : (1 - γ) * ∑ i ∈ Finset.range (2 * k + 2), γ ^ i =
          1 - γ ^ (2 * k + 2) := by
        have := geom_sum_mul γ (2 * k + 2)
        linarith
      have hsplit_01 : ∑ i ∈ Finset.range (2 * k + 2), γ ^ i =
          1 + γ + ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i := by
        have h0 : ∑ i ∈ Finset.range (2 * k + 2), γ ^ i =
            ∑ i ∈ Finset.range 2, γ ^ i + ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
            ← Finset.sum_Ico_consecutive (fun i ↦ γ ^ i) (show 0 ≤ 2 by omega) (by omega)]
        rw [h0, Finset.sum_range_succ, Finset.sum_range_one]
        ring
      rw [hsplit_01] at hsum_all
      have hsub_eq : (1 - γ) * ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i =
          1 - γ ^ (2 * k + 2) - (1 - γ) * (1 + γ) := by linarith
      calc γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2)) -
            γ ^ k * ((1 - γ ^ 2) * (1 + 2 * γ - γ ^ (k + 1)))
          = γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2) - (1 - γ) * (1 + 2 * γ - γ ^ (k + 1))) := by
              ring
        _ = γ ^ k * (1 + γ) *
              ((1 - γ) * ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i +
                (1 - γ) * (1 + γ) - (1 - γ) * (1 + 2 * γ - γ ^ (k + 1))) := by
              rw [hsub_eq]; ring
        _ = γ ^ k * (1 + γ) *
              ((1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ)) := by
              ring
    have hmul : 0 ≤ γ ^ k * (1 + γ) *
        ((1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ)) :=
      mul_nonneg (mul_nonneg (pow_nonneg hpos.le k) (by linarith)) hpoly
    linarith

/-- For $\gamma \ge 1/2$, $0 < \gamma < 1$, and $k \ge 1$, `rateCoeff₁ γ k < γ^k * (1 + γ)`
(`AnchoredVI.tex:293`). -/
lemma rateCoeff₁_lt_vi {γ : ℝ} (hγ₀ : 1 / 2 ≤ γ) (hγ₁ : γ < 1) {k : ℕ} (hk : 1 ≤ k) :
    rateCoeff₁ γ k < γ ^ k * (1 + γ) := by
  have hpos : 0 < γ := by linarith
  have hden : 0 < 1 - γ ^ (2 * k + 2) := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hpos.le hγ₁ (by omega)
    linarith
  rw [rateCoeff₁_eq_mul_div hpos.ne' hden.ne', div_lt_iff₀ hden]
  have hpoly : 0 < (1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ) := by
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
    refine mul_pos h1g ?_
    have hsplit : ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i =
        γ ^ 2 + ∑ i ∈ Finset.Ico 3 (2 * k + 2), γ ^ i := by
      rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hhalf : ∑ i ∈ Finset.Ico 3 (2 * k + 2), (1 / 2 : ℝ) ^ i =
        1 / 4 - (1 / 2 : ℝ) ^ (2 * k + 1) := by
      have hgeom := geom_sum_Ico' (show (1 / 2 : ℝ) ≠ 1 by norm_num) (show 3 ≤ 2 * k + 2 by omega)
      rw [hgeom]
      norm_num
      ring
    have hmon_sum : ∑ i ∈ Finset.Ico 3 (2 * k + 2), (1 / 2 : ℝ) ^ i ≤
        ∑ i ∈ Finset.Ico 3 (2 * k + 2), γ ^ i :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by norm_num) hγ₀ i
    have hmon_pow : (1 / 2 : ℝ) ^ (k + 1) ≤ γ ^ (k + 1) :=
      pow_le_pow_left₀ (by norm_num) hγ₀ (k + 1)
    have htail : (1 / 2 : ℝ) ^ (2 * k + 1) < (1 / 2 : ℝ) ^ (k + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hsq : 0 ≤ γ ^ 2 - γ + 1 / 4 := by nlinarith
    linarith
  have hid : γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2)) -
      γ ^ k * ((1 - γ ^ 2) * (1 + 2 * γ - γ ^ (k + 1))) =
      γ ^ k * (1 + γ) *
        ((1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ)) := by
    have hsum_all : (1 - γ) * ∑ i ∈ Finset.range (2 * k + 2), γ ^ i =
        1 - γ ^ (2 * k + 2) := by
      have := geom_sum_mul γ (2 * k + 2)
      linarith
    have hsplit_01 : ∑ i ∈ Finset.range (2 * k + 2), γ ^ i =
        1 + γ + ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i := by
      have h0 : ∑ i ∈ Finset.range (2 * k + 2), γ ^ i =
          ∑ i ∈ Finset.range 2, γ ^ i + ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive (fun i ↦ γ ^ i) (show 0 ≤ 2 by omega) (by omega)]
      rw [h0, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hsplit_01] at hsum_all
    have hsub_eq : (1 - γ) * ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i =
        1 - γ ^ (2 * k + 2) - (1 - γ) * (1 + γ) := by linarith
    calc γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2)) -
          γ ^ k * ((1 - γ ^ 2) * (1 + 2 * γ - γ ^ (k + 1)))
        = γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2) - (1 - γ) * (1 + 2 * γ - γ ^ (k + 1))) := by
            ring
      _ = γ ^ k * (1 + γ) *
            ((1 - γ) * ∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i +
              (1 - γ) * (1 + γ) - (1 - γ) * (1 + 2 * γ - γ ^ (k + 1))) := by
            rw [hsub_eq]; ring
      _ = γ ^ k * (1 + γ) *
            ((1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ)) := by
            ring
  have hmul : 0 < γ ^ k * (1 + γ) *
      ((1 - γ) * (∑ i ∈ Finset.Ico 2 (2 * k + 2), γ ^ i + γ ^ (k + 1) - γ)) :=
    mul_pos (mul_pos (pow_pos hpos k) (by linarith)) hpoly
  linarith

/-- For all $0 < \gamma < 1$ and $k \in \mathbb{N}$, `rateCoeff₂ γ k < γ^k * (1 + γ)`
(`AnchoredVI.tex:298`). -/
lemma rateCoeff₂_lt_vi {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    rateCoeff₂ γ k < γ ^ k * (1 + γ) := by
  have hden : 0 < 1 - γ ^ (2 * k + 2) := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  rw [rateCoeff₂_eq_mul_div hγ₀.ne' hden.ne', div_lt_iff₀ hden]
  have hpow2 : γ ^ (2 * k + 2) ≤ γ ^ 2 :=
    pow_le_pow_of_le_one hγ₀.le hγ₁.le (by omega)
  have hterm : 0 < (1 - γ) * γ ^ (k + 1) := mul_pos (sub_pos.mpr hγ₁) (pow_pos hγ₀ _)
  have hid : γ ^ k * (1 + γ) * (1 - γ ^ (2 * k + 2)) -
      γ ^ k * ((1 - γ ^ 2) * (1 + γ - γ ^ (k + 1))) =
      γ ^ k * (1 + γ) * (γ ^ 2 - γ ^ (2 * k + 2) + (1 - γ) * γ ^ (k + 1)) := by
    ring
  have hpos : 0 < γ ^ k * (1 + γ) * (γ ^ 2 - γ ^ (2 * k + 2) + (1 - γ) * γ ^ (k + 1)) :=
    mul_pos (mul_pos (pow_pos hγ₀ k) (by linarith)) (by linarith)
  linarith

/-- `rateCoeff₁ γ k / (1 - γ) = distCoeff γ k` for $\gamma \neq 1$. -/
lemma rateCoeff₁_div_one_sub_eq {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    rateCoeff₁ γ k / (1 - γ) = distCoeff γ k := by
  have hden : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  rw [rateCoeff₁_eq_mul_div hγ₀.ne' hden, distCoeff_def]
  have h1g : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  rw [show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring]
  field_simp [h1g, hden]

private lemma lowerBoundCoeff_eq_mul_div {γ : ℝ} (hγ₁ : γ ≠ 1) (k : ℕ) :
    lowerBoundCoeff γ k = γ ^ k * (1 - γ) / (1 - γ ^ (k + 1)) := by
  rw [lowerBoundCoeff_def]
  have hgeom : (∑ i ∈ Finset.range (k + 1), γ ^ i) * (1 - γ) = 1 - γ ^ (k + 1) := by
    have := geom_sum_mul γ (k + 1)
    linarith
  have h1g : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.symm
  rw [show ∑ i ∈ Finset.range (k + 1), γ ^ i = (1 - γ ^ (k + 1)) / (1 - γ) from
    eq_div_of_mul_eq h1g hgeom]
  rw [div_div_eq_mul_div]

/-- Lower half of the factor-$4$ optimality comparison (`AnchoredVI.tex:585–588`):
$\frac{\gamma^k}{\sum_{i=0}^k \gamma^i} \le \mathrm{rateCoeff}_2(\gamma, k)$. -/
lemma lowerBoundCoeff_le_rateCoeff₂ {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    lowerBoundCoeff γ k ≤ rateCoeff₂ γ k := by
  have hk1 : 0 < 1 - γ ^ (k + 1) := by
    have : γ ^ (k + 1) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hk2 : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  rw [lowerBoundCoeff_eq_mul_div hγ₁.ne k, rateCoeff₂_eq_mul_div hγ₀.ne' hk2]
  have hfac : 1 - γ ^ (2 * k + 2) = (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) := by
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]; ring
  rw [hfac, show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring]
  have hden2 : 0 < (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) :=
    mul_pos hk1 (by positivity)
  rw [div_le_div_iff₀ hk1 hden2]
  have hpow1 : γ ^ (k + 1) ≤ γ := by
    simpa using pow_le_pow_of_le_one hγ₀.le hγ₁.le (show 1 ≤ k + 1 by omega)
  have hpow2 : γ ^ (k + 2) ≤ γ ^ 2 := by
    simpa using pow_le_pow_of_le_one hγ₀.le hγ₁.le (show 2 ≤ k + 2 by omega)
  have hineq : 1 + γ ^ (k + 1) ≤ (1 + γ) * (1 + γ - γ ^ (k + 1)) := by
    have : (1 + γ) * (1 + γ - γ ^ (k + 1)) - (1 + γ ^ (k + 1)) =
        2 * (γ - γ ^ (k + 1)) + (γ ^ 2 - γ ^ (k + 2)) := by
      rw [pow_succ]; ring
    linarith
  have hfac_nn : 0 ≤ γ ^ k * (1 - γ) * (1 - γ ^ (k + 1)) := by
    have : 0 < 1 - γ := sub_pos.mpr hγ₁
    positivity
  calc γ ^ k * (1 - γ) * ((1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)))
      = γ ^ k * (1 - γ) * (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) := by ring
    _ ≤ γ ^ k * (1 - γ) * (1 - γ ^ (k + 1)) * ((1 + γ) * (1 + γ - γ ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hineq hfac_nn
    _ = γ ^ k * ((1 - γ) * (1 + γ) * (1 + γ - γ ^ (k + 1))) * (1 - γ ^ (k + 1)) := by ring

/-- Upper half of the factor-$4$ optimality comparison (`AnchoredVI.tex:585–588`):
$\mathrm{rateCoeff}_2(\gamma, k) \le 4 \frac{\gamma^k}{\sum_{i=0}^k \gamma^i}$. -/
lemma rateCoeff₂_le_four_mul_lowerBound {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    rateCoeff₂ γ k ≤ 4 * lowerBoundCoeff γ k := by
  have hk1 : 0 < 1 - γ ^ (k + 1) := by
    have : γ ^ (k + 1) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hk2 : 1 - γ ^ (2 * k + 2) ≠ 0 := by
    have : γ ^ (2 * k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  rw [lowerBoundCoeff_eq_mul_div hγ₁.ne k, rateCoeff₂_eq_mul_div hγ₀.ne' hk2]
  have hfac : 1 - γ ^ (2 * k + 2) = (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) := by
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]; ring
  rw [hfac, show 1 - γ ^ 2 = (1 - γ) * (1 + γ) by ring, mul_div_assoc']
  have hden2 : 0 < (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) :=
    mul_pos hk1 (by positivity)
  rw [div_le_div_iff₀ hden2 hk1]
  have hineq : (1 + γ) * (1 + γ - γ ^ (k + 1)) ≤ 4 * (1 + γ ^ (k + 1)) := by
    have h1 : 1 + γ ≤ 2 := by linarith
    have h2 : 1 + γ - γ ^ (k + 1) ≤ 2 := by
      have : 0 ≤ γ ^ (k + 1) := pow_nonneg hγ₀.le _
      linarith
    have h3 : 0 ≤ 1 + γ - γ ^ (k + 1) := by
      have : γ ^ (k + 1) ≤ 1 := pow_le_one₀ hγ₀.le hγ₁.le
      linarith
    have h4 : 0 ≤ γ ^ (k + 1) := pow_nonneg hγ₀.le _
    nlinarith
  have hfac_nn : 0 ≤ γ ^ k * (1 - γ) * (1 - γ ^ (k + 1)) := by
    have : 0 < 1 - γ := sub_pos.mpr hγ₁
    positivity
  calc γ ^ k * ((1 - γ) * (1 + γ) * (1 + γ - γ ^ (k + 1))) * (1 - γ ^ (k + 1))
      = γ ^ k * (1 - γ) * (1 - γ ^ (k + 1)) * ((1 + γ) * (1 + γ - γ ^ (k + 1))) := by ring
    _ ≤ γ ^ k * (1 - γ) * (1 - γ ^ (k + 1)) * (4 * (1 + γ ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hineq hfac_nn
    _ = 4 * (γ ^ k * (1 - γ)) * ((1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1))) := by ring

/-! ### Anchored Value Iteration Sequences and Distance-to-Solution Bound -/

/-- Anchored Value Iteration sequence `U^k = β_k U^0 + (1 - β_k) T U^{k-1}`
(`AnchoredVI.tex:249`). -/
def ancVI {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) : ℕ → E
  | 0 => U₀
  | k + 1 => ancBeta γ (k + 1) • U₀ + (1 - ancBeta γ (k + 1)) • T (ancVI T γ U₀ k)

lemma ancVI_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (k : ℕ) :
    ancVI T γ U₀ k = Nat.rec U₀
      (fun n acc ↦ ancBeta γ (n + 1) • U₀ + (1 - ancBeta γ (n + 1)) • T acc) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ancVI, ih]

@[simp, grind =]
lemma ancVI_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) :
    ancVI T γ U₀ 0 = U₀ := by
  simp [ancVI]

@[simp, grind =]
lemma ancVI_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (k : ℕ) :
    ancVI T γ U₀ (k + 1) =
      ancBeta γ (k + 1) • U₀ + (1 - ancBeta γ (k + 1)) • T (ancVI T γ U₀ k) := by
  simp [ancVI]

/-- Approximate Anchored Value Iteration sequence
`U^k = β_k U^0 + (1 - β_k) (T U^{k-1} + ε^{k-1})` (`AnchoredVI.tex:630-631`). -/
def apxAncVI {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (ε : ℕ → E) : ℕ → E
  | 0 => U₀
  | k + 1 => ancBeta γ (k + 1) • U₀ + (1 - ancBeta γ (k + 1)) • (T (apxAncVI T γ U₀ ε k) + ε k)

lemma apxAncVI_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (ε : ℕ → E) (k : ℕ) :
    apxAncVI T γ U₀ ε k = Nat.rec U₀
      (fun n acc ↦ ancBeta γ (n + 1) • U₀ + (1 - ancBeta γ (n + 1)) • (T acc + ε n)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [apxAncVI, ih]

@[simp, grind =]
lemma apxAncVI_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (ε : ℕ → E) :
    apxAncVI T γ U₀ ε 0 = U₀ := by
  simp [apxAncVI]

@[simp, grind =]
lemma apxAncVI_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (ε : ℕ → E) (k : ℕ) :
    apxAncVI T γ U₀ ε (k + 1) =
      ancBeta γ (k + 1) • U₀ +
        (1 - ancBeta γ (k + 1)) • (T (apxAncVI T γ U₀ ε k) + ε k) := by
  simp [apxAncVI]

lemma apxAncVI_zero_err {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : E → E) (γ : ℝ) (U₀ : E) (k : ℕ) :
    apxAncVI T γ U₀ (fun _ ↦ 0) k = ancVI T γ U₀ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Classical Approximate Value Iteration sequence `U^{k+1} = T U^k + ε^k`
(`AnchoredVI.tex:640`). -/
def apxVI {E : Type*} [Add E] (T : E → E) (U₀ : E) (ε : ℕ → E) : ℕ → E
  | 0 => U₀
  | k + 1 => T (apxVI T U₀ ε k) + ε k

lemma apxVI_def {E : Type*} [Add E] (T : E → E) (U₀ : E) (ε : ℕ → E) (k : ℕ) :
    apxVI T U₀ ε k = Nat.rec U₀ (fun n acc ↦ T acc + ε n) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [apxVI, ih]

@[simp, grind =]
lemma apxVI_zero {E : Type*} [Add E] (T : E → E) (U₀ : E) (ε : ℕ → E) :
    apxVI T U₀ ε 0 = U₀ := by
  simp [apxVI]

@[simp, grind =]
lemma apxVI_succ {E : Type*} [Add E] (T : E → E) (U₀ : E) (ε : ℕ → E) (k : ℕ) :
    apxVI T U₀ ε (k + 1) = T (apxVI T U₀ ε k) + ε k := by
  simp [apxVI]

/-- Sharp distance-to-solution coefficient bound
$\gamma^k \frac{1+\gamma}{1+\gamma^{k+1}} \le \mathrm{distCoeff}(\gamma, k)$
for $0 < \gamma < 1$. -/
lemma gamma_pow_mul_one_add_div_le_distCoeff {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (k : ℕ) :
    γ ^ k * (1 + γ) / (1 + γ ^ (k + 1)) ≤ distCoeff γ k := by
  rw [distCoeff_def]
  have h1p : 0 < 1 + γ ^ (k + 1) := by positivity
  have hsub : 0 < 1 - γ ^ (k + 1) := by
    have : γ ^ (k + 1) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
    linarith
  have hfac : 1 - γ ^ (2 * k + 2) = (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) := by
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, pow_add]; ring
  rw [hfac, div_le_div_iff₀ h1p (mul_pos hsub h1p)]
  have hle : 1 - γ ^ (k + 1) ≤ 1 + 2 * γ - γ ^ (k + 1) := by linarith
  have hnn : 0 ≤ γ ^ k * (1 + γ) * (1 + γ ^ (k + 1)) := by positivity
  calc γ ^ k * (1 + γ) * ((1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)))
      = γ ^ k * (1 + γ) * (1 + γ ^ (k + 1)) * (1 - γ ^ (k + 1)) := by ring
    _ ≤ γ ^ k * (1 + γ) * (1 + γ ^ (k + 1)) * (1 + 2 * γ - γ ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hle hnn
    _ = γ ^ k * ((1 + γ) * (1 + 2 * γ - γ ^ (k + 1))) * (1 + γ ^ (k + 1)) := by ring

/-- Exact sharp distance-to-solution bound for `ancVI` on any $\gamma$-contractive map $T$
with fixed point $U^\star$:
$\|U^k - U^\star\| \le \gamma^k \frac{1+\gamma}{1+\gamma^{k+1}} \|U^0 - U^\star\|$. -/
lemma norm_ancVI_sub_fixedPoint_le_sharp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {U₀ U_star : E}
    (hT_fix : T U_star = U_star)
    (hT_lip : ∀ x y, ‖T x - T y‖ ≤ γ * ‖x - y‖) (k : ℕ) :
    ‖ancVI T γ U₀ k - U_star‖ ≤ γ ^ k * (1 + γ) / (1 + γ ^ (k + 1)) * ‖U₀ - U_star‖ := by
  induction k with
  | zero =>
    have hne : 1 + γ ≠ 0 := by linarith
    simp [div_self hne]
  | succ k ih =>
    rw [ancVI_succ]
    have hsplit : ancBeta γ (k + 1) • U₀ + (1 - ancBeta γ (k + 1)) • T (ancVI T γ U₀ k) -
        U_star =
        ancBeta γ (k + 1) • (U₀ - U_star) +
          (1 - ancBeta γ (k + 1)) • (T (ancVI T γ U₀ k) - U_star) := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    rw [hsplit]
    have hb_nn : 0 ≤ ancBeta γ (k + 1) := (ancBeta_pos γ (k + 1)).le
    have h1b_nn : 0 ≤ 1 - ancBeta γ (k + 1) := one_sub_ancBeta_nonneg γ (k + 1)
    have hstep := calc
      ‖ancBeta γ (k + 1) • (U₀ - U_star) +
          (1 - ancBeta γ (k + 1)) • (T (ancVI T γ U₀ k) - U_star)‖
        ≤ ‖ancBeta γ (k + 1) • (U₀ - U_star)‖ +
            ‖(1 - ancBeta γ (k + 1)) • (T (ancVI T γ U₀ k) - U_star)‖ := norm_add_le _ _
      _ = ancBeta γ (k + 1) * ‖U₀ - U_star‖ +
            (1 - ancBeta γ (k + 1)) * ‖T (ancVI T γ U₀ k) - U_star‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hb_nn, Real.norm_of_nonneg h1b_nn]
      _ ≤ ancBeta γ (k + 1) * ‖U₀ - U_star‖ +
            (1 - ancBeta γ (k + 1)) * (γ * ‖ancVI T γ U₀ k - U_star‖) := by
            gcongr
            calc ‖T (ancVI T γ U₀ k) - U_star‖
                = ‖T (ancVI T γ U₀ k) - T U_star‖ := by rw [hT_fix]
              _ ≤ γ * ‖ancVI T γ U₀ k - U_star‖ := hT_lip (ancVI T γ U₀ k) U_star
      _ ≤ ancBeta γ (k + 1) * ‖U₀ - U_star‖ +
            (1 - ancBeta γ (k + 1)) *
              (γ * (γ ^ k * (1 + γ) / (1 + γ ^ (k + 1)) * ‖U₀ - U_star‖)) := by
            gcongr
      _ = (ancBeta γ (k + 1) +
            (1 - ancBeta γ (k + 1)) * γ * (γ ^ k * (1 + γ) / (1 + γ ^ (k + 1)))) *
              ‖U₀ - U_star‖ := by ring
    refine hstep.trans_eq ?_
    have hγsq : γ ^ 2 ≠ 1 := by nlinarith
    have hden2 : 1 - γ ^ (2 * (k + 2)) ≠ 0 := by
      have : γ ^ (2 * (k + 2)) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
      linarith
    have hpk1 : 1 + γ ^ (k + 1) ≠ 0 := by positivity
    have hpk2 : 1 + γ ^ (k + 2) ≠ 0 := by positivity
    have hsubk1 : 1 - γ ^ (k + 1) ≠ 0 := by
      have : γ ^ (k + 1) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
      linarith
    have h1b : 1 - ancBeta γ (k + 1) =
        (1 - γ ^ (2 * (k + 1))) / (1 - γ ^ (2 * (k + 2))) := by
      rw [ancBeta_eq_closed hγ₀.ne' hγsq (k + 1)]
      field_simp [hden2]
      rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, pow_add]
      ring
    congr 1
    rw [h1b, ancBeta_eq_closed hγ₀.ne' hγsq (k + 1)]
    have hf1 : 1 - γ ^ (2 * (k + 1)) = (1 - γ ^ (k + 1)) * (1 + γ ^ (k + 1)) := by
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]; ring
    have hf2 : 1 - γ ^ (2 * (k + 2)) = (1 - γ ^ (k + 2)) * (1 + γ ^ (k + 2)) := by
      rw [show 2 * (k + 2) = (k + 2) + (k + 2) by omega, pow_add]; ring
    have hsubk2 : 1 - γ ^ (k + 2) ≠ 0 := by
      have : γ ^ (k + 2) < 1 := pow_lt_one₀ hγ₀.le hγ₁ (by omega)
      linarith
    rw [hf1, hf2]
    field_simp [hsubk1, hpk1, hsubk2, hpk2]
    rw [show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add, pow_succ γ k]
    ring

/-- Distance-to-solution comparison bound (`AnchoredVI.tex:429`):
for any $\gamma$-contractive operator $T$ with fixed point $U^\star$,
$\|U^k - U^\star\| \le \mathrm{distCoeff}(\gamma, k) \|U^0 - U^\star\|$. -/
theorem norm_ancVI_sub_fixedPoint_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {U₀ U_star : E}
    (hT_fix : T U_star = U_star)
    (hT_lip : ∀ x y, ‖T x - T y‖ ≤ γ * ‖x - y‖) (k : ℕ) :
    ‖ancVI T γ U₀ k - U_star‖ ≤ distCoeff γ k * ‖U₀ - U_star‖ := by
  calc ‖ancVI T γ U₀ k - U_star‖
      ≤ γ ^ k * (1 + γ) / (1 + γ ^ (k + 1)) * ‖U₀ - U_star‖ :=
        norm_ancVI_sub_fixedPoint_le_sharp hγ₀ hγ₁ hT_fix hT_lip k
    _ ≤ distCoeff γ k * ‖U₀ - U_star‖ := by
        gcongr; exact gamma_pow_mul_one_add_div_le_distCoeff hγ₀ hγ₁ k

/-! ### Reverse-Indexed Linear Operator Products -/

/-- Reverse-indexed composition of linear operators
$\prod_{l=k}^i L_l = L_k \circ L_{k-1} \circ \cdots \circ L_i$ (`AnchoredVI.tex:397`),
defined as `LinearMap.id` when $k < i$. -/
def revCompLM {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) (i : ℕ) : ℕ → (E →ₗ[ℝ] E)
  | 0 => if i = 0 then L 0 else LinearMap.id
  | k + 1 => if i ≤ k + 1 then (L (k + 1)).comp (revCompLM L i k) else LinearMap.id

lemma revCompLM_of_lt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) {i k : ℕ} (h : k < i) :
    revCompLM L i k = LinearMap.id := by
  cases k with
  | zero => simp [revCompLM, show i ≠ 0 by omega]
  | succ k => simp [revCompLM, show ¬ i ≤ k + 1 by omega]

@[simp, grind =]
lemma revCompLM_succ_self {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) (k : ℕ) :
    revCompLM L (k + 1) k = LinearMap.id :=
  revCompLM_of_lt L (Nat.lt_succ_self k)

lemma revCompLM_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) {i k : ℕ} (hik : i ≤ k + 1) :
    revCompLM L i (k + 1) = (L (k + 1)).comp (revCompLM L i k) := by
  simp [revCompLM, hik]

lemma revCompLM_self {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) (k : ℕ) :
    revCompLM L k k = L k := by
  cases k with
  | zero => simp [revCompLM]
  | succ k => rw [revCompLM_succ L le_rfl, revCompLM_succ_self, LinearMap.comp_id]

@[simp]
lemma revCompLM_zero_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) :
    revCompLM L 0 0 = L 0 := by
  simp [revCompLM]

/-- Factoring out the rightmost operator `L i` from `revCompLM L i k`. -/
lemma revCompLM_comp_right {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) {i k : ℕ} (hik : i ≤ k) :
    (revCompLM L (i + 1) k).comp (L i) = revCompLM L i k := by
  induction k, hik using Nat.le_induction with
  | base =>
    rw [revCompLM_succ_self, LinearMap.id_comp, revCompLM_self]
  | succ m hm ih =>
    rw [revCompLM_succ L (by omega), LinearMap.comp_assoc, ih, ← revCompLM_succ L (by omega)]

/-- Norm bound `‖revCompLM L i k x‖ ≤ C ^ (k + 1 - i) * ‖x‖` when every operator `L l`
for `i ≤ l ≤ k` has operator bound `C ≥ 0`. -/
lemma norm_revCompLM_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℕ → (E →ₗ[ℝ] E)) {C : ℝ} (hC : 0 ≤ C) {i k : ℕ}
    (hL : ∀ l ∈ Finset.Icc i k, ∀ v : E, ‖L l v‖ ≤ C * ‖v‖) (x : E) :
    ‖revCompLM L i k x‖ ≤ C ^ (k + 1 - i) * ‖x‖ := by
  induction k with
  | zero =>
    by_cases hi : i = 0
    · subst hi; simp [hL 0 (by simp) x]
    · rw [revCompLM_of_lt L (by omega), show 0 + 1 - i = 0 by omega]
      simp
  | succ m ih =>
    by_cases him : i ≤ m + 1
    · rw [revCompLM_succ L him, LinearMap.comp_apply]
      have hLm := hL (m + 1) (Finset.mem_Icc.mpr ⟨him, le_rfl⟩) (revCompLM L i m x)
      have ihm := ih (fun l hl v ↦ hL l (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hl).1, (Finset.mem_Icc.mp hl).2.trans (Nat.le_succ m)⟩) v)
      calc ‖L (m + 1) (revCompLM L i m x)‖
          ≤ C * ‖revCompLM L i m x‖ := hLm
        _ ≤ C * (C ^ (m + 1 - i) * ‖x‖) := mul_le_mul_of_nonneg_left ihm hC
        _ = C ^ (m + 1 + 1 - i) * ‖x‖ := by
            rw [← mul_assoc, ← pow_succ', show m + 1 - i + 1 = m + 1 + 1 - i by omega]
    · rw [revCompLM_of_lt L (by omega), show m + 1 + 1 - i = 0 by omega]
      simp

end Papers.arxiv_2305_16569

