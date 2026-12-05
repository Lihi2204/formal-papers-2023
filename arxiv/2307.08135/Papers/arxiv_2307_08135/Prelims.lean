module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritro Pathak, "Open intervals in sums and
   products of Cantor sets", arXiv:2307.08135 (2023-07-16 preprint),
   https://arxiv.org/abs/2307.08135. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CantorSumset.Defs
public import PaperLib.MeasureTheory.Geometric.CantorSumset.Thickness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries, Parameter Definitions, and Existence of $\alpha_1(m)$, $k_\alpha$, and $t_\alpha$

This module defines the paper's combinatorial parameters, intervals, and image sets on
`MeasureTheory.centralCantorSet` and establishes the foundational analytic lemmas:

- **Theorem 1** (`iInter_image_pow_pi`): for nested compact sets $K_n \subseteq \mathbb{R}$,
  $\bigl\{ \sum c_j^m : c_j \in \bigcap_n K_n \bigr\} =
  \bigcap_n \bigl\{ \sum c_j^m : c_j \in K_n \bigr\}$ (with analogous statement for products).
- **Root $\alpha_1(m) \in (0, 1)$** (`alphaOne`, `alphaOne_mem_Ioo`, `alphaOne_root`,
  `alphaOne_ge_iff`, `alphaOne_lt_iff`, `one_third_le_alphaOne`): unique root in $(0, 1)$ of
  $2 + \bigl(\frac{1+\alpha}{2}\bigr)^m - 3\bigl(\frac{1+\alpha}{2}\bigr)^m
  \bigl(\frac{3-\alpha}{2}\bigr)^m = 0$, together with exact sign characterization on $(0, 1)$.
- **Tangency thresholds and minimal $(k_\alpha, t_\alpha)$ solutions** (`prodTangencyUpperSmall`,
  `prodTangencyUpperLarge`, `prodExponent`, `prodPairCount`, `prodParams_spec`): existence of the
  paper's $a_0 > 1$ satisfying $a_0 \log a_0 = \frac{1}{2e}$, $a_1(\alpha) > 1$ satisfying
  $a_1^3 \log a_1 = \frac{\beta_\alpha}{2e}$ (alongside the stronger
  $a_1^5 \log a_1 = \frac{\beta_\alpha}{2e}$), minimal $k_\alpha \ge 1$, and minimal
  $t_\alpha = s_\alpha + p_\alpha \ge 2$ solving the coupled ceiling system for Section 6.

## Main declarations

- `Papers.arxiv_2307_08135.sameSumS`, `Papers.arxiv_2307_08135.sameSumK`,
  `Papers.arxiv_2307_08135.sameSumR`, `Papers.arxiv_2307_08135.sameSumGamma`,
  `Papers.arxiv_2307_08135.sameSumInterval`
- `Papers.arxiv_2307_08135.c1SumS`, `Papers.arxiv_2307_08135.c1SumK`,
  `Papers.arxiv_2307_08135.c1SumR`, `Papers.arxiv_2307_08135.c1SumGamma`,
  `Papers.arxiv_2307_08135.c1SumInterval`
- `Papers.arxiv_2307_08135.thresholdExpr`, `Papers.arxiv_2307_08135.alphaOne`,
  `Papers.arxiv_2307_08135.alphaOne_root`, `Papers.arxiv_2307_08135.alphaOne_ge_iff`
- `Papers.arxiv_2307_08135.prodBeta`, `Papers.arxiv_2307_08135.prodTheta`,
  `Papers.arxiv_2307_08135.prodTangencyUpperSmall`,
  `Papers.arxiv_2307_08135.prodTangencyUpperLarge`,
  `Papers.arxiv_2307_08135.prodExponent`, `Papers.arxiv_2307_08135.prodPairCount`,
  `Papers.arxiv_2307_08135.prodGamma`, `Papers.arxiv_2307_08135.prodInterval`
- `Papers.arxiv_2307_08135.iInter_image_pow_pi`, `Papers.arxiv_2307_08135.iInter_image_prod_pi`

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1 (lines 131–133): `iInter_image_pow_pi`, `iInter_image_prod_pi`
  - Section 2, lines 158–178: `sameSumS`, `sameSumK`, `sameSumR`, `sameSumGamma`,
    `sameSumInterval`, `thresholdExpr`, `alphaOne`, `alphaOne_root`, `alphaOne_ge_iff`
  - Section 6, lines 720–800: `prodBeta`, `prodTheta`, `prodTangencyUpperSmall`,
    `prodTangencyUpperLarge`, `prodExponent`, `prodPairCount`, `prodGamma`, `prodInterval`
  - Section 8, lines 1081–1112: `c1SumS`, `c1SumK`, `c1SumR`, `c1SumGamma`, `c1SumInterval`

## Formalization Notes

See `README.md#formalization-notes` for Theorem 3 statement discrepancies and the implicit
$\phi(1) = 1$ normalization in Section 8 products. Two arithmetic typos in Section 6 prose
(`a_0^2 \log a_0 = 1/(2e)` for `a_0 \log a_0 = 1/(2e)` at line 756, and `t - 3` / `a_1^5 \log a_1`
for `t - 2` / `a_1^3 \log a_1` at lines 775 and 789) yield slightly smaller thresholds `a_0, a_1`
that also admit solutions `(k_\alpha, t_\alpha)` (verified in `prodParams_spec`).
-/

@[expose] public section

namespace Papers.arxiv_2307_08135

open PaperLib.MeasureTheory Set Filter Real

section NestedCompactImages

/-- **Theorem 1 (sumset of $m$-th powers)**: for an antitone sequence of compact sets
$K_n \subseteq \mathbb{R}$, the $r$-fold sum of $m$-th powers over $\bigcap_n K_n$ equals
$\bigcap_n \bigl\{ \sum_{j=1}^r c_j^m : c_j \in K_n \bigr\}$. -/
theorem iInter_image_pow_pi {K : ℕ → Set ℝ} (hanti : Antitone K)
    (hcomp : ∀ n, IsCompact (K n)) (r m : ℕ) :
    (fun x : Fin r → ℝ ↦ ∑ j, x j ^ m) '' (Set.univ.pi fun _ ↦ ⋂ n, K n) =
      ⋂ n, (fun x : Fin r → ℝ ↦ ∑ j, x j ^ m) '' (Set.univ.pi fun _ ↦ K n) := by
  have hcont : Continuous (fun x : Fin r → ℝ ↦ ∑ j, x j ^ m) := by
    have hsub : ∀ s : Finset (Fin r), Continuous (fun x : Fin r → ℝ ↦ ∑ j ∈ s, x j ^ m) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        have hpow : Continuous (fun x : Fin r → ℝ ↦ x j ^ m) := (continuous_apply j).pow m
        have hstep : Continuous (fun x : Fin r → ℝ ↦ x j ^ m + ∑ i ∈ s, x i ^ m) :=
          continuous_add.comp (hpow.prodMk ih)
        simpa only [Finset.sum_insert hj] using hstep
    exact hsub Finset.univ
  exact iInter_continuous_image_univ_pi hanti hcomp hcont

/-- **Theorem 1 (products)**: for an antitone sequence of compact sets $K_n \subseteq \mathbb{R}$,
the $r$-fold product over $\bigcap_n K_n$ equals
$\bigcap_n \bigl\{ \prod_{j=1}^r c_j : c_j \in K_n \bigr\}$. -/
theorem iInter_image_prod_pi {K : ℕ → Set ℝ} (hanti : Antitone K)
    (hcomp : ∀ n, IsCompact (K n)) (r : ℕ) :
    (fun x : Fin r → ℝ ↦ ∏ j, x j) '' (Set.univ.pi fun _ ↦ ⋂ n, K n) =
      ⋂ n, (fun x : Fin r → ℝ ↦ ∏ j, x j) '' (Set.univ.pi fun _ ↦ K n) := by
  have hcont : Continuous (fun x : Fin r → ℝ ↦ ∏ j, x j) := by
    have hsub : ∀ s : Finset (Fin r), Continuous (fun x : Fin r → ℝ ↦ ∏ j ∈ s, x j) := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert j s hj ih =>
        have hstep : Continuous (fun x : Fin r → ℝ ↦ x j * ∏ i ∈ s, x i) :=
          continuous_mul.comp ((continuous_apply j).prodMk ih)
        simpa only [Finset.prod_insert hj] using hstep
    exact hsub Finset.univ
  exact iInter_continuous_image_univ_pi hanti hcomp hcont

end NestedCompactImages

section SumsetDefinitions

/-- Combinatorial parameter $s_{\alpha, m} = \lceil ((1+\alpha)/2)^{1 - m} \rceil$
(or $\lceil 1 / ((1+\alpha)/2)^{m - 1} \rceil$ for $m \ge 1$). -/
noncomputable def sameSumS (α : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (1 / ((1 + α) / 2) ^ (m - 1))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumS`. -/
lemma sameSumS_def (α : ℝ) (m : ℕ) :
    sameSumS α m = Nat.ceil (1 / ((1 + α) / 2) ^ (m - 1)) := rfl

/-- Combinatorial parameter $k_{\alpha, m}$: $0$ for $\alpha \le 1/3$, and
$\lceil \frac{(3\alpha - 1)/2}{((1+\alpha)/2)^{m - 1} (1 - \alpha^2)/4} \rceil$
for $\alpha > 1/3$. -/
noncomputable def sameSumK (α : ℝ) (m : ℕ) : ℕ :=
  if 1 / 3 < α then
    Nat.ceil (((3 * α - 1) / 2) / (((1 + α) / 2) ^ (m - 1) * ((1 - α ^ 2) / 4)))
  else 0

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumK`. -/
lemma sameSumK_def (α : ℝ) (m : ℕ) :
    sameSumK α m =
      if 1 / 3 < α then
        Nat.ceil (((3 * α - 1) / 2) / (((1 + α) / 2) ^ (m - 1) * ((1 - α ^ 2) / 4)))
      else 0 := rfl

/-- Total number of summands $r_{\alpha, m} = 2 s_{\alpha, m} + 2 k_{\alpha, m}$. -/
noncomputable def sameSumR (α : ℝ) (m : ℕ) : ℕ :=
  2 * sameSumS α m + 2 * sameSumK α m

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumR`. -/
lemma sameSumR_def (α : ℝ) (m : ℕ) :
    sameSumR α m = 2 * sameSumS α m + 2 * sameSumK α m := rfl

/-- Half-count $s_{\alpha, m} + k_{\alpha, m} = r_{\alpha, m} / 2$. -/
noncomputable def sameSumHalf (α : ℝ) (m : ℕ) : ℕ :=
  sameSumS α m + sameSumK α m

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumHalf`. -/
lemma sameSumHalf_def (α : ℝ) (m : ℕ) :
    sameSumHalf α m = sameSumS α m + sameSumK α m := rfl

/-- Relation `sameSumR α m = 2 * sameSumHalf α m`. -/
@[simp, grind =]
lemma sameSumR_eq_two_mul_half (α : ℝ) (m : ℕ) :
    sameSumR α m = 2 * sameSumHalf α m := by
  rw [sameSumR_def, sameSumHalf_def]; ring

/-- For $\alpha \in (0, 1)$, $s_{\alpha, m} \ge 1$ and hence $r_{\alpha, m} \ge 2$. -/
lemma sameSumS_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    1 ≤ sameSumS α m := by
  rw [sameSumS_def]
  have hu : 0 < (1 + α) / 2 := by linarith
  exact Nat.one_le_cast.mp (Nat.le_ceil _ |>.trans'
    (one_le_div (pow_pos hu _) |>.mpr (pow_le_one₀ hu.le (by linarith))))

/-- Exact real identity `(sameSumR α m : ℝ) / 2 = sameSumHalf α m`. -/
lemma sameSumR_div_two (α : ℝ) (m : ℕ) :
    (sameSumR α m : ℝ) / 2 = (sameSumHalf α m : ℝ) := by
  rw [sameSumR_eq_two_mul_half]; push_cast; ring

/-- The set $\Gamma_{\alpha, m} =
\bigl\{\sum_{k=1}^{r_{\alpha, m}} c_k^m : c_k \in C_\alpha\bigr\}$. -/
noncomputable def sameSumGamma (α : ℝ) (m : ℕ) : Set ℝ :=
  (fun x : Fin (sameSumR α m) → ℝ ↦ ∑ j, x j ^ m) ''
    (Set.univ.pi fun _ ↦ centralCantorSet α)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumGamma`. -/
lemma sameSumGamma_def (α : ℝ) (m : ℕ) :
    sameSumGamma α m =
      (fun x : Fin (sameSumR α m) → ℝ ↦ ∑ j, x j ^ m) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α) := rfl

/-- Membership characterization for `Papers.arxiv_2307_08135.sameSumGamma`. -/
@[simp, grind =]
lemma mem_sameSumGamma_iff {α : ℝ} {m : ℕ} {z : ℝ} :
    z ∈ sameSumGamma α m ↔
      ∃ c : Fin (sameSumR α m) → ℝ, (∀ j, c j ∈ centralCantorSet α) ∧ ∑ j, c j ^ m = z := by
  simp [sameSumGamma_def, Set.mem_image]

/-- Target interval $I$ of Lemma 2:
$\bigl[\bigl(\frac{r}{2} - 1\bigr) + \bigl(\frac{r}{2} + 1\bigr)\bigl(\frac{1+\alpha}{2}\bigr)^m,
  \bigl(\frac{r}{2} + 1\bigr) + \bigl(\frac{r}{2} - 1\bigr)\bigl(\frac{1+\alpha}{2}\bigr)^m\bigr]$.
-/
noncomputable def sameSumInterval (α : ℝ) (m : ℕ) : Set ℝ :=
  Set.Icc
    (((sameSumR α m : ℝ) / 2 - 1) + ((sameSumR α m : ℝ) / 2 + 1) * ((1 + α) / 2) ^ m)
    (((sameSumR α m : ℝ) / 2 + 1) + ((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.sameSumInterval`. -/
lemma sameSumInterval_def (α : ℝ) (m : ℕ) :
    sameSumInterval α m =
      Set.Icc
        (((sameSumR α m : ℝ) / 2 - 1) + ((sameSumR α m : ℝ) / 2 + 1) * ((1 + α) / 2) ^ m)
        (((sameSumR α m : ℝ) / 2 + 1) + ((sameSumR α m : ℝ) / 2 - 1) * ((1 + α) / 2) ^ m) := rfl

/-- Section 8 $C^1$ sumset parameter $s_{\alpha, \phi} = \lceil g_1 / g_2 \rceil$. -/
noncomputable def c1SumS (g₁ g₂ : ℝ) : ℕ := Nat.ceil (g₁ / g₂)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1SumS`. -/
lemma c1SumS_def (g₁ g₂ : ℝ) : c1SumS g₁ g₂ = Nat.ceil (g₁ / g₂) := rfl

/-- Section 8 $C^1$ sumset parameter $k_{\alpha, \phi}$. -/
noncomputable def c1SumK (α g₁ g₂ : ℝ) : ℕ :=
  if 1 / 3 < α then
    Nat.ceil (((3 * α - 1) / 2) / ((g₂ / g₁) * ((1 - α ^ 2) / 4)))
  else 0

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1SumK`. -/
lemma c1SumK_def (α g₁ g₂ : ℝ) :
    c1SumK α g₁ g₂ =
      if 1 / 3 < α then
        Nat.ceil (((3 * α - 1) / 2) / ((g₂ / g₁) * ((1 - α ^ 2) / 4)))
      else 0 := rfl

/-- Section 8 $C^1$ sumset count $r_{\alpha, \phi} = 2 s_{\alpha, \phi} + 2 k_{\alpha, \phi}$. -/
noncomputable def c1SumR (α g₁ g₂ : ℝ) : ℕ :=
  2 * c1SumS g₁ g₂ + 2 * c1SumK α g₁ g₂

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1SumR`. -/
lemma c1SumR_def (α g₁ g₂ : ℝ) :
    c1SumR α g₁ g₂ = 2 * c1SumS g₁ g₂ + 2 * c1SumK α g₁ g₂ := rfl

/-- Section 8 $C^1$ sumset $\Gamma_{\alpha, \phi} =
\bigl\{\sum_{k=1}^{r_{\alpha, \phi}} \phi(c_k) : c_k \in C_\alpha\bigr\}$. -/
noncomputable def c1SumGamma (α g₁ g₂ : ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  (fun x : Fin (c1SumR α g₁ g₂) → ℝ ↦ ∑ j, φ (x j)) ''
    (Set.univ.pi fun _ ↦ centralCantorSet α)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1SumGamma`. -/
lemma c1SumGamma_def (α g₁ g₂ : ℝ) (φ : ℝ → ℝ) :
    c1SumGamma α g₁ g₂ φ =
      (fun x : Fin (c1SumR α g₁ g₂) → ℝ ↦ ∑ j, φ (x j)) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α) := rfl

/-- Membership characterization for `Papers.arxiv_2307_08135.c1SumGamma`. -/
@[simp, grind =]
lemma mem_c1SumGamma_iff {α g₁ g₂ : ℝ} {φ : ℝ → ℝ} {z : ℝ} :
    z ∈ c1SumGamma α g₁ g₂ φ ↔
      ∃ c : Fin (c1SumR α g₁ g₂) → ℝ, (∀ j, c j ∈ centralCantorSet α) ∧ ∑ j, φ (c j) = z := by
  simp [c1SumGamma_def, Set.mem_image]

/-- Section 8 $C^1$ target interval $I_\phi$. -/
noncomputable def c1SumInterval (α g₁ g₂ : ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  Set.Icc
    (((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ 1 + ((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ ((1 + α) / 2))
    (((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ 1 + ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ ((1 + α) / 2))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1SumInterval`. -/
lemma c1SumInterval_def (α g₁ g₂ : ℝ) (φ : ℝ → ℝ) :
    c1SumInterval α g₁ g₂ φ =
      Set.Icc
        (((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ 1 +
          ((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ ((1 + α) / 2))
        (((c1SumR α g₁ g₂ : ℝ) / 2 + 1) * φ 1 +
          ((c1SumR α g₁ g₂ : ℝ) / 2 - 1) * φ ((1 + α) / 2)) := rfl

end SumsetDefinitions

section AlphaOneRoot

/-- The threshold expression
$f_m(\alpha) = 2 + \bigl(\frac{1+\alpha}{2}\bigr)^m -
3\bigl(\frac{1+\alpha}{2}\bigr)^m\bigl(\frac{3-\alpha}{2}\bigr)^m$. -/
noncomputable def thresholdExpr (m : ℕ) (α : ℝ) : ℝ :=
  2 + ((1 + α) / 2) ^ m - 3 * (((1 + α) / 2) ^ m * ((3 - α) / 2) ^ m)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.thresholdExpr`. -/
lemma thresholdExpr_def (m : ℕ) (α : ℝ) :
    thresholdExpr m α =
      2 + ((1 + α) / 2) ^ m - 3 * (((1 + α) / 2) ^ m * ((3 - α) / 2) ^ m) := rfl

private lemma thresholdExpr_continuous (m : ℕ) : Continuous (thresholdExpr m) := by
  unfold thresholdExpr
  fun_prop

private lemma thresholdExpr_deriv (m : ℕ) (α : ℝ) :
    HasDerivAt (thresholdExpr m)
      (((m : ℝ) / 2) * ((1 + α) / 2) ^ (m - 1) *
        (1 - 3 * ((3 - α) / 2) ^ (m - 1) * (1 - α))) α := by
  cases m with
  | zero =>
    have hc : thresholdExpr 0 = fun _ ↦ (0 : ℝ) := by
      ext x; simp [thresholdExpr]; norm_num
    simpa [hc] using hasDerivAt_const α (0 : ℝ)
  | succ m =>
    have h1 : HasDerivAt (fun x ↦ ((1 + x) / 2) ^ (m + 1))
        ((↑(m + 1) : ℝ) * ((1 + α) / 2) ^ m * (1 / 2)) α := by
      have hi : HasDerivAt (fun x ↦ (1 + x) / 2) (1 / 2) α := by
        simpa using ((hasDerivAt_const α (1 : ℝ)).add (hasDerivAt_id α)).div_const 2
      exact HasDerivAt.pow (n := m + 1) hi
    have h2 : HasDerivAt (fun x ↦ ((3 - x) / 2) ^ (m + 1))
        ((↑(m + 1) : ℝ) * ((3 - α) / 2) ^ m * (-1 / 2)) α := by
      have hi : HasDerivAt (fun x ↦ (3 - x) / 2) (-1 / 2) α := by
        simpa using ((hasDerivAt_const α (3 : ℝ)).sub (hasDerivAt_id α)).div_const 2
      exact HasDerivAt.pow (n := m + 1) hi
    have hprod := h1.mul h2
    have hfull := ((hasDerivAt_const α (2 : ℝ)).add h1).sub (hprod.const_mul 3)
    have heq_fn : thresholdExpr (m + 1) =
        fun x ↦ ((2 : ℝ) + ((1 + x) / 2) ^ (m + 1)) -
          3 * (((1 + x) / 2) ^ (m + 1) * ((3 - x) / 2) ^ (m + 1)) := rfl
    rw [heq_fn]
    convert hfull using 1
    have hpow1 : ((1 + α) / 2) ^ (m + 1) = ((1 + α) / 2) * ((1 + α) / 2) ^ m := pow_succ' _ m
    have hpow2 : ((3 - α) / 2) ^ (m + 1) = ((3 - α) / 2) * ((3 - α) / 2) ^ m := pow_succ' _ m
    rw [Nat.add_sub_cancel, hpow1, hpow2]
    ring

private lemma critFactor_strictAntiOn (m : ℕ) :
    StrictAntiOn (fun α : ℝ ↦ 3 * ((3 - α) / 2) ^ (m - 1) * (1 - α)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ (3 - x) / 2 := by linarith [hx.2]
  have hy0 : 0 ≤ (3 - y) / 2 := by linarith [hy.2]
  have hy1 : 0 ≤ 1 - y := by linarith [hy.2]
  have h1 : 1 - y < 1 - x := by linarith
  have h2 : ((3 - y) / 2) ^ (m - 1) ≤ ((3 - x) / 2) ^ (m - 1) :=
    pow_le_pow_left₀ hy0 (by linarith) _
  have hpos : 0 < ((3 - x) / 2) ^ (m - 1) := pow_pos (by linarith [hx.2]) _
  calc 3 * ((3 - y) / 2) ^ (m - 1) * (1 - y)
      ≤ 3 * ((3 - x) / 2) ^ (m - 1) * (1 - y) := by gcongr
    _ < 3 * ((3 - x) / 2) ^ (m - 1) * (1 - x) := by nlinarith

private lemma thresholdExpr_zero_pos {m : ℕ} (hm : 1 ≤ m) : 0 < thresholdExpr m 0 := by
  rw [thresholdExpr_def]
  simp only [add_zero, sub_zero]
  rcases eq_or_lt_of_le hm with rfl | hgt
  · norm_num
  · have hm2 : 2 ≤ m := hgt
    have hmul : ((1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ m) = (3 / 4 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [hmul]
    have hpow : (3 / 4 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2
    have hpos : 0 < (1 / 2 : ℝ) ^ m := by positivity
    linarith

private lemma thresholdExpr_one (m : ℕ) : thresholdExpr m 1 = 0 := by
  rw [thresholdExpr_def]
  norm_num

private lemma thresholdExpr_one_third_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ thresholdExpr m (1 / 3) := by
  rw [thresholdExpr_def]
  norm_num
  have h1 : ((2 / 3 : ℝ) ^ m * (4 / 3 : ℝ) ^ m) = (8 / 9 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  rw [h1]
  have hpos : 0 < (2 / 3 : ℝ) ^ m := by positivity
  rcases le_or_gt 4 m with hm4 | hm4
  · have h4 : (8 / 9 : ℝ) ^ m ≤ (8 / 9 : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm4
    linarith [show 3 * (8 / 9 : ℝ) ^ 4 ≤ 2 by norm_num]
  · have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl <;> norm_num

/-- Existence and uniqueness of the root $\alpha_1(m) \in (0, 1)$ of
$2 + \bigl(\frac{1+\alpha}{2}\bigr)^m - 3\bigl(\frac{1+\alpha}{2}\bigr)^m
\bigl(\frac{3-\alpha}{2}\bigr)^m = 0$ for every $m \ge 1$, together with exact sign reversal. -/
theorem existsUnique_alphaOne {m : ℕ} (hm : 1 ≤ m) :
    ∃! α₁ : ℝ, α₁ ∈ Set.Ioo 0 1 ∧ thresholdExpr m α₁ = 0 ∧
      (∀ α ∈ Set.Ioo 0 1, thresholdExpr m α > 0 ↔ α < α₁) ∧
      (∀ α ∈ Set.Ioo 0 1, thresholdExpr m α < 0 ↔ α₁ < α) := by
  let g : ℝ → ℝ := fun α ↦ 3 * ((3 - α) / 2) ^ (m - 1) * (1 - α)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := critFactor_strictAntiOn m
  have hg0 : 1 < g 0 := by
    dsimp [g]
    have h32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hg1 : g 1 < 1 := by simp [g]
  obtain ⟨cm, hcm_Icc, hcm_eq⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1)
    zero_le_one hg_cont.continuousOn ⟨hg1.le, hg0.le⟩
  have hcm_Ioo : cm ∈ Set.Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne hcm_Icc.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hcm_Icc.2 fun h ↦ by subst h; linarith⟩
  have hAnti_left : StrictAntiOn (thresholdExpr m) (Set.Icc 0 cm) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 cm)
      (thresholdExpr_continuous m).continuousOn fun x hx ↦ ?_
    have hderiv := (thresholdExpr_deriv m x).deriv
    rw [hderiv]
    rw [interior_Icc] at hx
    have hx_Icc : x ∈ Set.Icc 0 1 := ⟨hx.1.le, hx.2.le.trans hcm_Icc.2⟩
    have hg_gt : 1 < g x := hcm_eq ▸ hg_anti hx_Icc hcm_Icc hx.2
    have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hm) two_pos
    have hu_pos : 0 < ((1 + x) / 2) ^ (m - 1) := pow_pos (by linarith [hx.1]) _
    have hfac_neg : 1 - g x < 0 := sub_neg.mpr hg_gt
    nlinarith [mul_pos hm_pos hu_pos]
  have hMono_right : StrictMonoOn (thresholdExpr m) (Set.Icc cm 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc cm 1)
      (thresholdExpr_continuous m).continuousOn fun x hx ↦ ?_
    have hderiv := (thresholdExpr_deriv m x).deriv
    rw [hderiv]
    rw [interior_Icc] at hx
    have hx_Icc : x ∈ Set.Icc 0 1 := ⟨hcm_Icc.1.trans hx.1.le, hx.2.le⟩
    have hg_lt : g x < 1 := hcm_eq ▸ hg_anti hcm_Icc hx_Icc hx.1
    have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hm) two_pos
    have hu_pos : 0 < ((1 + x) / 2) ^ (m - 1) := pow_pos (by linarith [hx_Icc.1]) _
    have hfac_pos : 0 < 1 - g x := sub_pos.mpr hg_lt
    exact mul_pos (mul_pos hm_pos hu_pos) hfac_pos
  have hf_cm_neg : thresholdExpr m cm < 0 := by
    have hlt := hMono_right ⟨le_rfl, hcm_Icc.2⟩ (right_mem_Icc.mpr hcm_Icc.2) hcm_Ioo.2
    simpa [thresholdExpr_one] using hlt
  have hf_right_neg : ∀ α ∈ Set.Ico cm 1, thresholdExpr m α < 0 := fun α hα ↦ by
    have hlt := hMono_right ⟨hα.1, hα.2.le⟩ (right_mem_Icc.mpr hcm_Icc.2) hα.2
    simpa [thresholdExpr_one] using hlt
  have hf0_pos : 0 < thresholdExpr m 0 := thresholdExpr_zero_pos hm
  obtain ⟨α₁, hα₁_Icc, hα₁_eq⟩ := intermediate_value_Icc' hcm_Icc.1
    (thresholdExpr_continuous m).continuousOn ⟨hf_cm_neg.le, hf0_pos.le⟩
  have hα₁_Ioo : α₁ ∈ Set.Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne hα₁_Icc.1 fun h ↦ by subst h; linarith,
      (lt_of_le_of_ne hα₁_Icc.2 fun h ↦ by subst h; linarith).trans hcm_Ioo.2⟩
  refine ⟨α₁, ⟨hα₁_Ioo, hα₁_eq, ?_, ?_⟩, ?_⟩
  · intro α hα
    constructor
    · intro hpos
      by_contra hge
      have hα_ge : α₁ ≤ α := not_lt.mp hge
      rcases le_or_gt α cm with hcm | hcm
      · rcases eq_or_lt_of_le hα_ge with rfl | hlt
        · linarith
        · have := hAnti_left ⟨hα₁_Icc.1, hα₁_Icc.2⟩ ⟨hα.1.le, hcm⟩ hlt
          linarith
      · have := hf_right_neg α ⟨hcm.le, hα.2⟩
        linarith
    · intro hlt
      have := hAnti_left ⟨hα.1.le, hlt.le.trans hα₁_Icc.2⟩ hα₁_Icc hlt
      linarith
  · intro α hα
    constructor
    · intro hneg
      by_contra hle
      have hα_le : α ≤ α₁ := not_lt.mp hle
      rcases eq_or_lt_of_le hα_le with rfl | hlt
      · linarith
      · have := hAnti_left ⟨hα.1.le, hlt.le.trans hα₁_Icc.2⟩ hα₁_Icc hlt
        linarith
    · intro hgt
      rcases le_or_gt α cm with hcm | hcm
      · have := hAnti_left hα₁_Icc ⟨hα.1.le, hcm⟩ hgt
        linarith
      · exact hf_right_neg α ⟨hcm.le, hα.2⟩
  · intro α' ⟨hα'_Ioo, hα'_eq, _, _⟩
    have hlt_cm : α' < cm := by
      by_contra hge
      have := hf_right_neg α' ⟨not_lt.mp hge, hα'_Ioo.2⟩
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hAnti_left ⟨hα'_Ioo.1.le, hlt_cm.le⟩ hα₁_Icc hlt
      linarith
    · have := hAnti_left hα₁_Icc ⟨hα'_Ioo.1.le, hlt_cm.le⟩ hgt
      linarith

/-- The unique threshold parameter $\alpha_1(m) \in (0, 1)$ at which
$2 + \bigl(\frac{1+\alpha}{2}\bigr)^m - 3\bigl(\frac{1+\alpha}{2}\bigr)^m
\bigl(\frac{3-\alpha}{2}\bigr)^m = 0$ ($m \ge 1$). -/
noncomputable def alphaOne (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then (existsUnique_alphaOne hm).choose else 1 / 3

/-- Explicit unfolding specification for `Papers.arxiv_2307_08135.alphaOne`. -/
lemma alphaOne_spec {m : ℕ} (hm : 1 ≤ m) :
    alphaOne m ∈ Set.Ioo 0 1 ∧ thresholdExpr m (alphaOne m) = 0 ∧
      (∀ α ∈ Set.Ioo 0 1, thresholdExpr m α > 0 ↔ α < alphaOne m) ∧
      (∀ α ∈ Set.Ioo 0 1, thresholdExpr m α < 0 ↔ alphaOne m < α) := by
  have hspec := (existsUnique_alphaOne hm).choose_spec
  simpa [alphaOne, hm] using hspec.1

/-- `alphaOne m ∈ (0, 1)` for $m \ge 1$. -/
lemma alphaOne_mem_Ioo {m : ℕ} (hm : 1 ≤ m) : alphaOne m ∈ Set.Ioo 0 1 :=
  (alphaOne_spec hm).1

/-- Root equation `thresholdExpr m (alphaOne m) = 0` for $m \ge 1$. -/
lemma alphaOne_root {m : ℕ} (hm : 1 ≤ m) : thresholdExpr m (alphaOne m) = 0 :=
  (alphaOne_spec hm).2.1

/-- Equivalence characterization for `alphaOne m`: for $\alpha \in (0, 1)$,
$2 + \bigl(\frac{1+\alpha}{2}\bigr)^m \ge 3\bigl(\frac{1+\alpha}{2}\bigr)^m
\bigl(\frac{3-\alpha}{2}\bigr)^m$ holds iff $\alpha \le \alpha_1(m)$. -/
lemma alphaOne_ge_iff {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    0 ≤ thresholdExpr m α ↔ α ≤ alphaOne m := by
  obtain ⟨_, hroot, hpos, hneg⟩ := alphaOne_spec hm
  constructor
  · intro hnn
    by_contra hlt
    exact ((hneg α hα).mpr (not_le.mp hlt)).not_ge hnn
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hroot.ge
    · exact ((hpos α hα).mpr hlt).le

/-- Strict negativity characterization: `thresholdExpr m α < 0 ↔ alphaOne m < α`
for $\alpha \in (0, 1)$ ($m \ge 1$). -/
lemma alphaOne_lt_iff {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    thresholdExpr m α < 0 ↔ alphaOne m < α :=
  (alphaOne_spec hm).2.2.2 α hα

/-- For all $m \ge 1$, $\frac{1}{3} \le \alpha_1(m)$ (with equality at $m = 1$). -/
lemma one_third_le_alphaOne {m : ℕ} (hm : 1 ≤ m) : 1 / 3 ≤ alphaOne m :=
  (alphaOne_ge_iff hm (by constructor <;> norm_num)).mp (thresholdExpr_one_third_nonneg hm)

/-- At $m = 1$, $\alpha_1(1) = \frac{1}{3}$. -/
@[simp]
lemma alphaOne_one : alphaOne 1 = 1 / 3 := by
  refine (existsUnique_alphaOne (m := 1) le_rfl).unique (alphaOne_spec le_rfl) ?_
  refine ⟨⟨by norm_num, by norm_num⟩, by rw [thresholdExpr_def]; norm_num, ?_, ?_⟩
  · intro α hα
    rw [thresholdExpr_def]
    have hsimp : 2 + ((1 + α) / 2) ^ 1 - 3 * (((1 + α) / 2) ^ 1 * ((3 - α) / 2) ^ 1) =
        (1 - 3 * α) * ((1 - α) / 4) := by ring
    rw [hsimp]
    have h1ma : 0 < (1 - α) / 4 := by linarith [hα.2]
    constructor
    · intro hpos
      have h13 : 0 < 1 - 3 * α := (mul_pos_iff_of_pos_right h1ma).mp hpos
      linarith
    · intro hlt
      exact mul_pos (by linarith) h1ma
  · intro α hα
    rw [thresholdExpr_def]
    have hsimp : 2 + ((1 + α) / 2) ^ 1 - 3 * (((1 + α) / 2) ^ 1 * ((3 - α) / 2) ^ 1) =
        (1 - 3 * α) * ((1 - α) / 4) := by ring
    rw [hsimp]
    have h1ma : 0 < (1 - α) / 4 := by linarith [hα.2]
    constructor
    · intro hneg
      by_contra hle
      have hnn : 0 ≤ (1 - 3 * α) * ((1 - α) / 4) := mul_nonneg (by linarith) h1ma.le
      linarith
    · intro hgt
      exact mul_neg_of_neg_of_pos (by linarith) h1ma

end AlphaOneRoot

section ProductParameters

/-- Ratio factor $\beta_\alpha = \frac{1 - \alpha^2}{6\alpha - 1 - \alpha^2}$ for Section 6
($\alpha > 1/3$). -/
noncomputable def prodBeta (α : ℝ) : ℝ :=
  (1 - α ^ 2) / (6 * α - 1 - α ^ 2)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodBeta`. -/
lemma prodBeta_def (α : ℝ) :
    prodBeta α = (1 - α ^ 2) / (6 * α - 1 - α ^ 2) := rfl

/-- Positivity and upper bound $0 < \beta_\alpha < 1$ for $1/3 < \alpha < 1$. -/
lemma prodBeta_mem_Ioo {α : ℝ} (h0 : 1 / 3 < α) (h1 : α < 1) :
    prodBeta α ∈ Set.Ioo 0 1 := by
  rw [prodBeta_def]
  have hnum : 0 < 1 - α ^ 2 := by nlinarith
  have hdiff : (6 * α - 1 - α ^ 2) - (1 - α ^ 2) = 2 * (3 * α - 1) := by ring
  have hden : 0 < 6 * α - 1 - α ^ 2 := by linarith
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Algebraic identity $\frac{1}{\beta_\alpha} - 1 =
\frac{(3\alpha - 1)/2}{(1 - \alpha^2)/4}$. -/
lemma prodBeta_inv_sub_one {α : ℝ} (h0 : 1 / 3 < α) (h1 : α < 1) :
    1 / prodBeta α - 1 = ((3 * α - 1) / 2) / ((1 - α ^ 2) / 4) := by
  have hnum : 1 - α ^ 2 ≠ 0 := by nlinarith
  have hden : 6 * α - 1 - α ^ 2 ≠ 0 := by
    have : 0 < 6 * α - 1 - α ^ 2 := by nlinarith
    exact this.ne'
  rw [prodBeta_def]
  field_simp [hnum, hden]
  ring

/-- Rightmost level-$k$ branch endpoint
$\theta_{\alpha, k} = 1 - \bigl(\frac{1-\alpha}{2}\bigr)^k$. -/
noncomputable def prodTheta (α : ℝ) (k : ℕ) : ℝ :=
  1 - ((1 - α) / 2) ^ k

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodTheta`. -/
lemma prodTheta_def (α : ℝ) (k : ℕ) :
    prodTheta α k = 1 - ((1 - α) / 2) ^ k := rfl

/-- For $\alpha \in (0, 1)$ and $k \ge 1$, $\theta_{\alpha, k} \in (0, 1)$ and
$\frac{1 + \alpha}{2} \le \theta_{\alpha, k}$. -/
lemma prodTheta_mem_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    prodTheta α k ∈ Set.Ioo 0 1 ∧ (1 + α) / 2 ≤ prodTheta α k := by
  rw [prodTheta_def]
  have hr0 : 0 < (1 - α) / 2 := by linarith
  have hr1 : (1 - α) / 2 < 1 / 2 := by linarith
  have hpow_pos : 0 < ((1 - α) / 2) ^ k := pow_pos hr0 k
  have hpow_le : ((1 - α) / 2) ^ k ≤ (1 - α) / 2 := by
    calc ((1 - α) / 2) ^ k ≤ ((1 - α) / 2) ^ 1 :=
          pow_le_pow_of_le_one hr0.le (by linarith) hk
      _ = (1 - α) / 2 := pow_one _
  have hle1 : ((1 - α) / 2) ^ k < 1 := hpow_le.trans_lt (by linarith)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Unique root $a_0 > 1$ of $a \log a = \frac{1}{2 e}$ (true tangency equation for Section 6
when $\alpha \le 1/3$). -/
theorem exists_prodTangencyUpperSmall :
    ∃ a₀ : ℝ, 1 < a₀ ∧ a₀ * Real.log a₀ = 1 / (2 * Real.exp 1) ∧ a₀ < 6 / 5 := by
  let f : ℝ → ℝ := fun a ↦ a * Real.log a
  have hf_cont : ContinuousOn f (Set.Icc 1 (6 / 5)) :=
    continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
  have hf1 : f 1 = 0 := by simp [f]
  have hf65 : 1 / (2 * Real.exp 1) < f (6 / 5) := by
    have hlog : 1 - (6 / 5 : ℝ)⁻¹ ≤ Real.log (6 / 5) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have he2 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hle1 : 1 / (2 * Real.exp 1) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h65_ge : (1 / 5 : ℝ) ≤ f (6 / 5) := by
      dsimp [f]
      linarith
    exact hle1.trans_le h65_ge
  have hval : 1 / (2 * Real.exp 1) ∈ Set.Icc (f 1) (f (6 / 5)) :=
    ⟨by rw [hf1]; positivity, hf65.le⟩
  obtain ⟨a₀, ha₀_Icc, ha₀_eq⟩ := intermediate_value_Icc (by norm_num) hf_cont hval
  have ha₀_gt : 1 < a₀ := lt_of_le_of_ne ha₀_Icc.1 fun h ↦ by
    subst h; simp [f] at ha₀_eq
  have ha₀_lt : a₀ < 6 / 5 := lt_of_le_of_ne ha₀_Icc.2 fun h ↦ by
    rw [h] at ha₀_eq; linarith [hf65]
  exact ⟨a₀, ha₀_gt, ha₀_eq, ha₀_lt⟩

/-- The Section 6 small-$\alpha$ tangency threshold $a_0 \in (1, 6/5)$ satisfying
$a_0 \log a_0 = \frac{1}{2e}$. -/
noncomputable def prodTangencyUpperSmall : ℝ := exists_prodTangencyUpperSmall.choose

/-- Specification of `Papers.arxiv_2307_08135.prodTangencyUpperSmall`. -/
lemma prodTangencyUpperSmall_spec :
    1 < prodTangencyUpperSmall ∧
      prodTangencyUpperSmall * Real.log prodTangencyUpperSmall = 1 / (2 * Real.exp 1) ∧
      prodTangencyUpperSmall < 6 / 5 :=
  exists_prodTangencyUpperSmall.choose_spec

/-- Existence of the paper's tangency root $a_1(\alpha) > 1$ for $1/3 < \alpha < 1$,
satisfying $a_1^3 \log a_1 = \frac{\beta_\alpha}{2e}$ (tangency of $a_1^{2t - 1}$ with
$\beta_\alpha(t - 2)$). -/
theorem exists_prodTangencyUpperLarge {α : ℝ} (h0 : 1 / 3 < α) (h1 : α < 1) :
    ∃ a₁ : ℝ, 1 < a₁ ∧ a₁ ^ 3 * Real.log a₁ = prodBeta α / (2 * Real.exp 1) := by
  obtain ⟨hb0, _⟩ := prodBeta_mem_Ioo h0 h1
  let rhs := prodBeta α / (2 * Real.exp 1)
  have hrhs_pos : 0 < rhs := by positivity
  let M := max 2 (2 * rhs + 2)
  let f : ℝ → ℝ := fun a ↦ a ^ 3 * Real.log a
  have hf_cont : ContinuousOn f (Set.Icc 1 M) :=
    (continuousOn_pow 3).mul (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
  have hf1 : f 1 = 0 := by simp [f]
  have hfM : rhs ≤ f M := by
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_rhs : 2 * rhs + 2 ≤ M := le_max_right _ _
    have hlog2 : 1 / 2 ≤ Real.log M := by
      have := Real.one_sub_inv_le_log_of_pos (x := M) (by linarith)
      have hinv : M⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    dsimp [f]
    calc rhs ≤ 2 * rhs + 2 := by linarith
      _ ≤ M := hM_rhs
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * (2 * Real.log M) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (2 * M) * Real.log M := by ring
      _ ≤ M ^ 3 * Real.log M := by
          have : 2 * M ≤ M ^ 3 := by
            have h2M : M ^ 2 = M * M := sq M
            nlinarith
          exact mul_le_mul_of_nonneg_right this (by linarith)
  obtain ⟨a₁, ha₁_Icc, ha₁_eq⟩ := intermediate_value_Icc (le_max_left 2 (2 * rhs + 2) |>.trans'
    (by norm_num)) hf_cont ⟨by rw [hf1]; exact hrhs_pos.le, hfM⟩
  have ha₁_gt : 1 < a₁ := lt_of_le_of_ne ha₁_Icc.1 fun h ↦ by
    subst h; simp [f] at ha₁_eq; linarith
  exact ⟨a₁, ha₁_gt, ha₁_eq⟩

/-- Tangency threshold $a_1(\alpha) > 1$ satisfying $a_1^3 \log a_1 = \frac{\beta_\alpha}{2e}$
for $1/3 < \alpha < 1$. -/
noncomputable def prodTangencyUpperLarge (α : ℝ) : ℝ :=
  if h : 1 / 3 < α ∧ α < 1 then (exists_prodTangencyUpperLarge h.1 h.2).choose else 2

/-- Specification of `Papers.arxiv_2307_08135.prodTangencyUpperLarge`. -/
lemma prodTangencyUpperLarge_spec {α : ℝ} (h0 : 1 / 3 < α) (h1 : α < 1) :
    1 < prodTangencyUpperLarge α ∧
      prodTangencyUpperLarge α ^ 3 * Real.log (prodTangencyUpperLarge α) =
        prodBeta α / (2 * Real.exp 1) := by
  have h : 1 / 3 < α ∧ α < 1 := ⟨h0, h1⟩
  have hdef : prodTangencyUpperLarge α = (exists_prodTangencyUpperLarge h.1 h.2).choose := by
    dsimp only [prodTangencyUpperLarge]
    split_ifs with h'
    · rfl
    · exact False.elim (h' h)
  rw [hdef]
  exact (exists_prodTangencyUpperLarge h0 h1).choose_spec

/-- Paper's threshold $a_1^{\mathrm{paper}}(\alpha) > 1$ satisfying
$a_1^5 \log a_1 = \frac{\beta_\alpha}{2e}$ (from the line 789 typo using $t - 3$). -/
theorem exists_prodTangencyPaper {α : ℝ} (h0 : 1 / 3 < α) (h1 : α < 1) :
    ∃ a₁ : ℝ, 1 < a₁ ∧ a₁ ^ 5 * Real.log a₁ = prodBeta α / (2 * Real.exp 1) := by
  obtain ⟨hb0, _⟩ := prodBeta_mem_Ioo h0 h1
  let rhs := prodBeta α / (2 * Real.exp 1)
  have hrhs_pos : 0 < rhs := by positivity
  let M := max 2 (2 * rhs + 2)
  let f : ℝ → ℝ := fun a ↦ a ^ 5 * Real.log a
  have hf_cont : ContinuousOn f (Set.Icc 1 M) :=
    (continuousOn_pow 5).mul (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
  have hf1 : f 1 = 0 := by simp [f]
  have hfM : rhs ≤ f M := by
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_rhs : 2 * rhs + 2 ≤ M := le_max_right _ _
    have hlog2 : 1 / 2 ≤ Real.log M := by
      have := Real.one_sub_inv_le_log_of_pos (x := M) (by linarith)
      have hinv : M⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    dsimp [f]
    calc rhs ≤ 2 * rhs + 2 := by linarith
      _ ≤ M := hM_rhs
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * (2 * Real.log M) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (2 * M) * Real.log M := by ring
      _ ≤ M ^ 5 * Real.log M := by
          have hM5 : 2 * M ≤ M ^ 5 := by
            have h2M : 2 * M ≤ M ^ 2 := by nlinarith
            exact h2M.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
          exact mul_le_mul_of_nonneg_right hM5 (by linarith)
  obtain ⟨a₁, ha₁_Icc, ha₁_eq⟩ := intermediate_value_Icc (le_max_left 2 (2 * rhs + 2) |>.trans'
    (by norm_num)) hf_cont ⟨by rw [hf1]; exact hrhs_pos.le, hfM⟩
  have ha₁_gt : 1 < a₁ := lt_of_le_of_ne ha₁_Icc.1 fun h ↦ by
    subst h; simp [f] at ha₁_eq; linarith
  exact ⟨a₁, ha₁_gt, ha₁_eq⟩

private lemma exists_minimal_pair_count_of_tangency {α a₁ : ℝ}
    (h0 : 1 / 3 < α) (h1 : α < 1) (ha₁_gt : 1 < a₁)
    (ha₁_eq : a₁ ^ 3 * Real.log a₁ = prodBeta α / (2 * Real.exp 1))
    {k : ℕ} (hk : 1 ≤ k) (hinv_le : 1 / prodTheta α k ≤ a₁) :
    ∃ t : ℕ, 2 ≤ t ∧
      t = Nat.ceil (1 / prodTheta α k ^ (2 * t - 1)) +
        Nat.ceil (((3 * α - 1) / 2) /
          (prodTheta α k ^ (2 * t - 1) * ((1 - α ^ 2) / 4))) := by
  classical
  have hα_pos : 0 < α := by linarith
  obtain ⟨⟨htheta0, htheta1⟩, _⟩ := prodTheta_mem_Ioo hα_pos h1 hk
  obtain ⟨hbeta0, hbeta1⟩ := prodBeta_mem_Ioo h0 h1
  let a := 1 / prodTheta α k
  have ha_gt : 1 < a := one_lt_one_div htheta0 htheta1
  have ha_pos : 0 < a := by positivity
  let c := 1 / prodBeta α - 1
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith [one_lt_one_div hbeta0 hbeta1]
  have hc_eq : c = ((3 * α - 1) / 2) / ((1 - α ^ 2) / 4) := prodBeta_inv_sub_one h0 h1
  let g : ℕ → ℕ := fun t ↦ Nat.ceil (a ^ (2 * t - 1)) + Nat.ceil (c * a ^ (2 * t - 1))
  have hg_mono : Monotone g := fun t₁ t₂ hle ↦ by
    have hpow : a ^ (2 * t₁ - 1) ≤ a ^ (2 * t₂ - 1) :=
      pow_le_pow_right₀ ha_gt.le (by omega)
    exact add_le_add (Nat.ceil_mono hpow) (Nat.ceil_mono (mul_le_mul_of_nonneg_left hpow hc_pos.le))
  have hg1 : 2 < g 1 := by
    have h1_lt : (1 : ℝ) < a ^ 1 := by simpa using ha_gt
    have hc1_pos : (0 : ℝ) < c * a ^ 1 := mul_pos hc_pos (by positivity)
    have hceil1 : 2 ≤ Nat.ceil (a ^ 1) := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using h1_lt))
    have hceil2 : 1 ≤ Nat.ceil (c * a ^ 1) := Nat.ceil_pos.mpr hc1_pos
    change 2 < Nat.ceil (a ^ (2 * 1 - 1)) + Nat.ceil (c * a ^ (2 * 1 - 1))
    rw [show 2 * 1 - 1 = 1 by norm_num]
    omega
  have hlog_pos : 0 < Real.log a₁ := Real.log_pos ha₁_gt
  let t_star : ℝ := 2 + 1 / (2 * Real.log a₁)
  have ht_star_gt : 2 < t_star := by
    dsimp [t_star]
    linarith [div_pos one_pos (by positivity : 0 < 2 * Real.log a₁)]
  let t₀ : ℕ := Nat.floor t_star
  have ht₀_ge : 2 ≤ t₀ := Nat.le_floor ht_star_gt.le
  have ht₀_le : (t₀ : ℝ) ≤ t_star := Nat.floor_le (by linarith)
  have ht_star_lt : t_star < (t₀ : ℝ) + 1 := Nat.lt_floor_add_one t_star
  have h_tangent_eq : a₁ ^ (2 * t_star - 1) = prodBeta α * (t_star - 2) := by
    have hexp_eq : 2 * t_star - 1 = (3 : ℕ) + 1 / Real.log a₁ := by
      dsimp [t_star]; field_simp [hlog_pos.ne']; ring
    rw [hexp_eq, Real.rpow_add (by linarith), Real.rpow_natCast]
    have hrpow_log : a₁ ^ (1 / Real.log a₁) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith), mul_one_div_cancel hlog_pos.ne']
    rw [hrpow_log]
    have ht_diff : t_star - 2 = 1 / (2 * Real.log a₁) := by dsimp [t_star]; ring
    rw [ht_diff]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    calc a₁ ^ 3 * Real.exp 1
        = (a₁ ^ 3 * Real.log a₁) * Real.exp 1 / Real.log a₁ := by
          field_simp [hlog_pos.ne']
      _ = (prodBeta α / (2 * Real.exp 1)) * Real.exp 1 / Real.log a₁ := by rw [ha₁_eq]
      _ = prodBeta α * (1 / (2 * Real.log a₁)) := by field_simp [hexp_ne, hlog_pos.ne']
  have ht₀_bd : g t₀ ≤ t₀ := by
    have ha_le_star : a ^ (2 * t₀ - 1) ≤ a₁ ^ (2 * t_star - 1) := by
      have ha_rpow : (a ^ (2 * t₀ - 1) : ℝ) = a ^ ((2 * t₀ - 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast a (2 * t₀ - 1)).symm
      rw [ha_rpow]
      have hexp_le : ((2 * t₀ - 1 : ℕ) : ℝ) ≤ 2 * t_star - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith
      calc a ^ ((2 * t₀ - 1 : ℕ) : ℝ)
          ≤ a₁ ^ ((2 * t₀ - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow ha_pos.le hinv_le (Nat.cast_nonneg _)
        _ ≤ a₁ ^ (2 * t_star - 1) :=
            Real.rpow_le_rpow_of_exponent_le ha₁_gt.le hexp_le
    have hlt_star : (1 + c) * a ^ (2 * t₀ - 1) < (t₀ : ℝ) - 1 := by
      have h1c : 1 + c = 1 / prodBeta α := by dsimp [c]; ring
      rw [h1c, one_div_mul_eq_div, div_lt_iff₀ hbeta0]
      calc a ^ (2 * t₀ - 1)
          ≤ a₁ ^ (2 * t_star - 1) := ha_le_star
        _ = prodBeta α * (t_star - 2) := h_tangent_eq
        _ < prodBeta α * ((t₀ : ℝ) - 1) := mul_lt_mul_of_pos_left (by linarith) hbeta0
        _ = ((t₀ : ℝ) - 1) * prodBeta α := by ring
    have hlt_ceil : (g t₀ : ℝ) < (t₀ : ℝ) + 1 := by
      dsimp [g]
      push_cast
      have hceil1 : (Nat.ceil (a ^ (2 * t₀ - 1)) : ℝ) < a ^ (2 * t₀ - 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hceil2 : (Nat.ceil (c * a ^ (2 * t₀ - 1)) : ℝ) < c * a ^ (2 * t₀ - 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by simpa [Nat.cast_succ] using hlt_ceil))
  have hex : ∃ n, 1 ≤ n ∧ n ≤ t₀ ∧ g n ≤ n := ⟨t₀, by omega, le_rfl, ht₀_bd⟩
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ m ≤ t₀ ∧ g m ≤ m := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hm_spec
    exact absurd hm_spec.2.2 (by omega)
  have hm_eq : g m = m := by
    refine le_antisymm hm_spec.2.2 ?_
    by_contra hlt
    have hm_gt : g m < m := not_le.mp hlt
    have hm_pred : g (m - 1) ≤ m - 1 :=
      (hg_mono (Nat.sub_le m 1)).trans (by omega)
    exact (Nat.find_min hex (Nat.sub_lt (by omega) Nat.zero_lt_one))
      ⟨by omega, (Nat.sub_le m 1).trans hm_spec.2.1, hm_pred⟩
  refine ⟨m, hm_ge2, ?_⟩
  conv_lhs => rw [← hm_eq]
  dsimp [g, a]
  rw [hc_eq]
  have h1d : (1 / prodTheta α k) ^ (2 * m - 1) = 1 / prodTheta α k ^ (2 * m - 1) :=
    one_div_pow _ _
  have hcd : (((3 * α - 1) / 2) / ((1 - α ^ 2) / 4)) * (1 / prodTheta α k) ^ (2 * m - 1) =
      ((3 * α - 1) / 2) / (prodTheta α k ^ (2 * m - 1) * ((1 - α ^ 2) / 4)) := by
    rw [h1d]; field_simp
  rw [hcd, h1d]

/-- Section 6 minimal level $k_\alpha \ge 1$ guaranteeing $\theta_{\alpha, k_\alpha}^{-1} \le
a_0$ (for $\alpha \le 1/3$) or $\theta_{\alpha, k_\alpha}^{-1} \le a_1(\alpha)$ (for
$\alpha > 1/3$). -/
noncomputable def prodExponent (α : ℝ) : ℕ :=
  let a_thr := if 1 / 3 < α then prodTangencyUpperLarge α else prodTangencyUpperSmall
  Nat.ceil (Real.log (1 - 1 / a_thr) / Real.log ((1 - α) / 2))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodExponent`. -/
lemma prodExponent_def (α : ℝ) :
    prodExponent α =
      Nat.ceil (Real.log (1 - 1 / (if 1 / 3 < α then prodTangencyUpperLarge α
        else prodTangencyUpperSmall)) / Real.log ((1 - α) / 2)) := rfl

private lemma prodExponent_spec_aux {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    1 ≤ prodExponent α ∧
      1 / prodTheta α (prodExponent α) ≤
        if 1 / 3 < α then prodTangencyUpperLarge α else prodTangencyUpperSmall := by
  let a_thr := if 1 / 3 < α then prodTangencyUpperLarge α else prodTangencyUpperSmall
  have ha_gt : 1 < a_thr := by
    dsimp only [a_thr]
    split_ifs with h
    · exact (prodTangencyUpperLarge_spec h h1).1
    · exact prodTangencyUpperSmall_spec.1
  have hr0 : 0 < (1 - α) / 2 := by linarith
  have hr1 : (1 - α) / 2 < 1 := by linarith
  have hlog_r_neg : Real.log ((1 - α) / 2) < 0 := Real.log_neg hr0 hr1
  have h1a0 : 0 < 1 - 1 / a_thr := sub_pos.mpr ((div_lt_one (by linarith)).mpr ha_gt)
  have h1a1 : 1 - 1 / a_thr < 1 := by linarith [div_pos one_pos (by linarith : 0 < a_thr)]
  have hlog_a_neg : Real.log (1 - 1 / a_thr) < 0 := Real.log_neg h1a0 h1a1
  have hdiv_pos : 0 < Real.log (1 - 1 / a_thr) / Real.log ((1 - α) / 2) :=
    div_pos_of_neg_of_neg hlog_a_neg hlog_r_neg
  have hk_ge1 : 1 ≤ prodExponent α := by
    rw [prodExponent_def]
    exact Nat.ceil_pos.mpr hdiv_pos
  have hk_le : Real.log (1 - 1 / a_thr) / Real.log ((1 - α) / 2) ≤ (prodExponent α : ℝ) := by
    rw [prodExponent_def]
    exact Nat.le_ceil _
  have hlog_pow : ((prodExponent α : ℝ) * Real.log ((1 - α) / 2)) ≤ Real.log (1 - 1 / a_thr) := by
    have := mul_le_mul_of_nonpos_right hk_le hlog_r_neg.le
    rwa [div_mul_cancel₀ _ hlog_r_neg.ne] at this
  have hpow_le : ((1 - α) / 2) ^ prodExponent α ≤ 1 - 1 / a_thr := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, mul_comm]
    exact (Real.exp_le_exp.mpr hlog_pow).trans_eq (Real.exp_log h1a0)
  have htheta_ge : 1 / a_thr ≤ prodTheta α (prodExponent α) := by
    rw [prodTheta_def]
    linarith
  have hinv_le : 1 / prodTheta α (prodExponent α) ≤ a_thr := by
    rw [div_le_iff₀ (prodTheta_mem_Ioo h0 h1 hk_ge1).1.1]
    have := mul_le_mul_of_nonneg_right htheta_ge (by linarith : 0 ≤ a_thr)
    rw [one_div_mul_cancel (by linarith)] at this
    linarith
  exact ⟨hk_ge1, hinv_le⟩

/-- Coupled Section 6 positive integer solution $t_\alpha \ge 2$ satisfying
$t_\alpha = s_\alpha + p_\alpha$. -/
theorem exists_prodPairCount {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∃ t : ℕ, 2 ≤ t ∧
      t = Nat.ceil (1 / prodTheta α (prodExponent α) ^ (2 * t - 1)) +
        (if 1 / 3 < α then
          Nat.ceil (((3 * α - 1) / 2) /
            (prodTheta α (prodExponent α) ^ (2 * t - 1) * ((1 - α ^ 2) / 4)))
        else 0) := by
  obtain ⟨hk_ge1, hinv_le⟩ := prodExponent_spec_aux h0 h1
  by_cases hgt : 1 / 3 < α
  · simp only [hgt, ↓reduceIte] at hinv_le
    simp only [hgt, ↓reduceIte]
    obtain ⟨ha₁_gt, ha₁_eq⟩ := prodTangencyUpperLarge_spec hgt h1
    exact exists_minimal_pair_count_of_tangency hgt h1 ha₁_gt ha₁_eq hk_ge1 hinv_le
  · simp only [hgt, ↓reduceIte] at hinv_le ⊢
    obtain ⟨_, _, ha₀_lt⟩ := prodTangencyUpperSmall_spec
    have hθ_mem := (prodTheta_mem_Ioo h0 h1 hk_ge1).1
    have hinv_gt : 1 < 1 / prodTheta α (prodExponent α) := one_lt_one_div hθ_mem.1 hθ_mem.2
    have hpow_gt : 1 < (1 / prodTheta α (prodExponent α)) ^ 3 := one_lt_pow₀ hinv_gt (by norm_num)
    have hpow_lt : (1 / prodTheta α (prodExponent α)) ^ 3 < 2 := by
      have h12 : (1 / prodTheta α (prodExponent α)) ^ 3 < (6 / 5 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (hinv_le.trans_lt ha₀_lt) (by positivity) (by norm_num)
      linarith [show (6 / 5 : ℝ) ^ 3 < 2 by norm_num]
    refine ⟨2, le_rfl, ?_⟩
    have hpow3 : 1 / prodTheta α (prodExponent α) ^ 3 = (1 / prodTheta α (prodExponent α)) ^ 3 := by
      rw [one_div_pow]
    have hceil2 : Nat.ceil (1 / prodTheta α (prodExponent α) ^ (2 * 2 - 1)) = 2 := by
      rw [show 2 * 2 - 1 = 3 by norm_num, hpow3]
      refine (Nat.ceil_eq_iff (by norm_num)).mpr ⟨?_, hpow_lt.le⟩
      simpa using hpow_gt
    omega

/-- Section 6 parameter $t_\alpha = s_\alpha + p_\alpha \ge 2$ (smallest solution of the coupled
Section 6 equations). -/
noncomputable def prodPairCount (α : ℝ) : ℕ :=
  if h : 0 < α ∧ α < 1 then Nat.find (exists_prodPairCount h.1 h.2) else 2

/-- Section 6 parameter $s_\alpha$. -/
noncomputable def prodS (α : ℝ) : ℕ :=
  Nat.ceil (1 / prodTheta α (prodExponent α) ^ (2 * prodPairCount α - 1))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodS`. -/
lemma prodS_def (α : ℝ) :
    prodS α = Nat.ceil (1 / prodTheta α (prodExponent α) ^ (2 * prodPairCount α - 1)) := rfl

/-- Section 6 parameter $p_\alpha$. -/
noncomputable def prodP (α : ℝ) : ℕ :=
  if 1 / 3 < α then
    Nat.ceil (((3 * α - 1) / 2) /
      (prodTheta α (prodExponent α) ^ (2 * prodPairCount α - 1) * ((1 - α ^ 2) / 4)))
  else 0

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodP`. -/
lemma prodP_def (α : ℝ) :
    prodP α =
      if 1 / 3 < α then
        Nat.ceil (((3 * α - 1) / 2) /
          (prodTheta α (prodExponent α) ^ (2 * prodPairCount α - 1) * ((1 - α ^ 2) / 4)))
      else 0 := rfl

/-- Section 6 specification: for $\alpha \in (0, 1)$, $k_\alpha \ge 1$, $t_\alpha \ge 2$,
$t_\alpha = s_\alpha + p_\alpha$, and $\theta_{\alpha, k_\alpha}^{-1} \le a_0$ / $a_1(\alpha)$. -/
lemma prodParams_spec {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    1 ≤ prodExponent α ∧ 2 ≤ prodPairCount α ∧
      prodPairCount α = prodS α + prodP α ∧
      1 / prodTheta α (prodExponent α) ≤
        (if 1 / 3 < α then prodTangencyUpperLarge α else prodTangencyUpperSmall) := by
  have hfind := Nat.find_spec (exists_prodPairCount h0 h1)
  have heq : prodPairCount α = Nat.find (exists_prodPairCount h0 h1) := by
    simp [prodPairCount, h0, h1]
  have haux := prodExponent_spec_aux h0 h1
  refine ⟨haux.1, heq ▸ hfind.1, ?_, haux.2⟩
  rw [prodS, prodP, heq]
  exact hfind.2

/-- The $2 t_\alpha$-fold product set
$\Gamma_\alpha = \bigl\{ \prod_{k=1}^{2 t_\alpha} c_k : c_k \in C_\alpha \bigr\}$. -/
noncomputable def prodGamma (α : ℝ) : Set ℝ :=
  (fun x : Fin (2 * prodPairCount α) → ℝ ↦ ∏ j, x j) ''
    (Set.univ.pi fun _ ↦ centralCantorSet α)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodGamma`. -/
lemma prodGamma_def (α : ℝ) :
    prodGamma α =
      (fun x : Fin (2 * prodPairCount α) → ℝ ↦ ∏ j, x j) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α) := rfl

/-- Membership characterization for `Papers.arxiv_2307_08135.prodGamma`. -/
@[simp, grind =]
lemma mem_prodGamma_iff {α z : ℝ} :
    z ∈ prodGamma α ↔
      ∃ c : Fin (2 * prodPairCount α) → ℝ, (∀ j, c j ∈ centralCantorSet α) ∧ ∏ j, c j = z := by
  simp [prodGamma_def, Set.mem_image]

/-- Target product interval of Theorem 5:
$I_\alpha = \bigl[ \theta_{\alpha, k_\alpha}^{t_\alpha + 1},
  \theta_{\alpha, k_\alpha}^{t_\alpha - 1} \bigr]$. -/
noncomputable def prodInterval (α : ℝ) : Set ℝ :=
  Set.Icc
    (prodTheta α (prodExponent α) ^ (prodPairCount α + 1))
    (prodTheta α (prodExponent α) ^ (prodPairCount α - 1))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.prodInterval`. -/
lemma prodInterval_def (α : ℝ) :
    prodInterval α =
      Set.Icc
        (prodTheta α (prodExponent α) ^ (prodPairCount α + 1))
        (prodTheta α (prodExponent α) ^ (prodPairCount α - 1)) := rfl

end ProductParameters

end Papers.arxiv_2307_08135
