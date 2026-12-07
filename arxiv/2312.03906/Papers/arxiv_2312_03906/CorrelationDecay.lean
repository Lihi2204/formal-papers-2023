module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_03906.FeasibleDist

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Correlation Decay and Gradient Contraction for the Recursion Map

Formalizes Section 4 of Gamarnik--Smedira (`arXiv:2312.03906v1`) under standard Lean axioms:
the prefix products $B_j$, suffix sums $A_j$, numerator/denominator split identities, partial
derivative bounds, the discrete $\ell^1$ gradient bound (Theorem 15) in terms of
`corrDecayRatioFactor`, directional derivatives along linear interpolations, and the mean-value
contraction theorem for `recursionMap`.

## Main declarations

- `prefixProdB`, `suffixSumA`, `recursionNum_eq_sum_prefixProdB_suffixSumA`: prefix/suffix
  factorization of `recursionNum`.
- `partialDerivU`, `partialDerivL`, `partialDerivF`, `gradL1Norm`, `supNormDiff`: partial
  derivatives of the recursion numerator, denominator, and map, gradient $\ell^1$ norm, and
  $\ell^\infty$ coordinate difference.
- `suffixSumA_le_one`, `prefixProdB_le`, `suffixSumA_eq_of_le_alphaFloor`,
  `prefixProdB_eq_of_le_alphaFloor`, `recursionNum_le_one`,
  `recursionDenom_le_allowedUpper_add_one`, `partialDerivU_le`, `partialDerivL_le`:
  structural bounds and $\alpha$-plateau invariance.
- `partialDerivF_loose_bound`, `partialDerivF_tighter_bound`,
  `partialDerivF_tighter_bound_of_int`, `gradL1Norm_le_corrDecayRatioFactor`: loose and tight
  partial-derivative bounds and the $\ell^1$ gradient bound.
- `hasDerivAt_recursionNum_line`, `hasDerivAt_recursionDenom_line`,
  `hasDerivAt_recursionMap_line`, `recursionMap_contraction`: mean-value contraction on convex
  segments of feasible, prefix-$\alpha$-invariant marginal distributions.

## Source correspondence

- `sections/correlation_decay.tex` (lines 7–193): Equations `(9)`–`(13)`,
  Lemmas 9–12, and Theorems 13–15.

## Formalization Notes

- For finite $N$, the bound $L_b \le (1-\alpha)N$ in Lemma 12
  (`sections/correlation_decay.tex:85`) misses $+1$ from indexing $0 \le m \le M$; the sharp
  finite-$N$ bounds use $M + 1 = \lfloor (1-\alpha)N \rfloor + 1$ and
  $A + 1 = \lfloor \alpha N \rfloor + 1$, giving `corrDecayRatioFactor` in Theorem 15.
  When $\alpha N \in \mathbb{N}$ and $0 < \alpha \le 1/2$, `partialDerivF_tighter_bound_of_int`
  recovers the continuous expression.
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Prefix Products, Suffix Sums, and Split Identities -/

section PrefixSuffix

/-- Prefix product $B_j(\bar{n}_{j-1}) = \prod_{r < j} y^r(\bar{n}_r)$. -/
def prefixProdB (d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (j : Fin d) (p : Fin j.1 → ℕ) : ℝ :=
  ∏ r : Fin j.1, y ⟨r.1, lt_trans r.2 j.2⟩
    fun i : Fin (r.1 + 1) ↦ p ⟨i.1, lt_of_lt_of_le i.2 r.2⟩

lemma prefixProdB_def (d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (j : Fin d) (p : Fin j.1 → ℕ) :
    prefixProdB d y j p =
      ∏ r : Fin j.1, y ⟨r.1, lt_trans r.2 j.2⟩
        fun i : Fin (r.1 + 1) ↦ p ⟨i.1, lt_of_lt_of_le i.2 r.2⟩ := by rfl

lemma prefixProdB_nonneg {d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : ∀ j tup, 0 ≤ y j tup) (j : Fin d) (p : Fin j.1 → ℕ) :
    0 ≤ prefixProdB d y j p := by
  rw [prefixProdB_def]
  exact Finset.prod_nonneg fun r _ ↦ hy _ _

/-- Suffix sum $A_j(n, \bar{n}_j) = \sum_{n_{j+1}, \dots, n_{d-1} \in S_n} \prod_{r > j}
y^r(\bar{n}_r)$. -/
def suffixSumA (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) : ℝ :=
  ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ allowedRange M N n),
    ∏ r : Fin (d - (j.1 + 1)),
      y ⟨j.1 + 1 + r.1, by omega⟩
        fun i : Fin (j.1 + 1 + r.1 + 1) ↦
          if h : i.1 < j.1 + 1 then tup ⟨i.1, h⟩
          else suf ⟨i.1 - (j.1 + 1), by omega⟩

lemma suffixSumA_def (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    suffixSumA M N d y n j tup =
      ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ allowedRange M N n),
        ∏ r : Fin (d - (j.1 + 1)),
          y ⟨j.1 + 1 + r.1, by omega⟩
            fun i : Fin (j.1 + 1 + r.1 + 1) ↦
              if h : i.1 < j.1 + 1 then tup ⟨i.1, h⟩
              else suf ⟨i.1 - (j.1 + 1), by omega⟩ := by rfl

lemma suffixSumA_nonneg {M N d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : ∀ j tup, 0 ≤ y j tup) (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    0 ≤ suffixSumA M N d y n j tup := by
  rw [suffixSumA_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hy _ _

private lemma prod_fin_erase_split {R : Type*} [CommMonoid R] {d : ℕ} (j : Fin d)
    (g : Fin d → R) :
    (∏ r ∈ Finset.univ.erase j, g r) =
      (∏ r : Fin j.1, g ⟨r.1, lt_trans r.2 j.2⟩) *
        (∏ r : Fin (d - (j.1 + 1)), g ⟨j.1 + 1 + r.1, by omega⟩) := by
  let f₁ : Fin j.1 → Fin d := fun r ↦ ⟨r.1, lt_trans r.2 j.2⟩
  let f₂ : Fin (d - (j.1 + 1)) → Fin d := fun r ↦ ⟨j.1 + 1 + r.1, by omega⟩
  let s₁ : Finset (Fin d) := Finset.univ.image f₁
  let s₂ : Finset (Fin d) := Finset.univ.image f₂
  have hinj₁ : Function.Injective f₁ := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hinj₂ : Function.Injective f₂ := fun a b h ↦ by
    have := Fin.mk.inj h; exact Fin.ext (by omega)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [s₁, s₂, Finset.mem_image, Finset.mem_univ, true_and, f₁, f₂] at hr₁ hr₂
    rcases hr₁ with ⟨a, rfl⟩; rcases hr₂ with ⟨b, hb⟩
    have := Fin.mk.inj hb; omega
  have hunion : Finset.univ.erase j = s₁ ∪ s₂ := by
    ext r
    have hr := r.2
    have hj := j.2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, s₁, s₂,
      Finset.mem_image, true_and, f₁, f₂]
    constructor
    · intro hne
      have hne' : r.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨⟨r.1, hlt⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨r.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩) heq
      · have := Fin.mk.inj heq; omega
      · have := Fin.mk.inj heq; omega
  rw [hunion, Finset.prod_union hdisj,
    Finset.prod_image (fun a _ b _ h ↦ hinj₁ h),
    Finset.prod_image (fun a _ b _ h ↦ hinj₂ h)]

private lemma prod_fin_split {R : Type*} [CommMonoid R] {d : ℕ} (j : Fin d) (g : Fin d → R) :
    (∏ r : Fin d, g r) =
      (∏ r : Fin j.1, g ⟨r.1, lt_trans r.2 j.2⟩) * g j *
        (∏ r : Fin (d - (j.1 + 1)), g ⟨j.1 + 1 + r.1, by omega⟩) := by
  rw [← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ j), prod_fin_erase_split j g,
    mul_right_comm]

private lemma piFinset_split_sum {d : ℕ} (S : Finset ℕ) (j : Fin d) (g : (Fin d → ℕ) → ℝ) :
    (∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ S), g ns) =
      ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ S),
        ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ S),
          g fun r : Fin d ↦
            if h : r.1 < j.1 + 1 then tup ⟨r.1, h⟩
            else suf ⟨r.1 - (j.1 + 1), by omega⟩ := by
  let toFun : (Fin (j.1 + 1) → ℕ) × (Fin (d - (j.1 + 1)) → ℕ) → (Fin d → ℕ) :=
    fun q r ↦ if h : r.1 < j.1 + 1 then q.1 ⟨r.1, h⟩ else q.2 ⟨r.1 - (j.1 + 1), by omega⟩
  let invFun : (Fin d → ℕ) → (Fin (j.1 + 1) → ℕ) × (Fin (d - (j.1 + 1)) → ℕ) :=
    fun ns ↦ (fun i ↦ ns ⟨i.1, lt_of_lt_of_le i.2 j.2⟩,
      fun s ↦ ns ⟨j.1 + 1 + s.1, by omega⟩)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun q _ ↦ toFun q) (fun ns _ ↦ invFun ns) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨tup, suf⟩ hq
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
    intro r; dsimp only [toFun]; split_ifs with h
    · exact hq.1 ⟨r.1, h⟩
    · exact hq.2 ⟨r.1 - (j.1 + 1), by omega⟩
  · intro ns hns
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hns ⊢
    exact ⟨fun i ↦ hns _, fun s ↦ hns _⟩
  · rintro ⟨tup, suf⟩ _
    ext i
    · simp only [invFun, toFun, i.2, ↓reduceDIte]
    · have hi := i.2; have hj := j.2; simp only [invFun, toFun]
      split_ifs with h
      · exfalso; omega
      · exact congrArg suf (Fin.ext (by dsimp only; omega))
  · intro ns _
    ext r
    have hr := r.2; simp only [toFun, invFun]; split_ifs with h
    · rfl
    · exact congrArg ns (Fin.ext (by dsimp only; omega))
  · intro _ _; rfl

private lemma prefixProdB_split_eq {d : ℕ} (z : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) (suf : Fin (d - (j.1 + 1)) → ℕ) :
    (∏ r : Fin j.1,
      z ⟨r.1, lt_trans r.2 j.2⟩ fun i : Fin (r.1 + 1) ↦
        (fun r' : Fin d ↦ if h : r'.1 < j.1 + 1 then tup ⟨r'.1, h⟩
          else suf ⟨r'.1 - (j.1 + 1), by omega⟩)
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (lt_trans r.2 j.2)⟩) =
      prefixProdB d z j (Fin.init tup) := by
  rw [prefixProdB_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  congr 1; funext i
  have hi : i.1 < j.1 + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le i.2 r.2)
  dsimp only
  rw [dite_eq_left hi]
  rfl

private lemma mid_split_eq {d : ℕ} (j : Fin d)
    (tup : Fin (j.1 + 1) → ℕ) (suf : Fin (d - (j.1 + 1)) → ℕ) :
    (fun i : Fin (j.1 + 1) ↦
      (fun r' : Fin d ↦ if h : r'.1 < j.1 + 1 then tup ⟨r'.1, h⟩
        else suf ⟨r'.1 - (j.1 + 1), by omega⟩)
        ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) = tup := by
  funext i; exact dite_eq_left i.2

/-- **Split Identity for `recursionNum`** (Equation `(10)`, `sections/correlation_decay.tex:21`):
for any coordinate `j : Fin d`, `recursionNum M N d y n` decomposes as a sum over prefixes
`tup : Fin (j.1 + 1) → ℕ` in `allowedRange M N n` of `B_j * y^j * A_j`. -/
theorem recursionNum_eq_sum_prefixProdB_suffixSumA (M N d : ℕ)
    (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) (j : Fin d) :
    recursionNum M N d y n =
      ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
        prefixProdB d y j (Fin.init tup) * y j tup * suffixSumA M N d y n j tup := by
  rw [recursionNum_def, piFinset_split_sum (allowedRange M N n) j]
  refine Finset.sum_congr rfl fun tup _ ↦ ?_
  rw [suffixSumA_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun suf _ ↦ ?_
  let ns : Fin d → ℕ := fun r ↦
    if h : r.1 < j.1 + 1 then tup ⟨r.1, h⟩ else suf ⟨r.1 - (j.1 + 1), by omega⟩
  rw [prod_fin_split j fun r : Fin d ↦
    y r fun i : Fin (r.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩]
  rw [prefixProdB_split_eq y j tup suf,
    show (y j fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) = y j tup by
      rw [mid_split_eq j tup suf]]

end PrefixSuffix

/-! ### 2. Partial Derivatives, Gradient $\ell^1$ Norm, and Sup-Norm Difference -/

section DerivativesAndNorms

/-- Partial derivative $\partial U_n / \partial y^j(\bar{n}_j)$. -/
def partialDerivU (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) : ℝ :=
  if (∀ i, tup i ∈ allowedRange M N n) then
    prefixProdB d y j (Fin.init tup) * suffixSumA M N d y n j tup
  else 0

lemma partialDerivU_def (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    partialDerivU M N d y n j tup =
      if (∀ i, tup i ∈ allowedRange M N n) then
        prefixProdB d y j (Fin.init tup) * suffixSumA M N d y n j tup
      else 0 := by rfl

lemma partialDerivU_nonneg {M N d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : ∀ j tup, 0 ≤ y j tup) (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    0 ≤ partialDerivU M N d y n j tup := by
  rw [partialDerivU_def]
  split_ifs
  · exact mul_nonneg (prefixProdB_nonneg hy j _) (suffixSumA_nonneg hy n j tup)
  · exact le_rfl

/-- Partial derivative $\partial L_b / \partial y^j(\bar{n}_j)$. -/
def partialDerivL (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 0 (min M (N - b)), partialDerivU M N d y m j tup

lemma partialDerivL_def (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    partialDerivL M N b d y j tup =
      ∑ m ∈ Finset.Icc 0 (min M (N - b)), partialDerivU M N d y m j tup := by rfl

lemma partialDerivL_nonneg {M N b d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : ∀ j tup, 0 ≤ y j tup) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    0 ≤ partialDerivL M N b d y j tup := by
  rw [partialDerivL_def]
  exact Finset.sum_nonneg fun m _ ↦ partialDerivU_nonneg hy m j tup

/-- Partial derivative $\partial f_{n,b}(\mathbf{y}) / \partial y^j(\bar{n}_j)$. -/
noncomputable def partialDerivF (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) : ℝ :=
  (recursionDenom M N b d y * partialDerivU M N d y n j tup -
    recursionNum M N d y n * partialDerivL M N b d y j tup) /
    (recursionDenom M N b d y) ^ 2

lemma partialDerivF_def (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    partialDerivF M N b d y n j tup =
      (recursionDenom M N b d y * partialDerivU M N d y n j tup -
        recursionNum M N d y n * partialDerivL M N b d y j tup) /
        (recursionDenom M N b d y) ^ 2 := by rfl

/-- The $\ell^1$ norm $\|\nabla f_{n,b}(\mathbf{y})\|_1$ summed over all coordinates `j : Fin d`
and tuples `tup ∈ [0, M]^{j+1}`. -/
noncomputable def gradL1Norm (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) : ℝ :=
  ∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
    |partialDerivF M N b d y n j tup|

lemma gradL1Norm_def (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    gradL1Norm M N b d y n =
      ∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        |partialDerivF M N b d y n j tup| := by rfl

lemma gradL1Norm_nonneg (M N b d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    0 ≤ gradL1Norm M N b d y n := by
  rw [gradL1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell^\infty$ difference $\|\mathbf{x} - \mathbf{y}\|_\infty$ over all `j : Fin d` and
tuples `tup ∈ [0, M]^{j+1}` (equal to `0` when `d = 0`). -/
noncomputable def supNormDiff (d M : ℕ) (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) : ℝ :=
  if h : 0 < d then
    (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦
      (Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)).sup'
        ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
        fun tup ↦ |x j tup - y j tup|
  else 0

lemma supNormDiff_def (d M : ℕ) (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) :
    supNormDiff d M x y =
      if h : 0 < d then
        (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦
          (Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)).sup'
            ⟨fun _ ↦ 0,
              Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
            fun tup ↦ |x j tup - y j tup|
      else 0 := by rfl

@[simp]
lemma supNormDiff_zero (M : ℕ) (x y : ∀ j : Fin 0, (Fin (j.1 + 1) → ℕ) → ℝ) :
    supNormDiff 0 M x y = 0 := by
  simp [supNormDiff_def]

lemma supNormDiff_nonneg (d M : ℕ) (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) :
    0 ≤ supNormDiff d M x y := by
  rw [supNormDiff_def]
  split_ifs with h
  · let j0 : Fin d := ⟨0, h⟩
    have hmem : (fun _ : Fin (j0.1 + 1) ↦ 0) ∈
        Fintype.piFinset (fun _ : Fin (j0.1 + 1) ↦ Finset.Icc 0 M) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩
    have h1 := Finset.le_sup' (f := fun tup ↦ |x j0 tup - y j0 tup|) hmem
    have h2 := Finset.le_sup' (f := fun j : Fin d ↦
      (Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)).sup'
        ⟨fun _ ↦ 0,
          Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
        fun tup ↦ |x j tup - y j tup|) (Finset.mem_univ j0)
    exact le_trans (abs_nonneg _) (le_trans h1 h2)
  · exact le_rfl

lemma abs_sub_le_supNormDiff {d M : ℕ} (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (j : Fin d) {tup : Fin (j.1 + 1) → ℕ} (htup : ∀ i, tup i ≤ M) :
    |x j tup - y j tup| ≤ supNormDiff d M x y := by
  rw [supNormDiff_def, dite_eq_left j.pos]
  have hmem : tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M) :=
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, htup i⟩
  have h1 := Finset.le_sup' (f := fun t ↦ |x j t - y j t|) hmem
  have h2 := Finset.le_sup' (f := fun r : Fin d ↦
    (Fintype.piFinset (fun _ : Fin (r.1 + 1) ↦ Finset.Icc 0 M)).sup'
      ⟨fun _ ↦ 0,
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
      fun t ↦ |x r t - y r t|) (Finset.mem_univ j)
  exact le_trans h1 h2

end DerivativesAndNorms

/-! ### 3. Bounds on $A_j$, $B_j$, $U_n$, $L_b$, and Partial Derivatives -/

section DerivativeBounds

private def evalY (d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (k : ℕ) (f : ℕ → ℕ) : ℝ :=
  if hk : k < d then y ⟨k, hk⟩ (fun i : Fin (k + 1) ↦ f i.1) else 0

private lemma evalY_congr {d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {f₁ f₂ : ℕ → ℕ} (hf : ∀ i ≤ k₁, f₁ i = f₂ i) :
    evalY d y k₁ f₁ = evalY d y k₂ f₂ := by
  subst hk; simp only [evalY]; split_ifs with h
  · congr 1; funext i; exact hf i.1 (Nat.lt_succ_iff.mp i.2)
  · rfl

private lemma evalY_lt {d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    {k : ℕ} (hk : k < d) (f : ℕ → ℕ) :
    evalY d y k f = y ⟨k, hk⟩ (fun i : Fin (k + 1) ↦ f i.1) := by
  simp [evalY, hk]

private def tailSum (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n k : ℕ) (p : Fin k → ℕ) : ℝ :=
  ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - k) ↦ allowedRange M N n),
    ∏ r : Fin (d - k),
      evalY d y (k + r.1) fun i ↦
        if h : i < k then p ⟨i, h⟩
        else if h' : i - k < d - k then suf ⟨i - k, h'⟩ else 0

private lemma tailSum_eq_suffixSumA (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ)
    (n : ℕ) (j : Fin d) (tup : Fin (j.1 + 1) → ℕ) :
    tailSum M N d y n (j.1 + 1) tup = suffixSumA M N d y n j tup := by
  rw [tailSum, suffixSumA_def]
  refine Finset.sum_congr rfl fun suf _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  have hr := r.2
  rw [evalY_lt (by omega)]
  congr 1; funext i
  split_ifs with h h'
  · rfl
  · rfl
  · exfalso; have := i.2; omega

private lemma tailSum_zero (M N d : ℕ) (y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    tailSum M N d y n 0 finZeroElim = recursionNum M N d y n := by
  rw [tailSum, recursionNum_def]
  refine Finset.sum_congr rfl fun suf _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  have hr : r.1 < d := by have := r.2; omega
  simp only [Nat.zero_add]
  rw [evalY_lt hr]
  congr 1; funext i
  have hid : i.1 < d := lt_of_lt_of_le i.2 hr
  have hnot : ¬ i.1 < 0 := Nat.not_lt_zero i.1
  simp only [hnot, ↓reduceDIte, Nat.sub_zero, hid]

private lemma tailSum_eq_one_of_ge {M N d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    {n k : ℕ} (hk : d ≤ k) (p : Fin k → ℕ) :
    tailSum M N d y n k p = 1 := by
  rw [tailSum]
  have hcard : (Fintype.piFinset (fun _ : Fin (d - k) ↦ allowedRange M N n)).card = 1 := by
    rw [Fintype.card_piFinset, Finset.prod_eq_one]
    intro r _; exfalso; have := r.2; omega
  rw [Finset.card_eq_one] at hcard
  rcases hcard with ⟨s, hs⟩
  rw [hs, Finset.sum_singleton]
  exact Finset.prod_eq_one fun r _ ↦ by exfalso; have := r.2; omega

private lemma fin_snoc_apply {k : ℕ} (p : Fin k → ℕ) (x : ℕ) (i : Fin (k + 1)) :
    (Fin.snoc p x : Fin (k + 1) → ℕ) i = if h : i.1 < k then p ⟨i.1, h⟩ else x := by
  cases i using Fin.lastCases with
  | last => simp
  | cast r => simp [r.2]

private lemma tailSum_succ {M N d : ℕ} {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    {n k : ℕ} (hk : k < d) (p : Fin k → ℕ) :
    tailSum M N d y n k p =
      ∑ x ∈ allowedRange M N n,
        y ⟨k, hk⟩ (Fin.snoc p x) * tailSum M N d y n (k + 1) (Fin.snoc p x) := by
  let S := allowedRange M N n
  let toFun : ℕ × (Fin (d - (k + 1)) → ℕ) → (Fin (d - k) → ℕ) :=
    fun q r ↦ if h : r.1 = 0 then q.1 else q.2 ⟨r.1 - 1, by have hr := r.2; omega⟩
  let invFun : (Fin (d - k) → ℕ) → ℕ × (Fin (d - (k + 1)) → ℕ) :=
    fun suf ↦ (suf ⟨0, by omega⟩, fun s ↦ suf ⟨s.1 + 1, by have hs := s.2; omega⟩)
  rw [tailSum]
  have hbij :
      (∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - k) ↦ S),
        ∏ r : Fin (d - k),
          evalY d y (k + r.1) fun i ↦
            if h : i < k then p ⟨i, h⟩
            else if h' : i - k < d - k then suf ⟨i - k, h'⟩ else 0) =
      ∑ q ∈ S ×ˢ Fintype.piFinset (fun _ : Fin (d - (k + 1)) ↦ S),
        ∏ r : Fin (d - k),
          evalY d y (k + r.1) fun i ↦
            if h : i < k then p ⟨i, h⟩
            else if h' : i - k < d - k then toFun q ⟨i - k, h'⟩ else 0 := by
    symm
    refine Finset.sum_bij' (fun q _ ↦ toFun q) (fun suf _ ↦ invFun suf) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, suf'⟩ hq
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hq ⊢
      intro r; dsimp only [toFun]; split_ifs with hr
      · exact hq.1
      · exact hq.2 _
    · intro suf hsuf
      simp only [Fintype.mem_piFinset, Finset.mem_product] at hsuf ⊢
      exact ⟨hsuf _, fun s ↦ hsuf _⟩
    · rintro ⟨x, suf'⟩ _
      ext <;> simp [invFun, toFun]
    · intro suf _
      ext r; have hr := r.2; dsimp only [toFun, invFun]; split_ifs with h0
      · exact congrArg suf (Fin.ext h0.symm)
      · exact congrArg suf (Fin.ext (by dsimp only; omega))
    · intro _ _; rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tailSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun suf' _ ↦ ?_
  have hprod :
      (∏ r : Fin (d - k),
        evalY d y (k + r.1) fun i ↦
          if h : i < k then p ⟨i, h⟩
          else if h' : i - k < d - k then toFun (x, suf') ⟨i - k, h'⟩ else 0) =
      ∏ r : Fin ((d - (k + 1)) + 1),
        evalY d y (k + r.1) fun i ↦
          if h : i < k then p ⟨i, h⟩
          else if h' : i - k < d - k then toFun (x, suf') ⟨i - k, h'⟩ else 0 :=
    Fintype.prod_equiv (finCongr (by omega : d - k = (d - (k + 1)) + 1)) _ _ fun _ ↦ rfl
  rw [hprod, Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.val_zero, Nat.add_zero]
    rw [evalY_lt hk]
    congr 1; funext i
    rw [fin_snoc_apply]
    split_ifs with hik hdk
    · rfl
    · have heq : i.1 - k = 0 := by omega
      simp only [toFun, heq, ↓reduceDIte]
    · exfalso; have := i.2; omega
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hs := s.2
    have hsval : s.succ.1 = s.1 + 1 := Fin.val_succ s
    refine evalY_congr (by omega) fun i hi ↦ ?_
    by_cases hik : i < k
    · have hik1 : i < k + 1 := by omega
      simp only [hik, hik1, ↓reduceDIte]
      rw [fin_snoc_apply]; dsimp only; simp only [hik, ↓reduceDIte]
    · by_cases hik1 : i < k + 1
      · have heq : i - k = 0 := by omega
        have hdk0 : 0 < d - k := by omega
        simp only [hik, hik1, ↓reduceDIte]
        rw [fin_snoc_apply]; dsimp only; simp only [hik, heq, hdk0, toFun, ↓reduceDIte]
      · have hdk : i - k < d - k := by omega
        have hdk1 : i - (k + 1) < d - (k + 1) := by omega
        have hne : i - k ≠ 0 := by omega
        simp only [hik, hik1, hdk, hdk1, ↓reduceDIte, toFun, hne]
        exact congrArg suf' (Fin.ext (by dsimp only; omega))

private lemma sum_allowedRange_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    {k : ℕ} (hk : k < vs.length) (p : Fin k → ℕ) (n : ℕ) :
    ∑ x ∈ allowedRange (allowedUpper α N) N n, y ⟨k, hk⟩ (Fin.snoc p x) ≤ 1 := by
  let M := allowedUpper α N
  have hsub : allowedRange M N n ⊆ Finset.Icc 0 M := fun x hx ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (mem_allowedRange_iff.mp hx).1⟩
  have hle :
      ∑ x ∈ allowedRange M N n, y ⟨k, hk⟩ (Fin.snoc p x) ≤
        ∑ x ∈ Finset.Icc 0 M, y ⟨k, hk⟩ (Fin.snoc p x) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
      feasibleMarginalDist_nonneg hy ⟨k, hk⟩ _
  refine le_trans hle ?_
  by_cases hp : IsFeasibleAssign G U M N (takePrefixAssign β vs k p)
  · exact (feasibleProbDist_sum_eq_one (feasibleMarginalDist_probDist hy ⟨k, hk⟩ p hp)).le
  · have hzero : ∀ x ∈ Finset.Icc 0 M, y ⟨k, hk⟩ (Fin.snoc p x) = 0 := by
      intro x _
      refine feasibleMarginalDist_eq_zero_of_not_feasible hy ⟨k, hk⟩ (Fin.snoc p x) fun hc ↦ hp ?_
      rw [takePrefixAssign_succ β vs hk p x] at hc
      have hnone : takePrefixAssign β vs k p vs[k] = none := by
        rw [takePrefixAssign_apply_mem_ge β vs hnd hk]
        exact hvsβ vs[k] (List.getElem_mem hk)
      exact isFeasibleAssign_update_rev hnone hc
    rw [Finset.sum_eq_zero hzero]
    exact zero_le_one

private lemma tailSum_le_one_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (n : ℕ) :
    ∀ (m k : ℕ) (p : Fin k → ℕ), vs.length - k = m →
      tailSum (allowedUpper α N) N vs.length y n k p ≤ 1
  | 0, k, p, hm => by
    rw [tailSum_eq_one_of_ge (by omega : vs.length ≤ k)]
  | m + 1, k, p, hm => by
    have hk : k < vs.length := by omega
    rw [tailSum_succ hk p]
    have hstep : ∀ x ∈ allowedRange (allowedUpper α N) N n,
        y ⟨k, hk⟩ (Fin.snoc p x) *
          tailSum (allowedUpper α N) N vs.length y n (k + 1) (Fin.snoc p x) ≤
        y ⟨k, hk⟩ (Fin.snoc p x) := by
      intro x _
      have hih := tailSum_le_one_aux hnd hvsβ hy n m (k + 1) (Fin.snoc p x) (by omega)
      exact mul_le_of_le_one_right (feasibleMarginalDist_nonneg hy ⟨k, hk⟩ _) hih
    exact le_trans (Finset.sum_le_sum hstep) (sum_allowedRange_le_one hnd hvsβ hy hk p n)

/-- **Lemma 9 (AB Bound, suffix bound)** (`sections/correlation_decay.tex:31–38`):
for any feasible marginal distribution `y`, $A_j(n, \bar{n}_j) \le 1$. -/
theorem suffixSumA_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (n : ℕ)
    (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ) :
    suffixSumA (allowedUpper α N) N vs.length y n j tup ≤ 1 := by
  rw [← tailSum_eq_suffixSumA]
  exact tailSum_le_one_aux hnd hvsβ hy n (vs.length - (j.1 + 1)) (j.1 + 1) tup rfl

/-- **Lemma 9 (AB Bound, prefix bound)** (`sections/correlation_decay.tex:31–38`):
for any feasible marginal distribution `y` with `α ≤ 1/2`,
$B_j(\bar{n}_{j-1}) \le \frac{1}{(\lfloor \alpha N \rfloor + 1)^{j.1}}$. -/
theorem prefixProdB_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (j : Fin vs.length) (p : Fin j.1 → ℕ) :
    prefixProdB vs.length y j p ≤ 1 / ((alphaFloor α N : ℝ) + 1) ^ j.1 := by
  rw [prefixProdB_def]
  have hle :
      (∏ r : Fin j.1, y ⟨r.1, lt_trans r.2 j.2⟩
        fun i : Fin (r.1 + 1) ↦ p ⟨i.1, lt_of_lt_of_le i.2 r.2⟩) ≤
      ∏ _r : Fin j.1, (1 / ((alphaFloor α N : ℝ) + 1)) := by
    refine Finset.prod_le_prod₀ (fun r _ ↦ feasibleMarginalDist_nonneg hy _ _) fun r _ ↦ ?_
    exact feasibleMarginalDist_le_inv_alphaFloor_add_one hα hnd hvsβ hy _ _
  simpa [one_div_pow] using hle

private lemma tailSum_congr_of_alpha (M N d : ℕ) {α : ℝ}
    {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsPrefixAlphaInvariant α N y) (n : ℕ) :
    ∀ (m k : ℕ) (p₁ p₂ : Fin k → ℕ), d - k = m →
      (∀ i, p₁ i = p₂ i ∨ (p₁ i ≤ alphaFloor α N ∧ p₂ i ≤ alphaFloor α N)) →
      tailSum M N d y n k p₁ = tailSum M N d y n k p₂
  | 0, k, p₁, p₂, hm, _ => by
    have hk : d ≤ k := by omega
    rw [tailSum_eq_one_of_ge hk, tailSum_eq_one_of_ge hk]
  | m + 1, k, p₁, p₂, hm, hp => by
    have hk : k < d := by omega
    rw [tailSum_succ hk p₁, tailSum_succ hk p₂]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsnoc : ∀ i : Fin (k + 1),
        (Fin.snoc p₁ x : Fin (k + 1) → ℕ) i = (Fin.snoc p₂ x : Fin (k + 1) → ℕ) i ∨
          ((Fin.snoc p₁ x : Fin (k + 1) → ℕ) i ≤ alphaFloor α N ∧
            (Fin.snoc p₂ x : Fin (k + 1) → ℕ) i ≤ alphaFloor α N) := by
      intro i
      cases i using Fin.lastCases with
      | last => exact Or.inl (by simp)
      | cast r => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hp r
    have hy' := hy
    rw [isPrefixAlphaInvariant_def] at hy'
    rw [hy' ⟨k, hk⟩ (Fin.snoc p₁ x) (Fin.snoc p₂ x) hsnoc,
      tailSum_congr_of_alpha M N d hy n m (k + 1)
        (Fin.snoc p₁ x) (Fin.snoc p₂ x) (by omega) hsnoc]

/-- **Lemma 10 (AB Same, suffix invariance)** (`sections/correlation_decay.tex:45–52`):
if `y` is prefix-$\alpha$-invariant and all entries of `tup₁, tup₂` are at most `⌊α N⌋`, then
`suffixSumA M N d y n j tup₁ = suffixSumA M N d y n j tup₂`. -/
theorem suffixSumA_eq_of_le_alphaFloor (M N d : ℕ) {α : ℝ}
    {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsPrefixAlphaInvariant α N y) (n : ℕ) (j : Fin d)
    {tup₁ tup₂ : Fin (j.1 + 1) → ℕ}
    (h1 : ∀ i, tup₁ i ≤ alphaFloor α N) (h2 : ∀ i, tup₂ i ≤ alphaFloor α N) :
    suffixSumA M N d y n j tup₁ = suffixSumA M N d y n j tup₂ := by
  rw [← tailSum_eq_suffixSumA, ← tailSum_eq_suffixSumA]
  exact tailSum_congr_of_alpha M N d hy n (d - (j.1 + 1)) (j.1 + 1) tup₁ tup₂ rfl
    fun i ↦ Or.inr ⟨h1 i, h2 i⟩

/-- **Lemma 10 (AB Same, prefix invariance)** (`sections/correlation_decay.tex:45–52`):
if `y` is prefix-$\alpha$-invariant and all entries of `p₁, p₂` are at most `⌊α N⌋`, then
`prefixProdB d y j p₁ = prefixProdB d y j p₂`. -/
theorem prefixProdB_eq_of_le_alphaFloor (d : ℕ) {α : ℝ} {N : ℕ}
    {y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsPrefixAlphaInvariant α N y) (j : Fin d)
    {p₁ p₂ : Fin j.1 → ℕ}
    (h1 : ∀ i, p₁ i ≤ alphaFloor α N) (h2 : ∀ i, p₂ i ≤ alphaFloor α N) :
    prefixProdB d y j p₁ = prefixProdB d y j p₂ := by
  rw [isPrefixAlphaInvariant_def] at hy
  rw [prefixProdB_def, prefixProdB_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact hy ⟨r.1, lt_trans r.2 j.2⟩ _ _ fun i ↦ Or.inr ⟨h1 _, h2 _⟩

/-- **Lemma 12 (upper bound, numerator)** (`sections/correlation_decay.tex:84`):
for any feasible marginal distribution `y`, $U_n(\mathbf{y}) \le 1$. -/
theorem recursionNum_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (n : ℕ) :
    recursionNum (allowedUpper α N) N vs.length y n ≤ 1 := by
  rw [← tailSum_zero]
  exact tailSum_le_one_aux hnd hvsβ hy n vs.length 0 finZeroElim (Nat.sub_zero _)

/-- **Lemma 12 (upper bound, denominator)** (`sections/correlation_decay.tex:85`):
for any feasible marginal distribution `y`,
$L_b(\mathbf{y}) \le \lfloor (1-\alpha)N \rfloor + 1$. -/
theorem recursionDenom_le_allowedUpper_add_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} {N b : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) :
    recursionDenom (allowedUpper α N) N b vs.length y ≤ (allowedUpper α N : ℝ) + 1 := by
  let M := allowedUpper α N
  rw [recursionDenom_def]
  have hle :
      ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N vs.length y m ≤
        ∑ _m ∈ Finset.Icc 0 (min M (N - b)), (1 : ℝ) :=
    Finset.sum_le_sum fun m _ ↦ recursionNum_le_one hnd hvsβ hy m
  refine le_trans hle ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.add_le_add_right (min_le_left M (N - b)) 1

/-- **Lemma 12 (upper bound, $\partial U_n$)** (`sections/correlation_decay.tex:86`):
for any feasible marginal distribution `y` with `α ≤ 1/2`,
$\partial U_n / \partial y^j(\bar{n}_j) \le \frac{1}{(\lfloor \alpha N \rfloor + 1)^{j.1}}$. -/
theorem partialDerivU_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (n : ℕ)
    (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ) :
    partialDerivU (allowedUpper α N) N vs.length y n j tup ≤
      1 / ((alphaFloor α N : ℝ) + 1) ^ j.1 := by
  rw [partialDerivU_def]
  split_ifs
  · have hB := prefixProdB_le hα hnd hvsβ hy j (Fin.init tup)
    have hA := suffixSumA_le_one hnd hvsβ hy n j tup
    have hB0 := prefixProdB_nonneg (feasibleMarginalDist_nonneg hy) j (Fin.init tup)
    exact le_trans (mul_le_of_le_one_right hB0 hA) hB
  · positivity

/-- **Lemma 12 (upper bound, $\partial L_b$)** (`sections/correlation_decay.tex:86`):
for any feasible marginal distribution `y` with `α ≤ 1/2`,
$\partial L_b / \partial y^j(\bar{n}_j) \le
\frac{\lfloor (1-\alpha)N \rfloor + 1}{(\lfloor \alpha N \rfloor + 1)^{j.1}}$. -/
theorem partialDerivL_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα : α ≤ 1 / 2) {N b : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ) :
    partialDerivL (allowedUpper α N) N b vs.length y j tup ≤
      ((allowedUpper α N : ℝ) + 1) / ((alphaFloor α N : ℝ) + 1) ^ j.1 := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  rw [partialDerivL_def]
  have hle :
      ∑ m ∈ Finset.Icc 0 (min M (N - b)), partialDerivU M N vs.length y m j tup ≤
        ∑ _m ∈ Finset.Icc 0 (min M (N - b)), (1 / ((A : ℝ) + 1) ^ j.1) :=
    Finset.sum_le_sum fun m _ ↦ partialDerivU_le hα hnd hvsβ hy m j tup
  refine le_trans hle ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
  have hcard : ((min M (N - b) + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (min_le_left _ _) 1
  calc
    ((min M (N - b) + 1 : ℕ) : ℝ) * (1 / ((A : ℝ) + 1) ^ j.1)
        ≤ ((M : ℝ) + 1) * (1 / ((A : ℝ) + 1) ^ j.1) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((M : ℝ) + 1) / ((A : ℝ) + 1) ^ j.1 := by ring

private lemma abs_sub_le_of_nonneg_le {a b c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ c)
    (hb0 : 0 ≤ b) (hb : b ≤ c) : |a - b| ≤ c := by
  rw [abs_le]; constructor <;> linarith

/-- **Theorem 13 (Loose Partial Bound)** (`sections/correlation_decay.tex:106–110`):
for any feasible marginal distribution `y`, $0 \le \alpha \le 1/2$, and $b \le M$,
$|\partial f_{n,b}(\mathbf{y}) / \partial y^j(\bar{n}_j)| \le
\frac{\lfloor (1-\alpha)N \rfloor + 1}{(\lfloor \alpha N \rfloor + 1)^{j.1 + 2}}$. -/
theorem partialDerivF_loose_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (n : ℕ)
    (j : Fin vs.length) (tup : Fin (j.1 + 1) → ℕ) :
    |partialDerivF (allowedUpper α N) N b vs.length y n j tup| ≤
      ((allowedUpper α N : ℝ) + 1) / ((alphaFloor α N : ℝ) + 1) ^ (j.1 + 2) := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  let d := vs.length
  have hy0 := feasibleMarginalDist_nonneg hy
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hL_ge : (A : ℝ) + 1 ≤ recursionDenom M N b d y :=
    recursionDenom_ge_alphaFloor_add_one hα0 hα1 hb hβ hy
  have hL_pos : 0 < recursionDenom M N b d y := lt_of_lt_of_le hApos hL_ge
  have hL_le : recursionDenom M N b d y ≤ (M : ℝ) + 1 :=
    recursionDenom_le_allowedUpper_add_one hnd hvsβ hy
  have hU_nonneg : 0 ≤ recursionNum M N d y n := recursionNum_nonneg hy0 n
  have hU_le : recursionNum M N d y n ≤ 1 := recursionNum_le_one hnd hvsβ hy n
  have hdU_nonneg : 0 ≤ partialDerivU M N d y n j tup := partialDerivU_nonneg hy0 n j tup
  have hdU_le : partialDerivU M N d y n j tup ≤ 1 / ((A : ℝ) + 1) ^ j.1 :=
    partialDerivU_le hα1 hnd hvsβ hy n j tup
  have hdL_nonneg : 0 ≤ partialDerivL M N b d y j tup := partialDerivL_nonneg hy0 j tup
  have hdL_le : partialDerivL M N b d y j tup ≤ ((M : ℝ) + 1) / ((A : ℝ) + 1) ^ j.1 :=
    partialDerivL_le hα1 hnd hvsβ hy j tup
  have hterm1 :
      recursionDenom M N b d y * partialDerivU M N d y n j tup ≤
        ((M : ℝ) + 1) / ((A : ℝ) + 1) ^ j.1 := by
    have h := mul_le_mul hL_le hdU_le hdU_nonneg (by positivity)
    rwa [mul_one_div] at h
  have hterm2 :
      recursionNum M N d y n * partialDerivL M N b d y j tup ≤
        ((M : ℝ) + 1) / ((A : ℝ) + 1) ^ j.1 :=
    le_trans (mul_le_mul hU_le hdL_le hdL_nonneg zero_le_one) (one_mul _).le
  have hnum := abs_sub_le_of_nonneg_le (mul_nonneg hL_pos.le hdU_nonneg) hterm1
    (mul_nonneg hU_nonneg hdL_nonneg) hterm2
  have hL2 : ((A : ℝ) + 1) ^ 2 ≤ (recursionDenom M N b d y) ^ 2 :=
    pow_le_pow_left₀ hApos.le hL_ge 2
  rw [partialDerivF_def, abs_div, abs_of_pos (pow_pos hL_pos 2)]
  refine le_trans (div_le_div_of_nonneg_right hnum (pow_nonneg hL_pos.le 2)) ?_
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hApos 2) hL2) ?_
  rw [div_div, ← pow_add]

private lemma card_piFinset_Icc (k M : ℕ) :
    (Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 M)).card = (M + 1) ^ k := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc, Nat.sub_zero]

private lemma card_sdiff_piFinset_le (N k m : ℕ) {α : ℝ} (hα1 : α ≤ 1 / 2) :
    ((Fintype.piFinset (fun _ : Fin k ↦ allowedRange (allowedUpper α N) N m) \
        Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (alphaFloor α N))).card : ℝ) ≤
      ((allowedUpper α N : ℝ) + 1) ^ k - ((alphaFloor α N : ℝ) + 1) ^ k := by
  let S_m := Fintype.piFinset (fun _ : Fin k ↦ allowedRange (allowedUpper α N) N m)
  let S_M := Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (allowedUpper α N))
  let S_A := Fintype.piFinset (fun _ : Fin k ↦ Finset.Icc 0 (alphaFloor α N))
  have hsub1 : S_m ⊆ S_M := fun tup htup ↦ Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, (mem_allowedRange_iff.mp (Fintype.mem_piFinset.mp htup i)).1⟩
  have hsub2 : S_A ⊆ S_M := fun tup htup ↦ Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp
      (Fintype.mem_piFinset.mp htup i)).2.trans (alphaFloor_le_allowedUpper hα1 N)⟩
  have hcard_le : (S_m \ S_A).card ≤ (S_M \ S_A).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hsub1 subset_rfl)
  calc
    ((S_m \ S_A).card : ℝ) ≤ ((S_M \ S_A).card : ℝ) := Nat.cast_le.mpr hcard_le
    _ = ((S_M.card - S_A.card : ℕ) : ℝ) := by rw [Finset.card_sdiff_of_subset hsub2]
    _ = (S_M.card : ℝ) - (S_A.card : ℝ) := Nat.cast_sub (Finset.card_le_card hsub2)
    _ = ((allowedUpper α N : ℝ) + 1) ^ k - ((alphaFloor α N : ℝ) + 1) ^ k := by
          rw [card_piFinset_Icc, card_piFinset_Icc]; push_cast; rfl

private lemma prod_tuple_le_inv_pow {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα1 : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ} {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y) (j : Fin vs.length)
    (n₁ n₂ : ℕ) (p₁ : Fin (j.1 + 1) → ℕ) (p₂ : Fin (j.1 + 1) → ℕ) :
    prefixProdB vs.length y j (Fin.init p₁) * y j p₁ *
        suffixSumA (allowedUpper α N) N vs.length y n₁ j p₁ *
        suffixSumA (allowedUpper α N) N vs.length y n₂ j p₂ ≤
      1 / ((alphaFloor α N : ℝ) + 1) ^ (j.1 + 1) := by
  have hy0 := feasibleMarginalDist_nonneg hy
  have hB := prefixProdB_le hα1 hnd hvsβ hy j (Fin.init p₁)
  have hy_le := feasibleMarginalDist_le_inv_alphaFloor_add_one hα1 hnd hvsβ hy j p₁
  have hA1 := suffixSumA_le_one hnd hvsβ hy n₁ j p₁
  have hA2 := suffixSumA_le_one hnd hvsβ hy n₂ j p₂
  have hA10 := suffixSumA_nonneg (M := allowedUpper α N) (N := N) hy0 n₁ j p₁
  have hA20 := suffixSumA_nonneg (M := allowedUpper α N) (N := N) hy0 n₂ j p₂
  have hmul := mul_le_mul (mul_le_mul (mul_le_mul hB hy_le (hy0 j p₁) (by positivity)) hA1 hA10
    (by positivity)) hA2 hA20 (by positivity)
  rwa [mul_one, mul_one, div_mul_div_comm, one_mul, ← pow_succ] at hmul

/-- **Theorem 14 (Tighter Partial Bound)** (`sections/correlation_decay.tex:123–164`):
on tuples $\bar{n}_j \in [0, \lfloor \alpha N \rfloor]^{j+1}$, prefix-$\alpha$-invariance induces
cancellation, yielding
$|\partial f_{n,b}(\mathbf{y}) / \partial y^j(\bar{n}_j)| \le
\frac{M + 1}{(A + 1)^{j.1 + 2}} \left(\left(\frac{M + 1}{A + 1}\right)^{j.1 + 1} - 1\right)$. -/
theorem partialDerivF_tighter_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (hy_inv : IsPrefixAlphaInvariant α N y)
    {n : ℕ} (hn : n ≤ allowedUpper α N)
    (j : Fin vs.length) {tup : Fin (j.1 + 1) → ℕ}
    (htup : ∀ i, tup i ≤ alphaFloor α N) :
    |partialDerivF (allowedUpper α N) N b vs.length y n j tup| ≤
      ((allowedUpper α N : ℝ) + 1) / ((alphaFloor α N : ℝ) + 1) ^ (j.1 + 2) *
        ((((allowedUpper α N : ℝ) + 1) / ((alphaFloor α N : ℝ) + 1)) ^ (j.1 + 1) - 1) := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  let d := vs.length
  let S_A := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
  have hy0 := feasibleMarginalDist_nonneg hy
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hL_ge : (A : ℝ) + 1 ≤ recursionDenom M N b d y :=
    recursionDenom_ge_alphaFloor_add_one hα0 hα1 hb hβ hy
  have hL_pos : 0 < recursionDenom M N b d y := lt_of_lt_of_le hApos hL_ge
  have htup_in_range : ∀ k ≤ M, ∀ i, tup i ∈ allowedRange M N k := fun k hk i ↦
    Icc_alphaFloor_subset_allowedRange hα0 hα1 N k hk
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, htup i⟩)
  have hdU_eq : partialDerivU M N d y n j tup =
      prefixProdB d y j (Fin.init tup) * suffixSumA M N d y n j tup := by
    rw [partialDerivU_def, ite_eq_left (htup_in_range n hn)]
  have hdL_eq : partialDerivL M N b d y j tup =
      ∑ m ∈ Finset.Icc 0 (min M (N - b)),
        prefixProdB d y j (Fin.init tup) * suffixSumA M N d y m j tup := by
    rw [partialDerivL_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2.trans (min_le_left _ _)
    rw [partialDerivU_def, ite_eq_left (htup_in_range m hmM)]
  have hdiff_eq :
      recursionDenom M N b d y * partialDerivU M N d y n j tup -
        recursionNum M N d y n * partialDerivL M N b d y j tup =
      prefixProdB d y j (Fin.init tup) *
        ∑ m ∈ Finset.Icc 0 (min M (N - b)),
          ((∑ mp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N m),
              prefixProdB d y j (Fin.init mp) * y j mp * suffixSumA M N d y m j mp *
                suffixSumA M N d y n j tup) -
            (∑ pp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
              prefixProdB d y j (Fin.init pp) * y j pp * suffixSumA M N d y n j pp *
                suffixSumA M N d y m j tup)) := by
    rw [hdU_eq, hdL_eq, recursionDenom_def, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => arg 1; rw [recursionNum_eq_sum_prefixProdB_suffixSumA M N d y m j]
    conv_lhs => arg 2; rw [recursionNum_eq_sum_prefixProdB_suffixSumA M N d y n j]
    rw [Finset.sum_mul, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSA_sub : ∀ {k : ℕ}, k ≤ M →
      S_A ⊆ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) := by
    intro k hk mp hmp
    rw [Fintype.mem_piFinset] at hmp ⊢
    exact fun i ↦ Icc_alphaFloor_subset_allowedRange hα0 hα1 N k hk (hmp i)
  have hcancel : ∀ m ∈ Finset.Icc 0 (min M (N - b)),
      |(∑ mp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N m),
          prefixProdB d y j (Fin.init mp) * y j mp * suffixSumA M N d y m j mp *
            suffixSumA M N d y n j tup) -
        (∑ pp ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
          prefixProdB d y j (Fin.init pp) * y j pp * suffixSumA M N d y n j pp *
            suffixSumA M N d y m j tup)| ≤
      (((M : ℝ) + 1) ^ (j.1 + 1) - ((A : ℝ) + 1) ^ (j.1 + 1)) / ((A : ℝ) + 1) ^ (j.1 + 1) := by
    intro m hm
    let f₁ : (Fin (j.1 + 1) → ℕ) → ℝ := fun mp ↦
      prefixProdB d y j (Fin.init mp) * y j mp * suffixSumA M N d y m j mp *
        suffixSumA M N d y n j tup
    let f₂ : (Fin (j.1 + 1) → ℕ) → ℝ := fun pp ↦
      prefixProdB d y j (Fin.init pp) * y j pp * suffixSumA M N d y n j pp *
        suffixSumA M N d y m j tup
    have heq_on_A : ∑ mp ∈ S_A, f₁ mp = ∑ pp ∈ S_A, f₂ pp := by
      refine Finset.sum_congr rfl fun mp hmp ↦ ?_
      have hmp_le : ∀ i, mp i ≤ A := fun i ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmp i)).2
      dsimp only [f₁, f₂]
      rw [suffixSumA_eq_of_le_alphaFloor M N d hy_inv m j hmp_le htup,
        suffixSumA_eq_of_le_alphaFloor M N d hy_inv n j htup hmp_le]
      ring
    have hs1 := (Finset.sum_sdiff (hSA_sub ((Finset.mem_Icc.mp hm).2.trans (min_le_left _ _)))
      (f := f₁)).symm
    have hs2 := (Finset.sum_sdiff (hSA_sub hn) (f := f₂)).symm
    rw [hs1, hs2, heq_on_A, add_sub_add_right_eq_sub]
    have hsdiff_le : ∀ {k : ℕ} (n₁ n₂ : ℕ),
        ∑ p ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) \ S_A,
          prefixProdB d y j (Fin.init p) * y j p * suffixSumA M N d y n₁ j p *
            suffixSumA M N d y n₂ j tup ≤
          (((M : ℝ) + 1) ^ (j.1 + 1) - ((A : ℝ) + 1) ^ (j.1 + 1)) /
            ((A : ℝ) + 1) ^ (j.1 + 1) := by
      intro k n₁ n₂
      have hs := Finset.sum_le_sum (s :=
        Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) \ S_A) fun p _ ↦
        prod_tuple_le_inv_pow hα1 hnd hvsβ hy j n₁ n₂ p tup
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      have hcard :
          ((Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N k) \ S_A).card : ℝ) ≤
            ((M : ℝ) + 1) ^ (j.1 + 1) - ((A : ℝ) + 1) ^ (j.1 + 1) :=
        card_sdiff_piFinset_le N (j.1 + 1) k hα1
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_right hcard (by positivity))
        (by rw [mul_one_div]))
    exact abs_sub_le_of_nonneg_le
      (Finset.sum_nonneg fun mp _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (prefixProdB_nonneg hy0 j _) (hy0 j mp)) (suffixSumA_nonneg hy0 m j mp))
        (suffixSumA_nonneg hy0 n j tup))
      (hsdiff_le m n)
      (Finset.sum_nonneg fun pp _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (prefixProdB_nonneg hy0 j _) (hy0 j pp)) (suffixSumA_nonneg hy0 n j pp))
        (suffixSumA_nonneg hy0 m j tup))
      (hsdiff_le n m)
  have hAM : (A : ℝ) + 1 ≤ (M : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (alphaFloor_le_allowedUpper hα1 N) 1
  have hdiff_nonneg : 0 ≤ (((M : ℝ) + 1) ^ (j.1 + 1) - ((A : ℝ) + 1) ^ (j.1 + 1)) /
      ((A : ℝ) + 1) ^ (j.1 + 1) :=
    div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hApos.le hAM (j.1 + 1))) (pow_nonneg hApos.le _)
  have hsum_abs :
      |recursionDenom M N b d y * partialDerivU M N d y n j tup -
          recursionNum M N d y n * partialDerivL M N b d y j tup| ≤
        (1 / ((A : ℝ) + 1) ^ j.1) * (((M : ℝ) + 1) *
          ((((M : ℝ) + 1) ^ (j.1 + 1) - ((A : ℝ) + 1) ^ (j.1 + 1)) /
            ((A : ℝ) + 1) ^ (j.1 + 1))) := by
    rw [hdiff_eq, abs_mul, abs_of_nonneg (prefixProdB_nonneg hy0 j (Fin.init tup))]
    refine mul_le_mul (prefixProdB_le hα1 hnd hvsβ hy j (Fin.init tup)) ?_
      (abs_nonneg _) (by positivity)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun m hm ↦ hcancel m hm) ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    have hcard : ((min M (N - b) + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (min_le_left _ _) 1
    exact mul_le_mul_of_nonneg_right hcard hdiff_nonneg
  have hL2 : ((A : ℝ) + 1) ^ 2 ≤ (recursionDenom M N b d y) ^ 2 :=
    pow_le_pow_left₀ hApos.le hL_ge 2
  have hAne : ((A : ℝ) + 1) ≠ 0 := hApos.ne'
  rw [partialDerivF_def, abs_div, abs_of_pos (pow_pos hL_pos 2)]
  refine le_trans (div_le_div_of_nonneg_right hsum_abs (pow_nonneg hL_pos.le 2)) ?_
  refine le_trans (div_le_div_of_nonneg_left (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) hdiff_nonneg)) (pow_pos hApos 2) hL2) (le_of_eq ?_)
  change _ = ((M : ℝ) + 1) / ((A : ℝ) + 1) ^ (j.1 + 2) *
    ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1)
  rw [show j.1 + 2 = 2 + j.1 by omega, pow_add, div_pow]
  field_simp [hAne]
  ring

private lemma pow_succ_sub_pow_succ_le {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    ∀ k : ℕ, a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1 : ℝ) * (a - b) * a ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pow_succ_sub_pow_succ_le hb0 hba k
    have h1 := mul_le_mul_of_nonneg_left ih (le_trans hb0 hba)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba (k + 1)) (sub_nonneg.mpr hba)
    calc
      a ^ (k + 2) - b ^ (k + 2)
          = a * (a ^ (k + 1) - b ^ (k + 1)) + (a - b) * b ^ (k + 1) := by ring
      _ ≤ a * ((k + 1 : ℝ) * (a - b) * a ^ k) + (a - b) * a ^ (k + 1) := add_le_add h1 h2
      _ = ((k + 1 : ℕ) + 1 : ℝ) * (a - b) * a ^ (k + 1) := by push_cast; ring

private lemma allowedUpper_eq_mul_of_int {α : ℝ} (hα1 : α ≤ 1 / 2) {N : ℕ}
    (hint : α * (N : ℝ) = (alphaFloor α N : ℝ)) :
    (allowedUpper α N : ℝ) = (1 - α) * (N : ℝ) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hAN : alphaFloor α N ≤ N := by
    have : (alphaFloor α N : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have h1 : (1 - α) * (N : ℝ) = ((N - alphaFloor α N : ℕ) : ℝ) := by
    rw [Nat.cast_sub hAN, ← hint]; ring
  rw [allowedUpper_def, h1, Nat.floor_natCast]

/-- **Corollary (Tighter Partial Bound, Integer $\alpha N$)** (`correlation_decay.tex:126`):
when $\alpha N = \lfloor \alpha N \rfloor$, $0 < \alpha \le 1/2$, and $0 < N$, on tuples
$\bar{n}_j \in [0, \alpha N]^{j+1}$,
$|\partial f_{n,b}(\mathbf{y}) / \partial y^j(\bar{n}_j)| \le
\frac{(j.1 + 1)(1 - 2\alpha)(1 - \alpha)^{j.1 + 1}}{\alpha^{2(j.1 + 1) + 1} N^{j.1 + 1}}$. -/
theorem partialDerivF_tighter_bound_of_int {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hN : 0 < N) (hint : α * (N : ℝ) = (alphaFloor α N : ℝ))
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (hy_inv : IsPrefixAlphaInvariant α N y)
    {n : ℕ} (hn : n ≤ allowedUpper α N)
    (j : Fin vs.length) {tup : Fin (j.1 + 1) → ℕ}
    (htup : ∀ i, tup i ≤ alphaFloor α N) :
    |partialDerivF (allowedUpper α N) N b vs.length y n j tup| ≤
      ((j.1 + 1 : ℝ) * (1 - 2 * α) * (1 - α) ^ (j.1 + 1)) /
        (α ^ (2 * (j.1 + 1) + 1) * (N : ℝ) ^ (j.1 + 1)) := by
  have htight := partialDerivF_tighter_bound hαpos.le hα1 hb hβ hnd hvsβ hy hy_inv hn j htup
  let M := allowedUpper α N
  let A := alphaFloor α N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hαN_pos : 0 < α * (N : ℝ) := mul_pos hαpos hNpos
  have h1α : 0 < 1 - α := by linarith
  have hM_eq : (M : ℝ) = (1 - α) * (N : ℝ) := allowedUpper_eq_mul_of_int hα1 hint
  have hA_eq : (A : ℝ) = α * (N : ℝ) := hint.symm
  have hratio_le : ((M : ℝ) + 1) / ((A : ℝ) + 1) ≤ (1 - α) / α := by
    rw [hM_eq, hA_eq, div_le_div_iff₀ (by positivity) hαpos]
    have h12 : 0 ≤ (1 - 2 * α) * (N : ℝ) := mul_nonneg (by linarith) hNpos.le
    nlinarith
  have hratio_ge1 : 1 ≤ ((M : ℝ) + 1) / ((A : ℝ) + 1) := by
    rw [one_le_div hApos]
    exact_mod_cast Nat.add_le_add_right (alphaFloor_le_allowedUpper hα1 N) 1
  have hpow_le : (((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1 ≤
      ((1 - α) / α) ^ (j.1 + 1) - 1 :=
    sub_le_sub_right (pow_le_pow_left₀ (by positivity) hratio_le (j.1 + 1)) 1
  have hpow_nonneg : 0 ≤ (((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1 :=
    sub_nonneg.mpr (one_le_pow₀ hratio_ge1)
  have hinv_le : 1 / ((A : ℝ) + 1) ^ (j.1 + 1) ≤ 1 / (α * (N : ℝ)) ^ (j.1 + 1) := by
    refine one_div_le_one_div_of_le (pow_pos hαN_pos _) (pow_le_pow_left₀ hαN_pos.le ?_ _)
    linarith [hA_eq]
  have hrewrite :
      ((M : ℝ) + 1) / ((A : ℝ) + 1) ^ (j.1 + 2) *
          ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1) =
        (((M : ℝ) + 1) / ((A : ℝ) + 1)) * (1 / ((A : ℝ) + 1) ^ (j.1 + 1)) *
          ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1) := by
    have hAne : ((A : ℝ) + 1) ≠ 0 := hApos.ne'
    rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ]
    field_simp [hAne]
  have hmid :
      (((M : ℝ) + 1) / ((A : ℝ) + 1)) * (1 / ((A : ℝ) + 1) ^ (j.1 + 1)) *
          ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1) ≤
        ((1 - α) / α) * (1 / (α * (N : ℝ)) ^ (j.1 + 1)) *
          (((1 - α) / α) ^ (j.1 + 1) - 1) :=
    mul_le_mul (mul_le_mul hratio_le hinv_le (by positivity) (div_nonneg h1α.le hαpos.le))
      hpow_le hpow_nonneg (mul_nonneg (div_nonneg h1α.le hαpos.le) (by positivity))
  have hpoly : (1 - α) ^ (j.1 + 1) - α ^ (j.1 + 1) ≤
      (j.1 + 1 : ℝ) * (1 - 2 * α) * (1 - α) ^ j.1 := by
    simpa [show (1 - α) - α = 1 - 2 * α by ring] using
      pow_succ_sub_pow_succ_le hαpos.le (by linarith : α ≤ 1 - α) j.1
  have hpoly_mul : (1 - α) * ((1 - α) ^ (j.1 + 1) - α ^ (j.1 + 1)) ≤
      (j.1 + 1 : ℝ) * (1 - 2 * α) * (1 - α) ^ (j.1 + 1) := by
    have h := mul_le_mul_of_nonneg_left hpoly h1α.le
    rwa [show (1 - α) * ((j.1 + 1 : ℝ) * (1 - 2 * α) * (1 - α) ^ j.1) =
      (j.1 + 1 : ℝ) * (1 - 2 * α) * (1 - α) ^ (j.1 + 1) by rw [pow_succ]; ring] at h
  have hfinal :
      ((1 - α) / α) * (1 / (α * (N : ℝ)) ^ (j.1 + 1)) * (((1 - α) / α) ^ (j.1 + 1) - 1) ≤
        ((j.1 + 1 : ℝ) * (1 - 2 * α) * (1 - α) ^ (j.1 + 1)) /
          (α ^ (2 * (j.1 + 1) + 1) * (N : ℝ) ^ (j.1 + 1)) := by
    have hα_pow : α ^ (2 * (j.1 + 1) + 1) = α * α ^ (j.1 + 1) * α ^ (j.1 + 1) := by
      rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
    have hsimp :
        ((1 - α) / α) * (1 / (α * (N : ℝ)) ^ (j.1 + 1)) * (((1 - α) / α) ^ (j.1 + 1) - 1) =
          ((1 - α) * ((1 - α) ^ (j.1 + 1) - α ^ (j.1 + 1))) /
            (α ^ (2 * (j.1 + 1) + 1) * (N : ℝ) ^ (j.1 + 1)) := by
      rw [div_pow, mul_pow, hα_pow]
      field_simp [hαpos.ne', hNpos.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_right hpoly_mul (by positivity)
  exact le_trans htight (by rw [hrewrite]; exact le_trans hmid hfinal)

/-- **Theorem 15 (Bounded Gradient)** (`sections/correlation_decay.tex:171–193`):
for any `n ≤ ⌊(1 - α)N⌋`, `0 ≤ α ≤ 1/2`, `b ≤ ⌊(1 - α)N⌋`, and any prefix-$\alpha$-invariant
feasible marginal distribution `y`,
$\|\nabla f_{n,b}(\mathbf{y})\|_1 \le \mathrm{corrDecayRatioFactor}(d, M + 1, A + 1)$. -/
theorem gradL1Norm_le_corrDecayRatioFactor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hy : IsFeasibleMarginalDist G U α N β vs y)
    (hy_inv : IsPrefixAlphaInvariant α N y)
    {n : ℕ} (hn : n ≤ allowedUpper α N) :
    gradL1Norm (allowedUpper α N) N b vs.length y n ≤
      corrDecayRatioFactor vs.length (allowedUpper α N + 1) (alphaFloor α N + 1) := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  let d := vs.length
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hratio_ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) / ((A : ℝ) + 1) := by
    rw [one_le_div hApos]
    exact_mod_cast Nat.add_le_add_right hAM 1
  have hcoord : ∀ j : Fin d,
      (∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        |partialDerivF M N b d y n j tup|) ≤
      2 * (((M : ℝ) + 1) / ((A : ℝ) + 1)) *
        ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ d - 1) := by
    intro j
    let S_all := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)
    let S_low := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 A)
    have hsub : S_low ⊆ S_all := fun tup htup ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_Icc.mpr
        ⟨Nat.zero_le _, (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp htup i)).2.trans hAM⟩
    have hsplit :
        ∑ tup ∈ S_all, |partialDerivF M N b d y n j tup| =
          (∑ tup ∈ S_low, |partialDerivF M N b d y n j tup|) +
            ∑ tup ∈ S_all \ S_low, |partialDerivF M N b d y n j tup| := by
      rw [← Finset.sum_sdiff hsub, add_comm]
    have hAne : ((A : ℝ) + 1) ≠ 0 := hApos.ne'
    have hlow_bound :
        ∑ tup ∈ S_low, |partialDerivF M N b d y n j tup| ≤
          (((M : ℝ) + 1) / ((A : ℝ) + 1)) *
            ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1) := by
      have hterm := Finset.sum_le_sum (s := S_low) fun tup htup ↦
        partialDerivF_tighter_bound hα0 hα1 hb hβ hnd hvsβ hy hy_inv hn j
          fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp htup i)).2
      rw [Finset.sum_const, card_piFinset_Icc, nsmul_eq_mul] at hterm
      refine le_trans hterm (le_of_eq ?_)
      push_cast
      change ((A : ℝ) + 1) ^ (j.1 + 1) *
          (((M : ℝ) + 1) / ((A : ℝ) + 1) ^ (j.1 + 2) *
            ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1)) = _
      rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ ((A : ℝ) + 1) (j.1 + 1)]
      field_simp [hAne]
    have hhigh_bound :
        ∑ tup ∈ S_all \ S_low, |partialDerivF M N b d y n j tup| ≤
          (((M : ℝ) + 1) / ((A : ℝ) + 1)) *
            ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1) := by
      have hterm := Finset.sum_le_sum (s := S_all \ S_low) fun tup _ ↦
        partialDerivF_loose_bound hα0 hα1 hb hβ hnd hvsβ hy n j tup
      rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, card_piFinset_Icc,
        card_piFinset_Icc, nsmul_eq_mul] at hterm
      refine le_trans hterm (le_of_eq ?_)
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.add_le_add_right hAM 1) _)]
      push_cast
      change (((M : ℝ) + 1) ^ (j.1 + 1) - ((A : ℝ) + 1) ^ (j.1 + 1)) *
          (((M : ℝ) + 1) / ((A : ℝ) + 1) ^ (j.1 + 2)) = _
      rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, pow_succ ((A : ℝ) + 1) (j.1 + 1), div_pow]
      field_simp [hAne]
    have hpow_d : (((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) ≤
        (((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ d :=
      pow_le_pow_right₀ hratio_ge1 j.2
    calc
      ∑ tup ∈ S_all, |partialDerivF M N b d y n j tup|
          ≤ 2 * (((M : ℝ) + 1) / ((A : ℝ) + 1)) *
              ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ (j.1 + 1) - 1) := by
            rw [hsplit]; linarith [hlow_bound, hhigh_bound]
      _ ≤ 2 * (((M : ℝ) + 1) / ((A : ℝ) + 1)) *
            ((((M : ℝ) + 1) / ((A : ℝ) + 1)) ^ d - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hpow_d 1) (by positivity)
  rw [gradL1Norm_def, corrDecayRatioFactor_def]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦ hcoord j
  refine le_trans hsum ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

end DerivativeBounds

/-! ### 4. Line Derivatives and Mean-Value Contraction -/

section Contraction

/-- Directional derivative of `recursionNum` along the affine segment
`s ↦ (1 - s) • y + s • x`. -/
theorem hasDerivAt_recursionNum_line (M N d : ℕ)
    (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ recursionNum M N d (fun j tup ↦ (1 - s) * y j tup + s * x j tup) n)
      (∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        partialDerivU M N d (fun j tup ↦ (1 - t) * y j tup + t * x j tup) n j tup *
          (x j tup - y j tup))
      t := by
  let z : ℝ → ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ :=
    fun s j tup ↦ (1 - s) * y j tup + s * x j tup
  have hpt : ∀ (j : Fin d) (tup : Fin (j.1 + 1) → ℕ),
      HasDerivAt (fun s ↦ z s j tup) (x j tup - y j tup) t := fun j tup ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * y j tup) (-y j tup) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (y j tup)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * x j tup) (x j tup) t := by
      simpa using (hasDerivAt_id t).mul_const (x j tup)
    convert h1.add h2 using 1; ring
  have hprod : ∀ ns : Fin d → ℕ,
      HasDerivAt
        (fun s ↦ ∏ j : Fin d, z s j fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)
        (∑ j : Fin d,
          (∏ r ∈ (Finset.univ : Finset (Fin d)).erase j,
            z t r fun i : Fin (r.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩) *
          (x j (fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) -
           y j (fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)))
        t := fun ns ↦ by
    simpa [smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin d)))
        fun j _ ↦ hpt j fun i ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩
  have hsum :
      HasDerivAt
        (fun s ↦ recursionNum M N d (z s) n)
        (∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ allowedRange M N n),
          ∑ j : Fin d,
            (∏ r ∈ (Finset.univ : Finset (Fin d)).erase j,
              z t r fun i : Fin (r.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩) *
            (x j (fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) -
             y j (fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩)))
        t := by
    have hfun : (fun s ↦ recursionNum M N d (z s) n) =
        fun s ↦ ∑ ns ∈ Fintype.piFinset (fun _ : Fin d ↦ allowedRange M N n),
          ∏ j : Fin d, z s j fun i : Fin (j.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
      funext s; exact recursionNum_def M N d (z s) n
    rw [hfun]
    exact HasDerivAt.fun_sum fun ns _ ↦ hprod ns
  convert hsum using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piFinset_split_sum (allowedRange M N n) j]
  have hinner :
      (∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
        ∑ suf ∈ Fintype.piFinset (fun _ : Fin (d - (j.1 + 1)) ↦ allowedRange M N n),
          (∏ r ∈ (Finset.univ : Finset (Fin d)).erase j,
            z t r fun i : Fin (r.1 + 1) ↦
              (fun r' : Fin d ↦ if h : r'.1 < j.1 + 1 then tup ⟨r'.1, h⟩
                else suf ⟨r'.1 - (j.1 + 1), by omega⟩)
                ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩) *
          (x j (fun i : Fin (j.1 + 1) ↦
              (fun r' : Fin d ↦ if h : r'.1 < j.1 + 1 then tup ⟨r'.1, h⟩
                else suf ⟨r'.1 - (j.1 + 1), by omega⟩)
                ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩) -
           y j (fun i : Fin (j.1 + 1) ↦
              (fun r' : Fin d ↦ if h : r'.1 < j.1 + 1 then tup ⟨r'.1, h⟩
                else suf ⟨r'.1 - (j.1 + 1), by omega⟩)
                ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩))) =
      ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n),
        prefixProdB d (z t) j (Fin.init tup) * suffixSumA M N d (z t) n j tup *
          (x j tup - y j tup) := by
    refine Finset.sum_congr rfl fun tup _ ↦ ?_
    rw [suffixSumA_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun suf _ ↦ ?_
    let ns : Fin d → ℕ := fun r' ↦
      if h : r'.1 < j.1 + 1 then tup ⟨r'.1, h⟩ else suf ⟨r'.1 - (j.1 + 1), by omega⟩
    rw [prod_fin_erase_split j fun r ↦
      z t r fun i : Fin (r.1 + 1) ↦ ns ⟨i.1, Nat.lt_of_lt_of_le i.2 r.2⟩]
    dsimp only [ns]
    rw [prefixProdB_split_eq (z t) j tup suf, mid_split_eq j tup suf]
  rw [hinner]
  let S_n := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ allowedRange M N n)
  let S_M := Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M)
  have hsub : S_n ⊆ S_M := fun tup htup ↦ Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, (mem_allowedRange_iff.mp (Fintype.mem_piFinset.mp htup i)).1⟩
  rw [← Finset.sum_sdiff hsub]
  have hzero :
      ∑ tup ∈ S_M \ S_n, partialDerivU M N d (z t) n j tup * (x j tup - y j tup) = 0 := by
    refine Finset.sum_eq_zero fun tup htup ↦ ?_
    have hnot : ¬ (∀ i, tup i ∈ allowedRange M N n) := fun h ↦
      (Finset.mem_sdiff.mp htup).2 (Fintype.mem_piFinset.mpr h)
    rw [partialDerivU_def, ite_eq_right hnot, zero_mul]
  have heq_Sn :
      ∑ tup ∈ S_n, partialDerivU M N d (z t) n j tup * (x j tup - y j tup) =
        ∑ tup ∈ S_n,
          prefixProdB d (z t) j (Fin.init tup) * suffixSumA M N d (z t) n j tup *
            (x j tup - y j tup) := by
    refine Finset.sum_congr rfl fun tup htup ↦ ?_
    rw [partialDerivU_def, ite_eq_left (Fintype.mem_piFinset.mp htup)]
  change (∑ tup ∈ S_M \ S_n, partialDerivU M N d (z t) n j tup * (x j tup - y j tup)) +
      ∑ tup ∈ S_n, partialDerivU M N d (z t) n j tup * (x j tup - y j tup) = _
  rw [hzero, zero_add, heq_Sn]

/-- Directional derivative of `recursionDenom` along the affine segment
`s ↦ (1 - s) • y + s • x`. -/
theorem hasDerivAt_recursionDenom_line (M N b d : ℕ)
    (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ recursionDenom M N b d (fun j tup ↦ (1 - s) * y j tup + s * x j tup))
      (∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        partialDerivL M N b d (fun j tup ↦ (1 - t) * y j tup + t * x j tup) j tup *
          (x j tup - y j tup))
      t := by
  let z : ℝ → ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ :=
    fun s j tup ↦ (1 - s) * y j tup + s * x j tup
  have hsum :
      HasDerivAt
        (fun s ↦ ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N d (z s) m)
        (∑ m ∈ Finset.Icc 0 (min M (N - b)),
          ∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
            partialDerivU M N d (z t) m j tup * (x j tup - y j tup))
        t := HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_recursionNum_line M N d x y m t
  have hfun : (fun s ↦ recursionDenom M N b d (z s)) =
      fun s ↦ ∑ m ∈ Finset.Icc 0 (min M (N - b)), recursionNum M N d (z s) m := by
    funext s; exact recursionDenom_def M N b d (z s)
  rw [hfun]
  convert hsum using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tup _ ↦ ?_
  rw [partialDerivL_def, Finset.sum_mul]

/-- Directional derivative of `recursionMap` along the affine segment
`s ↦ (1 - s) • y + s • x`, for `n ≤ min M (N - b)` and nonvanishing denominator. -/
theorem hasDerivAt_recursionMap_line (M N b d : ℕ)
    (x y : ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ) {n : ℕ} (hn : n ≤ min M (N - b))
    (t : ℝ) (hL : recursionDenom M N b d (fun j tup ↦ (1 - t) * y j tup + t * x j tup) ≠ 0) :
    HasDerivAt
      (fun s ↦ recursionMap M N b d (fun j tup ↦ (1 - s) * y j tup + s * x j tup) n)
      (∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        partialDerivF M N b d (fun j tup ↦ (1 - t) * y j tup + t * x j tup) n j tup *
          (x j tup - y j tup))
      t := by
  let z : ℝ → ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ :=
    fun s j tup ↦ (1 - s) * y j tup + s * x j tup
  have hdiv := (hasDerivAt_recursionNum_line M N d x y n t).div
    (hasDerivAt_recursionDenom_line M N b d x y t) hL
  have hfun : (fun s ↦ recursionMap M N b d (z s) n) =
      fun s ↦ recursionNum M N d (z s) n / recursionDenom M N b d (z s) := by
    funext s; rw [recursionMap_def, ite_eq_left hn]
  rw [hfun]
  convert hdiv using 1
  simp_rw [partialDerivF_def, div_mul_eq_mul_div, ← Finset.sum_div]
  refine congrArg (· / (recursionDenom M N b d (z t)) ^ 2) ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun tup _ ↦ by ring

/-- **Mean-Value Contraction from an Explicit Gradient Bound**:
for any two prefix-$\alpha$-invariant feasible marginal distributions `x` and `y` with
$0 \le \alpha \le 1/2$ and $b \le \lfloor (1-\alpha)N \rfloor$, if every convex-segment
interpolant satisfies $\|\nabla f_{n,b}(\mathbf{z})\|_1 \le c$ (with $0 \le c$), then
$|f_{n,b}(\mathbf{x}) - f_{n,b}(\mathbf{y})| \le c \|\mathbf{x} - \mathbf{y}\|_\infty$. -/
theorem recursionMap_contraction_of_gradBound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    {x y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hx : IsFeasibleMarginalDist G U α N β vs x) (hx_inv : IsPrefixAlphaInvariant α N x)
    (hy : IsFeasibleMarginalDist G U α N β vs y) (hy_inv : IsPrefixAlphaInvariant α N y)
    {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hgrad_bound : ∀ {z : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ},
      IsFeasibleMarginalDist G U α N β vs z → IsPrefixAlphaInvariant α N z →
      n ≤ min (allowedUpper α N) (N - b) →
      gradL1Norm (allowedUpper α N) N b vs.length z n ≤ c) :
    |recursionMap (allowedUpper α N) N b vs.length x n -
        recursionMap (allowedUpper α N) N b vs.length y n| ≤
      c * supNormDiff vs.length (allowedUpper α N) x y := by
  let M := allowedUpper α N
  let d := vs.length
  by_cases hn : n ≤ min M (N - b)
  · let z : ℝ → ∀ j : Fin d, (Fin (j.1 + 1) → ℕ) → ℝ :=
      fun s j tup ↦ (1 - s) * y j tup + s * x j tup
    let f : ℝ → ℝ := fun s ↦ recursionMap M N b d (z s) n
    let f' : ℝ → ℝ := fun s ↦
      ∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
        partialDerivF M N b d (z s) n j tup * (x j tup - y j tup)
    have hz_eq : ∀ s : ℝ, (fun j tup ↦ s * x j tup + (1 - s) * y j tup) = z s := fun s ↦ by
      funext j tup; dsimp only [z]; ring
    have hz_feas : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        IsFeasibleMarginalDist G U α N β vs (z s) := fun s hs ↦ by
      have hlin := linear_interpolation_marginalDist hx hy hs.1 hs.2
      rwa [hz_eq s] at hlin
    have hz_inv : ∀ s : ℝ, IsPrefixAlphaInvariant α N (z s) := fun s ↦ by
      have hlin := linear_interpolation_prefixAlphaInvariant hx_inv hy_inv s
      rwa [hz_eq s] at hlin
    have hz_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s := fun s hs ↦ by
      have hL_ge := recursionDenom_ge_alphaFloor_add_one hα0 hα1 hb hβ (hz_feas s hs)
      exact hasDerivAt_recursionMap_line M N b d x y hn s
        (lt_of_lt_of_le (by positivity) hL_ge).ne'
    have hcont : ContinuousOn f (Set.Icc 0 1) := fun s hs ↦
      (hz_deriv s hs).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hcont
      fun s hs ↦ hz_deriv s ⟨hs.1.le, hs.2.le⟩
    have hf1 : f 1 = recursionMap M N b d x n := by
      have hz1 : z 1 = x := by funext j tup; simp [z]
      dsimp only [f]; rw [hz1]
    have hf0 : f 0 = recursionMap M N b d y n := by
      have hz0 : z 0 = y := by funext j tup; simp [z]
      dsimp only [f]; rw [hz0]
    have hslope : f' s = recursionMap M N b d x n - recursionMap M N b d y n := by
      simpa [hf1, hf0] using hs_eq
    have hgrad := hgrad_bound (hz_feas s ⟨hs.1.le, hs.2.le⟩) (hz_inv s) hn
    have hbound : |f' s| ≤ gradL1Norm M N b d (z s) n * supNormDiff d M x y := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 :
          ∑ j : Fin d, |∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
            partialDerivF M N b d (z s) n j tup * (x j tup - y j tup)| ≤
          ∑ j : Fin d, ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
            |partialDerivF M N b d (z s) n j tup| * supNormDiff d M x y := by
        refine Finset.sum_le_sum fun j _ ↦ le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun tup htup ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_sub_le_supNormDiff x y j fun i ↦
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp htup i)).2)
          (abs_nonneg _)
      refine le_trans h1 ?_
      simp_rw [← Finset.sum_mul]
      rw [gradL1Norm_def]
    rw [← hslope]
    exact le_trans hbound (mul_le_mul_of_nonneg_right hgrad (supNormDiff_nonneg d M x y))
  · rw [recursionMap_def, ite_eq_right hn, recursionMap_def, ite_eq_right hn, sub_zero, abs_zero]
    exact mul_nonneg hc0 (supNormDiff_nonneg d M x y)

/-- **Mean-Value Contraction for `recursionMap`** (`sections/algorithms.tex:66–73`):
for any two prefix-$\alpha$-invariant feasible marginal distributions `x` and `y` with
$0 \le \alpha \le 1/2$ and $b \le \lfloor (1-\alpha)N \rfloor$,
$|f_{n,b}(\mathbf{x}) - f_{n,b}(\mathbf{y})| \le
\mathrm{corrDecayRatioFactor}(d, M+1, A+1) \|\mathbf{x} - \mathbf{y}\|_\infty$
for every `n : ℕ` (including `n > min M (N - b)` and `vs.length = 0`). -/
theorem recursionMap_contraction {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N b : ℕ}
    (hb : b ≤ allowedUpper α N) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) {vs : List V}
    (hnd : vs.Nodup) (hvsβ : ∀ u ∈ vs, β u = none)
    {x y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ}
    (hx : IsFeasibleMarginalDist G U α N β vs x) (hx_inv : IsPrefixAlphaInvariant α N x)
    (hy : IsFeasibleMarginalDist G U α N β vs y) (hy_inv : IsPrefixAlphaInvariant α N y)
    (n : ℕ) :
    |recursionMap (allowedUpper α N) N b vs.length x n -
        recursionMap (allowedUpper α N) N b vs.length y n| ≤
      corrDecayRatioFactor vs.length (allowedUpper α N + 1) (alphaFloor α N + 1) *
        supNormDiff vs.length (allowedUpper α N) x y := by
  have hAM : alphaFloor α N ≤ allowedUpper α N := alphaFloor_le_allowedUpper hα1 N
  have hc0 : 0 ≤ corrDecayRatioFactor vs.length (allowedUpper α N + 1) (alphaFloor α N + 1) :=
    corrDecayRatioFactor_nonneg vs.length (Nat.add_le_add_right hAM 1) (Nat.succ_pos _)
  exact recursionMap_contraction_of_gradBound hα0 hα1 hb hβ hx hx_inv hy hy_inv hc0
    fun hz hz_inv hn' ↦
      gradL1Norm_le_corrDecayRatioFactor hα0 hα1 hb hβ hnd hvsβ hz hz_inv
        (hn'.trans (min_le_left _ _))

end Contraction

end Papers.arxiv_2312_03906
