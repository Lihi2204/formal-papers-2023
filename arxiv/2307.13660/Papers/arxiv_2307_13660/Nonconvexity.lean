module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v1),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13660.HessianSpectrum

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Tractable $O((n + m)^2)$ Upper Bound on Non-Convexity (Theorem 4)

This module formalizes the subtraction-Kronecker product $\mathbf{B} \ominus \mathbf{C}$, the
symmetrized exponential $\mathrm{ch}_c(a) = c^a + c^{-a}$, the Frobenius norm bound on
$\mathbf{H} = \nabla^2\sigma_c$, and Theorem 4 from Section 3.3 and
Appendix A of Vladyslav Oles, *Computing the Gromov--Hausdorff distance using gradient methods*
(`arXiv:2307.13660v1`), together with nonnegativity of the doubled radicand and existence and
uniqueness of the parameter $\alpha \in [0, 1/2)$ for nonempty finite pseudometric spaces with
$d_{\max} > 0$ and $c \ge 1$.

## Main declarations

- `Papers.arxiv_2307_13660.subKronecker`, `Papers.arxiv_2307_13660.ch`,
  `Papers.arxiv_2307_13660.entrywiseFrobNormSq_relaxHessian_le`: subtraction-Kronecker product
  $\mathbf{B} \ominus \mathbf{C}$, symmetrized exponential $\mathrm{ch}_c(a) = c^a + c^{-a}$, and
  upper bound on $\|\mathbf{H}\|_2^2$.
- `Papers.arxiv_2307_13660.maxDiam`, `Papers.arxiv_2307_13660.nonconvCoeff`: maximum diameter
  $d_{\max} = \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$ and coefficient $p_{\max}$.
- `Papers.arxiv_2307_13660.thm_nonconvexity_radicand_nonneg`,
  `Papers.arxiv_2307_13660.nconv_le_of_eq`,
  `Papers.arxiv_2307_13660.exists_alpha_thm_nonconvexity`: Theorem 4,
  certifying nonnegativity of the doubled radicand, bounding $\mathrm{nconv}(\sigma_c) \le \alpha$
  in $O((n + m)^2)$ time and memory, and establishing joint satisfiability for
  $\alpha \in [0, 1/2)$.

## Source correspondence

In `sections/3_minimization.tex` and `A_proofs.tex`:
- Section 3.3 and Appendix A: `subKronecker`, `ch`, `ch_mul_ch_eq`,
  `entrywiseOneNorm_ch_le`, `entrywiseFrobNormSq_subKronecker`,
  `frobInner_commuted_subKronecker_W_U_V_eq_zero`, `maxDiam`, `nonconvCoeff`,
  `entrywiseFrobNormSq_relaxHessian_le`, `thm_nonconvexity_radicand_nonneg`, `nconv_le_of_eq`,
  `exists_alpha_thm_nonconvexity`.

## Formalization Notes

In `sections/3_minimization.tex` (line 60), the statement of Theorem 4 omits the factor of $2$ in
the exponent of $c^{2 d_{\max}} + c^{-2 d_{\max}} - 2$; Appendix A (`sections/A_proofs.tex`,
line 195) derives $\mathrm{ch}(2 d_{\max}) - 2 = c^{2 d_{\max}} + c^{-2 d_{\max}} - 2$ from
$\mathrm{ch}(2\mathbf{U} \ominus 2\mathbf{V})$. `nconv_le_of_eq` formalizes the corrected
expression from Appendix A; see `README.md#formalization-notes`.
-/

public section

open Filter Metric Set
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2307_13660

/-! ### 1. Subtraction-Kronecker Product, $\mathrm{ch}_c$, and Frobenius Bound -/

section SubKroneckerAndCh

private lemma sum_mul_sum_eq_quad {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (f : α → γ → ℝ) (g : β → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a c * g b d) =
      (∑ a : α, ∑ c : γ, f a c) * (∑ b : β, ∑ d : δ, g b d) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
    arg 2
    ext c
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
    arg 2
    ext d
    rw [Finset.sum_comm]

/-- Subtraction-Kronecker product $\mathbf{B} \ominus \mathbf{C}$ with entries
$(\mathbf{B} \ominus \mathbf{C})_{(i, i'), (j, j')} = B_{ij} - C_{i'j'}$. -/
@[nolint defsWithUnderscore, expose]
def subKronecker {ι κ ι' κ' : Type*} (B : Matrix ι κ ℝ) (C : Matrix ι' κ' ℝ) :
    Matrix (ι × ι') (κ × κ') ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1 - C p.2 q.2

/-- Definitional formula for `subKronecker`. -/
theorem subKronecker_def {ι κ ι' κ' : Type*} (B : Matrix ι κ ℝ) (C : Matrix ι' κ' ℝ) :
    subKronecker B C = Matrix.of fun p q ↦ B p.1 q.1 - C p.2 q.2 :=
  rfl

/-- Entry evaluation for `subKronecker`. -/
@[simp]
theorem subKronecker_apply {ι κ ι' κ' : Type*} (B : Matrix ι κ ℝ) (C : Matrix ι' κ' ℝ)
    (p : ι × ι') (q : κ × κ') :
    subKronecker B C p q = B p.1 q.1 - C p.2 q.2 :=
  rfl

/-- Symmetrized exponential function $\mathrm{ch}_c(a) = c^a + c^{-a}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def ch (c a : ℝ) : ℝ :=
  c ^ a + c ^ (-a)

/-- Definitional formula for `ch`. -/
theorem ch_def (c a : ℝ) : ch c a = c ^ a + c ^ (-a) :=
  rfl

/-- Evaluation of `ch` at `0`. -/
@[simp]
theorem ch_zero (c : ℝ) : ch c 0 = 2 := by
  simp only [ch_def, neg_zero, Real.rpow_zero]
  norm_num

/-- Evenness of `ch`. -/
theorem ch_neg (c a : ℝ) : ch c (-a) = ch c a := by
  simp only [ch_def, neg_neg, add_comm]

/-- Absolute value invariance of `ch`. -/
theorem ch_abs (c a : ℝ) : ch c |a| = ch c a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha, ch_neg]

/-- Lower bound $\mathrm{ch}_c(a) \ge 2$ for $c > 0$. -/
theorem two_le_ch {c : ℝ} (hc : 0 < c) (a : ℝ) : 2 ≤ ch c a := by
  have hmul : c ^ a * c ^ (-a) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have hsq : 0 ≤ (c ^ a) ^ 2 - 2 * (c ^ a * c ^ (-a)) + (c ^ (-a)) ^ 2 := by
    have := sq_nonneg (c ^ a - c ^ (-a))
    linarith [show (c ^ a - c ^ (-a)) ^ 2 = (c ^ a) ^ 2 - 2 * (c ^ a * c ^ (-a)) + (c ^ (-a)) ^ 2
      by ring]
  have hsum_sq :
      (c ^ a + c ^ (-a)) ^ 2 = (c ^ a) ^ 2 + 2 * (c ^ a * c ^ (-a)) + (c ^ (-a)) ^ 2 := by
    ring
  have hpos : 0 ≤ c ^ a + c ^ (-a) :=
    add_nonneg (Real.rpow_nonneg hc.le a) (Real.rpow_nonneg hc.le (-a))
  rw [ch_def]
  nlinarith

/-- Nonnegativity of `ch` for $c > 0$. -/
theorem ch_nonneg {c : ℝ} (hc : 0 < c) (a : ℝ) : 0 ≤ ch c a :=
  zero_le_two.trans (two_le_ch hc a)

/-- Product-to-sum identity $\mathrm{ch}_c(a)\mathrm{ch}_c(b) = \mathrm{ch}_c(a + b) +
\mathrm{ch}_c(a - b)$ for $c > 0$. -/
theorem ch_mul_ch_eq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ch c a * ch c b = ch c (a + b) + ch c (a - b) := by
  simp only [ch_def]
  have h1 : c ^ a * c ^ b = c ^ (a + b) := (Real.rpow_add hc a b).symm
  have h2 : c ^ a * c ^ (-b) = c ^ (a - b) := by
    rw [← Real.rpow_add hc, ← sub_eq_add_neg]
  have h3 : c ^ (-a) * c ^ b = c ^ (-(a - b)) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have h4 : c ^ (-a) * c ^ (-b) = c ^ (-(a + b)) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  calc (c ^ a + c ^ (-a)) * (c ^ b + c ^ (-b))
      = c ^ a * c ^ b + c ^ a * c ^ (-b) + c ^ (-a) * c ^ b + c ^ (-a) * c ^ (-b) := by ring
    _ = (c ^ (a + b) + c ^ (-(a + b))) + (c ^ (a - b) + c ^ (-(a - b))) := by
      rw [h1, h2, h3, h4]; ring

/-- Convexity secant bound $\mathrm{ch}_c(x) - 2 \le \frac{x}{M}(\mathrm{ch}_c(M) - 2)$ for
$0 \le x \le M$, $0 < M$, and $c > 0$. -/
theorem ch_sub_two_le_of_le {c : ℝ} (hc : 0 < c) {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M)
    (hM : 0 < M) :
    ch c x - 2 ≤ (x / M) * (ch c M - 2) := by
  let f : ℝ → ℝ := fun t ↦ ch c t - 2
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have h1 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (t * Real.log c)) :=
      convexOn_exp.comp_linearMap
        ((LinearMap.mulRight ℝ (Real.log c)) : ℝ →ₗ[ℝ] ℝ)
    have h2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp ((-t) * Real.log c)) :=
      convexOn_exp.comp_linearMap
        ((LinearMap.mulRight ℝ (Real.log c)).comp (-LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    have hsum : ConvexOn ℝ Set.univ (fun t : ℝ ↦ c ^ t + c ^ (-t) - 2) := by
      have heq : (fun t : ℝ ↦ c ^ t + c ^ (-t) - 2) =
          fun t ↦ Real.exp (t * Real.log c) + Real.exp ((-t) * Real.log c) + (-2) := by
        ext t
        rw [Real.rpow_def_of_pos hc t, Real.rpow_def_of_pos hc (-t), mul_comm (Real.log c) t,
          mul_comm (Real.log c) (-t)]
        ring
      rw [heq]
      exact (h1.add h2).add (convexOn_const (-2) convex_univ)
    simpa [f, ch_def] using hsum
  have h0 : f 0 = 0 := by simp [f]
  have ha : 0 ≤ 1 - x / M := sub_nonneg.mpr ((div_le_one hM).mpr hxM)
  have hb : 0 ≤ x / M := div_nonneg hx hM.le
  have hab : (1 - x / M) + x / M = 1 := sub_add_cancel 1 (x / M)
  have hcomb : (1 - x / M) • (0 : ℝ) + (x / M) • M = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact div_mul_cancel₀ x hM.ne'
  have hsec := hf_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ M) ha hb hab
  rw [hcomb, h0] at hsec
  simpa [f] using hsec

/-- Entrywise $1$-norm bound on $\mathrm{ch}_c(\mathbf{A})$ given any positive upper bound $M$ on
the entries of $|\mathbf{A}|$. -/
theorem entrywiseOneNorm_ch_le_of_bound {α β : Type*} [Fintype α] [Fintype β]
    {c : ℝ} (hc : 0 < c) (A : Matrix α β ℝ) {M : ℝ} (hM : 0 < M)
    (hAM : ∀ p q, |A p q| ≤ M) :
    entrywiseOneNorm (Matrix.of fun p q ↦ ch c (A p q)) ≤
      (Real.sqrt (Fintype.card α * Fintype.card β) *
        Real.sqrt (entrywiseFrobNormSq A) / M + 1) * (ch c M - 2) +
        2 * (Fintype.card α * Fintype.card β) := by
  have hchM_nonneg : 0 ≤ ch c M - 2 := sub_nonneg.mpr (two_le_ch hc M)
  have hsum_eq :
      entrywiseOneNorm (Matrix.of fun p q ↦ ch c (A p q)) =
        (∑ p : α, ∑ q : β, (ch c |A p q| - 2)) + 2 * (Fintype.card α * Fintype.card β) := by
    simp only [entrywiseOneNorm_def, Matrix.of_apply, abs_of_nonneg (ch_nonneg hc _), ch_abs,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_le :
      (∑ p : α, ∑ q : β, (ch c |A p q| - 2)) ≤ (entrywiseOneNorm A / M) * (ch c M - 2) := by
    calc (∑ p : α, ∑ q : β, (ch c |A p q| - 2))
        ≤ ∑ p : α, ∑ q : β, (|A p q| / M) * (ch c M - 2) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
            ch_sub_two_le_of_le hc (abs_nonneg _) (hAM p q) hM
      _ = (entrywiseOneNorm A / M) * (ch c M - 2) := by
          simp only [entrywiseOneNorm_def, div_eq_mul_inv, Finset.sum_mul]
  have hcs : entrywiseOneNorm A ≤
      Real.sqrt (Fintype.card α * Fintype.card β) * Real.sqrt (entrywiseFrobNormSq A) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
      (fun _ ↦ (1 : ℝ)) (fun p ↦ |A p.1 p.2|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Nat.cast_mul, nsmul_eq_mul, mul_one, sq_abs] at hsq
    have h1_eq : (∑ x : α × β, |A x.1 x.2|) = entrywiseOneNorm A := by
      rw [Fintype.sum_prod_type, entrywiseOneNorm_def]
    have h2_eq : (∑ x : α × β, A x.1 x.2 ^ 2) = entrywiseFrobNormSq A := by
      rw [Fintype.sum_prod_type, entrywiseFrobNormSq_def]
    rw [h1_eq, h2_eq] at hsq
    calc entrywiseOneNorm A
        ≤ Real.sqrt (entrywiseOneNorm A ^ 2) := by
          rw [Real.sqrt_sq (entrywiseOneNorm_nonneg A)]
      _ ≤ Real.sqrt ((Fintype.card α * Fintype.card β : ℝ) * entrywiseFrobNormSq A) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Fintype.card α * Fintype.card β) * Real.sqrt (entrywiseFrobNormSq A) :=
          Real.sqrt_mul (by positivity) _
  rw [hsum_eq]
  have hdiv_le : entrywiseOneNorm A / M ≤
      Real.sqrt (Fintype.card α * Fintype.card β) * Real.sqrt (entrywiseFrobNormSq A) / M :=
    div_le_div_of_nonneg_right hcs hM.le
  nlinarith

/-- Entrywise $1$-norm bound on $\mathrm{ch}_c(\mathbf{A})$ in terms of $\|\mathbf{A}\|_2$ and
$\|\mathbf{A}\|_\infty$. -/
theorem entrywiseOneNorm_ch_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {c : ℝ} (hc : 0 < c) (A : Matrix α β ℝ) (hsup : 0 < entrywiseSupNorm A) :
    entrywiseOneNorm (Matrix.of fun p q ↦ ch c (A p q)) ≤
      (Real.sqrt (Fintype.card α * Fintype.card β) *
        Real.sqrt (entrywiseFrobNormSq A) / entrywiseSupNorm A + 1) *
        (ch c (entrywiseSupNorm A) - 2) + 2 * (Fintype.card α * Fintype.card β) :=
  entrywiseOneNorm_ch_le_of_bound hc A hsup (abs_apply_le_entrywiseSupNorm A)

/-- Squared Frobenius norm of `subKronecker B C` for entrywise nonnegative matrices `B, C`. -/
theorem entrywiseFrobNormSq_subKronecker {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    {B : Matrix ι κ ℝ} {C : Matrix ι' κ' ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i' j', 0 ≤ C i' j') :
    entrywiseFrobNormSq (subKronecker B C) =
      (Fintype.card ι' * Fintype.card κ') * entrywiseFrobNormSq B +
        (Fintype.card ι * Fintype.card κ) * entrywiseFrobNormSq C -
        2 * entrywiseOneNorm B * entrywiseOneNorm C := by
  have hB1 : entrywiseOneNorm B = ∑ i, ∑ j, B i j := by
    simp only [entrywiseOneNorm_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hB i j)
  have hC1 : entrywiseOneNorm C = ∑ i', ∑ j', C i' j' := by
    simp only [entrywiseOneNorm_def]
    exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ abs_of_nonneg (hC i' j')
  rw [hB1, hC1]
  simp only [entrywiseFrobNormSq_def, subKronecker_apply, Fintype.sum_prod_type]
  have hexp : ∀ i i' j j',
      (B i j - C i' j') ^ 2 = B i j ^ 2 + C i' j' ^ 2 - 2 * (B i j * C i' j') :=
    fun _ _ _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsB :
      (∑ i : ι, ∑ i' : ι', ∑ j : κ, ∑ j' : κ', B i j ^ 2) =
        (Fintype.card ι' * Fintype.card κ') * ∑ i : ι, ∑ j : κ, B i j ^ 2 := by
    have h1 : ∀ i : ι, (∑ i' : ι', ∑ j : κ, ∑ j' : κ', B i j ^ 2) =
        (Fintype.card ι' * Fintype.card κ') * ∑ j : κ, B i j ^ 2 := by
      intro i
      have h2 : ∀ j : κ, (∑ j' : κ', B i j ^ 2) = (Fintype.card κ' : ℝ) * B i j ^ 2 :=
        fun j ↦ by simp [Finset.sum_const, nsmul_eq_mul]
      simp_rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1, ← Finset.mul_sum]
  have hsC :
      (∑ i : ι, ∑ i' : ι', ∑ j : κ, ∑ j' : κ', C i' j' ^ 2) =
        (Fintype.card ι * Fintype.card κ) * ∑ i' : ι', ∑ j' : κ', C i' j' ^ 2 := by
    have h1 : ∀ i' : ι', (∑ j : κ, ∑ j' : κ', C i' j' ^ 2) =
        (Fintype.card κ : ℝ) * ∑ j' : κ', C i' j' ^ 2 :=
      fun i' ↦ by simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsBC :
      (∑ i : ι, ∑ i' : ι', ∑ j : κ, ∑ j' : κ', 2 * (B i j * C i' j')) =
        2 * (∑ i : ι, ∑ j : κ, B i j) * (∑ i' : ι', ∑ j' : κ', C i' j') := by
    have h := sum_mul_sum_eq_quad (fun i j ↦ 2 * B i j) (fun i' j' ↦ C i' j')
    have hpull : (∑ i : ι, ∑ j : κ, 2 * B i j) = 2 * ∑ i : ι, ∑ j : κ, B i j := by
      simp only [← Finset.mul_sum]
    have h2 : (∑ i : ι, ∑ i' : ι', ∑ j : κ, ∑ j' : κ', 2 * (B i j * C i' j')) =
        ∑ i : ι, ∑ i' : ι', ∑ j : κ, ∑ j' : κ', (2 * B i j) * C i' j' := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [h2, h, hpull]
  rw [hsB, hsC, hsBC]

/-- Orthogonality of $(\mathbf{W} \ominus \mathbf{W}^T)\mathbf{K}$ and
$\mathbf{U} \ominus \mathbf{V}$ under the Frobenius inner product. -/
theorem frobInner_commuted_subKronecker_W_U_V_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X,
      (blockW X Y k i - blockW X Y j h) * (blockU X Y j k - blockV X Y i h) = 0 := by
  have hU : ∀ a b : Y ⊕ X, blockU X Y a b = blockU X Y b a := fun a b ↦ by
    simpa using congrFun (congrFun (blockU_transpose X Y) b) a
  have hV : ∀ a b : X ⊕ Y, blockV X Y a b = blockV X Y b a := fun a b ↦ by
    simpa using congrFun (congrFun (blockV_transpose X Y) b) a
  have hexp : ∀ i j h k,
      (blockW X Y k i - blockW X Y j h) * (blockU X Y j k - blockV X Y i h) =
        blockW X Y k i * blockU X Y j k - blockW X Y j h * blockU X Y j k -
          blockW X Y k i * blockV X Y i h + blockW X Y j h * blockV X Y i h :=
    fun _ _ _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 :
      (∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y k i * blockU X Y j k) =
        ∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y j h * blockU X Y j k := by
    have hL :
        (∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y k i * blockU X Y j k) =
          (Fintype.card (X ⊕ Y) : ℝ) *
            ∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ k : Y ⊕ X, blockW X Y k i * blockU X Y j k := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hR :
        (∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y j h * blockU X Y j k) =
          (Fintype.card (X ⊕ Y) : ℝ) *
            ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y j h * blockU X Y j k := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hL, hR]
    congr 1
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [hU]
  have ht2 :
      (∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y k i * blockV X Y i h) =
        ∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y j h * blockV X Y i h := by
    have hL :
        (∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y k i * blockV X Y i h) =
          (Fintype.card (Y ⊕ X) : ℝ) *
            ∑ i : X ⊕ Y, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y k i * blockV X Y i h := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hR :
        (∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, ∑ k : Y ⊕ X, blockW X Y j h * blockV X Y i h) =
          (Fintype.card (Y ⊕ X) : ℝ) *
            ∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ∑ h : X ⊕ Y, blockW X Y j h * blockV X Y i h := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
    rw [hL, hR]
    congr 1
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2
      ext h
      rw [Finset.sum_comm]
    simp_rw [hV]
  rw [ht1, ht2]
  ring

/-- Maximum diameter $d_{\max} = \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def maxDiam (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ℝ :=
  max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y))

/-- Definitional formula for `maxDiam`. -/
theorem maxDiam_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    maxDiam X Y = max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) :=
  rfl

/-- Parameter $p_{\max} = \frac{(2\sqrt{2} + 4)(n + m)^2 \sqrt{(n + m)^2 \|\mathbf{W}\|_2^2 -
\|\mathbf{W}\|_1^2}}{d_{\max}} + 6$. -/
@[nolint defsWithUnderscore, expose]
noncomputable def nonconvCoeff (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : ℝ :=
  ((2 * Real.sqrt 2 + 4) * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) *
    Real.sqrt (((Fintype.card (X ⊕ Y) : ℝ) ^ 2) * entrywiseFrobNormSq (blockW X Y) -
      (entrywiseOneNorm (blockW X Y)) ^ 2)) / maxDiam X Y + 6

/-- Definitional formula for `nonconvCoeff`. -/
theorem nonconvCoeff_def (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    nonconvCoeff X Y =
      ((2 * Real.sqrt 2 + 4) * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) *
        Real.sqrt (((Fintype.card (X ⊕ Y) : ℝ) ^ 2) * entrywiseFrobNormSq (blockW X Y) -
          (entrywiseOneNorm (blockW X Y)) ^ 2)) / maxDiam X Y + 6 :=
  rfl

private lemma blockV_nonneg_and_le_maxDiam {X Y : Type*} [Finite X] [Finite Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (i j : X ⊕ Y) :
    0 ≤ blockV X Y i j ∧ blockV X Y i j ≤ maxDiam X Y := by
  rcases i with x | y <;> rcases j with x' | y'
  · exact ⟨dist_nonneg, (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_univ x) (Set.mem_univ x')).trans (le_max_left _ _)⟩
  · exact ⟨le_rfl, Metric.diam_nonneg.trans (le_max_left _ _)⟩
  · exact ⟨le_rfl, Metric.diam_nonneg.trans (le_max_left _ _)⟩
  · exact ⟨dist_nonneg, (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_univ y) (Set.mem_univ y')).trans (le_max_right _ _)⟩

private lemma blockU_nonneg_and_le_maxDiam {X Y : Type*} [Finite X] [Finite Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (i j : Y ⊕ X) :
    0 ≤ blockU X Y i j ∧ blockU X Y i j ≤ maxDiam X Y := by
  rcases i with y | x <;> rcases j with y' | x'
  · exact ⟨dist_nonneg, (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_univ y) (Set.mem_univ y')).trans (le_max_right _ _)⟩
  · exact ⟨le_rfl, Metric.diam_nonneg.trans (le_max_left _ _)⟩
  · exact ⟨le_rfl, Metric.diam_nonneg.trans (le_max_left _ _)⟩
  · exact ⟨dist_nonneg, (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_univ x) (Set.mem_univ x')).trans (le_max_left _ _)⟩

private lemma blockW_nonneg_and_le_maxDiam {X Y : Type*} [Finite X] [Finite Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (i : Y ⊕ X) (j : X ⊕ Y) :
    0 ≤ blockW X Y i j ∧ blockW X Y i j ≤ maxDiam X Y := by
  rcases i with y | x <;> rcases j with x' | y'
  · exact ⟨le_rfl, Metric.diam_nonneg.trans (le_max_left _ _)⟩
  · exact ⟨dist_nonneg, (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_univ y) (Set.mem_univ y')).trans (le_max_right _ _)⟩
  · exact ⟨dist_nonneg, (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_univ x) (Set.mem_univ x')).trans (le_max_left _ _)⟩
  · exact ⟨le_rfl, Metric.diam_nonneg.trans (le_max_left _ _)⟩

private lemma blockU_frob_and_one_eq_blockW (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    entrywiseFrobNormSq (blockU X Y) = entrywiseFrobNormSq (blockW X Y) ∧
      entrywiseOneNorm (blockU X Y) = entrywiseOneNorm (blockW X Y) := by
  refine ⟨?_, ?_⟩
  · simp only [entrywiseFrobNormSq_def, Fintype.sum_sum_type, blockU_inl_inl, blockU_inl_inr,
      blockU_inr_inl, blockU_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl,
      blockW_inr_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, zero_add]
  · simp only [entrywiseOneNorm_def, Fintype.sum_sum_type, blockU_inl_inl, blockU_inl_inr,
      blockU_inr_inl, blockU_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl,
      blockW_inr_inr, abs_zero, Finset.sum_const_zero, add_zero, zero_add]

private lemma blockV_frob_and_one_eq_blockW (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    entrywiseFrobNormSq (blockV X Y) = entrywiseFrobNormSq (blockW X Y) ∧
      entrywiseOneNorm (blockV X Y) = entrywiseOneNorm (blockW X Y) := by
  refine ⟨?_, ?_⟩
  · simp only [entrywiseFrobNormSq_def, Fintype.sum_sum_type, blockV_inl_inl, blockV_inl_inr,
      blockV_inr_inl, blockV_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl,
      blockW_inr_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, zero_add]
    exact add_comm _ _
  · simp only [entrywiseOneNorm_def, Fintype.sum_sum_type, blockV_inl_inl, blockV_inl_inr,
      blockV_inr_inl, blockV_inr_inr, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl,
      blockW_inr_inr, abs_zero, Finset.sum_const_zero, add_zero, zero_add]
    exact add_comm _ _

private def diffUVMatrix (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ :=
  Matrix.of fun p q ↦ blockU X Y p.2 q.2 - blockV X Y p.1 q.1

private def diffWMatrix (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Matrix ((X ⊕ Y) × (Y ⊕ X)) ((X ⊕ Y) × (Y ⊕ X)) ℝ :=
  Matrix.of fun p q ↦ blockW X Y q.2 p.1 - blockW X Y p.2 q.1

private lemma frobNormSq_diffUVMatrix (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    entrywiseFrobNormSq (diffUVMatrix X Y) =
      2 * (((Fintype.card (X ⊕ Y) : ℝ) ^ 2) * entrywiseFrobNormSq (blockW X Y) -
        (entrywiseOneNorm (blockW X Y)) ^ 2) := by
  have hcard_swap : (Fintype.card (Y ⊕ X) : ℝ) = Fintype.card (X ⊕ Y) := by
    simp only [Fintype.card_sum, Nat.cast_add]; ring
  have hsub := entrywiseFrobNormSq_subKronecker
    (fun i j ↦ (blockU_nonneg_and_le_maxDiam (X := X) (Y := Y) i j).1)
    (fun i j ↦ (blockV_nonneg_and_le_maxDiam (X := X) (Y := Y) i j).1)
  rw [(blockU_frob_and_one_eq_blockW X Y).1, (blockU_frob_and_one_eq_blockW X Y).2,
    (blockV_frob_and_one_eq_blockW X Y).1, (blockV_frob_and_one_eq_blockW X Y).2,
    hcard_swap] at hsub
  have heq : entrywiseFrobNormSq (diffUVMatrix X Y) =
      entrywiseFrobNormSq (subKronecker (blockU X Y) (blockV X Y)) := by
    simp only [entrywiseFrobNormSq_def, diffUVMatrix, subKronecker_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [heq, hsub]
  ring

private lemma frobNormSq_diffWMatrix (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    entrywiseFrobNormSq (diffWMatrix X Y) =
      2 * (((Fintype.card (X ⊕ Y) : ℝ) ^ 2) * entrywiseFrobNormSq (blockW X Y) -
        (entrywiseOneNorm (blockW X Y)) ^ 2) := by
  have hcard_swap : (Fintype.card (Y ⊕ X) : ℝ) = Fintype.card (X ⊕ Y) := by
    simp only [Fintype.card_sum, Nat.cast_add]; ring
  have hsub := entrywiseFrobNormSq_subKronecker
    (fun i j ↦ (blockW_nonneg_and_le_maxDiam (X := X) (Y := Y) i j).1)
    (fun i j ↦ (blockW_nonneg_and_le_maxDiam (X := X) (Y := Y) i j).1)
  rw [hcard_swap] at hsub
  have heq : entrywiseFrobNormSq (diffWMatrix X Y) =
      entrywiseFrobNormSq (subKronecker (blockW X Y) (blockW X Y)) := by
    simp only [entrywiseFrobNormSq_def, diffWMatrix, subKronecker_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    conv_lhs =>
      arg 2
      ext i
      arg 2
      ext j
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext k
      rw [Finset.sum_comm]
  rw [heq, hsub]
  ring

private lemma frobInner_diffUVMatrix_diffWMatrix (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    frobInner (diffUVMatrix X Y) (diffWMatrix X Y) = 0 := by
  simp only [frobInner_def, diffUVMatrix, diffWMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  simp_rw [mul_comm (blockU X Y _ _ - blockV X Y _ _)]
  exact frobInner_commuted_subKronecker_W_U_V_eq_zero

private lemma frobNormSq_relaxHessian_eq_sum_ch (X Y : Type*) [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c) :
    (1 / 4) * entrywiseFrobNormSq (relaxHessian X Y c) =
      entrywiseOneNorm (Matrix.of fun p q ↦ ch c (2 * diffUVMatrix X Y p q)) +
      entrywiseOneNorm (Matrix.of fun p q ↦ ch c (2 * diffWMatrix X Y p q)) +
      2 * entrywiseOneNorm (Matrix.of fun p q ↦ ch c ((diffUVMatrix X Y + diffWMatrix X Y) p q)) +
      2 * entrywiseOneNorm (Matrix.of fun p q ↦ ch c ((diffUVMatrix X Y - diffWMatrix X Y) p q)) +
      4 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) := by
  have hcard_swap : (Fintype.card (Y ⊕ X) : ℝ) = Fintype.card (X ⊕ Y) := by
    simp only [Fintype.card_sum, Nat.cast_add]; ring
  have hcard_idx : (Fintype.card ((X ⊕ Y) × (Y ⊕ X)) : ℝ) = (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, hcard_swap]; ring
  have hH_entry : ∀ p q,
      (1 / 4) * (relaxHessian X Y c p q) ^ 2 =
        ch c (2 * diffUVMatrix X Y p q) + ch c (2 * diffWMatrix X Y p q) +
          2 * ch c ((diffUVMatrix X Y + diffWMatrix X Y) p q) +
          2 * ch c ((diffUVMatrix X Y - diffWMatrix X Y) p q) + 4 := by
    intro p q
    have hHpq : relaxHessian X Y c p q =
        2 * (ch c (diffUVMatrix X Y p q) + ch c (diffWMatrix X Y p q)) := by
      simp only [relaxHessian_apply, ch_def, diffUVMatrix, diffWMatrix, Matrix.of_apply]
      have h1 : c ^ blockV X Y p.1 q.1 * c ^ (-blockU X Y p.2 q.2) =
          c ^ (-(blockU X Y p.2 q.2 - blockV X Y p.1 q.1)) := by
        rw [← Real.rpow_add hc]; congr 1; ring
      have h2 : c ^ (-blockV X Y p.1 q.1) * c ^ blockU X Y p.2 q.2 =
          c ^ (blockU X Y p.2 q.2 - blockV X Y p.1 q.1) := by
        rw [← Real.rpow_add hc]; congr 1; ring
      have h3 : c ^ blockW X Y q.2 p.1 * c ^ (-blockW X Y p.2 q.1) =
          c ^ (blockW X Y q.2 p.1 - blockW X Y p.2 q.1) := by
        rw [← Real.rpow_add hc, sub_eq_add_neg]
      have h4 : c ^ (-blockW X Y q.2 p.1) * c ^ blockW X Y p.2 q.1 =
          c ^ (-(blockW X Y q.2 p.1 - blockW X Y p.2 q.1)) := by
        rw [← Real.rpow_add hc]; congr 1; ring
      rw [h1, h2, h3, h4]
      ring
    have hD2 := ch_mul_ch_eq hc (diffUVMatrix X Y p q) (diffUVMatrix X Y p q)
    rw [← two_mul, sub_self, ch_zero] at hD2
    have hK2 := ch_mul_ch_eq hc (diffWMatrix X Y p q) (diffWMatrix X Y p q)
    rw [← two_mul, sub_self, ch_zero] at hK2
    have hDK := ch_mul_ch_eq hc (diffUVMatrix X Y p q) (diffWMatrix X Y p q)
    rw [hHpq]
    have hsq : (2 * (ch c (diffUVMatrix X Y p q) + ch c (diffWMatrix X Y p q))) ^ 2 =
        4 * (ch c (diffUVMatrix X Y p q) * ch c (diffUVMatrix X Y p q) +
          ch c (diffWMatrix X Y p q) * ch c (diffWMatrix X Y p q) +
          2 * (ch c (diffUVMatrix X Y p q) * ch c (diffWMatrix X Y p q))) := by ring
    rw [hsq, hD2, hK2, hDK, Matrix.add_apply, Matrix.sub_apply]
    ring
  have hmul2 : ∀ g : ((X ⊕ Y) × (Y ⊕ X)) → ((X ⊕ Y) × (Y ⊕ X)) → ℝ,
      (∑ p, ∑ q, 2 * g p q) = 2 * ∑ p, ∑ q, g p q := fun _ ↦ by
    simp only [← Finset.mul_sum]
  simp only [entrywiseFrobNormSq_def, entrywiseOneNorm_def, Matrix.of_apply, Finset.mul_sum,
    abs_of_nonneg (ch_nonneg hc _)]
  simp_rw [hH_entry]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_idx]
  rw [hmul2, hmul2]
  ring

/-- Upper bound $\frac{1}{4}\|\mathbf{H}\|_2^2 \le p_{\max}(\mathrm{ch}_c(2d_{\max}) - 2) +
16(n + m)^4$. -/
theorem entrywiseFrobNormSq_relaxHessian_le {X Y : Type*} [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {c : ℝ} (hc : 0 < c)
    (hdmax : 0 < maxDiam X Y) :
    (1 / 4) * entrywiseFrobNormSq (relaxHessian X Y c) ≤
      nonconvCoeff X Y * (ch c (2 * maxDiam X Y) - 2) +
        16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) := by
  let N : ℝ := Fintype.card (X ⊕ Y)
  have hcard_swap : (Fintype.card (Y ⊕ X) : ℝ) = N := by
    simp only [N, Fintype.card_sum, Nat.cast_add]; ring
  have hcard_idx : (Fintype.card ((X ⊕ Y) × (Y ⊕ X)) : ℝ) = N ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, hcard_swap]; ring
  let D := diffUVMatrix X Y
  let K := diffWMatrix X Y
  have hD_frob : entrywiseFrobNormSq D =
      2 * (N ^ 2 * entrywiseFrobNormSq (blockW X Y) - (entrywiseOneNorm (blockW X Y)) ^ 2) :=
    frobNormSq_diffUVMatrix X Y
  have hK_frob : entrywiseFrobNormSq K =
      2 * (N ^ 2 * entrywiseFrobNormSq (blockW X Y) - (entrywiseOneNorm (blockW X Y)) ^ 2) :=
    frobNormSq_diffWMatrix X Y
  have hDK_inner : frobInner D K = 0 := frobInner_diffUVMatrix_diffWMatrix X Y
  have hD_plus_K_frob : entrywiseFrobNormSq (D + K) =
      4 * (N ^ 2 * entrywiseFrobNormSq (blockW X Y) - (entrywiseOneNorm (blockW X Y)) ^ 2) := by
    have hexp : entrywiseFrobNormSq (D + K) =
        entrywiseFrobNormSq D + 2 * frobInner D K + entrywiseFrobNormSq K := by
      simp only [entrywiseFrobNormSq_def, frobInner_def, Matrix.add_apply]
      have h : ∀ p q, (D p q + K p q) ^ 2 = D p q ^ 2 + 2 * (D p q * K p q) + K p q ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [h, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexp, hD_frob, hK_frob, hDK_inner]
    ring
  have hD_sub_K_frob : entrywiseFrobNormSq (D - K) =
      4 * (N ^ 2 * entrywiseFrobNormSq (blockW X Y) - (entrywiseOneNorm (blockW X Y)) ^ 2) := by
    rw [entrywiseFrobNormSq_sub, hD_frob, hK_frob, hDK_inner]
    ring
  have hbD : ∀ p q, |D p q| ≤ maxDiam X Y := fun p q ↦ by
    have hU := blockU_nonneg_and_le_maxDiam (X := X) (Y := Y) p.2 q.2
    have hV := blockV_nonneg_and_le_maxDiam (X := X) (Y := Y) p.1 q.1
    dsimp [D, diffUVMatrix]
    rw [abs_le]
    constructor <;> linarith
  have hbK : ∀ p q, |K p q| ≤ maxDiam X Y := fun p q ↦ by
    have hW1 := blockW_nonneg_and_le_maxDiam (X := X) (Y := Y) q.2 p.1
    have hW2 := blockW_nonneg_and_le_maxDiam (X := X) (Y := Y) p.2 q.1
    dsimp [K, diffWMatrix]
    rw [abs_le]
    constructor <;> linarith
  have h2M : 0 < 2 * maxDiam X Y := by linarith
  have hb1 :
      entrywiseOneNorm (Matrix.of fun p q ↦ ch c (2 * D p q)) ≤
        (Real.sqrt (Fintype.card ((X ⊕ Y) × (Y ⊕ X)) * Fintype.card ((X ⊕ Y) × (Y ⊕ X))) *
          Real.sqrt (entrywiseFrobNormSq (Matrix.of fun p q ↦ 2 * D p q)) /
          (2 * maxDiam X Y) + 1) * (ch c (2 * maxDiam X Y) - 2) +
          2 * (Fintype.card ((X ⊕ Y) × (Y ⊕ X)) * Fintype.card ((X ⊕ Y) × (Y ⊕ X))) := by
    simpa only [Matrix.of_apply] using
      entrywiseOneNorm_ch_le_of_bound hc (Matrix.of fun p q ↦ 2 * D p q) h2M
        (fun p q ↦ by
          simp only [Matrix.of_apply, abs_mul, Nat.abs_ofNat]
          linarith [hbD p q])
  have hb2 :
      entrywiseOneNorm (Matrix.of fun p q ↦ ch c (2 * K p q)) ≤
        (Real.sqrt (Fintype.card ((X ⊕ Y) × (Y ⊕ X)) * Fintype.card ((X ⊕ Y) × (Y ⊕ X))) *
          Real.sqrt (entrywiseFrobNormSq (Matrix.of fun p q ↦ 2 * K p q)) /
          (2 * maxDiam X Y) + 1) * (ch c (2 * maxDiam X Y) - 2) +
          2 * (Fintype.card ((X ⊕ Y) × (Y ⊕ X)) * Fintype.card ((X ⊕ Y) × (Y ⊕ X))) := by
    simpa only [Matrix.of_apply] using
      entrywiseOneNorm_ch_le_of_bound hc (Matrix.of fun p q ↦ 2 * K p q) h2M
        (fun p q ↦ by
          simp only [Matrix.of_apply, abs_mul, Nat.abs_ofNat]
          linarith [hbK p q])
  have hb3 := entrywiseOneNorm_ch_le_of_bound hc (D + K) h2M
    (fun p q ↦ (abs_add_le _ _).trans (by linarith [hbD p q, hbK p q]))
  have hb4 := entrywiseOneNorm_ch_le_of_bound hc (D - K) h2M
    (fun p q ↦ (abs_sub _ _).trans (by linarith [hbD p q, hbK p q]))
  have hfrob_2D : entrywiseFrobNormSq (Matrix.of fun p q ↦ 2 * D p q) =
      4 * entrywiseFrobNormSq D := by
    simp only [entrywiseFrobNormSq_def, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hfrob_2K : entrywiseFrobNormSq (Matrix.of fun p q ↦ 2 * K p q) =
      4 * entrywiseFrobNormSq K := by
    simp only [entrywiseFrobNormSq_def, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfrob_2D] at hb1
  rw [hfrob_2K] at hb2
  simp only [hcard_idx] at hb1 hb2 hb3 hb4
  have hN2_sqrt : Real.sqrt (N ^ 2 * N ^ 2) = N ^ 2 := by
    rw [Real.sqrt_mul_self (sq_nonneg N)]
  rw [hN2_sqrt] at hb1 hb2 hb3 hb4
  let Q := N ^ 2 * entrywiseFrobNormSq (blockW X Y) - (entrywiseOneNorm (blockW X Y)) ^ 2
  have hQ_nonneg : 0 ≤ Q := by
    have : 0 ≤ entrywiseFrobNormSq D := entrywiseFrobNormSq_nonneg D
    rw [hD_frob] at this
    dsimp [Q]
    linarith
  have hsqrt1 : Real.sqrt (4 * entrywiseFrobNormSq D) = 2 * Real.sqrt 2 * Real.sqrt Q := by
    rw [hD_frob, show 4 * (2 * Q) = (2 ^ 2) * (2 * Q) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul zero_le_two]
    ring
  have hsqrt2 : Real.sqrt (4 * entrywiseFrobNormSq K) = 2 * Real.sqrt 2 * Real.sqrt Q := by
    rw [hK_frob, show 4 * (2 * Q) = (2 ^ 2) * (2 * Q) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_mul zero_le_two]
    ring
  have hsqrt3 : Real.sqrt (entrywiseFrobNormSq (D + K)) = 2 * Real.sqrt Q := by
    rw [hD_plus_K_frob, show 4 * Q = (2 ^ 2) * Q by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt4 : Real.sqrt (entrywiseFrobNormSq (D - K)) = 2 * Real.sqrt Q := by
    rw [hD_sub_K_frob, show 4 * Q = (2 ^ 2) * Q by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsqrt1] at hb1
  rw [hsqrt2] at hb2
  rw [hsqrt3] at hb3
  rw [hsqrt4] at hb4
  have hfrac :
      (N ^ 2 * (2 * Real.sqrt 2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) +
        (N ^ 2 * (2 * Real.sqrt 2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) +
        2 * (N ^ 2 * (2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) +
        2 * (N ^ 2 * (2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) =
      nonconvCoeff X Y := by
    rw [nonconvCoeff_def]
    dsimp [N, Q]
    field_simp [hdmax.ne']
    ring
  have hconst : 2 * (N ^ 2 * N ^ 2) + 2 * (N ^ 2 * N ^ 2) +
      2 * (2 * (N ^ 2 * N ^ 2)) + 2 * (2 * (N ^ 2 * N ^ 2)) + 4 * N ^ 4 =
      16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) := by
    dsimp [N]; ring
  rw [frobNormSq_relaxHessian_eq_sum_ch X Y hc]
  calc entrywiseOneNorm (Matrix.of fun p q ↦ ch c (2 * D p q)) +
        entrywiseOneNorm (Matrix.of fun p q ↦ ch c (2 * K p q)) +
        2 * entrywiseOneNorm (Matrix.of fun p q ↦ ch c ((D + K) p q)) +
        2 * entrywiseOneNorm (Matrix.of fun p q ↦ ch c ((D - K) p q)) +
        4 * N ^ 4
      ≤ ((N ^ 2 * (2 * Real.sqrt 2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) *
          (ch c (2 * maxDiam X Y) - 2) + 2 * (N ^ 2 * N ^ 2)) +
        ((N ^ 2 * (2 * Real.sqrt 2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) *
          (ch c (2 * maxDiam X Y) - 2) + 2 * (N ^ 2 * N ^ 2)) +
        2 * ((N ^ 2 * (2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) *
          (ch c (2 * maxDiam X Y) - 2) + 2 * (N ^ 2 * N ^ 2)) +
        2 * ((N ^ 2 * (2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) *
          (ch c (2 * maxDiam X Y) - 2) + 2 * (N ^ 2 * N ^ 2)) + 4 * N ^ 4 := by
          linarith [hb1, hb2, hb3, hb4]
    _ = ((N ^ 2 * (2 * Real.sqrt 2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) +
          (N ^ 2 * (2 * Real.sqrt 2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) +
          2 * (N ^ 2 * (2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1) +
          2 * (N ^ 2 * (2 * Real.sqrt Q) / (2 * maxDiam X Y) + 1)) *
          (ch c (2 * maxDiam X Y) - 2) +
        (2 * (N ^ 2 * N ^ 2) + 2 * (N ^ 2 * N ^ 2) +
          2 * (2 * (N ^ 2 * N ^ 2)) + 2 * (2 * (N ^ 2 * N ^ 2)) + 4 * N ^ 4) := by ring
    _ = nonconvCoeff X Y * (ch c (2 * maxDiam X Y) - 2) +
          16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) := by
          rw [hfrac, hconst]

end SubKroneckerAndCh

/-! ### 2. Theorem 4: Tractable Non-Convexity Bound (`thm:nonconvexity`) -/

section NonconvexityTheorem

private lemma negEigSum_sq_le_four_card_sq_mul_radicand {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hdmax : 0 < maxDiam X Y) {c : ℝ} (hc_pos : 0 < c) :
    (negEigSum X Y c) ^ 2 ≤
      4 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) *
        (16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) +
          (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
          (16 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 4)) *
            (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
            (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2) := by
  let N : ℝ := Fintype.card (X ⊕ Y)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_one : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  let hH := isHermitian_relaxHessian X Y c
  obtain ⟨r₀, hr₀⟩ := exists_eigenvalue_ge_rayleigh (X := X) (Y := Y) hc_pos
  let L : ℝ := 8 / N ^ 2 *
    entrywiseOneNorm (entrywisePow c (blockW X Y)) *
    entrywiseOneNorm (entrywisePow c (-blockW X Y))
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg (by positivity) (entrywiseOneNorm_nonneg _))
      (entrywiseOneNorm_nonneg _)
  have heig_r₀_nonneg : 0 ≤ hH.eigenvalues r₀ := hL_nonneg.trans hr₀
  have hneg_r₀ : max (-(hH.eigenvalues r₀)) 0 = 0 :=
    max_eq_right (neg_nonpos.mpr heig_r₀_nonneg)
  have hneg_erase : negEigSum X Y c =
      ∑ r ∈ Finset.univ.erase r₀, max (-(hH.eigenvalues r)) 0 := by
    rw [negEigSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), hneg_r₀,
      zero_add]
  have hcs :
      (negEigSum X Y c) ^ 2 ≤
        (N ^ 2 - 1) * ∑ r ∈ Finset.univ.erase r₀, (max (-(hH.eigenvalues r)) 0) ^ 2 := by
    rw [hneg_erase]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase r₀)
      (fun _ ↦ (1 : ℝ)) (fun r ↦ max (-(hH.eigenvalues r)) 0)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
      Finset.card_univ, Fintype.card_prod] at h
    have hcard_swap : (Fintype.card (Y ⊕ X) : ℝ) = N := by
      simp only [N, Fintype.card_sum, Nat.cast_add]; ring
    have hcard_sub : ((Fintype.card (X ⊕ Y) * Fintype.card (Y ⊕ X) - 1 : ℕ) : ℝ) = N ^ 2 - 1 := by
      have hpos : 1 ≤ Fintype.card (X ⊕ Y) * Fintype.card (Y ⊕ X) :=
        Nat.mul_pos Fintype.card_pos Fintype.card_pos
      rw [Nat.cast_sub hpos, Nat.cast_mul, hcard_swap, Nat.cast_one]
      dsimp [N]
      ring
    rwa [nsmul_eq_mul, mul_one, hcard_sub] at h
  have hterm_le :
      (∑ r ∈ Finset.univ.erase r₀, (max (-(hH.eigenvalues r)) 0) ^ 2) ≤
        ∑ r ∈ Finset.univ.erase r₀, (hH.eigenvalues r) ^ 2 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rcases le_total 0 (hH.eigenvalues r) with hr | hr
    · rw [max_eq_right (neg_nonpos.mpr hr)]
      simp [sq_nonneg]
    · rw [max_eq_left (neg_nonneg.mpr hr), neg_sq]
  have htail_eq :
      (∑ r ∈ Finset.univ.erase r₀, (hH.eigenvalues r) ^ 2) =
        entrywiseFrobNormSq (relaxHessian X Y c) - (hH.eigenvalues r₀) ^ 2 := by
    have htot := sum_eigenvalues_sq_eq (X := X) (Y := Y) c
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)] at htot
    linarith
  have hfrob_le :
      entrywiseFrobNormSq (relaxHessian X Y c) ≤
        4 * ((c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y +
          16 * N ^ 4) := by
    have h := entrywiseFrobNormSq_relaxHessian_le hc_pos hdmax
    rw [ch_def] at h
    dsimp [N]
    linarith
  have hL_sq_le :
      4 * ((16 / N ^ 4) *
        (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
        (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2) ≤
          (hH.eigenvalues r₀) ^ 2 := by
    have hsq : L ^ 2 ≤ (hH.eigenvalues r₀) ^ 2 :=
      pow_le_pow_left₀ hL_nonneg hr₀ 2
    have hL2 : L ^ 2 = 4 * ((16 / N ^ 4) *
        (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
        (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2) := by
      dsimp [L]
      field_simp [hN_pos.ne']
      ring
    linarith
  let D := 16 * N ^ 4 +
    (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
    (16 / N ^ 4) *
      (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
      (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2
  have htail_nonneg :
      0 ≤ entrywiseFrobNormSq (relaxHessian X Y c) - (hH.eigenvalues r₀) ^ 2 := by
    rw [← htail_eq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN2_sub_nonneg : 0 ≤ N ^ 2 - 1 := by nlinarith
  have h1 : (negEigSum X Y c) ^ 2 ≤
      (N ^ 2 - 1) * (entrywiseFrobNormSq (relaxHessian X Y c) - (hH.eigenvalues r₀) ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hterm_le.trans htail_eq.le) hN2_sub_nonneg)
  have h2 : (N ^ 2 - 1) * (entrywiseFrobNormSq (relaxHessian X Y c) - (hH.eigenvalues r₀) ^ 2) ≤
      N ^ 2 * (4 * D) := by
    have hdiff4 : entrywiseFrobNormSq (relaxHessian X Y c) - (hH.eigenvalues r₀) ^ 2 ≤ 4 * D := by
      dsimp [D]; linarith
    nlinarith [htail_nonneg]
  dsimp [N, D] at h1 h2 ⊢
  linarith

/-- Nonnegativity of the doubled radicand in Theorem 4 (`sections/A_proofs.tex` line 195)
whenever $d_{\max} > 0$ and $c > 0$. -/
theorem thm_nonconvexity_radicand_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hdmax : 0 < maxDiam X Y) {c : ℝ} (hc : 0 < c) :
    0 ≤ 16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) +
      (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
      (16 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 4)) *
        (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
        (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2 := by
  classical
  have hneg_sq := negEigSum_sq_le_four_card_sq_mul_radicand (X := X) (Y := Y) hdmax hc
  have hN_pos : (0 : ℝ) < Fintype.card (X ⊕ Y) := Nat.cast_pos.mpr Fintype.card_pos
  have hN2_pos : 0 < 4 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 2) := by positivity
  nlinarith [sq_nonneg (negEigSum X Y c)]

/-- **Theorem 4 (`thm:nonconvexity`)**: for nonempty finite pseudometric spaces $X, Y$ with
$d_{\max} = \max\{\mathrm{diam}(X), \mathrm{diam}(Y)\} > 0$, $\alpha \in [0, 1/2)$, and $c \ge 1$
satisfying
$$\frac{2\alpha}{\frac{1}{2} - \alpha} = \frac{\sqrt{16(n + m)^4 + \left(c^{2d_{\max}} +
c^{-2d_{\max}} - 2\right) p_{\max} - \frac{16}{(n + m)^4}\|c^{\mathbf{W}}\|_1^2
\|c^{-\mathbf{W}}\|_1^2}}{n + m},$$
the normalized non-convexity measure satisfies $\mathrm{nconv}(\sigma_c) \le \alpha$. -/
theorem nconv_le_of_eq {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hdmax : 0 < maxDiam X Y) {α c : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hc : 1 ≤ c)
    (heq : 2 * α / (1 / 2 - α) =
      Real.sqrt (16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) +
        (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
        (16 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 4)) *
          (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
          (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2) /
        (Fintype.card (X ⊕ Y) : ℝ)) :
    nconv X Y c ≤ α := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  let N : ℝ := Fintype.card (X ⊕ Y)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let D := 16 * N ^ 4 +
    (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
    (16 / N ^ 4) *
      (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
      (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2
  have hneg_sq_le : (negEigSum X Y c) ^ 2 ≤ 4 * N ^ 2 * D :=
    negEigSum_sq_le_four_card_sq_mul_radicand (X := X) (Y := Y) hdmax hc_pos
  have hD_nonneg : 0 ≤ D := thm_nonconvexity_radicand_nonneg (X := X) (Y := Y) hdmax hc_pos
  have hneg_le_sqrt : negEigSum X Y c ≤ 2 * N * Real.sqrt D := by
    have hsq : (negEigSum X Y c) ^ 2 ≤ (2 * N * Real.sqrt D) ^ 2 := by
      calc (negEigSum X Y c) ^ 2
          ≤ 4 * N ^ 2 * D := hneg_sq_le
        _ = (2 * N) ^ 2 * (Real.sqrt D) ^ 2 := by rw [Real.sq_sqrt hD_nonneg]; ring
        _ = (2 * N * Real.sqrt D) ^ 2 := by ring
    have h0 : 0 ≤ negEigSum X Y c := negEigSum_nonneg X Y c
    have h1 : 0 ≤ 2 * N * Real.sqrt D := by positivity
    nlinarith
  have hneg_le_alpha : negEigSum X Y c ≤ 4 * N ^ 2 * (α / (1 / 2 - α)) := by
    have hsqrt_eq : Real.sqrt D / N = 2 * α / (1 / 2 - α) := by
      dsimp [D, N]; exact heq.symm
    have h2N : 2 * N * Real.sqrt D = 4 * N ^ 2 * (α / (1 / 2 - α)) := by
      calc 2 * N * Real.sqrt D
          = 2 * N ^ 2 * (Real.sqrt D / N) := by field_simp [hN_pos.ne']
        _ = 2 * N ^ 2 * (2 * α / (1 / 2 - α)) := by rw [hsqrt_eq]
        _ = 4 * N ^ 2 * (α / (1 / 2 - α)) := by ring
    linarith
  rw [nconv_eq_negEigSum (X := X) (Y := Y) hc_pos]
  have hden_pos : 0 < 2 * negEigSum X Y c + 8 * N ^ 2 := by
    have := negEigSum_nonneg X Y c
    positivity
  have hhalf_pos : 0 < 1 / 2 - α := sub_pos.mpr hα.2
  rw [div_le_iff₀ hden_pos]
  have hmul_half : (1 / 2 - α) * negEigSum X Y c ≤ 4 * N ^ 2 * α := by
    have h := mul_le_mul_of_nonneg_left hneg_le_alpha hhalf_pos.le
    have hrhs : (1 / 2 - α) * (4 * N ^ 2 * (α / (1 / 2 - α))) = 4 * N ^ 2 * α := by
      calc (1 / 2 - α) * (4 * N ^ 2 * (α / (1 / 2 - α)))
          = 4 * N ^ 2 * (((1 / 2 - α) * α) / (1 / 2 - α)) := by ring
        _ = 4 * N ^ 2 * α := by rw [mul_div_cancel_left₀ α hhalf_pos.ne']
    linarith
  dsimp [N] at hmul_half ⊢
  linarith

/-- Joint satisfiability / non-vacuity of Theorem 4 (`nconv_le_of_eq`): for nonempty finite
pseudometric spaces $X, Y$ with $d_{\max} > 0$ and every $c \ge 1$, the doubled radicand from
`sections/A_proofs.tex` line 195 is nonnegative and there exists a unique $\alpha \in [0, 1/2)$
solving the Theorem 4 equation (and hence satisfying $\mathrm{nconv}(\sigma_c) \le \alpha$). -/
theorem exists_alpha_thm_nonconvexity {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hdmax : 0 < maxDiam X Y) {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ 16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) +
      (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
      (16 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 4)) *
        (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
        (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2 ∧
    ∃! α : ℝ, α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      2 * α / (1 / 2 - α) =
        Real.sqrt (16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) +
          (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
          (16 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 4)) *
            (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
            (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2) /
          (Fintype.card (X ⊕ Y) : ℝ) ∧
      nconv X Y c ≤ α := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hD_nonneg := thm_nonconvexity_radicand_nonneg (X := X) (Y := Y) hdmax hc_pos
  let N : ℝ := Fintype.card (X ⊕ Y)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let R : ℝ :=
    Real.sqrt (16 * ((Fintype.card (X ⊕ Y) : ℝ) ^ 4) +
      (c ^ (2 * maxDiam X Y) + c ^ (-(2 * maxDiam X Y)) - 2) * nonconvCoeff X Y -
      (16 / ((Fintype.card (X ⊕ Y) : ℝ) ^ 4)) *
        (entrywiseOneNorm (entrywisePow c (blockW X Y))) ^ 2 *
        (entrywiseOneNorm (entrywisePow c (-blockW X Y))) ^ 2) / N
  have hR_nonneg : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) hN_pos.le
  let α₀ : ℝ := R / (2 * (2 + R))
  have hden_pos : 0 < 2 * (2 + R) := by linarith
  have hα₀_mem : α₀ ∈ Set.Ico (0 : ℝ) (1 / 2) := by
    refine ⟨div_nonneg hR_nonneg hden_pos.le, ?_⟩
    rw [div_lt_div_iff₀ hden_pos zero_lt_two]
    linarith
  have hhalf_pos : 0 < 1 / 2 - α₀ := sub_pos.mpr hα₀_mem.2
  have hα₀_eq : 2 * α₀ / (1 / 2 - α₀) = R := by
    dsimp [α₀]
    have hsub : 1 / 2 - R / (2 * (2 + R)) = 2 / (2 * (2 + R)) := by
      field_simp [hden_pos.ne']
      ring
    rw [hsub]
    field_simp [hden_pos.ne']
  have hα₀_le : nconv X Y c ≤ α₀ := nconv_le_of_eq hdmax hα₀_mem hc hα₀_eq
  refine ⟨hD_nonneg, α₀, ⟨hα₀_mem, hα₀_eq, hα₀_le⟩, ?_⟩
  rintro α ⟨hα_mem, hα_eq, _⟩
  have hhalf_α : 0 < 1 / 2 - α := sub_pos.mpr hα_mem.2
  have h1 : 2 * α = R * (1 / 2 - α) := (div_eq_iff hhalf_α.ne').mp hα_eq
  have h2 : 2 * α₀ = R * (1 / 2 - α₀) := (div_eq_iff hhalf_pos.ne').mp hα₀_eq
  have hdiff : (2 + R) * (α - α₀) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by linarith))

end NonconvexityTheorem

end Papers.arxiv_2307_13660

end
