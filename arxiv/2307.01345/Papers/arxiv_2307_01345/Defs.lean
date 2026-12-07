module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Lajos Lóczi, "Linear multistep
   methods with repeated global Richardson extrapolation", arXiv:2307.01345 (v2),
   https://arxiv.org/abs/2307.01345. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Repeated Global Richardson Extrapolation (RGRE) Definitions and Error Cancellation

Core definitions for repeated global Richardson extrapolation (RGRE) applied to linear multistep
methods (`arXiv:2307.01345v2`, Sections 1–2): the recursive extrapolation operator
$r_n^{[\ell]}(h)$, the closed-form formulas for $\ell = 1, 2, 3$, equivalence with multiple
Richardson extrapolation for $\ell = 2$, and algebraic order acceleration from $p$ to $p + \ell$
given an asymptotic global error expansion.

## Main declarations

- `Papers.arxiv_2307_01345.rgreStep`: single Richardson extrapolation step of order $q$.
- `Papers.arxiv_2307_01345.rgreSeq`: $\ell$-fold repeated global Richardson extrapolation
  sequence $r_n^{[\ell]}(h)$.
- `Papers.arxiv_2307_01345.rgreOne`, `Papers.arxiv_2307_01345.rgreTwo`,
  `Papers.arxiv_2307_01345.rgreThree`: explicit closed-form RGRE formulas for $\ell = 1, 2, 3$.
- `Papers.arxiv_2307_01345.multipleRE_eq_rgreTwo`: identity $r_n^{\mathrm{multiple}}(h) =
  r_n^{[2]}(h)$ (`\label{rem:ismeteltRE}`).
- `Papers.arxiv_2307_01345.rgreWeight`: explicit affine weights of $r_n^{[\ell]}(h)$ across
  dyadic grid levels $j = 0, \dots, \ell$.
- `Papers.arxiv_2307_01345.dyadicGridFamily`,
  `Papers.arxiv_2307_01345.HasAsymptoticErrorExpansion`,
  `Papers.arxiv_2307_01345.rgreSeq_sub_exact_norm_le`: order-$p + \ell$ convergence rate of
  $r_n^{[\ell]}(h)$ from an asymptotic global error expansion (`\label{convergencethm}`, error
  cancellation step).

## Source correspondence

- `FL_ArXiv.tex` (`arXiv:2307.01345v2`):
  - Equations `\eqref{egyszeresRE}`–`\eqref{haromszorosRE}`: `rgreOne`, `rgreTwo`, `rgreThree`,
    `rgreSeq_one`, `rgreSeq_two`, `rgreSeq_three`.
  - Remark `\label{rem:ismeteltRE}`: `multipleRE`, `multipleRE_eq_rgreTwo`.
  - Theorem `\label{convergencethm}` (error-cancellation step): `HasAsymptoticErrorExpansion`,
    `rgreSeq_sub_exact_norm_le`, `rgreOne_sub_exact_norm_le`, `rgreTwo_sub_exact_norm_le`,
    `rgreThree_sub_exact_norm_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_01345

section ExtrapolationDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step of global Richardson extrapolation eliminating an $O(h^q)$ leading error term
between fine-grid value $u_{\mathrm{fine}}$ (step $h/2$) and coarse-grid value
$u_{\mathrm{coarse}}$ (step $h$):
$\frac{2^q u_{\mathrm{fine}} - u_{\mathrm{coarse}}}{2^q - 1}$. -/
noncomputable def rgreStep (q : ℕ) (uFine uCoarse : E) : E :=
  ((2 : ℝ) ^ q - 1)⁻¹ • ((2 : ℝ) ^ q • uFine - uCoarse)

/-- Definitional unfolding of `rgreStep`. -/
lemma rgreStep_def (q : ℕ) (uFine uCoarse : E) :
    rgreStep q uFine uCoarse = ((2 : ℝ) ^ q - 1)⁻¹ • ((2 : ℝ) ^ q • uFine - uCoarse) := by rfl

/-- Repeated global Richardson extrapolation sequence $r_n^{[\ell]}(h)$ of base order $p$
applied $\ell$ times to a dyadic grid family $y_{\mathrm{grid}}\ j\ m \approx y(t_0 + m h / 2^j)$.
For $\ell = 0$, $r_n^{[0]}(h) = y_{\mathrm{grid}}\ 0\ n$; for $\ell + 1$, it extrapolates
$r_{2n}^{[\ell]}(h/2)$ and $r_n^{[\ell]}(h)$ with exponent $p + \ell$. -/
noncomputable def rgreSeq (p : ℕ) : ℕ → (ℕ → ℕ → E) → ℕ → E
  | 0, yGrid, n => yGrid 0 n
  | ℓ + 1, yGrid, n =>
      rgreStep (p + ℓ) (rgreSeq p ℓ (fun j m ↦ yGrid (j + 1) m) (2 * n)) (rgreSeq p ℓ yGrid n)

/-- Zeroth RGRE sequence $r_n^{[0]}(h) = y_n(h)$. -/
@[simp, grind =] lemma rgreSeq_zero (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreSeq p 0 yGrid n = yGrid 0 n := by rfl

/-- Recursive step of `rgreSeq`. -/
@[simp, grind =] lemma rgreSeq_succ (p ℓ : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreSeq p (ℓ + 1) yGrid n =
      rgreStep (p + ℓ) (rgreSeq p ℓ (fun j m ↦ yGrid (j + 1) m) (2 * n))
        (rgreSeq p ℓ yGrid n) := by rfl

/-- Explicit single global Richardson extrapolation formula $r_n^{[1]}(h)$
(`\eqref{egyszeresRE}`). -/
noncomputable def rgreOne (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) : E :=
  ((2 : ℝ) ^ p - 1)⁻¹ • ((2 : ℝ) ^ p • yGrid 1 (2 * n) - yGrid 0 n)

/-- Definitional unfolding of `rgreOne`. -/
lemma rgreOne_def (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreOne p yGrid n = ((2 : ℝ) ^ p - 1)⁻¹ • ((2 : ℝ) ^ p • yGrid 1 (2 * n) - yGrid 0 n) := by rfl

/-- Explicit twice-repeated global Richardson extrapolation formula $r_n^{[2]}(h)$
(`\eqref{ketszeresRE}`). -/
noncomputable def rgreTwo (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) : E :=
  (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1))⁻¹ •
    ((2 : ℝ) ^ (2 * p + 1) • yGrid 2 (4 * n) -
      (3 * (2 : ℝ) ^ p) • yGrid 1 (2 * n) + yGrid 0 n)

/-- Definitional unfolding of `rgreTwo`. -/
lemma rgreTwo_def (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreTwo p yGrid n =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1))⁻¹ •
        ((2 : ℝ) ^ (2 * p + 1) • yGrid 2 (4 * n) -
          (3 * (2 : ℝ) ^ p) • yGrid 1 (2 * n) + yGrid 0 n) := by rfl

/-- Explicit thrice-repeated global Richardson extrapolation formula $r_n^{[3]}(h)$
(`\eqref{haromszorosRE}`). -/
noncomputable def rgreThree (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) : E :=
  (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1) * ((2 : ℝ) ^ (p + 2) - 1))⁻¹ •
    ((2 : ℝ) ^ (3 * p + 3) • yGrid 3 (8 * n) -
      (7 * (2 : ℝ) ^ (2 * p + 1)) • yGrid 2 (4 * n) +
      (7 * (2 : ℝ) ^ p) • yGrid 1 (2 * n) - yGrid 0 n)

/-- Definitional unfolding of `rgreThree`. -/
lemma rgreThree_def (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreThree p yGrid n =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1) * ((2 : ℝ) ^ (p + 2) - 1))⁻¹ •
        ((2 : ℝ) ^ (3 * p + 3) • yGrid 3 (8 * n) -
          (7 * (2 : ℝ) ^ (2 * p + 1)) • yGrid 2 (4 * n) +
          (7 * (2 : ℝ) ^ p) • yGrid 1 (2 * n) - yGrid 0 n) := by rfl

private lemma two_pow_sub_one_ne_zero {q : ℕ} (hq : 1 ≤ q) : (2 : ℝ) ^ q - 1 ≠ 0 := by
  have h1 : (1 : ℝ) < (2 : ℝ) ^ q := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-- Scalar weights $w_{p,\ell,j}$ representing $r_n^{[\ell]}(h)$ as an affine linear combination
$\sum_{j=0}^\ell w_{p,\ell,j} y_{2^j n}(h / 2^j)$. -/
noncomputable def rgreWeight (p : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | ℓ + 1, j =>
      ((2 : ℝ) ^ (p + ℓ) - 1)⁻¹ *
        ((2 : ℝ) ^ (p + ℓ) * (if j = 0 then 0 else rgreWeight p ℓ (j - 1)) -
          (if j ≤ ℓ then rgreWeight p ℓ j else 0))

/-- Base-level weight $w_{p,0,j} = \delta_{j,0}$. -/
@[simp, grind =] lemma rgreWeight_zero (p j : ℕ) :
    rgreWeight p 0 j = if j = 0 then 1 else 0 := by rfl

/-- Recursive step for RGRE scalar weights $w_{p,\ell+1,j}$. -/
@[simp, grind =] lemma rgreWeight_succ (p ℓ j : ℕ) :
    rgreWeight p (ℓ + 1) j =
      ((2 : ℝ) ^ (p + ℓ) - 1)⁻¹ *
        ((2 : ℝ) ^ (p + ℓ) * (if j = 0 then 0 else rgreWeight p ℓ (j - 1)) -
          (if j ≤ ℓ then rgreWeight p ℓ j else 0)) := by rfl

/-- The coarse-grid RGRE weight $w_{p,\ell,0}$ is non-zero for every base order $p \ge 1$ and
repetition count $\ell \in \mathbb{N}$. -/
theorem rgreWeight_zero_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    ∀ ℓ : ℕ, rgreWeight p ℓ 0 ≠ 0
  | 0 => by simp
  | ℓ + 1 => by
      have hd : (2 : ℝ) ^ (p + ℓ) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
      have ih := rgreWeight_zero_ne_zero hp ℓ
      simp only [rgreWeight_succ, ↓reduceIte, Nat.zero_le, mul_zero, zero_sub, mul_neg,
        neg_ne_zero]
      exact mul_ne_zero (inv_ne_zero hd) ih

/-- Expansion of `rgreSeq p ℓ` as a finite weighted sum over dyadic grid levels $j \le \ell$. -/
theorem rgreSeq_eq_sum_rgreWeight (p : ℕ) :
    ∀ ℓ : ℕ, ∀ (yGrid : ℕ → ℕ → E) (n : ℕ),
      rgreSeq p ℓ yGrid n =
        ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j • yGrid j (2 ^ j * n)
  | 0, yGrid, n => by simp [rgreWeight]
  | ℓ + 1, yGrid, n => by
      have ihFine := rgreSeq_eq_sum_rgreWeight p ℓ (fun j m ↦ yGrid (j + 1) m) (2 * n)
      have ihCoarse := rgreSeq_eq_sum_rgreWeight p ℓ yGrid n
      rw [rgreSeq_succ, rgreStep_def, ihFine, ihCoarse]
      have hfine_shift :
          (∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j • yGrid (j + 1) (2 ^ j * (2 * n))) =
          ∑ j ∈ Finset.range (ℓ + 2),
            (if j = 0 then (0 : ℝ) else rgreWeight p ℓ (j - 1)) • yGrid j (2 ^ j * n) := by
        rw [Finset.sum_range_succ'
          (fun j ↦ (if j = 0 then (0 : ℝ) else rgreWeight p ℓ (j - 1)) • yGrid j (2 ^ j * n))]
        simp only [↓reduceIte, zero_smul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2; rw [pow_succ]; ring
      have hcoarse_pad :
          (∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j • yGrid j (2 ^ j * n)) =
          ∑ j ∈ Finset.range (ℓ + 2),
            (if j ≤ ℓ then rgreWeight p ℓ j else 0) • yGrid j (2 ^ j * n) := by
        have hnot : ¬ (ℓ + 1 ≤ ℓ) := by omega
        rw [Finset.sum_range_succ _ (ℓ + 1), ite_eq_right (fun h ↦ absurd h hnot)]
        simp only [zero_smul, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        split_ifs
        rfl
      rw [hfine_shift, hcoarse_pad, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [rgreWeight, sub_smul, mul_smul]

/-- For $\ell = 1$, `rgreSeq p 1` agrees with the explicit formula `rgreOne p`
(`\eqref{egyszeresRE}`). -/
theorem rgreSeq_one (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreSeq p 1 yGrid n = rgreOne p yGrid n := by
  simp [rgreSeq, rgreStep, rgreOne]

private lemma rgreWeight_two_eval {p : ℕ} (hp : 1 ≤ p) :
    rgreWeight p 2 0 = (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1))⁻¹ ∧
    rgreWeight p 2 1 =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1))⁻¹ * (-(3 * (2 : ℝ) ^ p)) ∧
    rgreWeight p 2 2 =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1))⁻¹ * (2 : ℝ) ^ (2 * p + 1) := by
  have hd0 : (2 : ℝ) ^ p - 1 ≠ 0 := two_pow_sub_one_ne_zero hp
  have hd1 : (2 : ℝ) ^ (p + 1) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
  have h10 : rgreWeight p 1 0 = -((2 : ℝ) ^ p - 1)⁻¹ := by simp [rgreWeight]
  have h11 : rgreWeight p 1 1 = ((2 : ℝ) ^ p - 1)⁻¹ * (2 : ℝ) ^ p := by simp [rgreWeight]
  refine ⟨?_, ?_, ?_⟩
  · simp [rgreWeight]
  · have h1 : rgreWeight p 2 1 =
        ((2 : ℝ) ^ (p + 1) - 1)⁻¹ * ((2 : ℝ) ^ (p + 1) * rgreWeight p 1 0 - rgreWeight p 1 1) := by
      simp [rgreWeight]
    rw [h1, h10, h11]; field_simp [hd0, hd1]; rw [pow_succ]; ring
  · have h2 : rgreWeight p 2 2 =
        ((2 : ℝ) ^ (p + 1) - 1)⁻¹ * ((2 : ℝ) ^ (p + 1) * rgreWeight p 1 1) := by
      simp [rgreWeight]
    rw [h2, h11]; field_simp [hd0, hd1]
    rw [show 2 * p + 1 = p + (p + 1) by ring, pow_add]; ring

/-- For $\ell = 2$, `rgreSeq p 2` agrees with the explicit formula `rgreTwo p`
(`\eqref{ketszeresRE}`) for every base order $p \ge 1$. -/
theorem rgreSeq_two {p : ℕ} (hp : 1 ≤ p) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreSeq p 2 yGrid n = rgreTwo p yGrid n := by
  obtain ⟨hw0, hw1, hw2⟩ := rgreWeight_two_eval hp
  rw [rgreSeq_eq_sum_rgreWeight, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hw0, hw1, hw2, rgreTwo_def]
  simp only [pow_zero, one_mul, pow_one, show 2 ^ 2 = 4 by norm_num]
  module

private lemma rgreWeight_three_eval {p : ℕ} (hp : 1 ≤ p) :
    rgreWeight p 3 0 =
      -(((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1) * ((2 : ℝ) ^ (p + 2) - 1))⁻¹ ∧
    rgreWeight p 3 1 =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1) * ((2 : ℝ) ^ (p + 2) - 1))⁻¹ *
        (7 * (2 : ℝ) ^ p) ∧
    rgreWeight p 3 2 =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1) * ((2 : ℝ) ^ (p + 2) - 1))⁻¹ *
        (-(7 * (2 : ℝ) ^ (2 * p + 1))) ∧
    rgreWeight p 3 3 =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ (p + 1) - 1) * ((2 : ℝ) ^ (p + 2) - 1))⁻¹ *
        (2 : ℝ) ^ (3 * p + 3) := by
  have hd0 : (2 : ℝ) ^ p - 1 ≠ 0 := two_pow_sub_one_ne_zero hp
  have hd1 : (2 : ℝ) ^ (p + 1) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
  have hd2 : (2 : ℝ) ^ (p + 2) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
  obtain ⟨hw0, hw1, hw2⟩ := rgreWeight_two_eval hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep : rgreWeight p 3 0 =
        ((2 : ℝ) ^ (p + 2) - 1)⁻¹ * (-rgreWeight p 2 0) := by
      simp [rgreWeight]
    rw [hstep, hw0]; field_simp [hd0, hd1, hd2]
  · have hstep : rgreWeight p 3 1 =
        ((2 : ℝ) ^ (p + 2) - 1)⁻¹ * ((2 : ℝ) ^ (p + 2) * rgreWeight p 2 0 - rgreWeight p 2 1) := by
      simp [rgreWeight]
    rw [hstep, hw0, hw1]
    rw [show p + 2 = (p + 1) + 1 by ring, pow_add]; field_simp [hd0, hd1, hd2]; ring
  · have hstep : rgreWeight p 3 2 =
        ((2 : ℝ) ^ (p + 2) - 1)⁻¹ * ((2 : ℝ) ^ (p + 2) * rgreWeight p 2 1 - rgreWeight p 2 2) := by
      simp [rgreWeight]
    rw [hstep, hw1, hw2]
    rw [show p + 2 = (p + 1) + 1 by ring, show 2 * p + 1 = p + (p + 1) by ring, pow_add, pow_add]
    field_simp [hd0, hd1, hd2]; ring
  · have hstep : rgreWeight p 3 3 =
        ((2 : ℝ) ^ (p + 2) - 1)⁻¹ * ((2 : ℝ) ^ (p + 2) * rgreWeight p 2 2) := by
      simp [rgreWeight]
    rw [hstep, hw2]
    rw [show 3 * p + 3 = (p + 2) + (2 * p + 1) by ring, pow_add]
    field_simp [hd0, hd1, hd2]; ring

/-- For $\ell = 3$, `rgreSeq p 3` agrees with the explicit formula `rgreThree p`
(`\eqref{haromszorosRE}`) for every base order $p \ge 1$. -/
theorem rgreSeq_three {p : ℕ} (hp : 1 ≤ p) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    rgreSeq p 3 yGrid n = rgreThree p yGrid n := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ := rgreWeight_three_eval hp
  rw [rgreSeq_eq_sum_rgreWeight, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hw0, hw1, hw2, hw3, rgreThree_def]
  simp only [pow_zero, one_mul, pow_one, show 2 ^ 2 = 4 by norm_num, show 2 ^ 3 = 8 by norm_num]
  module

/-- Multiple Richardson extrapolation sequence $r_n^{\mathrm{multiple}}(h)$ defined from
$r^{[1]}$ via $\frac{2^{p+1} r_{2n}^{[1]}(h/2) - r_n^{[1]}(h)}{2^{p+1}-1}$
(`\label{rem:ismeteltRE}`). -/
noncomputable def multipleRE (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) : E :=
  ((2 : ℝ) ^ (p + 1) - 1)⁻¹ •
    ((2 : ℝ) ^ (p + 1) • rgreOne p (fun j m ↦ yGrid (j + 1) m) (2 * n) - rgreOne p yGrid n)

/-- Definitional unfolding of `multipleRE`. -/
lemma multipleRE_def (p : ℕ) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    multipleRE p yGrid n = ((2 : ℝ) ^ (p + 1) - 1)⁻¹ •
      ((2 : ℝ) ^ (p + 1) • rgreOne p (fun j m ↦ yGrid (j + 1) m) (2 * n) -
        rgreOne p yGrid n) := by rfl

/-- Remark `\label{rem:ismeteltRE}`: multiple Richardson extrapolation coincides identically
with twice-repeated global Richardson extrapolation $r_n^{[2]}(h)$ for every $p \ge 1$. -/
theorem multipleRE_eq_rgreTwo {p : ℕ} (hp : 1 ≤ p) (yGrid : ℕ → ℕ → E) (n : ℕ) :
    multipleRE p yGrid n = rgreTwo p yGrid n := by
  rw [multipleRE_def, ← rgreSeq_one, ← rgreSeq_one, ← rgreStep_def, ← rgreSeq_succ]
  exact rgreSeq_two hp yGrid n

/-- The RGRE weights sum to $1$: $\sum_{j=0}^\ell w_{p,\ell,j} = 1$. -/
theorem sum_rgreWeight_eq_one {p : ℕ} (hp : 1 ≤ p) :
    ∀ ℓ : ℕ, ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j = 1
  | 0 => by simp [rgreWeight]
  | ℓ + 1 => by
      have ih := sum_rgreWeight_eq_one hp ℓ
      have hd : (2 : ℝ) ^ (p + ℓ) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
      have hnot : ¬ (ℓ + 1 ≤ ℓ) := by omega
      have h1 : (∑ j ∈ Finset.range (ℓ + 2),
          (if j = 0 then (0 : ℝ) else rgreWeight p ℓ (j - 1))) = 1 := by
        rw [Finset.sum_range_succ' (fun j ↦ if j = 0 then (0 : ℝ) else rgreWeight p ℓ (j - 1))]
        simpa using ih
      have h2 : (∑ j ∈ Finset.range (ℓ + 2),
          (if j ≤ ℓ then rgreWeight p ℓ j else 0)) = 1 := by
        rw [Finset.sum_range_succ _ (ℓ + 1), ite_eq_right (fun h ↦ absurd h hnot), add_zero]
        have heq : (∑ j ∈ Finset.range (ℓ + 1), if j ≤ ℓ then rgreWeight p ℓ j else 0) =
            ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          split_ifs
          rfl
        rw [heq, ih]
      simp only [rgreWeight, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2]
      field_simp [hd]

/-- Error-annihilation identity for RGRE weights: for every $r < \ell$,
$\sum_{j=0}^\ell w_{p,\ell,j} (2^{-j})^{p + r} = 0$. -/
theorem sum_rgreWeight_mul_inv_two_pow_eq_zero {p : ℕ} (hp : 1 ≤ p) :
    ∀ ℓ r : ℕ, r < ℓ →
      ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + r) = 0
  | 0, r, hr => absurd hr (Nat.not_lt_zero r)
  | ℓ + 1, r, hr => by
      have hd : (2 : ℝ) ^ (p + ℓ) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
      have hnot : ¬ (ℓ + 1 ≤ ℓ) := by omega
      have hfine : (∑ j ∈ Finset.range (ℓ + 2),
          (if j = 0 then (0 : ℝ) else rgreWeight p ℓ (j - 1)) * ((2 : ℝ) ^ j)⁻¹ ^ (p + r)) =
          ((2 : ℝ) ^ (p + r))⁻¹ *
            ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + r) := by
        rw [Finset.sum_range_succ' (fun j ↦
          (if j = 0 then (0 : ℝ) else rgreWeight p ℓ (j - 1)) * ((2 : ℝ) ^ j)⁻¹ ^ (p + r)),
          Finset.mul_sum]
        simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ, mul_inv, mul_pow, ← inv_pow (2 : ℝ) (p + r)]; ring
      have hcoarse : (∑ j ∈ Finset.range (ℓ + 2),
          (if j ≤ ℓ then rgreWeight p ℓ j else 0) * ((2 : ℝ) ^ j)⁻¹ ^ (p + r)) =
          ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + r) := by
        rw [Finset.sum_range_succ _ (ℓ + 1), ite_eq_right (fun h ↦ absurd h hnot), zero_mul,
          add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        split_ifs
        rfl
      have hstep : (∑ j ∈ Finset.range (ℓ + 2),
          rgreWeight p (ℓ + 1) j * ((2 : ℝ) ^ j)⁻¹ ^ (p + r)) =
          ((2 : ℝ) ^ (p + ℓ) - 1)⁻¹ *
            ((2 : ℝ) ^ (p + ℓ) * ((2 : ℝ) ^ (p + r))⁻¹ - 1) *
            ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + r) := by
        simp only [rgreWeight, sub_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hfine, hcoarse]
        ring
      rw [hstep]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · rw [sum_rgreWeight_mul_inv_two_pow_eq_zero hp ℓ r hlt, mul_zero]
      · have h2 : (2 : ℝ) ^ (p + r) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [mul_inv_cancel₀ h2, sub_self, mul_zero, zero_mul]

/-- Leading error constant `rgreLeadConst p ℓ` bounding $\|r_n^{[\ell]}(h) - y(t^*)\| \le
C_{\mathrm{lead}} \cdot C \cdot h^{p + \ell}$. -/
noncomputable def rgreLeadConst (p ℓ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (ℓ + 1), |rgreWeight p ℓ j| * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ)

/-- Definitional unfolding of `rgreLeadConst`. -/
lemma rgreLeadConst_def (p ℓ : ℕ) :
    rgreLeadConst p ℓ =
      ∑ j ∈ Finset.range (ℓ + 1), |rgreWeight p ℓ j| * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) := by rfl

/-- `rgreLeadConst p ℓ` is non-negative. -/
lemma rgreLeadConst_nonneg (p ℓ : ℕ) : 0 ≤ rgreLeadConst p ℓ := by
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

end ExtrapolationDefs

section DyadicGridFamily

/-- Dyadic grid-family adapter converting a step-size-indexed sequence
$h \mapsto (m \mapsto y_m(h))$ into $(h, j, m) \mapsto y_m(h / 2^j)$ consumed by `rgreSeq`. -/
noncomputable def dyadicGridFamily {E : Type*} (ySeq : ℝ → ℕ → E) (h : ℝ) (j m : ℕ) : E :=
  ySeq (h / (2 : ℝ) ^ j) m

/-- Definitional unfolding of `dyadicGridFamily`. -/
lemma dyadicGridFamily_def {E : Type*} (ySeq : ℝ → ℕ → E) :
    dyadicGridFamily ySeq = fun h j m ↦ ySeq (h / (2 : ℝ) ^ j) m := by rfl

/-- Pointwise evaluation of `dyadicGridFamily`. -/
@[simp, grind =] lemma dyadicGridFamily_apply {E : Type*} (ySeq : ℝ → ℕ → E) (h : ℝ)
    (j m : ℕ) :
    dyadicGridFamily ySeq h j m = ySeq (h / (2 : ℝ) ^ j) m := by rfl

end DyadicGridFamily

section ErrorCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Asymptotic global error expansion of order $p$ up to remainder $O(h^{p + \ell})$ at a fixed
grid point $t^*$: there exist step-size-independent error coefficients $e_0, \dots, e_{\ell-1}
\in E$ and remainder maps such that for every $h \in (0, h_0]$ and $n \in \mathbb{N}$ with
$t_0 + n h = t^*$ and every dyadic level $j \le \ell$,
$y_{2^j n}(h / 2^j) - y_{\mathrm{exact}} = \sum_{r=0}^{\ell-1} (h/2^j)^{p+r} e_r +
(h/2^j)^{p+\ell} E_{\mathrm{rem}}(j, h)$ with $\|E_{\mathrm{rem}}(j, h)\| \le C$. -/
def HasAsymptoticErrorExpansion (p ℓ : ℕ) (yGrid : ℝ → ℕ → ℕ → E) (yExact : E)
    (t₀ tStar h₀ C : ℝ) : Prop :=
  ∃ (e : ℕ → E) (rem : ℕ → ℝ → E),
    ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ n : ℕ, t₀ + (n : ℝ) * h = tStar →
      ∀ j ≤ ℓ,
        yGrid h j (2 ^ j * n) - yExact =
          (∑ r ∈ Finset.range ℓ, ((h / (2 : ℝ) ^ j) ^ (p + r)) • e r) +
            ((h / (2 : ℝ) ^ j) ^ (p + ℓ)) • rem j h ∧
        ‖rem j h‖ ≤ C

/-- Definitional unfolding of `HasAsymptoticErrorExpansion`. -/
lemma hasAsymptoticErrorExpansion_def (p ℓ : ℕ) (yGrid : ℝ → ℕ → ℕ → E) (yExact : E)
    (t₀ tStar h₀ C : ℝ) :
    HasAsymptoticErrorExpansion p ℓ yGrid yExact t₀ tStar h₀ C =
      (∃ (e : ℕ → E) (rem : ℕ → ℝ → E),
        ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ∀ n : ℕ, t₀ + (n : ℝ) * h = tStar →
          ∀ j ≤ ℓ,
            yGrid h j (2 ^ j * n) - yExact =
              (∑ r ∈ Finset.range ℓ, ((h / (2 : ℝ) ^ j) ^ (p + r)) • e r) +
                ((h / (2 : ℝ) ^ j) ^ (p + ℓ)) • rem j h ∧
            ‖rem j h‖ ≤ C) := by rfl

/-- Theorem `\label{convergencethm}` (error-cancellation theorem): given an asymptotic global
error expansion of order $p$ up to remainder $O(h^{p + \ell})$ at $t^*$, the $\ell$-fold RGRE
sequence satisfies $\|r_n^{[\ell]}(h) - y(t^*)\| \le C_{\mathrm{lead}}(p, \ell) \cdot C \cdot
h^{p + \ell}$ for all $h \in (0, h_0]$ and $n \in \mathbb{N}$ with $t_0 + n h = t^*$. -/
theorem rgreSeq_sub_exact_norm_le {p ℓ : ℕ} (hp : 1 ≤ p)
    {yGrid : ℝ → ℕ → ℕ → E} {yExact : E} {t₀ tStar h₀ C : ℝ}
    (hexp : HasAsymptoticErrorExpansion p ℓ yGrid yExact t₀ tStar h₀ C)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) h₀) (n : ℕ) (hn : t₀ + (n : ℝ) * h = tStar) :
    ‖rgreSeq p ℓ (yGrid h) n - yExact‖ ≤ rgreLeadConst p ℓ * C * h ^ (p + ℓ) := by
  rcases hexp with ⟨e, rem, hrem⟩
  have hsum1 := sum_rgreWeight_eq_one hp ℓ
  have hdiff : rgreSeq p ℓ (yGrid h) n - yExact =
      ∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j • (yGrid h j (2 ^ j * n) - yExact) := by
    rw [rgreSeq_eq_sum_rgreWeight]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
  have hcancel : (∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j •
      (∑ r ∈ Finset.range ℓ, ((h / (2 : ℝ) ^ j) ^ (p + r)) • e r)) = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrlt : r < ℓ := Finset.mem_range.mp hr
    have hcoeff : (∑ j ∈ Finset.range (ℓ + 1),
        (rgreWeight p ℓ j * (h / (2 : ℝ) ^ j) ^ (p + r)) • e r) =
        (h ^ (p + r) * ∑ j ∈ Finset.range (ℓ + 1),
          rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + r)) • e r := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, mul_pow]; congr 1; ring
    rw [hcoeff, sum_rgreWeight_mul_inv_two_pow_eq_zero hp ℓ r hrlt, mul_zero, zero_smul]
  have hrem_eq : rgreSeq p ℓ (yGrid h) n - yExact =
      ∑ j ∈ Finset.range (ℓ + 1),
        (rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) * h ^ (p + ℓ)) • rem j h := by
    rw [hdiff]
    have hsub : (∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j • (yGrid h j (2 ^ j * n) - yExact)) =
        (∑ j ∈ Finset.range (ℓ + 1), rgreWeight p ℓ j •
          (∑ r ∈ Finset.range ℓ, ((h / (2 : ℝ) ^ j) ^ (p + r)) • e r)) +
        ∑ j ∈ Finset.range (ℓ + 1),
          rgreWeight p ℓ j • (((h / (2 : ℝ) ^ j) ^ (p + ℓ)) • rem j h) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [(hrem h hh n hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1, smul_add]
    rw [hsub, hcancel, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv, mul_pow]; congr 1; ring
  rw [hrem_eq]
  calc ‖∑ j ∈ Finset.range (ℓ + 1),
          (rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) * h ^ (p + ℓ)) • rem j h‖
      ≤ ∑ j ∈ Finset.range (ℓ + 1),
          ‖(rgreWeight p ℓ j * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) * h ^ (p + ℓ)) • rem j h‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (ℓ + 1),
          (|rgreWeight p ℓ j| * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) * h ^ (p + ℓ)) * C := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h2j_nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) := by positivity
        have hh_nonneg : (0 : ℝ) ≤ h ^ (p + ℓ) := pow_nonneg hh.1.le _
        have hfac_nonneg : 0 ≤ |rgreWeight p ℓ j| * ((2 : ℝ) ^ j)⁻¹ ^ (p + ℓ) * h ^ (p + ℓ) :=
          mul_nonneg (mul_nonneg (abs_nonneg _) h2j_nonneg) hh_nonneg
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg h2j_nonneg, abs_of_nonneg hh_nonneg]
        exact mul_le_mul_of_nonneg_left (hrem h hh n hn j hjle).2 hfac_nonneg
    _ = rgreLeadConst p ℓ * C * h ^ (p + ℓ) := by
        rw [rgreLeadConst, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Specialization of `rgreSeq_sub_exact_norm_le` to $\ell = 1$:
$r_n^{[1]}(h) - y(t^*) = O(h^{p+1})$ (`\label{convergencethm}`). -/
theorem rgreOne_sub_exact_norm_le {p : ℕ} (hp : 1 ≤ p)
    {yGrid : ℝ → ℕ → ℕ → E} {yExact : E} {t₀ tStar h₀ C : ℝ}
    (hexp : HasAsymptoticErrorExpansion p 1 yGrid yExact t₀ tStar h₀ C)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) h₀) (n : ℕ) (hn : t₀ + (n : ℝ) * h = tStar) :
    ‖rgreOne p (yGrid h) n - yExact‖ ≤ rgreLeadConst p 1 * C * h ^ (p + 1) := by
  rw [← rgreSeq_one]
  exact rgreSeq_sub_exact_norm_le hp hexp hh n hn

/-- Specialization of `rgreSeq_sub_exact_norm_le` to $\ell = 2$:
$r_n^{[2]}(h) - y(t^*) = O(h^{p+2})$ (`\label{convergencethm}`). -/
theorem rgreTwo_sub_exact_norm_le {p : ℕ} (hp : 1 ≤ p)
    {yGrid : ℝ → ℕ → ℕ → E} {yExact : E} {t₀ tStar h₀ C : ℝ}
    (hexp : HasAsymptoticErrorExpansion p 2 yGrid yExact t₀ tStar h₀ C)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) h₀) (n : ℕ) (hn : t₀ + (n : ℝ) * h = tStar) :
    ‖rgreTwo p (yGrid h) n - yExact‖ ≤ rgreLeadConst p 2 * C * h ^ (p + 2) := by
  rw [← rgreSeq_two hp]
  exact rgreSeq_sub_exact_norm_le hp hexp hh n hn

/-- Specialization of `rgreSeq_sub_exact_norm_le` to $\ell = 3$:
$r_n^{[3]}(h) - y(t^*) = O(h^{p+3})$ (`\label{convergencethm}`). -/
theorem rgreThree_sub_exact_norm_le {p : ℕ} (hp : 1 ≤ p)
    {yGrid : ℝ → ℕ → ℕ → E} {yExact : E} {t₀ tStar h₀ C : ℝ}
    (hexp : HasAsymptoticErrorExpansion p 3 yGrid yExact t₀ tStar h₀ C)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) h₀) (n : ℕ) (hn : t₀ + (n : ℝ) * h = tStar) :
    ‖rgreThree p (yGrid h) n - yExact‖ ≤ rgreLeadConst p 3 * C * h ^ (p + 3) := by
  rw [← rgreSeq_three hp]
  exact rgreSeq_sub_exact_norm_le hp hexp hh n hn

/-- Non-vacuity benchmark for `HasAsymptoticErrorExpansion`: an explicit grid family with
non-vanishing $O(h)$ error term `(h / 2^j)` admits a valid expansion of order $p = 1$, length
$\ell = 1$, canceling the $O(h)$ term under `rgreOne` to $O(h^2)$. -/
theorem hasAsymptoticErrorExpansion_nonvacuous_example :
    let yGrid : ℝ → ℕ → ℕ → ℝ := fun h j m ↦
      1 + ((m : ℝ) * (h / (2 : ℝ) ^ j)) * (h / (2 : ℝ) ^ j) + (h / (2 : ℝ) ^ j) ^ 2
    HasAsymptoticErrorExpansion 1 1 yGrid (1 : ℝ) 0 1 1 1 ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, (0 : ℝ) + (n : ℝ) * h = 1 →
        ‖rgreOne 1 (yGrid h) n - (1 : ℝ)‖ ≤ rgreLeadConst 1 1 * 1 * h ^ 2 := by
  intro yGrid
  have hexp : HasAsymptoticErrorExpansion 1 1 yGrid (1 : ℝ) 0 1 1 1 := by
    refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun h _ n hn j _ ↦ ?_⟩
    have hnh : (n : ℝ) * h = 1 := by linarith
    have h2n : ((2 ^ j * n : ℕ) : ℝ) * (h / (2 : ℝ) ^ j) = 1 := by
      push_cast
      have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2j]
      exact hnh
    refine ⟨?_, by norm_num⟩
    simp only [yGrid, h2n, Finset.sum_range_one, pow_one, add_zero, smul_eq_mul, mul_one]
    ring
  exact ⟨hexp, fun h hh n hn ↦ rgreOne_sub_exact_norm_le le_rfl hexp hh n hn⟩

end ErrorCancellation

end Papers.arxiv_2307_01345
