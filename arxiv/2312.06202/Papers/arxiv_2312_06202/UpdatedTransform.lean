module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitong Wang, Chang Liu, Jun Zhao,
   "Transforms for Multiplicative and Fractional Programming with Broad Applications in Edge
   Computing and Communication Networks", arXiv:2312.06202 (v1),
   https://arxiv.org/abs/2312.06202v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Updated Transform for Non-Negative Multiplicative Programming

This module formalizes Section III ("Updated Transform") and Appendices A and B of Yitong Wang,
Chang Liu, and Jun Zhao, *"Transforms for Multiplicative and Fractional Programming with Broad
Applications in Edge Computing and Communication Networks"* (`arXiv:2312.06202v1`) under standard
Lean axioms. It extends the quadratic decoupling surrogate for multiplicative programming from
strictly positive factors to non-negative factors via an adaptive shift constant `c` and truncated
auxiliary variable `y`.

## Main declarations

- Convexity helpers: `convexOn_sq_of_convexOn_nonneg`, `convexOn_finset_sum`.
- Core definitions: `updatedSurrogate`, `adaptiveConst`, `updatedAux`, `updatedAuxAdaptive`,
  `simplifiedAux`, `updatedSumObj`, `updatedSumSurrogate`, `updatedCompObj`,
  `updatedCompSurrogate`, `IsUpdatedAlgoSeq`.
- Properties (P1)–(P5) and single-product characterization:
  `updatedSurrogate_eq_decoupled`, `updatedAuxAdaptive_add_adaptiveConst_pos`,
  `hasDerivAt_updatedSurrogate_y`, `hasDerivAt_deriv_updatedSurrogate_y`,
  `secondDeriv_updatedSurrogate_y_nonneg`, `convexOn_updatedSurrogate_y`,
  `strictAntiOn_updatedSurrogate_y`, `strictMonoOn_updatedSurrogate_y`,
  `strictMonoOn_updatedSurrogate_y_of_lt`, `isLeast_updatedSurrogate_of_pos`,
  `isLeast_updatedSurrogate_of_eq_zero`, `tendsto_updatedSurrogate_adaptive`,
  `convexOn_updatedSurrogate_x`, `swappedUpdatedSurrogate_eq_mul_of_pos`.
- Multiple-product and composite sum-of-functions-of-products transform:
  `updatedCompObj_le_updatedCompSurrogate`, `convexOn_updatedCompSurrogate_x`,
  `exists_isMinOn_updatedCompSurrogate_iff_of_pos`, `isMinOn_updatedCompObj_iff_of_pos`,
  `fderiv_updatedCompSurrogate_eq_of_pos`, `isKKTPoint_updatedCompSurrogate_iff_of_pos`,
  `tendsto_updatedCompSurrogate_adaptive`, `updatedCompSurrogate_algoSeq_antitone`.
- Statement discrepancy counterexamples and intended-domain witnesses:
  `exists_simplifiedAux_gt_min_updatedSurrogate`,
  `exists_boundary_zero_not_isMinOn_updatedSurrogate`,
  `exists_updatedAlgoSeq_witness_fin2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.06202v1`):

- Properties (P1)–(P5) (lines 505–513, 564–576): `updatedSurrogate_eq_decoupled`,
  `isLeast_updatedSurrogate_of_pos`, `isLeast_updatedSurrogate_of_eq_zero`,
  `secondDeriv_updatedSurrogate_y_nonneg`, `convexOn_updatedSurrogate_y`,
  `updatedAuxAdaptive_add_adaptiveConst_pos`.
- Theorem 3 (`\label{updatedtransformtheory}`, lines 522–550, including Footnote 2 on
  line 523) and Appendix A (`\label{proofA}`, lines 1215–1270): `updatedSurrogate`,
  `adaptiveConst`, `updatedAux`, `updatedAuxAdaptive`, `strictAntiOn_updatedSurrogate_y`,
  `strictMonoOn_updatedSurrogate_y`, `strictMonoOn_updatedSurrogate_y_of_lt`,
  `updatedSurrogate_updatedAux_le`, `swappedUpdatedSurrogate_eq_mul_of_pos`.
- Corollary 3 (`Simplified Transform`, lines 554–560): `simplifiedAux`,
  `mul_le_updatedSurrogate`, `tendsto_updatedSurrogate_simplifiedAux`,
  `exists_simplifiedAux_gt_min_updatedSurrogate`.
- Multiple-product MP (`\label{MTP}`, lines 593–615), Corollary 4 (`\label{CO4}`, lines
  618–634), and Appendix B (`\label{proofB}`,
  lines 1277–1289): `updatedSumObj`, `updatedSumSurrogate`, `updatedCompObj`,
  `updatedCompSurrogate`, `exists_isMinOn_updatedCompSurrogate_iff_of_pos`,
  `isMinOn_updatedCompObj_iff_of_pos`, `tendsto_updatedCompSurrogate_adaptive`,
  `exists_boundary_zero_not_isMinOn_updatedSurrogate`.
- Algorithm 2 (`\label{algorithm1}`, lines 658–682): `IsUpdatedAlgoSeq`,
  `updatedCompSurrogate_algoSeq_antitone`, `updatedCompObj_algoSeq_antitone_of_pos`,
  `isKKTPoint_updatedCompSurrogate_iff_of_pos`.

## Formalization Notes

1. In Corollary 3 (`Simplified Transform`, lines 554–560), for a fixed positive constant `c > 0`,
   evaluating `F_update(x, y)` at `y = B(x) / (2 A(x))` yields a strict upper bound rather than
   `A(x) B(x)` or `min_{y ≥ 0} F_update(x, y)` (`exists_simplifiedAux_gt_min_updatedSurrogate`);
   exact recovery holds at `c = 0` (`updatedSurrogate_simplifiedAux_zero`) and asymptotically as
   `c → 0⁺` (`tendsto_updatedSurrogate_simplifiedAux`), while for fixed `c > 0` the exact
   minimizer over `y ≥ 0` is `updatedAux A B c x` (`updatedSurrogate_updatedAux_le`).
2. In Corollary 4 (`\label{CO4_1}`, lines 618–634) and Appendix B (`\label{proofB}`,
   lines 1277–1289), when `B_k(x) = 0` occurs at a global minimizer on the feasible set and `c_1`
   is a fixed positive constant, `min_{y_k ≥ 0} F_update,k(x, y_k) = A_k(x)^2 c_1 > 0` shifts the
   surrogate value away from `A_k(x) B_k(x) = 0` and can change the global minimizer
   (`exists_boundary_zero_not_isMinOn_updatedSurrogate`). Exact minimizer equivalence holds on the
   positive locus `B_k(x) > 0` (`exists_isMinOn_updatedCompSurrogate_iff_of_pos`), and on the full
   non-negative domain `B_k(x) ≥ 0` the adaptive surrogate converges to the original objective as
   `c₁ → 0⁺` (`tendsto_updatedCompSurrogate_adaptive`).
-/

public section

namespace Papers.arxiv_2312_06202

open Set Filter Optimization
open scoped Topology BigOperators

section ConvexityHelpers

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- If `f` is convex and non-negative on `X`, then `x ↦ (f x) ^ 2` is convex on `X`. -/
theorem convexOn_sq_of_convexOn_nonneg {X : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ X f) (hf0 : ∀ x ∈ X, 0 ≤ f x) :
    ConvexOn ℝ X (fun x ↦ (f x) ^ 2) := by
  refine ⟨hf.1, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb0 : 0 ≤ f (a • x₁ + b • x₂) := hf0 _ (hf.1 hx₁ hx₂ ha hb hab)
  have hcomb : f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ := hf.2 hx₁ hx₂ ha hb hab
  have hsq1 : (f (a • x₁ + b • x₂)) ^ 2 ≤ (a * f x₁ + b * f x₂) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg hcomb0, abs_of_nonneg (hcomb0.trans hcomb)]
      exact hcomb)
  have hsq2 : (a * f x₁ + b * f x₂) ^ 2 ≤ a * (f x₁) ^ 2 + b * (f x₂) ^ 2 := by
    rw [← sub_nonneg]
    calc a * (f x₁) ^ 2 + b * (f x₂) ^ 2 - (a * f x₁ + b * f x₂) ^ 2
        = (a + b) * (a * (f x₁) ^ 2 + b * (f x₂) ^ 2) - (a * f x₁ + b * f x₂) ^ 2 := by
          rw [hab, one_mul]
      _ = a * b * (f x₁ - f x₂) ^ 2 := by ring
      _ ≥ 0 := by positivity
  exact hsq1.trans hsq2

/-- Finite sums of functions convex on `X` are convex on `X`. -/
theorem convexOn_finset_sum {ι : Type*} (s : Finset ι) {X : Set E} {f : ι → E → ℝ}
    (hX : Convex ℝ X) (hf : ∀ k ∈ s, ConvexOn ℝ X (f k)) :
    ConvexOn ℝ X (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hX
  | @insert a s ha ih =>
    refine ((hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))).congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

end ConvexityHelpers

section CoreDefs

variable {E : Type*}

/-- The shifted quadratic surrogate `A(x)^2 (y + c) + B(x)^2 / (4 (y + c))` for a single product
`A(x) B(x)` with auxiliary variable `y` and shift constant `c`. -/
noncomputable def updatedSurrogate (A B : E → ℝ) (x : E) (y c : ℝ) : ℝ :=
  (A x) ^ 2 * (y + c) + (B x) ^ 2 / (4 * (y + c))

theorem updatedSurrogate_def (A B : E → ℝ) :
    updatedSurrogate A B = fun x y c ↦ (A x) ^ 2 * (y + c) + (B x) ^ 2 / (4 * (y + c)) := by rfl

@[simp, grind =]
theorem updatedSurrogate_apply (A B : E → ℝ) (x : E) (y c : ℝ) :
    updatedSurrogate A B x y c = (A x) ^ 2 * (y + c) + (B x) ^ 2 / (4 * (y + c)) := by rfl

/-- The adaptive shift constant equal to `0` when `B(x) > 0` and `c₁` otherwise. -/
noncomputable def adaptiveConst (B : E → ℝ) (c₁ : ℝ) (x : E) : ℝ :=
  if 0 < B x then 0 else c₁

theorem adaptiveConst_def (B : E → ℝ) (c₁ : ℝ) :
    adaptiveConst B c₁ = fun x ↦ if 0 < B x then 0 else c₁ := by rfl

@[simp, grind =]
theorem adaptiveConst_apply (B : E → ℝ) (c₁ : ℝ) (x : E) :
    adaptiveConst B c₁ x = if 0 < B x then 0 else c₁ := by rfl

/-- The truncated auxiliary variable equal to `B(x) / (2 A(x)) - c` when `c ≤ B(x) / (2 A(x))`
and `0` otherwise. -/
noncomputable def updatedAux (A B : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  if c ≤ B x / (2 * A x) then B x / (2 * A x) - c else 0

theorem updatedAux_def (A B : E → ℝ) (c : ℝ) :
    updatedAux A B c = fun x ↦ if c ≤ B x / (2 * A x) then B x / (2 * A x) - c else 0 := by rfl

@[simp, grind =]
theorem updatedAux_apply (A B : E → ℝ) (c : ℝ) (x : E) :
    updatedAux A B c x = if c ≤ B x / (2 * A x) then B x / (2 * A x) - c else 0 := by rfl

/-- The adaptive auxiliary variable combining `updatedAux` with `adaptiveConst`. -/
noncomputable def updatedAuxAdaptive (A B : E → ℝ) (c₁ : ℝ) (x : E) : ℝ :=
  updatedAux A B (adaptiveConst B c₁ x) x

theorem updatedAuxAdaptive_def (A B : E → ℝ) (c₁ : ℝ) :
    updatedAuxAdaptive A B c₁ = fun x ↦ updatedAux A B (adaptiveConst B c₁ x) x := by rfl

@[simp, grind =]
theorem updatedAuxAdaptive_apply (A B : E → ℝ) (c₁ : ℝ) (x : E) :
    updatedAuxAdaptive A B c₁ x = updatedAux A B (adaptiveConst B c₁ x) x := by rfl

/-- The unshifted auxiliary expression `B(x) / (2 A(x))`. -/
noncomputable def simplifiedAux (A B : E → ℝ) (x : E) : ℝ := B x / (2 * A x)

theorem simplifiedAux_def (A B : E → ℝ) : simplifiedAux A B = fun x ↦ B x / (2 * A x) := by rfl

@[simp, grind =]
theorem simplifiedAux_apply (A B : E → ℝ) (x : E) : simplifiedAux A B x = B x / (2 * A x) := by rfl

/-- Sum-of-products objective `∑ k, A_k(x) B_k(x)`. -/
noncomputable def updatedSumObj {ι : Type*} [Fintype ι] (A B : ι → E → ℝ) (x : E) : ℝ :=
  ∑ k, A k x * B k x

theorem updatedSumObj_def {ι : Type*} [Fintype ι] (A B : ι → E → ℝ) :
    updatedSumObj A B = fun x ↦ ∑ k, A k x * B k x := by rfl

@[simp, grind =]
theorem updatedSumObj_apply {ι : Type*} [Fintype ι] (A B : ι → E → ℝ) (x : E) :
    updatedSumObj A B x = ∑ k, A k x * B k x := by rfl

/-- Sum-of-products updated surrogate `∑ k, updatedSurrogate (A k) (B k) x (y k) (c k)`. -/
noncomputable def updatedSumSurrogate {ι : Type*} [Fintype ι] (A B : ι → E → ℝ) (x : E)
    (y c : ι → ℝ) : ℝ :=
  ∑ k, updatedSurrogate (A k) (B k) x (y k) (c k)

theorem updatedSumSurrogate_def {ι : Type*} [Fintype ι] (A B : ι → E → ℝ) :
    updatedSumSurrogate A B = fun x y c ↦ ∑ k, updatedSurrogate (A k) (B k) x (y k) (c k) := by
  rfl

@[simp, grind =]
theorem updatedSumSurrogate_apply {ι : Type*} [Fintype ι] (A B : ι → E → ℝ) (x : E)
    (y c : ι → ℝ) :
    updatedSumSurrogate A B x y c = ∑ k, updatedSurrogate (A k) (B k) x (y k) (c k) := by rfl

/-- Composite sum-of-functions-of-products objective `∑ k, G_k(A_k(x) B_k(x))`. -/
noncomputable def updatedCompObj {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (A B : ι → E → ℝ)
    (x : E) : ℝ :=
  ∑ k, G k (A k x * B k x)

theorem updatedCompObj_def {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (A B : ι → E → ℝ) :
    updatedCompObj G A B = fun x ↦ ∑ k, G k (A k x * B k x) := by rfl

@[simp, grind =]
theorem updatedCompObj_apply {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (A B : ι → E → ℝ) (x : E) :
    updatedCompObj G A B x = ∑ k, G k (A k x * B k x) := by rfl

/-- Composite updated surrogate objective `∑ k, G_k(updatedSurrogate (A k) (B k) x (y k) (c k))`. -/
noncomputable def updatedCompSurrogate {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (A B : ι → E → ℝ)
    (x : E) (y c : ι → ℝ) : ℝ :=
  ∑ k, G k (updatedSurrogate (A k) (B k) x (y k) (c k))

theorem updatedCompSurrogate_def {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (A B : ι → E → ℝ) :
    updatedCompSurrogate G A B =
      fun x y c ↦ ∑ k, G k (updatedSurrogate (A k) (B k) x (y k) (c k)) := by rfl

@[simp, grind =]
theorem updatedCompSurrogate_apply {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ) (A B : ι → E → ℝ)
    (x : E) (y c : ι → ℝ) :
    updatedCompSurrogate G A B x y c =
      ∑ k, G k (updatedSurrogate (A k) (B k) x (y k) (c k)) := by rfl

end CoreDefs

section AdaptiveCharacterization

variable {E : Type*}

/-- When `B(x) > 0`, the adaptive constant `adaptiveConst B c₁ x` equals `0`. -/
theorem adaptiveConst_eq_zero_of_pos {B : E → ℝ} {c₁ : ℝ} {x : E} (hB : 0 < B x) :
    adaptiveConst B c₁ x = 0 := by
  rw [adaptiveConst_apply]; split_ifs; rfl

/-- When `B(x) ≤ 0`, the adaptive constant `adaptiveConst B c₁ x` equals `c₁`. -/
theorem adaptiveConst_eq_of_nonpos {B : E → ℝ} {c₁ : ℝ} {x : E} (hB : B x ≤ 0) :
    adaptiveConst B c₁ x = c₁ := by
  rw [adaptiveConst_apply]; split_ifs with h <;> [linarith; rfl]

/-- When `B(x) = 0`, the adaptive constant `adaptiveConst B c₁ x` equals `c₁`. -/
theorem adaptiveConst_eq_of_eq_zero {B : E → ℝ} {c₁ : ℝ} {x : E} (hB : B x = 0) :
    adaptiveConst B c₁ x = c₁ :=
  adaptiveConst_eq_of_nonpos hB.le

/-- When `c₁ ≥ 0`, `adaptiveConst B c₁ x` is non-negative everywhere. -/
theorem adaptiveConst_nonneg {B : E → ℝ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (x : E) :
    0 ≤ adaptiveConst B c₁ x := by
  rw [adaptiveConst_apply]; split_ifs <;> [exact le_rfl; exact hc₁]

/-- When `c ≤ B(x) / (2 A(x))`, `updatedAux` equals `B(x) / (2 A(x)) - c`. -/
theorem updatedAux_of_le {A B : E → ℝ} {c : ℝ} {x : E} (h : c ≤ B x / (2 * A x)) :
    updatedAux A B c x = B x / (2 * A x) - c := by
  rw [updatedAux_apply]; split_ifs; rfl

/-- When `B(x) / (2 A(x)) < c`, `updatedAux` truncates to `0`. -/
theorem updatedAux_of_lt {A B : E → ℝ} {c : ℝ} {x : E} (h : B x / (2 * A x) < c) :
    updatedAux A B c x = 0 := by
  rw [updatedAux_apply]; split_ifs with hle <;> [linarith; rfl]

/-- The truncated auxiliary variable `updatedAux` is always non-negative. -/
theorem updatedAux_nonneg (A B : E → ℝ) (c : ℝ) (x : E) : 0 ≤ updatedAux A B c x := by
  rw [updatedAux_apply]; split_ifs with h <;> [exact sub_nonneg.mpr h; exact le_rfl]

/-- When `A(x) > 0` and `B(x) > 0`, `updatedAuxAdaptive A B c₁ x` equals `B(x) / (2 A(x))`. -/
theorem updatedAuxAdaptive_eq_of_pos {A B : E → ℝ} {c₁ : ℝ} {x : E}
    (hA : 0 < A x) (hB : 0 < B x) :
    updatedAuxAdaptive A B c₁ x = B x / (2 * A x) := by
  have hdiv : 0 ≤ B x / (2 * A x) := by positivity
  rw [updatedAuxAdaptive_apply, adaptiveConst_eq_zero_of_pos hB, updatedAux_of_le hdiv, sub_zero]

/-- When `A(x) > 0` and `B(x) > 0`, the effective denominator `y(x) + c(x)` equals
`B(x) / (2 A(x))`. -/
theorem updatedAuxAdaptive_add_adaptiveConst_eq_of_pos {A B : E → ℝ} {c₁ : ℝ} {x : E}
    (hA : 0 < A x) (hB : 0 < B x) :
    updatedAuxAdaptive A B c₁ x + adaptiveConst B c₁ x = B x / (2 * A x) := by
  rw [updatedAuxAdaptive_eq_of_pos hA hB, adaptiveConst_eq_zero_of_pos hB, add_zero]

/-- When `B(x) = 0` and `c₁ ≥ 0`, `updatedAuxAdaptive A B c₁ x` equals `0`. -/
theorem updatedAuxAdaptive_eq_zero_of_eq_zero {A B : E → ℝ} {c₁ : ℝ} {x : E}
    (hB : B x = 0) (hc₁ : 0 ≤ c₁) :
    updatedAuxAdaptive A B c₁ x = 0 := by
  rw [updatedAuxAdaptive_apply, adaptiveConst_eq_of_eq_zero hB, updatedAux_apply, hB, zero_div]
  split_ifs with h <;> [linarith; rfl]

/-- When `B(x) = 0` and `c₁ ≥ 0`, the effective denominator `y(x) + c(x)` equals `c₁`. -/
theorem updatedAuxAdaptive_add_adaptiveConst_eq_of_eq_zero {A B : E → ℝ} {c₁ : ℝ} {x : E}
    (hB : B x = 0) (hc₁ : 0 ≤ c₁) :
    updatedAuxAdaptive A B c₁ x + adaptiveConst B c₁ x = c₁ := by
  rw [updatedAuxAdaptive_eq_zero_of_eq_zero hB hc₁, adaptiveConst_eq_of_eq_zero hB, zero_add]

/-- The adaptive auxiliary variable is always non-negative. -/
theorem updatedAuxAdaptive_nonneg (A B : E → ℝ) (c₁ : ℝ) (x : E) :
    0 ≤ updatedAuxAdaptive A B c₁ x :=
  updatedAux_nonneg A B (adaptiveConst B c₁ x) x

/-- When `A(x) > 0`, `B(x) ≥ 0`, and `c₁ > 0`, the effective denominator
`updatedAuxAdaptive A B c₁ x + adaptiveConst B c₁ x` is strictly positive across the entire
non-negative domain. -/
theorem updatedAuxAdaptive_add_adaptiveConst_pos {A B : E → ℝ} {c₁ : ℝ} {x : E}
    (hA : 0 < A x) (hB : 0 ≤ B x) (hc₁ : 0 < c₁) :
    0 < updatedAuxAdaptive A B c₁ x + adaptiveConst B c₁ x := by
  rcases hB.eq_or_lt with hB0 | hBpos
  · rw [updatedAuxAdaptive_add_adaptiveConst_eq_of_eq_zero hB0.symm hc₁.le]; exact hc₁
  · rw [updatedAuxAdaptive_add_adaptiveConst_eq_of_pos hA hBpos]; positivity

end AdaptiveCharacterization

section SingleProductProperties

variable {E : Type*}

/-- Decoupling identity decomposing `updatedSurrogate` into `A(x)^2 (y + c)` plus
`B(x)^2 (1 / (4 (y + c)))`. -/
theorem updatedSurrogate_eq_decoupled (A B : E → ℝ) (x : E) (y c : ℝ) :
    updatedSurrogate A B x y c =
      (A x) ^ 2 * (y + c) + (B x) ^ 2 * (1 / (4 * (y + c))) := by
  rw [updatedSurrogate_apply, div_eq_mul_one_div]

/-- At `c = 0`, `updatedSurrogate` reduces to `A(x)^2 y + B(x)^2 / (4 y)`. -/
theorem updatedSurrogate_zero_eq (A B : E → ℝ) (x : E) (y : ℝ) :
    updatedSurrogate A B x y 0 = (A x) ^ 2 * y + (B x) ^ 2 / (4 * y) := by
  rw [updatedSurrogate_apply, add_zero]

/-- Square-completion identity for `updatedSurrogate A B x y c - A x * B x` when `y + c ≠ 0`. -/
theorem updatedSurrogate_sub_mul_eq (A B : E → ℝ) (x : E) {y c : ℝ} (hyc : y + c ≠ 0) :
    updatedSurrogate A B x y c - A x * B x =
      (A x * (y + c) - B x / 2) ^ 2 / (y + c) := by
  rw [updatedSurrogate_apply]
  have h4 : 4 * (y + c) ≠ 0 := mul_ne_zero (by norm_num) hyc
  field_simp [hyc, h4]; ring

/-- Whenever `0 < y + c`, `updatedSurrogate A B x y c` upper-bounds `A(x) B(x)`. -/
theorem mul_le_updatedSurrogate (A B : E → ℝ) (x : E) {y c : ℝ} (hyc : 0 < y + c) :
    A x * B x ≤ updatedSurrogate A B x y c := by
  rw [← sub_nonneg, updatedSurrogate_sub_mul_eq A B x hyc.ne']; positivity

/-- When `A(x) > 0` and `0 < y + c`, `updatedSurrogate A B x y c = A x * B x` holds if and only
if `y = B(x) / (2 A(x)) - c`. -/
theorem updatedSurrogate_eq_mul_iff {A B : E → ℝ} {x : E} {y c : ℝ}
    (hA : 0 < A x) (hyc : 0 < y + c) :
    updatedSurrogate A B x y c = A x * B x ↔ y = B x / (2 * A x) - c := by
  rw [← sub_eq_zero, updatedSurrogate_sub_mul_eq A B x hyc.ne', div_eq_zero_iff,
    or_iff_left hyc.ne', sq_eq_zero_iff, sub_eq_zero]
  have h2A : 2 * A x ≠ 0 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_sub_iff_add_eq, eq_div_iff h2A]; linarith
  · have hyc_eq : y + c = B x / (2 * A x) := by linarith
    rw [hyc_eq]; field_simp [hA.ne']

/-- Evaluating `updatedSurrogate` at `y = simplifiedAux A B x` and `c = 0` recovers `A(x) B(x)`
whenever `A(x) ≠ 0` and `B(x) ≠ 0`. -/
theorem updatedSurrogate_simplifiedAux_zero {A B : E → ℝ} {x : E}
    (hA : A x ≠ 0) (hB : B x ≠ 0) :
    updatedSurrogate A B x (simplifiedAux A B x) 0 = A x * B x := by
  rw [updatedSurrogate_apply, simplifiedAux_apply, add_zero]; field_simp [hA, hB]; ring

/-- As `c → 0⁺`, `updatedSurrogate A B x (simplifiedAux A B x) c` converges to `A(x) B(x)` for
`A(x) > 0` and `B(x) ≥ 0`. -/
theorem tendsto_updatedSurrogate_simplifiedAux {A B : E → ℝ} {x : E}
    (hA : 0 < A x) (hB : 0 ≤ B x) :
    Tendsto (fun c ↦ updatedSurrogate A B x (simplifiedAux A B x) c)
      (𝓝[>] 0) (𝓝 (A x * B x)) := by
  rcases hB.eq_or_lt with hB0 | hBpos
  · have heq : (fun c ↦ updatedSurrogate A B x (simplifiedAux A B x) c) =
        fun c ↦ (A x) ^ 2 * c := by
      ext c; rw [updatedSurrogate_apply, simplifiedAux_apply, ← hB0]; ring
    rw [heq, ← hB0, mul_zero]
    have hcont : Continuous (fun c : ℝ ↦ (A x) ^ 2 * c) := continuous_const.mul continuous_id
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  · have hy0 : simplifiedAux A B x + 0 ≠ 0 := by rw [simplifiedAux_apply, add_zero]; positivity
    have hcont : ContinuousAt (fun c : ℝ ↦ updatedSurrogate A B x (simplifiedAux A B x) c) 0 := by
      change ContinuousAt (fun c : ℝ ↦ (A x) ^ 2 * (simplifiedAux A B x + c) +
        (B x) ^ 2 / (4 * (simplifiedAux A B x + c))) 0
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add
        (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
          (mul_ne_zero (by norm_num) hy0))
    rw [← updatedSurrogate_simplifiedAux_zero hA.ne' hBpos.ne']
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Symmetric non-negative `A(x) ≥ 0`, strictly positive `B(x) > 0` formulation obtained by
applying `updatedSurrogate B A`: denominators stay positive for `c₁ > 0` and exact product
recovery holds whenever `A(x) > 0`. -/
theorem swappedUpdatedSurrogate_eq_mul_of_pos {A B : E → ℝ} {c₁ : ℝ} {x : E}
    (hA : 0 ≤ A x) (hB : 0 < B x) (hc₁ : 0 < c₁) :
    0 < updatedAuxAdaptive B A c₁ x + adaptiveConst A c₁ x ∧
      A x * B x ≤ updatedSurrogate B A x (updatedAuxAdaptive B A c₁ x) (adaptiveConst A c₁ x) ∧
      (0 < A x →
        updatedSurrogate B A x (updatedAuxAdaptive B A c₁ x) (adaptiveConst A c₁ x) =
          A x * B x) := by
  have hpos := updatedAuxAdaptive_add_adaptiveConst_pos hB hA hc₁
  refine ⟨hpos, ?_, fun hApos ↦ ?_⟩
  · rw [mul_comm]; exact mul_le_updatedSurrogate B A x hpos
  · rw [updatedAuxAdaptive_eq_of_pos hB hApos, adaptiveConst_eq_zero_of_pos hApos]
    rw [(updatedSurrogate_eq_mul_iff hB (by rw [add_zero]; positivity)).mpr (sub_zero _).symm,
      mul_comm]

/-- First partial derivative of `y ↦ updatedSurrogate A B x y c` when `y + c ≠ 0`. -/
theorem hasDerivAt_updatedSurrogate_y (A B : E → ℝ) (x : E) {y c : ℝ} (hyc : y + c ≠ 0) :
    HasDerivAt (fun y ↦ updatedSurrogate A B x y c)
      ((A x) ^ 2 - (B x) ^ 2 / (4 * (y + c) ^ 2)) y := by
  have h_shift : HasDerivAt (fun z : ℝ ↦ z + c) 1 y := by
    simpa using (hasDerivAt_id y).add_const c
  have h4ne : 4 * (y + c) ≠ 0 := mul_ne_zero (by norm_num) hyc
  have h_inv : HasDerivAt (fun z : ℝ ↦ (4 * (z + c))⁻¹) (-(4 * 1) / (4 * (y + c)) ^ 2) y :=
    (h_shift.const_mul 4).inv h4ne
  have h_rec : HasDerivAt (fun z : ℝ ↦ (B x) ^ 2 / (4 * (z + c)))
      ((B x) ^ 2 * (-(4 * 1) / (4 * (y + c)) ^ 2)) y := by
    simpa only [div_eq_mul_inv] using h_inv.const_mul ((B x) ^ 2)
  have h_sum := HasDerivAt.add (h_shift.const_mul ((A x) ^ 2)) h_rec
  have h_fn : (fun z ↦ updatedSurrogate A B x z c) =
      ((fun z ↦ (A x) ^ 2 * (z + c)) + fun z ↦ (B x) ^ 2 / (4 * (z + c))) := rfl
  have h_val : (A x) ^ 2 * 1 + (B x) ^ 2 * (-(4 * 1) / (4 * (y + c)) ^ 2) =
      (A x) ^ 2 - (B x) ^ 2 / (4 * (y + c) ^ 2) := by field_simp [hyc]; ring
  rw [h_fn, ← h_val]; exact h_sum

/-- Closed form for `deriv (fun y ↦ updatedSurrogate A B x y c) y` when `y + c ≠ 0`. -/
theorem deriv_updatedSurrogate_y (A B : E → ℝ) (x : E) {y c : ℝ} (hyc : y + c ≠ 0) :
    deriv (fun y ↦ updatedSurrogate A B x y c) y =
      (A x) ^ 2 - (B x) ^ 2 / (4 * (y + c) ^ 2) :=
  (hasDerivAt_updatedSurrogate_y A B x hyc).deriv

/-- Second partial derivative of `y ↦ updatedSurrogate A B x y c` when `y + c ≠ 0`. -/
theorem hasDerivAt_deriv_updatedSurrogate_y (A B : E → ℝ) (x : E) {y c : ℝ} (hyc : y + c ≠ 0) :
    HasDerivAt (deriv (fun z ↦ updatedSurrogate A B x z c))
      ((B x) ^ 2 / (2 * (y + c) ^ 3)) y := by
  have h_shift : HasDerivAt (fun z : ℝ ↦ z + c) 1 y := by
    simpa using (hasDerivAt_id y).add_const c
  have h_sq : HasDerivAt (fun z : ℝ ↦ (z + c) ^ 2) (1 * (y + c) + (y + c) * 1) y := by
    have h := h_shift.mul h_shift
    have hfn : ((fun z : ℝ ↦ z + c) * fun z : ℝ ↦ z + c) = fun z : ℝ ↦ (z + c) ^ 2 := by
      ext z; exact (sq (z + c)).symm
    rwa [hfn] at h
  have hden_ne : 4 * (y + c) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hyc)
  have h_inv : HasDerivAt (fun z : ℝ ↦ (4 * (z + c) ^ 2)⁻¹)
      (-(4 * (1 * (y + c) + (y + c) * 1)) / (4 * (y + c) ^ 2) ^ 2) y :=
    (h_sq.const_mul 4).inv hden_ne
  have h_div : HasDerivAt (fun z : ℝ ↦ (B x) ^ 2 / (4 * (z + c) ^ 2))
      ((B x) ^ 2 * (-(4 * (1 * (y + c) + (y + c) * 1)) / (4 * (y + c) ^ 2) ^ 2)) y := by
    simpa only [div_eq_mul_inv] using h_inv.const_mul ((B x) ^ 2)
  have h_sub := HasDerivAt.sub (hasDerivAt_const y ((A x) ^ 2)) h_div
  have h_alg : 0 - (B x) ^ 2 * (-(4 * (1 * (y + c) + (y + c) * 1)) / (4 * (y + c) ^ 2) ^ 2) =
      (B x) ^ 2 / (2 * (y + c) ^ 3) := by field_simp [hyc]; ring
  rw [h_alg] at h_sub
  have h_open : IsOpen {z : ℝ | z + c ≠ 0} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have h_ev : (fun z ↦ (A x) ^ 2 - (B x) ^ 2 / (4 * (z + c) ^ 2)) =ᶠ[𝓝 y]
      deriv (fun z ↦ updatedSurrogate A B x z c) := by
    filter_upwards [h_open.mem_nhds hyc] with z hz
    exact (deriv_updatedSurrogate_y A B x hz).symm
  exact h_sub.congr_of_eventuallyEq h_ev.symm

/-- For `0 < y + c`, the second partial derivative in `y` of `updatedSurrogate` is non-negative. -/
theorem secondDeriv_updatedSurrogate_y_nonneg (A B : E → ℝ) (x : E) {y c : ℝ} (hyc : 0 < y + c) :
    0 ≤ deriv (deriv (fun z ↦ updatedSurrogate A B x z c)) y := by
  rw [(hasDerivAt_deriv_updatedSurrogate_y A B x hyc.ne').deriv]; positivity

/-- For fixed `x` and `c`, `y ↦ updatedSurrogate A B x y c` is convex on `{y : ℝ | 0 < y + c}`. -/
theorem convexOn_updatedSurrogate_y (A B : E → ℝ) (x : E) (c : ℝ) :
    ConvexOn ℝ {y : ℝ | 0 < y + c} (fun y ↦ updatedSurrogate A B x y c) := by
  refine ⟨fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  · simp only [mem_ofPred_eq, smul_eq_mul] at hy₁ hy₂ ⊢
    have h_eq : a * y₁ + b * y₂ + c = a * (y₁ + c) + b * (y₂ + c) := by
      calc a * y₁ + b * y₂ + c = a * y₁ + b * y₂ + (a + b) * c := by rw [hab, one_mul]
        _ = a * (y₁ + c) + b * (y₂ + c) := by ring
    rw [h_eq]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · have := mul_pos ha_pos hy₁; have := mul_nonneg hb hy₂.le; linarith
  · simp only [mem_ofPred_eq, smul_eq_mul, updatedSurrogate_apply] at hy₁ hy₂ ⊢
    set u₁ := y₁ + c; set u₂ := y₂ + c
    have hu : a * y₁ + b * y₂ + c = a * u₁ + b * u₂ := by
      calc a * y₁ + b * y₂ + c = a * y₁ + b * y₂ + (a + b) * c := by rw [hab, one_mul]
        _ = a * u₁ + b * u₂ := by ring
    have hu_pos : 0 < a * u₁ + b * u₂ := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zero_add] at hab; subst hab; linarith
      · have := mul_pos ha_pos hy₁; have := mul_nonneg hb hy₂.le; linarith
    rw [hu, ← sub_nonneg]
    have h_diff :
        a * ((A x) ^ 2 * u₁ + (B x) ^ 2 / (4 * u₁)) +
          b * ((A x) ^ 2 * u₂ + (B x) ^ 2 / (4 * u₂)) -
          ((A x) ^ 2 * (a * u₁ + b * u₂) + (B x) ^ 2 / (4 * (a * u₁ + b * u₂))) =
        (B x) ^ 2 * (a * b * (u₁ - u₂) ^ 2) / (4 * u₁ * u₂ * (a * u₁ + b * u₂)) := by
      have h1 : (a * u₂ + b * u₁) * (a * u₁ + b * u₂) - (a + b) ^ 2 * u₁ * u₂ =
          a * b * (u₁ - u₂) ^ 2 := by ring
      rw [← h1, hab, one_pow, one_mul]
      have h4u₁ : 4 * u₁ ≠ 0 := by positivity
      have h4u₂ : 4 * u₂ ≠ 0 := by positivity
      have h4u : 4 * (a * u₁ + b * u₂) ≠ 0 := by positivity
      field_simp [hy₁.ne', hy₂.ne', hu_pos.ne', h4u₁, h4u₂, h4u]; ring
    rw [h_diff]; positivity

/-- When `c > 0`, `y ↦ updatedSurrogate A B x y c` is convex on `[0, ∞)`. -/
theorem convexOn_updatedSurrogate_y_Ici (A B : E → ℝ) (x : E) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Ici 0) (fun y ↦ updatedSurrogate A B x y c) :=
  (convexOn_updatedSurrogate_y A B x c).subset
    (fun _ hy ↦ add_pos_of_nonneg_of_pos hy hc) (convex_Ici 0)

private lemma updatedSurrogate_sub_updatedSurrogate_y (A B : E → ℝ) (x : E) {y₁ y₂ c : ℝ}
    (hy₁ : y₁ + c ≠ 0) (hy₂ : y₂ + c ≠ 0) :
    updatedSurrogate A B x y₂ c - updatedSurrogate A B x y₁ c =
      (y₂ - y₁) * ((A x) ^ 2 - (B x) ^ 2 / (4 * (y₁ + c) * (y₂ + c))) := by
  rw [updatedSurrogate_apply, updatedSurrogate_apply]
  have h4₁ : 4 * (y₁ + c) ≠ 0 := mul_ne_zero (by norm_num) hy₁
  have h4₂ : 4 * (y₂ + c) ≠ 0 := mul_ne_zero (by norm_num) hy₂
  field_simp [hy₁, hy₂, h4₁, h4₂]; ring

/-- When `A(x) > 0`, `y ↦ updatedSurrogate A B x y c` is strictly decreasing on
`{y : ℝ | 0 < y + c ∧ y ≤ B(x) / (2 A(x)) - c}`. -/
theorem strictAntiOn_updatedSurrogate_y {A B : E → ℝ} {x : E} {c : ℝ} (hA : 0 < A x) :
    StrictAntiOn (fun y ↦ updatedSurrogate A B x y c)
      {y : ℝ | 0 < y + c ∧ y ≤ B x / (2 * A x) - c} := by
  intro y₁ ⟨hy₁c, _⟩ y₂ ⟨hy₂c, hy₂le⟩ hlt
  dsimp only
  rw [← sub_neg, updatedSurrogate_sub_updatedSurrogate_y A B x hy₁c.ne' hy₂c.ne']
  have hy₂c_le : y₂ + c ≤ B x / (2 * A x) := by linarith
  have h2A : 0 < 2 * A x := by positivity
  have h_mul₂ : 2 * A x * (y₂ + c) ≤ B x := (le_div_iff₀' h2A).mp hy₂c_le
  have h_mul₁ : 2 * A x * (y₁ + c) < B x :=
    (mul_lt_mul_of_pos_left (by linarith) h2A).trans_le h_mul₂
  have h2 : 0 < 2 * A x * (y₂ + c) := by positivity
  have h_prod : 4 * (A x) ^ 2 * (y₁ + c) * (y₂ + c) < (B x) ^ 2 := by
    calc 4 * (A x) ^ 2 * (y₁ + c) * (y₂ + c)
        = (2 * A x * (y₁ + c)) * (2 * A x * (y₂ + c)) := by ring
      _ < B x * (2 * A x * (y₂ + c)) := mul_lt_mul_of_pos_right h_mul₁ h2
      _ ≤ B x * B x := mul_le_mul_of_nonneg_left h_mul₂ (h2.le.trans h_mul₂)
      _ = (B x) ^ 2 := (sq (B x)).symm
  have h_div : (A x) ^ 2 < (B x) ^ 2 / (4 * (y₁ + c) * (y₂ + c)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr h_div)

/-- When `A(x) > 0` and `B(x) ≥ 0`, `y ↦ updatedSurrogate A B x y c` is strictly increasing on
`[B(x) / (2 A(x)) - c, ∞)`. -/
theorem strictMonoOn_updatedSurrogate_y {A B : E → ℝ} {x : E} {c : ℝ}
    (hA : 0 < A x) (hB : 0 ≤ B x) :
    StrictMonoOn (fun y ↦ updatedSurrogate A B x y c) (Ici (B x / (2 * A x) - c)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [mem_Ici] at hy₁ hy₂; dsimp only
  have hdiv0 : 0 ≤ B x / (2 * A x) := by positivity
  have hy₁c_nonneg : 0 ≤ y₁ + c := by linarith
  have hy₂c_pos : 0 < y₂ + c := by linarith
  rcases hy₁c_nonneg.eq_or_lt with hy₁_eq | hy₁c_pos
  · have hB0 : B x = 0 := by
      have h3 : B x / (2 * A x) = 0 := by linarith
      exact (div_eq_zero_iff.mp h3).resolve_right (by positivity)
    rw [updatedSurrogate_apply, updatedSurrogate_apply, ← hy₁_eq, hB0]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]; positivity
  · rw [← sub_pos, updatedSurrogate_sub_updatedSurrogate_y A B x hy₁c_pos.ne' hy₂c_pos.ne']
    have h2A : 0 < 2 * A x := by positivity
    have h_mul₁ : B x ≤ 2 * A x * (y₁ + c) := (div_le_iff₀' h2A).mp (by linarith)
    have h_mul₂ : B x < 2 * A x * (y₂ + c) :=
      h_mul₁.trans_lt (mul_lt_mul_of_pos_left (by linarith) h2A)
    have h1 : 0 < 2 * A x * (y₁ + c) := by positivity
    have h_prod : (B x) ^ 2 < 4 * (A x) ^ 2 * (y₁ + c) * (y₂ + c) := by nlinarith
    have h_div : (B x) ^ 2 / (4 * (y₁ + c) * (y₂ + c)) < (A x) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h_div)

/-- When `A(x) > 0`, `B(x) ≥ 0`, and `B(x) / (2 A(x)) < c`, `y ↦ updatedSurrogate A B x y c` is
strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_updatedSurrogate_y_of_lt {A B : E → ℝ} {x : E} {c : ℝ}
    (hA : 0 < A x) (hB : 0 ≤ B x) (hc : B x / (2 * A x) < c) :
    StrictMonoOn (fun y ↦ updatedSurrogate A B x y c) (Ici 0) :=
  (strictMonoOn_updatedSurrogate_y hA hB).mono fun _ hy ↦ by
    simp only [mem_Ici] at hy ⊢; linarith

/-- The truncated auxiliary variable `updatedAux A B c x` minimizes
`y ↦ updatedSurrogate A B x y c` over all `y ≥ 0` satisfying `0 < y + c`. -/
theorem updatedSurrogate_updatedAux_le {A B : E → ℝ} {x : E} {y c : ℝ}
    (hA : 0 < A x) (hB : 0 ≤ B x) (hy : 0 ≤ y) (hyc : 0 < y + c) :
    updatedSurrogate A B x (updatedAux A B c x) c ≤ updatedSurrogate A B x y c := by
  by_cases hle : c ≤ B x / (2 * A x)
  · rw [updatedAux_of_le hle]
    have hdiv : 0 ≤ B x / (2 * A x) := by positivity
    rcases hdiv.eq_or_lt with hdiv0 | hdiv_pos
    · have hy_mem : y ∈ Ici (B x / (2 * A x) - c) := by simp only [mem_Ici]; linarith
      exact (strictMonoOn_updatedSurrogate_y hA hB).monotoneOn
        (show B x / (2 * A x) - c ∈ Ici (B x / (2 * A x) - c) from le_rfl) hy_mem hy_mem
    · rw [(updatedSurrogate_eq_mul_iff hA (by linarith)).mpr rfl]
      exact mul_le_updatedSurrogate A B x hyc
  · push Not at hle; rw [updatedAux_of_lt hle]
    exact (strictMonoOn_updatedSurrogate_y_of_lt hA hB hle).monotoneOn
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy

/-- For `A(x) > 0` and `y > 0`, `updatedSurrogate A B x y 0 = A(x) B(x)` holds if and only if
`y = B(x) / (2 A(x))`. -/
theorem updatedSurrogate_zero_eq_mul_iff_of_pos {A B : E → ℝ} {x : E} {y : ℝ}
    (hA : 0 < A x) (hy : 0 < y) :
    updatedSurrogate A B x y 0 = A x * B x ↔ y = B x / (2 * A x) := by
  simpa using updatedSurrogate_eq_mul_iff (c := 0) hA (by simpa using hy)

/-- When `A(x) > 0` and `B(x) > 0`, `A(x) B(x)` is the least value of
`y ↦ updatedSurrogate A B x y 0` on `(0, ∞)`. -/
theorem isLeast_updatedSurrogate_of_pos {A B : E → ℝ} {x : E}
    (hA : 0 < A x) (hB : 0 < B x) :
    IsLeast ((fun y ↦ updatedSurrogate A B x y 0) '' Ioi 0) (A x * B x) := by
  have hy_pos : 0 < B x / (2 * A x) := by positivity
  refine ⟨⟨B x / (2 * A x), mem_Ioi.mpr hy_pos,
    (updatedSurrogate_zero_eq_mul_iff_of_pos hA hy_pos).mpr rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact mul_le_updatedSurrogate A B x (by simpa using hy)

/-- When `A(x) > 0`, `B(x) = 0`, and `c₁ > 0`, `(A x)^2 * c₁` is the least value of
`y ↦ updatedSurrogate A B x y c₁` on `[0, ∞)`, uniquely attained at `y = 0`. -/
theorem isLeast_updatedSurrogate_of_eq_zero {A B : E → ℝ} {x : E} {c₁ : ℝ}
    (hA : 0 < A x) (hB : B x = 0) (hc₁ : 0 < c₁) :
    IsLeast ((fun y ↦ updatedSurrogate A B x y c₁) '' Ici 0) ((A x) ^ 2 * c₁) ∧
      ∀ y, updatedSurrogate A B x y c₁ = (A x) ^ 2 * c₁ ↔ y = 0 := by
  have h0 : updatedSurrogate A B x 0 c₁ = (A x) ^ 2 * c₁ := by
    rw [updatedSurrogate_apply, hB]; ring
  refine ⟨⟨⟨0, show (0 : ℝ) ∈ Ici 0 from le_rfl, h0⟩, ?_⟩, fun y ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; rw [← h0]
    have hlt : B x / (2 * A x) < c₁ := by rw [hB, zero_div]; exact hc₁
    exact (strictMonoOn_updatedSurrogate_y_of_lt hA hB.ge hlt).monotoneOn
      (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy
  · rw [updatedSurrogate_apply, hB, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
    have hA2 : (A x) ^ 2 ≠ 0 := by positivity
    exact ⟨fun h ↦ by have hyc : y + c₁ = c₁ := mul_left_cancel₀ hA2 h; linarith,
      by rintro rfl; ring⟩

/-- For any `x` with `A(x) > 0` and `B(x) ≥ 0`, the adaptive surrogate value converges to
`A(x) B(x)` as `c₁ → 0⁺`. -/
theorem tendsto_updatedSurrogate_adaptive {A B : E → ℝ} {x : E}
    (hA : 0 < A x) (hB : 0 ≤ B x) :
    Tendsto
      (fun c₁ ↦ updatedSurrogate A B x (updatedAuxAdaptive A B c₁ x) (adaptiveConst B c₁ x))
      (𝓝[>] 0) (𝓝 (A x * B x)) := by
  rcases hB.eq_or_lt with hB0 | hBpos
  · rw [← hB0, mul_zero]
    have h_ev :
        (fun c₁ ↦ updatedSurrogate A B x (updatedAuxAdaptive A B c₁ x) (adaptiveConst B c₁ x))
          =ᶠ[𝓝[>] 0] fun c₁ ↦ (A x) ^ 2 * c₁ := by
      filter_upwards [self_mem_nhdsWithin] with c₁ hc₁
      simp only [mem_Ioi] at hc₁
      rw [updatedAuxAdaptive_eq_zero_of_eq_zero hB0.symm hc₁.le,
        adaptiveConst_eq_of_eq_zero hB0.symm, updatedSurrogate_apply, ← hB0]
      ring
    have hcont : Continuous (fun c₁ : ℝ ↦ (A x) ^ 2 * c₁) := continuous_const.mul continuous_id
    have h_lim : Tendsto (fun c₁ : ℝ ↦ (A x) ^ 2 * c₁) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact h_lim.congr' h_ev.symm
  · have h_ev :
        (fun c₁ ↦ updatedSurrogate A B x (updatedAuxAdaptive A B c₁ x) (adaptiveConst B c₁ x))
          =ᶠ[𝓝[>] 0] fun _ ↦ A x * B x := by
      filter_upwards [self_mem_nhdsWithin] with c₁ _
      rw [updatedAuxAdaptive_eq_of_pos hA hBpos, adaptiveConst_eq_zero_of_pos hBpos]
      exact (updatedSurrogate_zero_eq_mul_iff_of_pos hA (by positivity)).mpr rfl
    exact tendsto_const_nhds.congr' h_ev.symm

/-- For fixed `y` and `c` with `0 < y + c`, if `A` and `B` are non-negative convex functions on
`X`, then `x ↦ updatedSurrogate A B x y c` is convex on `X`. -/
theorem convexOn_updatedSurrogate_x [AddCommMonoid E] [Module ℝ E] {X : Set E} {A B : E → ℝ}
    {y c : ℝ} (hA : ConvexOn ℝ X A) (hA0 : ∀ x ∈ X, 0 ≤ A x)
    (hB : ConvexOn ℝ X B) (hB0 : ∀ x ∈ X, 0 ≤ B x) (hyc : 0 < y + c) :
    ConvexOn ℝ X (fun x ↦ updatedSurrogate A B x y c) := by
  have h1 := (convexOn_sq_of_convexOn_nonneg hA hA0).smul hyc.le
  have h2 := (convexOn_sq_of_convexOn_nonneg hB hB0).smul (by positivity : 0 ≤ (4 * (y + c))⁻¹)
  refine (h1.add h2).congr fun x _ ↦ ?_
  simp only [Pi.add_apply, smul_eq_mul, updatedSurrogate_apply, div_eq_mul_inv]; ring

end SingleProductProperties

section MultipleProductAndComposite

variable {E ι : Type*} [Fintype ι]

/-- Whenever `0 < y k + c k` for all `k`, `updatedSumSurrogate` upper-bounds `updatedSumObj`. -/
theorem updatedSumObj_le_updatedSumSurrogate (A B : ι → E → ℝ) (x : E)
    {y c : ι → ℝ} (hyc : ∀ k, 0 < y k + c k) :
    updatedSumObj A B x ≤ updatedSumSurrogate A B x y c :=
  Finset.sum_le_sum fun k _ ↦ mul_le_updatedSurrogate (A k) (B k) x (hyc k)

/-- When each `G k` is monotone and `0 < y k + c k`, `updatedCompSurrogate` upper-bounds
`updatedCompObj`. -/
theorem updatedCompObj_le_updatedCompSurrogate {G : ι → ℝ → ℝ}
    (A B : ι → E → ℝ) (x : E) {y c : ι → ℝ}
    (hG : ∀ k, Monotone (G k)) (hyc : ∀ k, 0 < y k + c k) :
    updatedCompObj G A B x ≤ updatedCompSurrogate G A B x y c :=
  Finset.sum_le_sum fun k _ ↦ hG k (mul_le_updatedSurrogate (A k) (B k) x (hyc k))

/-- Evaluating `updatedCompSurrogate` at `y k = B k x / (2 * A k x)` and `c = 0` recovers
`updatedCompObj G A B x` whenever `A k x > 0` and `B k x > 0`. -/
theorem updatedCompSurrogate_eq_updatedCompObj_of_pos (G : ι → ℝ → ℝ)
    (A B : ι → E → ℝ) (x : E) (hA : ∀ k, 0 < A k x) (hB : ∀ k, 0 < B k x) :
    updatedCompSurrogate G A B x (fun k ↦ B k x / (2 * A k x)) 0 =
      updatedCompObj G A B x := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hyk : 0 < B k x / (2 * A k x) := by have := hA k; have := hB k; positivity
  rw [Pi.zero_apply, (updatedSurrogate_zero_eq_mul_iff_of_pos (hA k) hyk).mpr rfl]

/-- Joint convexity in `x` of `updatedCompSurrogate G A B x y c` when each `G k` is monotone and
convex, each `A k` and `B k` is non-negative and convex on `X`, and `0 < y k + c k`. -/
theorem convexOn_updatedCompSurrogate_x [AddCommMonoid E] [Module ℝ E] {X : Set E}
    {G : ι → ℝ → ℝ} {A B : ι → E → ℝ} {y c : ι → ℝ}
    (hX : Convex ℝ X) (hG_mono : ∀ k, Monotone (G k)) (hG_conv : ∀ k, ConvexOn ℝ univ (G k))
    (hA : ∀ k, ConvexOn ℝ X (A k)) (hA0 : ∀ k, ∀ x ∈ X, 0 ≤ A k x)
    (hB : ∀ k, ConvexOn ℝ X (B k)) (hB0 : ∀ k, ∀ x ∈ X, 0 ≤ B k x)
    (hyc : ∀ k, 0 < y k + c k) :
    ConvexOn ℝ X (fun x ↦ updatedCompSurrogate G A B x y c) := by
  refine convexOn_finset_sum Finset.univ hX fun k _ ↦
    ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact (hG_mono k ((convexOn_updatedSurrogate_x (hA k) (hA0 k)
    (hB k) (hB0 k) (hyc k)).2 hx₁ hx₂ ha hb hab)).trans ((hG_conv k).2 trivial trivial ha hb hab)

/-- On the positive locus `A_k(x) > 0`, `B_k(x) > 0` with `Monotone (G k)`, `xStar ∈ X` minimizes
`updatedCompObj G A B` on `X` if and only if there exists `yStar > 0` such that `(xStar, yStar)`
minimizes `updatedCompSurrogate G A B · · 0` on `X ×ˢ {y | ∀ k, 0 < y k}`. -/
theorem exists_isMinOn_updatedCompSurrogate_iff_of_pos {X : Set E}
    {G : ι → ℝ → ℝ} {A B : ι → E → ℝ} {xStar : E}
    (hG : ∀ k, Monotone (G k)) (hA : ∀ x ∈ X, ∀ k, 0 < A k x) (hB : ∀ x ∈ X, ∀ k, 0 < B k x)
    (hxStar : xStar ∈ X) :
    (∃ yStar : ι → ℝ, (∀ k, 0 < yStar k) ∧
      IsMinOn (fun p : E × (ι → ℝ) ↦ updatedCompSurrogate G A B p.1 p.2 0)
        (X ×ˢ {y : ι → ℝ | ∀ k, 0 < y k}) (xStar, yStar)) ↔
      IsMinOn (updatedCompObj G A B) X xStar := by
  constructor
  · rintro ⟨yStar, hyStar, hmin⟩ x hx
    have hyx : ∀ k, 0 < B k x / (2 * A k x) := fun k ↦ by
      have := hA x hx k; have := hB x hx k; positivity
    have hlow : updatedCompObj G A B xStar ≤ updatedCompSurrogate G A B xStar yStar 0 :=
      updatedCompObj_le_updatedCompSurrogate A B xStar hG fun k ↦ by simpa using hyStar k
    have hstep := hmin (show (x, fun k ↦ B k x / (2 * A k x)) ∈
      X ×ˢ {y : ι → ℝ | ∀ k, 0 < y k} from ⟨hx, hyx⟩)
    change updatedCompSurrogate G A B xStar yStar 0 ≤
      updatedCompSurrogate G A B x (fun k ↦ B k x / (2 * A k x)) 0 at hstep
    rw [updatedCompSurrogate_eq_updatedCompObj_of_pos G A B x (hA x hx) (hB x hx)] at hstep
    exact hlow.trans hstep
  · intro hmin
    refine ⟨fun k ↦ B k xStar / (2 * A k xStar),
      fun k ↦ by have := hA xStar hxStar k; have := hB xStar hxStar k; positivity, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change updatedCompSurrogate G A B xStar (fun k ↦ B k xStar / (2 * A k xStar)) 0 ≤
      updatedCompSurrogate G A B x y 0
    rw [updatedCompSurrogate_eq_updatedCompObj_of_pos G A B xStar
      (hA xStar hxStar) (hB xStar hxStar)]
    exact (hmin hx).trans
      (updatedCompObj_le_updatedCompSurrogate A B x hG fun k ↦ by simpa using hy k)

/-- Under `StrictMono (G k)` on the positive locus `A_k(x) > 0`, `B_k(x) > 0`, a feasible pair
`(xStar, yStar)` minimizes `updatedCompSurrogate G A B · · 0` if and only if `xStar` minimizes
`updatedCompObj G A B` on `X` and `yStar k = B k xStar / (2 * A k xStar)` for all `k`. -/
theorem isMinOn_updatedCompObj_iff_of_pos {X : Set E}
    {G : ι → ℝ → ℝ} {A B : ι → E → ℝ} {xStar : E} {yStar : ι → ℝ}
    (hG : ∀ k, StrictMono (G k)) (hA : ∀ x ∈ X, ∀ k, 0 < A k x) (hB : ∀ x ∈ X, ∀ k, 0 < B k x)
    (hxStar : xStar ∈ X) (hyStar : ∀ k, 0 < yStar k) :
    IsMinOn (fun p : E × (ι → ℝ) ↦ updatedCompSurrogate G A B p.1 p.2 0)
      (X ×ˢ {y : ι → ℝ | ∀ k, 0 < y k}) (xStar, yStar) ↔
      IsMinOn (updatedCompObj G A B) X xStar ∧ ∀ k, yStar k = B k xStar / (2 * A k xStar) := by
  have hG_mono : ∀ k, Monotone (G k) := fun k ↦ (hG k).monotone
  constructor
  · intro hmin
    have hmin_x : IsMinOn (updatedCompObj G A B) X xStar :=
      (exists_isMinOn_updatedCompSurrogate_iff_of_pos hG_mono hA hB hxStar).mp
        ⟨yStar, hyStar, hmin⟩
    have hyOpt : ∀ k, 0 < B k xStar / (2 * A k xStar) := fun k ↦ by
      have := hA xStar hxStar k; have := hB xStar hxStar k; positivity
    have h_le : updatedCompSurrogate G A B xStar yStar 0 ≤ updatedCompObj G A B xStar := by
      have h1 := hmin (show (xStar, fun k ↦ B k xStar / (2 * A k xStar)) ∈
        X ×ˢ {y : ι → ℝ | ∀ k, 0 < y k} from ⟨hxStar, hyOpt⟩)
      change updatedCompSurrogate G A B xStar yStar 0 ≤
        updatedCompSurrogate G A B xStar (fun k ↦ B k xStar / (2 * A k xStar)) 0 at h1
      rwa [updatedCompSurrogate_eq_updatedCompObj_of_pos G A B xStar
        (hA xStar hxStar) (hB xStar hxStar)] at h1
    have h_term_le : ∀ k ∈ (Finset.univ : Finset ι),
        G k (A k xStar * B k xStar) ≤ G k (updatedSurrogate (A k) (B k) xStar (yStar k) 0) :=
      fun k _ ↦ hG_mono k (mul_le_updatedSurrogate (A k) (B k) xStar (by simpa using hyStar k))
    have h_eq := (Finset.sum_eq_sum_iff_of_le h_term_le).mp
      (le_antisymm (Finset.sum_le_sum h_term_le) h_le)
    refine ⟨hmin_x, fun k ↦ (updatedSurrogate_zero_eq_mul_iff_of_pos (hA xStar hxStar k)
      (hyStar k)).mp ((hG k).injective (h_eq k (Finset.mem_univ k)).symm)⟩
  · rintro ⟨hmin_x, hy_eq⟩ ⟨x, y⟩ ⟨hx, hy⟩
    change updatedCompSurrogate G A B xStar yStar 0 ≤ updatedCompSurrogate G A B x y 0
    rw [funext hy_eq, updatedCompSurrogate_eq_updatedCompObj_of_pos G A B xStar
      (hA xStar hxStar) (hB xStar hxStar)]
    exact (hmin_x hx).trans
      (updatedCompObj_le_updatedCompSurrogate A B x hG_mono fun k ↦ by simpa using hy k)

private lemma hasFDerivAt_updatedSurrogate_eq_of_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℝ} {xStar : E} (hA : 0 < A xStar) (hB : 0 < B xStar)
    (hdA : DifferentiableAt ℝ A xStar) (hdB : DifferentiableAt ℝ B xStar) :
    HasFDerivAt (fun x ↦ updatedSurrogate A B x (B xStar / (2 * A xStar)) 0)
      (A xStar • fderiv ℝ B xStar + B xStar • fderiv ℝ A xStar) xStar := by
  set yStar := B xStar / (2 * A xStar)
  have hA_sq : HasFDerivAt (fun x ↦ (A x) ^ 2) ((2 * A xStar) • fderiv ℝ A xStar) xStar := by
    simpa [pow_one] using hdA.hasFDerivAt.pow 2
  have hB_sq : HasFDerivAt (fun x ↦ (B x) ^ 2) ((2 * B xStar) • fderiv ℝ B xStar) xStar := by
    simpa [pow_one] using hdB.hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun x ↦ (A x) ^ 2 * yStar)
      ((yStar * (2 * A xStar)) • fderiv ℝ A xStar) xStar := by
    simpa [mul_comm, smul_smul] using hA_sq.mul_const yStar
  have h2 : HasFDerivAt (fun x ↦ (B x) ^ 2 / (4 * yStar))
      (((4 * yStar)⁻¹ * (2 * B xStar)) • fderiv ℝ B xStar) xStar := by
    refine ((hB_sq.mul_const (4 * yStar)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ div_eq_mul_inv ((B z) ^ 2) (4 * yStar))).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hfn : (fun x ↦ updatedSurrogate A B x yStar 0) =
      fun x ↦ (A x) ^ 2 * yStar + (B x) ^ 2 / (4 * yStar) := by
    ext x; exact updatedSurrogate_zero_eq A B x yStar
  rw [hfn]
  refine (h1.fun_add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, yStar]
  field_simp [hA.ne', hB.ne']; ring

/-- At `y* k = B_k(x*) / (2 A_k(x*))` and `c = 0`, the Fréchet derivative of
`x ↦ updatedCompSurrogate G A B x y* 0` at `x*` coincides with
`fderiv ℝ (updatedCompObj G A B) x*`. -/
theorem fderiv_updatedCompSurrogate_eq_of_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ι → ℝ → ℝ} {A B : ι → E → ℝ} {xStar : E}
    (hA : ∀ k, 0 < A k xStar) (hB : ∀ k, 0 < B k xStar)
    (hdA : ∀ k, DifferentiableAt ℝ (A k) xStar)
    (hdB : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hdG : ∀ k, DifferentiableAt ℝ (G k) (A k xStar * B k xStar)) :
    fderiv ℝ (fun x ↦ updatedCompSurrogate G A B x (fun k ↦ B k xStar / (2 * A k xStar)) 0)
      xStar = fderiv ℝ (updatedCompObj G A B) xStar := by
  let L : ι → StrongDual ℝ E := fun k ↦
    deriv (G k) (A k xStar * B k xStar) •
      (A k xStar • fderiv ℝ (B k) xStar + B k xStar • fderiv ℝ (A k) xStar)
  have h_surr : HasFDerivAt
      (fun x ↦ updatedCompSurrogate G A B x (fun k ↦ B k xStar / (2 * A k xStar)) 0)
      (∑ k, L k) xStar := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hF := hasFDerivAt_updatedSurrogate_eq_of_pos (hA k) (hB k) (hdA k) (hdB k)
    have hyk : 0 < B k xStar / (2 * A k xStar) := by have := hA k; have := hB k; positivity
    have h_val : updatedSurrogate (A k) (B k) xStar (B k xStar / (2 * A k xStar)) 0 =
        A k xStar * B k xStar :=
      (updatedSurrogate_zero_eq_mul_iff_of_pos (hA k) hyk).mpr rfl
    have hG_d : HasDerivAt (G k) (deriv (G k) (A k xStar * B k xStar))
        (updatedSurrogate (A k) (B k) xStar (B k xStar / (2 * A k xStar)) 0) := by
      rw [h_val]; exact (hdG k).hasDerivAt
    exact hG_d.comp_hasFDerivAt xStar hF
  have h_obj : HasFDerivAt (updatedCompObj G A B) (∑ k, L k) xStar :=
    HasFDerivAt.fun_sum fun k _ ↦
      (hdG k).hasDerivAt.comp_hasFDerivAt xStar ((hdA k).hasFDerivAt.fun_mul (hdB k).hasFDerivAt)
  rw [h_surr.fderiv, h_obj.fderiv]

/-- KKT stationary-point equivalence between the composite updated surrogate at
`y* k = B_k(x*) / (2 A_k(x*))`, `c = 0`, and `updatedCompObj G A B`. -/
theorem isKKTPoint_updatedCompSurrogate_iff_of_pos [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {G : ι → ℝ → ℝ} {A B : ι → E → ℝ} {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ}
    {xStar : E} (μ : ιEq → ℝ) (lam : ιIneq → ℝ)
    (hA : ∀ k, 0 < A k xStar) (hB : ∀ k, 0 < B k xStar)
    (hdA : ∀ k, DifferentiableAt ℝ (A k) xStar)
    (hdB : ∀ k, DifferentiableAt ℝ (B k) xStar)
    (hdG : ∀ k, DifferentiableAt ℝ (G k) (A k xStar * B k xStar)) :
    (NonlinearProgram.mk
      (fun x ↦ updatedCompSurrogate G A B x (fun k ↦ B k xStar / (2 * A k xStar)) 0)
      eqCon ineqCon).IsKKTPoint xStar μ lam ↔
      (NonlinearProgram.mk (updatedCompObj G A B) eqCon ineqCon).IsKKTPoint xStar μ lam := by
  simp only [NonlinearProgram.isKKTPoint_iff, NonlinearProgram.isFeasible_iff,
    fderiv_updatedCompSurrogate_eq_of_pos hA hB hdA hdB hdG]

private lemma tendsto_finset_sum_nhds {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ}
    {l : Filter ℝ} {a : κ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun c ↦ ∑ i ∈ s, f i c) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As `c₁ → 0⁺`, the composite updated surrogate evaluated at the adaptive auxiliary variables
and constants converges pointwise to `updatedCompObj G A B x` across `A_k(x) > 0`, `B_k(x) ≥ 0`. -/
theorem tendsto_updatedCompSurrogate_adaptive {G : ι → ℝ → ℝ}
    {A B : ι → E → ℝ} {x : E} (hA : ∀ k, 0 < A k x) (hB : ∀ k, 0 ≤ B k x)
    (hG : ∀ k, ContinuousAt (G k) (A k x * B k x)) :
    Tendsto
      (fun c₁ ↦ updatedCompSurrogate G A B x
        (fun k ↦ updatedAuxAdaptive (A k) (B k) c₁ x)
        (fun k ↦ adaptiveConst (B k) c₁ x))
      (𝓝[>] 0) (𝓝 (updatedCompObj G A B x)) := by
  rw [updatedCompObj_apply]
  exact tendsto_finset_sum_nhds Finset.univ fun k _ ↦
    (hG k).tendsto.comp (tendsto_updatedSurrogate_adaptive (hA k) (hB k))

/-- Predicate characterizing an alternating block-coordinate descent sequence for the composite
updated surrogate with shift vector `c`. -/
def IsUpdatedAlgoSeq (G : ι → ℝ → ℝ) (A B : ι → E → ℝ) (X : Set E) (c : ι → ℝ)
    (xSeq : ℕ → E) (ySeq : ℕ → ι → ℝ) : Prop :=
  (∀ t, xSeq t ∈ X) ∧
  (∀ t k, ySeq t k = updatedAux (A k) (B k) (c k) (xSeq t)) ∧
  (∀ t, IsMinOn (fun x ↦ updatedCompSurrogate G A B x (ySeq t) c) X (xSeq (t + 1)))

theorem isUpdatedAlgoSeq_def (G : ι → ℝ → ℝ) (A B : ι → E → ℝ) (X : Set E) (c : ι → ℝ)
    (xSeq : ℕ → E) (ySeq : ℕ → ι → ℝ) :
    IsUpdatedAlgoSeq G A B X c xSeq ySeq =
      ((∀ t, xSeq t ∈ X) ∧
        (∀ t k, ySeq t k = updatedAux (A k) (B k) (c k) (xSeq t)) ∧
        (∀ t, IsMinOn (fun x ↦ updatedCompSurrogate G A B x (ySeq t) c) X (xSeq (t + 1)))) := by
  rfl

@[simp, grind =]
theorem isUpdatedAlgoSeq_iff (G : ι → ℝ → ℝ) (A B : ι → E → ℝ) (X : Set E) (c : ι → ℝ)
    (xSeq : ℕ → E) (ySeq : ℕ → ι → ℝ) :
    IsUpdatedAlgoSeq G A B X c xSeq ySeq ↔
      (∀ t, xSeq t ∈ X) ∧
        (∀ t k, ySeq t k = updatedAux (A k) (B k) (c k) (xSeq t)) ∧
        (∀ t, IsMinOn (fun x ↦ updatedCompSurrogate G A B x (ySeq t) c) X (xSeq (t + 1))) := by
  rfl

/-- Monotone non-increasing (`Antitone`) descent of `updatedCompSurrogate` along any
`IsUpdatedAlgoSeq` sequence, covering both `B_k > 0` with `c = 0` and `B_k ≥ 0` with `c > 0`. -/
theorem updatedCompSurrogate_algoSeq_antitone {G : ι → ℝ → ℝ}
    {A B : ι → E → ℝ} {X : Set E} {c : ι → ℝ} {xSeq : ℕ → E} {ySeq : ℕ → ι → ℝ}
    (hSeq : IsUpdatedAlgoSeq G A B X c xSeq ySeq) (hG : ∀ k, Monotone (G k))
    (hA : ∀ x ∈ X, ∀ k, 0 < A k x) (hB : ∀ x ∈ X, ∀ k, 0 ≤ B k x)
    (hBc : ∀ x ∈ X, ∀ k, 0 < B k x ∨ 0 < c k) :
    Antitone (fun t ↦ updatedCompSurrogate G A B (xSeq t) (ySeq t) c) := by
  rcases hSeq with ⟨hx, hy, hmin⟩
  refine antitone_nat_of_succ_le fun t ↦ ?_
  refine (Finset.sum_le_sum fun k _ ↦ hG k ?_).trans (hmin t (hx t))
  rw [hy (t + 1) k]
  have hy_nn : 0 ≤ ySeq t k := by rw [hy t k]; exact updatedAux_nonneg _ _ _ _
  have hyc_pos : 0 < ySeq t k + c k := by
    rw [hy t k]
    by_cases hle : c k ≤ B k (xSeq t) / (2 * A k (xSeq t))
    · rw [updatedAux_of_le hle, sub_add_cancel]
      rcases hBc (xSeq t) (hx t) k with hBp | hcp
      · have := hA (xSeq t) (hx t) k; positivity
      · exact hcp.trans_le hle
    · push Not at hle; rw [updatedAux_of_lt hle, zero_add]
      have : 0 ≤ B k (xSeq t) / (2 * A k (xSeq t)) := by
        have := hA (xSeq t) (hx t) k; have := hB (xSeq t) (hx t) k; positivity
      linarith
  exact updatedSurrogate_updatedAux_le (hA _ (hx (t + 1)) k) (hB _ (hx (t + 1)) k) hy_nn hyc_pos

/-- On the strictly positive locus `B_k(x) > 0` with `c = 0`, `updatedCompObj` is antitone along
any `IsUpdatedAlgoSeq` sequence. -/
theorem updatedCompObj_algoSeq_antitone_of_pos {G : ι → ℝ → ℝ}
    {A B : ι → E → ℝ} {X : Set E} {xSeq : ℕ → E} {ySeq : ℕ → ι → ℝ}
    (hSeq : IsUpdatedAlgoSeq G A B X 0 xSeq ySeq)
    (hG : ∀ k, Monotone (G k)) (hA : ∀ x ∈ X, ∀ k, 0 < A k x) (hB : ∀ x ∈ X, ∀ k, 0 < B k x) :
    Antitone (fun t ↦ updatedCompObj G A B (xSeq t)) := by
  have h_eq : (fun t ↦ updatedCompObj G A B (xSeq t)) =
      fun t ↦ updatedCompSurrogate G A B (xSeq t) (ySeq t) 0 := by
    ext t
    have hy_eq : ySeq t = fun k ↦ B k (xSeq t) / (2 * A k (xSeq t)) := by
      ext k; rw [hSeq.2.1 t k, Pi.zero_apply, updatedAux_of_le, sub_zero]
      have := hA (xSeq t) (hSeq.1 t) k; have := hB (xSeq t) (hSeq.1 t) k; positivity
    rw [hy_eq, updatedCompSurrogate_eq_updatedCompObj_of_pos G A B (xSeq t)
      (hA (xSeq t) (hSeq.1 t)) (hB (xSeq t) (hSeq.1 t))]
  rw [h_eq]
  exact updatedCompSurrogate_algoSeq_antitone hSeq hG hA
    (fun x hx k ↦ (hB x hx k).le) (fun x hx k ↦ Or.inl (hB x hx k))

end MultipleProductAndComposite

section CounterexamplesAndWitnesses

/-- Counterexample showing that for a fixed positive shift `c > 0`, evaluating `updatedSurrogate`
at `y = simplifiedAux A B x` strictly exceeds both `A(x) B(x)` and the minimum over `y ≥ 0`. -/
theorem exists_simplifiedAux_gt_min_updatedSurrogate :
    ∃ (A B : ℝ → ℝ) (x c : ℝ),
      ConvexOn ℝ (Icc (0 : ℝ) 1) A ∧ (∀ z ∈ Icc (0 : ℝ) 1, 0 < A z) ∧
      ConvexOn ℝ (Icc (0 : ℝ) 1) B ∧ (∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ B z) ∧
      x ∈ Icc (0 : ℝ) 1 ∧ 0 < c ∧
      A x * B x < updatedSurrogate A B x (simplifiedAux A B x) c ∧
      updatedSurrogate A B x (updatedAux A B c x) c <
        updatedSurrogate A B x (simplifiedAux A B x) c := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 2, 0, 1, convexOn_const 1 (convex_Icc 0 1), fun _ _ ↦ by norm_num,
    convexOn_const 2 (convex_Icc 0 1), fun _ _ ↦ by norm_num, ⟨le_rfl, zero_le_one⟩, zero_lt_one,
    ?_, ?_⟩ <;> norm_num [updatedSurrogate_apply, simplifiedAux_apply, updatedAux_apply]

/-- Counterexample on `X = [0, 1] ⊆ ℝ` with strictly positive convex `A(x) = 1 + x`, non-negative
convex `B(x) = 1 - x` (whose product `1 - x^2` is strictly concave and vanishes at its unique
global minimizer `x* = 1`), and `G = id`: for every fixed `c₁ > 0`, `x* = 1` fails to minimize the
transformed surrogate under both the adaptive constant rule and a constant shift `c₁`. -/
theorem exists_boundary_zero_not_isMinOn_updatedSurrogate :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (A B : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (G : Fin 1 → ℝ → ℝ) (xStar : EuclideanSpace ℝ (Fin 1)),
      Convex ℝ X ∧ X.Nonempty ∧
      (∀ k, StrictMono (G k)) ∧ (∀ k, ConvexOn ℝ univ (G k)) ∧
      (∀ k, ConvexOn ℝ X (A k)) ∧ (∀ x ∈ X, ∀ k, 0 < A k x) ∧
      (∀ k, ConvexOn ℝ X (B k)) ∧ (∀ x ∈ X, ∀ k, 0 ≤ B k x) ∧
      ¬ ConvexOn ℝ X (updatedCompObj G A B) ∧
      xStar ∈ X ∧ B 0 xStar = 0 ∧ IsMinOn (updatedCompObj G A B) X xStar ∧
      (∀ c₁ > 0, ∀ yStar : Fin 1 → ℝ, (∀ k, 0 ≤ yStar k) →
        ¬ IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) ↦
          updatedCompSurrogate G A B p.1 p.2 (fun k ↦ adaptiveConst (B k) c₁ p.1))
          {p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) |
            p.1 ∈ X ∧ (∀ k, 0 ≤ p.2 k) ∧ (∀ k, 0 < p.2 k + adaptiveConst (B k) c₁ p.1)}
          (xStar, yStar)) ∧
      (∀ c₁ > 0, ∀ yStar : Fin 1 → ℝ, (∀ k, 0 ≤ yStar k) →
        ¬ IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) ↦
          updatedCompSurrogate G A B p.1 p.2 (fun _ ↦ c₁))
          (X ×ˢ {y : Fin 1 → ℝ | ∀ k, 0 ≤ y k}) (xStar, yStar)) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let A : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 1 + x 0
  let B : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 1 - x 0
  let G : Fin 1 → ℝ → ℝ := fun _ t ↦ t
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let xZero : EuclideanSpace ℝ (Fin 1) := 0
  have hX_conv : Convex ℝ X := fun x hx y hy a b ha hb hab ↦ by
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), by
      calc a * x 0 + b * y 0 ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by linarith⟩
  have hxStar_mem : xStar ∈ X := by simp [X, xStar]
  have hxZero_mem : xZero ∈ X := by simp [X, xZero]
  have hA_conv : ∀ k, ConvexOn ℝ X (A k) := fun _ ↦
    ⟨hX_conv, fun x _ y _ a b _ _ hab ↦ by
      simp only [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hB_conv : ∀ k, ConvexOn ℝ X (B k) := fun _ ↦
    ⟨hX_conv, fun x _ y _ a b _ _ hab ↦ by
      simp only [B, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hnot_conv : ¬ ConvexOn ℝ X (updatedCompObj G A B) := by
    intro hconv
    have hmid := hconv.2 hxZero_mem hxStar_mem
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [updatedCompObj_apply, Fin.sum_univ_one, G, A, B, xZero, xStar,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hmid
    norm_num at hmid
  have hmin_true : IsMinOn (updatedCompObj G A B) X xStar := fun x hx ↦ by
    change updatedCompObj G A B xStar ≤ updatedCompObj G A B x
    simp only [updatedCompObj_apply, Fin.sum_univ_one, G, A, B, xStar]
    have hx0 : 0 ≤ x 0 := hx.1; have hx1 : x 0 ≤ 1 := hx.2
    norm_num; nlinarith
  refine ⟨X, A, B, G, xStar, hX_conv, ⟨xStar, hxStar_mem⟩,
    fun _ ↦ strictMono_id, fun _ ↦ convexOn_id convex_univ,
    hA_conv, fun x hx _ ↦ by dsimp [A]; linarith [hx.1],
    hB_conv, fun x hx _ ↦ by dsimp [B]; linarith [hx.2],
    hnot_conv, hxStar_mem, by simp [B, xStar], hmin_true, ?_, ?_⟩
  · intro c₁ hc₁ yStar hyStar hmin
    let t : ℝ := max 0 (1 - c₁)
    let xAlt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
    have ht0 : 0 ≤ t := le_max_left 0 (1 - c₁)
    have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
    have hxAlt : xAlt ∈ X := by simp [X, xAlt, ht0, ht1.le]
    have hB_star : B 0 xStar = 0 := by simp [B, xStar]
    have hB_alt : 0 < B 0 xAlt := by simp [B, xAlt]; linarith
    have hy_pos : 0 < (1 - t) / (2 * (1 + t)) := by positivity
    have hle := hmin (show (xAlt, fun _ ↦ (1 - t) / (2 * (1 + t))) ∈
      {p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) |
        p.1 ∈ X ∧ (∀ k, 0 ≤ p.2 k) ∧ (∀ k, 0 < p.2 k + adaptiveConst (B k) c₁ p.1)} from
      ⟨hxAlt, fun _ ↦ hy_pos.le, fun k ↦ by
        fin_cases k
        rw [adaptiveConst_eq_zero_of_pos hB_alt, add_zero]
        exact hy_pos⟩)
    change updatedCompSurrogate G A B xStar yStar (fun k ↦ adaptiveConst (B k) c₁ xStar) ≤
      updatedCompSurrogate G A B xAlt (fun _ ↦ (1 - t) / (2 * (1 + t)))
        (fun k ↦ adaptiveConst (B k) c₁ xAlt) at hle
    simp only [updatedCompSurrogate_apply, Fin.sum_univ_one, G,
      adaptiveConst_eq_of_eq_zero hB_star, adaptiveConst_eq_zero_of_pos hB_alt] at hle
    have hval_alt : updatedSurrogate (A 0) (B 0) xAlt ((1 - t) / (2 * (1 + t))) 0 =
        (1 + t) * (1 - t) := by
      have hAp : 0 < A 0 xAlt := by simp [A, xAlt]; linarith
      have hiff := (updatedSurrogate_zero_eq_mul_iff_of_pos (B := B 0) hAp hy_pos).mpr
        (by simp [A, B, xAlt])
      simpa [A, B, xAlt] using hiff
    rw [hval_alt, updatedSurrogate_apply, hB_star] at hle
    have hy0 : 0 ≤ yStar 0 := hyStar 0
    have hA_star : A 0 xStar = 2 := by simp [A, xStar]; norm_num
    have hzero_div : (0 : ℝ) ^ 2 / (4 * (yStar 0 + c₁)) = 0 := by simp
    rw [hA_star, hzero_div, add_zero] at hle
    have ht_ge : 1 - c₁ ≤ t := le_max_right 0 (1 - c₁)
    nlinarith
  · intro c₁ hc₁ yStar hyStar hmin
    let eps : ℝ := min 1 (c₁ ^ 2 / (1 + 4 * c₁ ^ 2))
    let t : ℝ := 1 - eps
    let xAlt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
    have heps_pos : 0 < eps := lt_min zero_lt_one (by positivity)
    have heps_le1 : eps ≤ 1 := min_le_left _ _
    have heps_le2 : eps ≤ c₁ ^ 2 / (1 + 4 * c₁ ^ 2) := min_le_right _ _
    have hxAlt : xAlt ∈ X := by
      simp only [X, mem_ofPred_eq, xAlt, Matrix.cons_val_zero, t]
      exact ⟨by linarith, by linarith⟩
    have hle := hmin (show (xAlt, (0 : Fin 1 → ℝ)) ∈ X ×ˢ {y : Fin 1 → ℝ | ∀ k, 0 ≤ y k} from
      ⟨hxAlt, fun _ ↦ le_rfl⟩)
    change updatedCompSurrogate G A B xStar yStar (fun _ ↦ c₁) ≤
      updatedCompSurrogate G A B xAlt 0 (fun _ ↦ c₁) at hle
    simp only [updatedCompSurrogate_apply, Fin.sum_univ_one, G,
      updatedSurrogate_apply, Pi.zero_apply, zero_add] at hle
    have hA_star : A 0 xStar = 2 := by simp [A, xStar]; norm_num
    have hB_star : B 0 xStar = 0 := by simp [B, xStar]
    have hA_alt : A 0 xAlt = 2 - eps := by simp [A, xAlt, t]; ring
    have hB_alt : B 0 xAlt = eps := by simp [B, xAlt, t]
    rw [hA_star, hB_star, hA_alt, hB_alt] at hle
    have hy0 : 0 ≤ yStar 0 := hyStar 0
    have hmul : eps * (1 + 4 * c₁ ^ 2) ≤ c₁ ^ 2 :=
      (le_div_iff₀ (by positivity)).mp heps_le2
    have hstrict : (2 - eps) ^ 2 * c₁ + eps ^ 2 / (4 * c₁) < 4 * c₁ := by
      have h1 : (2 - eps) ^ 2 * c₁ * (4 * c₁) + eps ^ 2 < 4 * c₁ * (4 * c₁) := by nlinarith
      have h2 : ((2 - eps) ^ 2 * c₁ + eps ^ 2 / (4 * c₁)) * (4 * c₁) =
          (2 - eps) ^ 2 * c₁ * (4 * c₁) + eps ^ 2 := by field_simp [hc₁.ne']
      nlinarith
    have h4 : 4 * c₁ ≤ 2 ^ 2 * (yStar 0 + c₁) + 0 ^ 2 / (4 * (yStar 0 + c₁)) := by
      have : 0 ^ 2 / (4 * (yStar 0 + c₁)) = 0 := by simp
      rw [this]; nlinarith
    linarith [hle, hstrict, h4]

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with `K = 2` products where
`B 0 x > 0` on the simplex while `B 1 x = x 1` vanishes on the boundary `x 1 = 0`, jointly
inhabiting `IsUpdatedAlgoSeq`, surrogate convexity, and positive adaptive denominators. -/
theorem exists_updatedAlgoSeq_witness_fin2 :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (G : Fin 2 → ℝ → ℝ)
      (A B : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (ySeq : ℕ → Fin 2 → ℝ),
      Convex ℝ X ∧ X.Nonempty ∧
      (∀ k, Monotone (G k)) ∧ (∀ k, ConvexOn ℝ univ (G k)) ∧
      (∀ k, ConvexOn ℝ X (A k)) ∧ (∀ x ∈ X, ∀ k, 0 < A k x) ∧
      (∀ k, ConvexOn ℝ X (B k)) ∧ (∀ x ∈ X, ∀ k, 0 ≤ B k x) ∧
      (∃ x₀ ∈ X, 0 < B 0 x₀ ∧ B 1 x₀ = 0) ∧
      (∀ x ∈ X, ∀ k, 0 < updatedAuxAdaptive (A k) (B k) 1 x + adaptiveConst (B k) 1 x) ∧
      ConvexOn ℝ X (fun x ↦ updatedCompSurrogate G A B x (ySeq 0) (fun _ ↦ 1)) ∧
      IsUpdatedAlgoSeq G A B X (fun _ ↦ 1) xSeq ySeq ∧
      Antitone (fun t ↦ updatedCompSurrogate G A B (xSeq t) (ySeq t) (fun _ ↦ 1)) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 2}
  let G : Fin 2 → ℝ → ℝ := fun _ t ↦ t
  let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ if k = 0 then x 0 + 1 else x 1 + 1
  let B : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ if k = 0 then x 0 + 1 else x 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let ySeq : ℕ → Fin 2 → ℝ := fun _ k ↦ updatedAux (A k) (B k) 1 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X := by simp [X]
  have hX : Convex ℝ X := fun x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ a b ha hb hab ↦ by
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    calc a * x 0 + b * y 0 + (a * x 1 + b * y 1)
        = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
      _ ≤ a * 2 + b * 2 := add_le_add (mul_le_mul_of_nonneg_left hxs ha)
          (mul_le_mul_of_nonneg_left hys hb)
      _ = 2 := by linarith
  have hA_conv : ∀ k, ConvexOn ℝ X (A k) := fun k ↦
    ⟨hX, fun x₁ _ x₂ _ a b _ _ hab ↦ by
      simp only [A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> linarith⟩
  have hB_conv : ∀ k, ConvexOn ℝ X (B k) := fun k ↦
    ⟨hX, fun x₁ _ x₂ _ a b _ _ hab ↦ by
      simp only [B, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> linarith⟩
  have hA_pos : ∀ x ∈ X, ∀ k, 0 < A k x := fun x ⟨hx0, hx1, _⟩ k ↦ by
    dsimp [A]; split_ifs <;> linarith
  have hB_nn : ∀ x ∈ X, ∀ k, 0 ≤ B k x := fun x ⟨hx0, hx1, _⟩ k ↦ by
    dsimp [B]; split_ifs <;> linarith
  have hyc : ∀ k, 0 < ySeq 0 k + c k := fun k ↦
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (updatedAux_nonneg _ _ _ _))
  have hseq : IsUpdatedAlgoSeq G A B X c xSeq ySeq := by
    refine ⟨fun _ ↦ h0_mem, fun _ _ ↦ rfl, fun t x ⟨hx0, hx1, _⟩ ↦ ?_⟩
    change updatedCompSurrogate G A B 0 (ySeq t) c ≤ updatedCompSurrogate G A B x (ySeq t) c
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp only [G, ySeq, c]
    rw [updatedSurrogate_apply, updatedSurrogate_apply]
    have hyc_k : 0 < updatedAux (A k) (B k) 1 0 + 1 := hyc k
    have hA_le : (A k 0) ^ 2 ≤ (A k x) ^ 2 := by
      simp only [A, PiLp.zero_apply]; split_ifs <;> nlinarith
    have hB_le : (B k 0) ^ 2 ≤ (B k x) ^ 2 := by
      simp only [B, PiLp.zero_apply]; split_ifs <;> nlinarith
    exact add_le_add (mul_le_mul_of_nonneg_right hA_le hyc_k.le)
      (div_le_div_of_nonneg_right hB_le (by positivity))
  exact ⟨X, G, A, B, xSeq, ySeq, hX, ⟨0, h0_mem⟩,
    fun _ ↦ monotone_id, fun _ ↦ convexOn_id convex_univ,
    hA_conv, hA_pos, hB_conv, hB_nn,
    ⟨0, h0_mem, by simp [B], by simp [B]⟩,
    fun x hx k ↦ updatedAuxAdaptive_add_adaptiveConst_pos (hA_pos x hx k) (hB_nn x hx k)
      zero_lt_one,
    convexOn_updatedCompSurrogate_x hX (fun _ ↦ monotone_id) (fun _ ↦ convexOn_id convex_univ)
      hA_conv (fun k x hx ↦ (hA_pos x hx k).le) hB_conv (fun k x hx ↦ hB_nn x hx k) hyc,
    hseq,
    updatedCompSurrogate_algoSeq_antitone hseq (fun _ ↦ monotone_id) hA_pos hB_nn
      (fun _ _ _ ↦ Or.inr zero_lt_one)⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2312_06202
