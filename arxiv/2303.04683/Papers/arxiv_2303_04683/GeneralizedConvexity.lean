module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v1), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries of Mathematical Optimization (§4.1)

This module formalizes Section 4.1 of `arXiv:2303.04683v1`:

1. **Generalized Convexity and Concavity Notions (Definitions 1–3)**:
   - `IsConvexOn`, `IsConcaveOn` (Definition 1) and equivalences with Mathlib's `ConvexOn` and
     `ConcaveOn`.
   - `IsPseudoconvexOn`, `IsPseudoconcaveOn` (Definition 2).
   - `IsQuasiconvexOn`, `IsQuasiconcaveOn` (Definition 3) and equivalences with Mathlib's
     `QuasiconvexOn` and `QuasiconcaveOn`.
2. **Duality and Hierarchy of Generalized Convexity (Lemmas 1 and 2)**:
   - Lemma 1: sign duality between concavity and convexity,
     pseudoconcavity and pseudoconvexity, and quasiconcavity and quasiconvexity.
   - Lemma 2 (`\label{ConvexityRelationships}`, Eqs. 5–6):
     $\text{Convexity} \Rightarrow \text{Pseudoconvexity} \Rightarrow \text{Quasiconvexity}$ and
     $\text{Concavity} \Rightarrow \text{Pseudoconcavity} \Rightarrow \text{Quasiconcavity}$ for
     differentiable functions on convex sets.
3. **Karush–Kuhn–Tucker Optimality Conditions (Lemmas 3 and 4)**:
   - `IsIneqKKT`: primal feasibility, dual feasibility, complementary slackness, and first-order
     Lagrangian stationarity on a domain $S \subseteq E$.
   - Lemma 3 (`\label{lemmacvxuseKKT}`, Boyd–Vandenberghe Chapters 3–4): KKT sufficiency
     (`isGlobalMin_of_convex_isIneqKKT`) and KKT necessity under Slater's condition
     (`exists_isIneqKKT_of_convex_slater`) proved via geometric Hahn–Banach separation.
   - Lemma 4 (`\label{lemmauseKKT}`, Cambini–Martein Theorem 4.4.1): KKT sufficiency for
     pseudoconvex objectives with differentiable quasiconvex inequality constraints
     (`isGlobalMin_of_pseudoconvex_quasiconvex_isIneqKKT`).

## Main declarations

* `Papers.arxiv_2303_04683.IsConvexOn`, `Papers.arxiv_2303_04683.IsConcaveOn`
* `Papers.arxiv_2303_04683.IsPseudoconvexOn`, `Papers.arxiv_2303_04683.IsPseudoconcaveOn`
* `Papers.arxiv_2303_04683.IsQuasiconvexOn`, `Papers.arxiv_2303_04683.IsQuasiconcaveOn`
* `Papers.arxiv_2303_04683.isConcaveOn_iff_neg_isConvexOn`
* `Papers.arxiv_2303_04683.isPseudoconcaveOn_iff_neg_isPseudoconvexOn`
* `Papers.arxiv_2303_04683.isQuasiconcaveOn_iff_neg_isQuasiconvexOn`
* `Papers.arxiv_2303_04683.isPseudoconvexOn_of_isConvexOn`
* `Papers.arxiv_2303_04683.isQuasiconvexOn_of_isPseudoconvexOn`
* `Papers.arxiv_2303_04683.isPseudoconcaveOn_of_isConcaveOn`
* `Papers.arxiv_2303_04683.isQuasiconcaveOn_of_isPseudoconcaveOn`
* `Papers.arxiv_2303_04683.IsIneqKKT`
* `Papers.arxiv_2303_04683.isGlobalMin_of_convex_isIneqKKT`
* `Papers.arxiv_2303_04683.exists_isIneqKKT_of_convex_slater`
* `Papers.arxiv_2303_04683.isGlobalMin_of_pseudoconvex_quasiconvex_isIneqKKT`

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

section GeneralizedConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Definitions 1–3 and Lemma 1 (§4.1) -/

/-- Helper converting one-parameter `[0, 1]` convex-combination predicates into Mathlib's two-weight
`(a, b)` form with `a + b = 1`. -/
private lemma segment_pred_iff_two_weight {S : Set E} {P : E → E → ℝ → ℝ → Prop} :
    (Convex ℝ S ∧ ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      P x₁ x₂ t (1 - t)) ↔
    (Convex ℝ S ∧ ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b →
      a + b = 1 → P x₁ x₂ a b) := by
  refine ⟨fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩,
    fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ t ht ↦
      hf hx₁ hx₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  exact hf hx₁ hx₂ ⟨ha, by linarith⟩

/-- Definition 1 (Convexity, Section 4.1): a function $f : E \to \mathbb{R}$ on a convex set
$\mathcal{S} \subseteq E$ is convex if for all $x_1, x_2 \in \mathcal{S}$ and $t \in [0, 1]$,
$f(t x_1 + (1 - t) x_2) \le t f(x_1) + (1 - t) f(x_2)$. -/
def IsConvexOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧
    ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂

theorem isConvexOn_def (S : Set E) (f : E → ℝ) :
    IsConvexOn S f =
      (Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (t • x₁ + (1 - t) • x₂) ≤ t * f x₁ + (1 - t) * f x₂) :=
  rfl

/-- Concavity on $\mathcal{S} \subseteq E$ (Section 4.1): for all $x_1, x_2 \in \mathcal{S}$ and
$t \in [0, 1]$, $t f(x_1) + (1 - t) f(x_2) \le f(t x_1 + (1 - t) x_2)$. -/
def IsConcaveOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧
    ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      t * f x₁ + (1 - t) * f x₂ ≤ f (t • x₁ + (1 - t) • x₂)

theorem isConcaveOn_def (S : Set E) (f : E → ℝ) :
    IsConcaveOn S f =
      (Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t * f x₁ + (1 - t) * f x₂ ≤ f (t • x₁ + (1 - t) • x₂)) :=
  rfl

/-- `IsConvexOn` coincides with Mathlib's `ConvexOn ℝ S f`. -/
theorem isConvexOn_iff_convexOn {S : Set E} {f : E → ℝ} :
    IsConvexOn S f ↔ ConvexOn ℝ S f := by
  simp only [IsConvexOn, ConvexOn, smul_eq_mul]
  exact segment_pred_iff_two_weight (E := E)
    (P := fun x₁ x₂ a b ↦ f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂)

/-- `IsConcaveOn` coincides with Mathlib's `ConcaveOn ℝ S f`. -/
theorem isConcaveOn_iff_concaveOn {S : Set E} {f : E → ℝ} :
    IsConcaveOn S f ↔ ConcaveOn ℝ S f := by
  simp only [IsConcaveOn, ConcaveOn, smul_eq_mul]
  exact segment_pred_iff_two_weight (E := E)
    (P := fun x₁ x₂ a b ↦ a * f x₁ + b * f x₂ ≤ f (a • x₁ + b • x₂))

/-- Finite sum of concave functions on a convex set `S` is concave on `S`. -/
theorem concaveOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set E} (hS : Convex ℝ S)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using concaveOn_const (0 : ℝ) hS
  | insert a t hat ih =>
    have ha : ConcaveOn ℝ S (f a) := hf a (Finset.mem_insert_self a t)
    have ht : ConcaveOn ℝ S (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (ha.add ht).congr fun x _ ↦ ?_
    simp [Finset.sum_insert hat]

/-- Finite sum of convex functions on a convex set `S` is convex on `S`. -/
theorem convexOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set E} (hS : Convex ℝ S)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hS
  | insert a t hat ih =>
    have ha : ConvexOn ℝ S (f a) := hf a (Finset.mem_insert_self a t)
    have ht : ConvexOn ℝ S (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (ha.add ht).congr fun x _ ↦ ?_
    simp [Finset.sum_insert hat]

/-- Definition 2 (Pseudoconvexity, Section 4.1): a function $f : E \to \mathbb{R}$ on a convex set
$\mathcal{S} \subseteq E$ is pseudoconvex if for all $x_1, x_2 \in \mathcal{S}$,
$f(x_1) > f(x_2)$ implies $\nabla f(x_1) \cdot (x_2 - x_1) < 0$ (expressed via the Fréchet
derivative `fderiv ℝ f x₁ (x₂ - x₁) < 0`). -/
def IsPseudoconvexOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧
    ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₂ < f x₁ → fderiv ℝ f x₁ (x₂ - x₁) < 0

theorem isPseudoconvexOn_def (S : Set E) (f : E → ℝ) :
    IsPseudoconvexOn S f =
      (Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₂ < f x₁ → fderiv ℝ f x₁ (x₂ - x₁) < 0) :=
  rfl

@[simp, grind =]
theorem isPseudoconvexOn_iff (S : Set E) (f : E → ℝ) :
    IsPseudoconvexOn S f ↔
      Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₂ < f x₁ → fderiv ℝ f x₁ (x₂ - x₁) < 0 :=
  Iff.rfl

/-- Pseudoconcavity on $\mathcal{S} \subseteq E$ (Section 4.1): for all $x_1, x_2 \in \mathcal{S}$,
$f(x_1) < f(x_2)$ implies $\nabla f(x_1) \cdot (x_2 - x_1) > 0$. -/
def IsPseudoconcaveOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧
    ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ < f x₂ → 0 < fderiv ℝ f x₁ (x₂ - x₁)

theorem isPseudoconcaveOn_def (S : Set E) (f : E → ℝ) :
    IsPseudoconcaveOn S f =
      (Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ < f x₂ → 0 < fderiv ℝ f x₁ (x₂ - x₁)) :=
  rfl

@[simp, grind =]
theorem isPseudoconcaveOn_iff (S : Set E) (f : E → ℝ) :
    IsPseudoconcaveOn S f ↔
      Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ < f x₂ → 0 < fderiv ℝ f x₁ (x₂ - x₁) :=
  Iff.rfl

/-- Definition 3 (Quasiconvexity, Section 4.1): a function $f : E \to \mathbb{R}$ on a convex set
$\mathcal{S} \subseteq E$ is quasiconvex if for all $x_1, x_2 \in \mathcal{S}$ and $t \in [0, 1]$,
$f(t x_1 + (1 - t) x_2) \le \max\{f(x_1), f(x_2)\}$. -/
def IsQuasiconvexOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧
    ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      f (t • x₁ + (1 - t) • x₂) ≤ max (f x₁) (f x₂)

theorem isQuasiconvexOn_def (S : Set E) (f : E → ℝ) :
    IsQuasiconvexOn S f =
      (Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          f (t • x₁ + (1 - t) • x₂) ≤ max (f x₁) (f x₂)) :=
  rfl

/-- Quasiconcavity on $\mathcal{S} \subseteq E$ (Section 4.1): for all $x_1, x_2 \in \mathcal{S}$
and $t \in [0, 1]$, $\min\{f(x_1), f(x_2)\} \le f(t x_1 + (1 - t) x_2)$. -/
def IsQuasiconcaveOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧
    ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      min (f x₁) (f x₂) ≤ f (t • x₁ + (1 - t) • x₂)

theorem isQuasiconcaveOn_def (S : Set E) (f : E → ℝ) :
    IsQuasiconcaveOn S f =
      (Convex ℝ S ∧
        ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          min (f x₁) (f x₂) ≤ f (t • x₁ + (1 - t) • x₂)) :=
  rfl

/-- `IsQuasiconvexOn` coincides with Mathlib's `QuasiconvexOn ℝ S f`. -/
theorem isQuasiconvexOn_iff_quasiconvexOn {S : Set E} {f : E → ℝ} :
    IsQuasiconvexOn S f ↔ QuasiconvexOn ℝ S f := by
  rw [IsQuasiconvexOn, quasiconvexOn_iff_le_max]
  exact segment_pred_iff_two_weight (E := E)
    (P := fun x₁ x₂ a b ↦ f (a • x₁ + b • x₂) ≤ max (f x₁) (f x₂))

/-- `IsQuasiconcaveOn` coincides with Mathlib's `QuasiconcaveOn ℝ S f`. -/
theorem isQuasiconcaveOn_iff_quasiconcaveOn {S : Set E} {f : E → ℝ} :
    IsQuasiconcaveOn S f ↔ QuasiconcaveOn ℝ S f := by
  rw [IsQuasiconcaveOn, quasiconcaveOn_iff_min_le]
  exact segment_pred_iff_two_weight (E := E)
    (P := fun x₁ x₂ a b ↦ min (f x₁) (f x₂) ≤ f (a • x₁ + b • x₂))

/-- Lemma 1 (Convexity versus Concavity, part 1):
$f$ is concave on $\mathcal{S}$ if and only if $-f$ is convex on $\mathcal{S}$. -/
theorem isConcaveOn_iff_neg_isConvexOn {S : Set E} {f : E → ℝ} :
    IsConcaveOn S f ↔ IsConvexOn S (-f) := by
  rw [isConcaveOn_iff_concaveOn, isConvexOn_iff_convexOn, neg_convexOn_iff]

/-- Lemma 1 (Convexity versus Concavity, part 2):
$f$ is pseudoconcave on $\mathcal{S}$ if and only if $-f$ is pseudoconvex on $\mathcal{S}$. -/
theorem isPseudoconcaveOn_iff_neg_isPseudoconvexOn {S : Set E} {f : E → ℝ} :
    IsPseudoconcaveOn S f ↔ IsPseudoconvexOn S (-f) := by
  refine ⟨fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩,
    fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩⟩
  · simp only [Pi.neg_apply, neg_lt_neg_iff] at hlt
    have hpos := hf hx₁ hx₂ hlt
    have hfd : fderiv ℝ (-f) x₁ (x₂ - x₁) = -fderiv ℝ f x₁ (x₂ - x₁) := by
      rw [fderiv_neg, neg_apply]
    linarith
  · have hlt' : (-f) x₂ < (-f) x₁ := neg_lt_neg hlt
    have hneg := hf hx₁ hx₂ hlt'
    have hfd : fderiv ℝ (-f) x₁ (x₂ - x₁) = -fderiv ℝ f x₁ (x₂ - x₁) := by
      rw [fderiv_neg, neg_apply]
    linarith

/-- Lemma 1 (Convexity versus Concavity, part 3):
$f$ is quasiconcave on $\mathcal{S}$ if and only if $-f$ is quasiconvex on $\mathcal{S}$. -/
theorem isQuasiconcaveOn_iff_neg_isQuasiconvexOn {S : Set E} {f : E → ℝ} :
    IsQuasiconcaveOn S f ↔ IsQuasiconvexOn S (-f) := by
  refine ⟨fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩,
    fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩⟩
  · have hle := min_le_iff.mp (hf hx₁ hx₂ ht)
    simp only [Pi.neg_apply, le_max_iff, neg_le_neg_iff]
    exact hle
  · have hle := le_max_iff.mp (hf hx₁ hx₂ ht)
    simp only [Pi.neg_apply, neg_le_neg_iff] at hle
    exact min_le_iff.mpr hle

/-! ### 2. First-Order Inequalities and Lemma 2 (§4.1) -/

/-- First-order gradient inequality for a differentiable convex function: if `ConvexOn ℝ S f` and
`f` is differentiable at `x₁ ∈ S`, then `f x₁ + fderiv ℝ f x₁ (x₂ - x₁) ≤ f x₂` for all
`x₂ ∈ S`. -/
theorem convexOn_add_fderiv_le {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hdiff : DifferentiableAt ℝ f x₁) :
    f x₁ + fderiv ℝ f x₁ (x₂ - x₁) ≤ f x₂ := by
  let g : ℝ → ℝ := fun t ↦ f (x₁ + t • (x₂ - x₁))
  have hg_deriv : HasDerivAt g (fderiv ℝ f x₁ (x₂ - x₁)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₁ + t • (x₂ - x₁)) (x₂ - x₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x₂ - x₁) |>.const_add x₁
    have hf0 : HasFDerivAt f (fderiv ℝ f x₁) (x₁ + (0 : ℝ) • (x₂ - x₁)) := by
      simpa using hdiff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  have hslope_le : ∀ t ∈ Ioo (0 : ℝ) 1, t⁻¹ • (g (0 + t) - g 0) ≤ f x₂ - f x₁ := by
    intro t ht
    have hcomb : x₁ + t • (x₂ - x₁) = (1 - t) • x₁ + t • x₂ := by module
    have hconv := hf.2 hx₁ hx₂ (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hg0 : g 0 = f x₁ := by simp [g]
    have hgt : g (0 + t) = f ((1 - t) • x₁ + t • x₂) := by simp [g, hcomb]
    rw [hgt, hg0, smul_eq_mul, inv_mul_le_iff₀ ht.1]
    linarith
  have hev : ∀ᶠ t in 𝓝[Ioi 0] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) ≤ f x₂ - f x₁ := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht1 ht0
    exact hslope_le t ⟨ht0, ht1⟩
  have hle : fderiv ℝ f x₁ (x₂ - x₁) ≤ f x₂ - f x₁ :=
    le_of_tendsto hg_deriv.tendsto_slope_zero_right hev
  linarith

/-- First-order gradient inequality for a differentiable concave function: if `ConcaveOn ℝ S f`
and `f` is differentiable at `x₁ ∈ S`, then `f x₂ ≤ f x₁ + fderiv ℝ f x₁ (x₂ - x₁)` for all
`x₂ ∈ S`. -/
theorem concaveOn_le_add_fderiv {S : Set E} {f : E → ℝ} (hf : ConcaveOn ℝ S f)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hdiff : DifferentiableAt ℝ f x₁) :
    f x₂ ≤ f x₁ + fderiv ℝ f x₁ (x₂ - x₁) := by
  have h := convexOn_add_fderiv_le (neg_convexOn_iff.mpr hf) hx₁ hx₂ hdiff.neg
  simp only [Pi.neg_apply, fderiv_neg, neg_apply] at h
  linarith

/-- Lemma 2 (Relationships between notions, Eq. 5 part 1):
for a differentiable function on a convex set $\mathcal{S}$, convexity implies pseudoconvexity. -/
theorem isPseudoconvexOn_of_isConvexOn {S : Set E} {f : E → ℝ} (hf : IsConvexOn S f)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    IsPseudoconvexOn S f := by
  have hconv : ConvexOn ℝ S f := isConvexOn_iff_convexOn.mp hf
  refine ⟨hconv.1, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩
  have hgrad := convexOn_add_fderiv_le hconv hx₁ hx₂ (hdiff x₁ hx₁)
  linarith

/-- Lemma 2 (Relationships between notions, Eq. 5 part 2):
for a differentiable function on a convex set $\mathcal{S}$, pseudoconvexity implies
quasiconvexity. -/
theorem isQuasiconvexOn_of_isPseudoconvexOn {S : Set E} {f : E → ℝ} (hf : IsPseudoconvexOn S f)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    IsQuasiconvexOn S f := by
  refine ⟨hf.1, fun x₁ hx₁ x₂ hx₂ t ht ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let γ : ℝ → E := fun s ↦ s • x₁ + (1 - s) • x₂
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S := fun s hs ↦
    hf.1 hx₁ hx₂ hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  have hγ_cont : Continuous γ := by fun_prop
  have hg_cont : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hdiff (γ s) (hγ_mem s hs)).continuousAt.continuousWithinAt.comp
      hγ_cont.continuousWithinAt (mapsTo_image γ (Icc 0 1))
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hg_cont
  have hmax_lt : max (f x₁) (f x₂) < f (γ s₀) := hgt.trans_le (hs₀_max ht)
  have hs₀_ne0 : s₀ ≠ 0 := by
    rintro rfl
    have : f (γ 0) = f x₂ := by simp [γ]
    linarith [le_max_right (f x₁) (f x₂)]
  have hs₀_ne1 : s₀ ≠ 1 := by
    rintro rfl
    have : f (γ 1) = f x₁ := by simp [γ]
    linarith [le_max_left (f x₁) (f x₂)]
  have hs₀_Ioo : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs₀_mem.1 (Ne.symm hs₀_ne0), lt_of_le_of_ne hs₀_mem.2 hs₀_ne1⟩
  have hloc : IsLocalMax (f ∘ γ) s₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀_Ioo] with s hs
    exact hs₀_max (Ioo_subset_Icc_self hs)
  have hγ_deriv : HasDerivAt γ (x₁ - x₂) s₀ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) s₀ :=
      (hasDerivAt_id s₀).smul_const x₁
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₂) ((-1 : ℝ) • x₂) s₀ :=
      ((hasDerivAt_id s₀).const_sub (1 : ℝ)).smul_const x₂
    convert h1.add h2 using 1
    module
  have hcomp_deriv : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ s₀) (x₁ - x₂)) s₀ :=
    (hdiff (γ s₀) (hγ_mem s₀ hs₀_mem)).hasFDerivAt.comp_hasDerivAt s₀ hγ_deriv
  have hderiv_zero : fderiv ℝ f (γ s₀) (x₁ - x₂) = 0 := by
    rw [← hcomp_deriv.deriv]
    exact hloc.deriv_eq_zero
  have hfx₁ : f x₁ < f (γ s₀) := (le_max_left (f x₁) (f x₂)).trans_lt hmax_lt
  have hpseudo₁ := hf.2 (hγ_mem s₀ hs₀_mem) hx₁ hfx₁
  have hvec₁ : x₁ - γ s₀ = (1 - s₀) • (x₁ - x₂) := by
    simp only [γ]
    module
  rw [hvec₁, map_smul, smul_eq_mul, hderiv_zero, mul_zero] at hpseudo₁
  exact lt_irrefl 0 hpseudo₁

/-- Lemma 2 (Relationships between notions, Eq. 6 part 1):
for a differentiable function on a convex set $\mathcal{S}$, concavity implies pseudoconcavity. -/
theorem isPseudoconcaveOn_of_isConcaveOn {S : Set E} {f : E → ℝ} (hf : IsConcaveOn S f)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    IsPseudoconcaveOn S f := by
  rw [isPseudoconcaveOn_iff_neg_isPseudoconvexOn]
  exact isPseudoconvexOn_of_isConvexOn (isConcaveOn_iff_neg_isConvexOn.mp hf)
    fun x hx ↦ (hdiff x hx).neg

/-- Lemma 2 (Relationships between notions, Eq. 6 part 2):
for a differentiable function on a convex set $\mathcal{S}$, pseudoconcavity implies
quasiconcavity. -/
theorem isQuasiconcaveOn_of_isPseudoconcaveOn {S : Set E} {f : E → ℝ} (hf : IsPseudoconcaveOn S f)
    (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    IsQuasiconcaveOn S f := by
  rw [isQuasiconcaveOn_iff_neg_isQuasiconvexOn]
  exact isQuasiconvexOn_of_isPseudoconvexOn (isPseudoconcaveOn_iff_neg_isPseudoconvexOn.mp hf)
    fun x hx ↦ (hdiff x hx).neg

/-! ### 3. KKT Optimality Lemmas (Lemmas 3 and 4, §4.1) -/

/-- Karush–Kuhn–Tucker (KKT) conditions for minimizing $f : E \to \mathbb{R}$ over a domain
$S \subseteq E$ subject to inequality constraints $g_i(x) \le 0$ ($i \in \mathrm{Fin}\ m$):
primal feasibility, dual feasibility ($\mu_i \ge 0$), complementary slackness
($\mu_i g_i(x^*) = 0$), and first-order stationarity (Section 4.1, Lemmas 3 and 4). -/
structure IsIneqKKT {m : ℕ} (S : Set E) (f : E → ℝ) (g : Fin m → E → ℝ)
    (xstar : E) (mu : Fin m → ℝ) : Prop where
  /-- The point $x^*$ lies in the domain $S$. -/
  mem_domain : xstar ∈ S
  /-- Primal feasibility: $g_i(x^*) \le 0$ for all $i$. -/
  primal_feasible : ∀ i : Fin m, g i xstar ≤ 0
  /-- Dual feasibility: $\mu_i \ge 0$ for all $i$. -/
  dual_feasible : ∀ i : Fin m, 0 ≤ mu i
  /-- Complementary slackness: $\mu_i g_i(x^*) = 0$ for all $i$. -/
  compl_slackness : ∀ i : Fin m, mu i * g i xstar = 0
  /-- Stationarity of the Lagrangian on $S$:
  $\nabla f(x^*) \cdot (x - x^*) + \sum_i \mu_i \nabla g_i(x^*) \cdot (x - x^*) \ge 0$ for all
  $x \in S$ (which holds with $= 0$ whenever $\nabla f(x^*) + \sum_i \mu_i \nabla g_i(x^*) = 0$). -/
  stationarity : ∀ x ∈ S,
    0 ≤ fderiv ℝ f xstar (x - xstar) + ∑ i : Fin m, mu i * fderiv ℝ (g i) xstar (x - xstar)

/-- Exact zero-gradient Lagrangian stationarity
`fderiv ℝ f xstar + ∑ i, mu i • fderiv ℝ (g i) xstar = 0` implies `IsIneqKKT.stationarity`. -/
theorem isIneqKKT_of_fderiv_eq_zero {m : ℕ} {S : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {xstar : E} {mu : Fin m → ℝ} (hmem : xstar ∈ S) (hprimal : ∀ i, g i xstar ≤ 0)
    (hdual : ∀ i, 0 ≤ mu i) (hcompl : ∀ i, mu i * g i xstar = 0)
    (hstat : fderiv ℝ f xstar + ∑ i : Fin m, mu i • fderiv ℝ (g i) xstar = 0) :
    IsIneqKKT S f g xstar mu where
  mem_domain := hmem
  primal_feasible := hprimal
  dual_feasible := hdual
  compl_slackness := hcompl
  stationarity := fun x _ ↦ by
    have h0 := DFunLike.congr_fun hstat (x - xstar)
    simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, zero_apply] at h0
    linarith

/-- Differentiable quasiconvexity directional property: if $g$ is quasiconvex on $S$, differentiable
at $x^* \in S$, and $g(x) \le g(x^*)$ for $x \in S$, then $\nabla g(x^*) \cdot (x - x^*) \le 0$. -/
theorem fderiv_nonpos_of_isQuasiconvexOn {S : Set E} {g : E → ℝ} (hg : IsQuasiconvexOn S g)
    {xstar x : E} (hxstar : xstar ∈ S) (hx : x ∈ S)
    (hdiff : DifferentiableAt ℝ g xstar) (hle : g x ≤ g xstar) :
    fderiv ℝ g xstar (x - xstar) ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ g (xstar + t • (x - xstar))
  have hφ_deriv : HasDerivAt φ (fderiv ℝ g xstar (x - xstar)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xstar + t • (x - xstar)) (x - xstar) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - xstar) |>.const_add xstar
    have hg0 : HasFDerivAt g (fderiv ℝ g xstar) (xstar + (0 : ℝ) • (x - xstar)) := by
      simpa using hdiff.hasFDerivAt
    exact hg0.comp_hasDerivAt 0 hline
  have hslope_nonpos : ∀ t ∈ Ioo (0 : ℝ) 1, t⁻¹ • (φ (0 + t) - φ 0) ≤ 0 := by
    intro t ht
    have hcomb : xstar + t • (x - xstar) = t • x + (1 - t) • xstar := by module
    have hqc := hg.2 hx hxstar ⟨ht.1.le, ht.2.le⟩
    have hmax : max (g x) (g xstar) = g xstar := max_eq_right hle
    have hφ0 : φ 0 = g xstar := by simp [φ]
    have hφt : φ (0 + t) ≤ g xstar := by simpa [φ, hcomb, hmax] using hqc
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (by linarith)
  have hev : ∀ᶠ t in 𝓝[Ioi 0] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht1 ht0
    exact hslope_nonpos t ⟨ht0, ht1⟩
  exact le_of_tendsto hφ_deriv.tendsto_slope_zero_right hev

/-- Lemma 4 (Theorem 4.4.1 of Cambini–Martein): for an inequality-constrained
minimization problem, if the objective $f$ is pseudoconvex on $S$ and all constraints $g_i$ are
quasiconvex on $S$ and differentiable at $x^*$, then any point $x^*$ satisfying the KKT conditions
is globally optimal over $\{x \in S \mid \forall i, g_i(x) \le 0\}$. -/
theorem isGlobalMin_of_pseudoconvex_quasiconvex_isIneqKKT {m : ℕ} {S : Set E}
    {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E} {mu : Fin m → ℝ}
    (hf : IsPseudoconvexOn S f) (hg : ∀ i : Fin m, IsQuasiconvexOn S (g i))
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (g i) xstar)
    (hkkt : IsIneqKKT S f g xstar mu) :
    ∀ x ∈ S, (∀ i : Fin m, g i x ≤ 0) → f xstar ≤ f x := by
  intro x hx hfeas
  have hsum_nonpos : ∑ i : Fin m, mu i * fderiv ℝ (g i) xstar (x - xstar) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hkkt.dual_feasible i) with hmu0 | hmu_pos
    · rw [← hmu0, zero_mul]
    · have hgi0 : g i xstar = 0 :=
        (mul_eq_zero.mp (hkkt.compl_slackness i)).resolve_left hmu_pos.ne'
      have hgle : g i x ≤ g i xstar := by linarith [hfeas i]
      have hfd_le := fderiv_nonpos_of_isQuasiconvexOn (hg i) hkkt.mem_domain hx (hdiff i) hgle
      exact mul_nonpos_of_nonneg_of_nonpos hmu_pos.le hfd_le
  have hstat := hkkt.stationarity x hx
  have hfd_nonneg : 0 ≤ fderiv ℝ f xstar (x - xstar) := by linarith
  by_contra hlt
  push Not at hlt
  have hneg := hf.2 hkkt.mem_domain hx hlt
  linarith

/-- Lemma 3, part 1 (Chapters 3 and 4 of Boyd–Vandenberghe):
for a convex optimization problem (convex objective $f$ and convex constraints $g_i$, all
differentiable at $x^*$), the KKT conditions are sufficient for global optimality. -/
theorem isGlobalMin_of_convex_isIneqKKT {m : ℕ} {S : Set E}
    {f : E → ℝ} {g : Fin m → E → ℝ} {xstar : E} {mu : Fin m → ℝ}
    (hf : IsConvexOn S f) (hg : ∀ i : Fin m, IsConvexOn S (g i))
    (hf_diff : DifferentiableAt ℝ f xstar)
    (hg_diff : ∀ i : Fin m, DifferentiableAt ℝ (g i) xstar)
    (hkkt : IsIneqKKT S f g xstar mu) :
    ∀ x ∈ S, (∀ i : Fin m, g i x ≤ 0) → f xstar ≤ f x := by
  intro x hx hfeas
  have hconv_f : ConvexOn ℝ S f := isConvexOn_iff_convexOn.mp hf
  have h1 := convexOn_add_fderiv_le hconv_f hkkt.mem_domain hx hf_diff
  have hsum_le : ∑ i : Fin m, mu i * fderiv ℝ (g i) xstar (x - xstar) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hconv_g : ConvexOn ℝ S (g i) := isConvexOn_iff_convexOn.mp (hg i)
    have h2 := convexOn_add_fderiv_le hconv_g hkkt.mem_domain hx (hg_diff i)
    have h3 := mul_le_mul_of_nonneg_left h2 (hkkt.dual_feasible i)
    rw [mul_add, hkkt.compl_slackness i, zero_add] at h3
    have h4 : mu i * g i x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hkkt.dual_feasible i) (hfeas i)
    linarith
  have hstat := hkkt.stationarity x hx
  linarith

/-- First-order variational necessity at any global minimizer $x^*$ of a differentiable objective
$f$ over a convex feasible set: for every feasible $x$, $0 \le \nabla f(x^*) \cdot (x - x^*)$. -/
theorem fderiv_nonneg_of_isMinOn_convex {m : ℕ} {S : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {xstar : E} (hS : Convex ℝ S) (hg : ∀ i : Fin m, IsConvexOn S (g i))
    (hxstar : xstar ∈ S) (hprimal : ∀ i : Fin m, g i xstar ≤ 0)
    (hmin : ∀ x ∈ S, (∀ i : Fin m, g i x ≤ 0) → f xstar ≤ f x)
    (hf_diff : DifferentiableAt ℝ f xstar) :
    ∀ x ∈ S, (∀ i : Fin m, g i x ≤ 0) → 0 ≤ fderiv ℝ f xstar (x - xstar) := by
  intro x hx hfeas
  let φ : ℝ → ℝ := fun t ↦ f (xstar + t • (x - xstar))
  have hφ_deriv : HasDerivAt φ (fderiv ℝ f xstar (x - xstar)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ xstar + t • (x - xstar)) (x - xstar) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - xstar) |>.const_add xstar
    have hf0 : HasFDerivAt f (fderiv ℝ f xstar) (xstar + (0 : ℝ) • (x - xstar)) := by
      simpa using hf_diff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  have hslope_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    intro t ht
    have hcomb : xstar + t • (x - xstar) = t • x + (1 - t) • xstar := by module
    have hmem : t • x + (1 - t) • xstar ∈ S :=
      hS hx hxstar ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    have hfeas_t : ∀ i : Fin m, g i (t • x + (1 - t) • xstar) ≤ 0 := fun i ↦ by
      have hgi := (hg i).2 hx hxstar ⟨ht.1.le, ht.2.le⟩
      nlinarith [hfeas i, hprimal i, ht.1, ht.2]
    have hle := hmin (t • x + (1 - t) • xstar) hmem hfeas_t
    have hφ0 : φ 0 = f xstar := by simp [φ]
    have hφt : f xstar ≤ φ (0 + t) := by simpa [φ, hcomb] using hle
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (by linarith)
  have hev : ∀ᶠ t in 𝓝[Ioi 0] (0 : ℝ), 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht1 ht0
    exact hslope_nonneg t ⟨ht0, ht1⟩
  exact ge_of_tendsto hφ_deriv.tendsto_slope_zero_right hev

/-- Lemma 3, part 2 (Chapters 3 and 4 of Boyd–Vandenberghe):
for a convex optimization problem (convex objective $f$ and convex inequality constraints
$g_i \le 0$ on a convex set $S$, all differentiable at a global minimizer $x^* \in S$), if Slater's
condition holds ($\exists \hat{x} \in S,\ \forall i,\ g_i(\hat{x}) < 0$), then the KKT conditions
are necessary for optimality: there exists a dual multiplier vector
$\mu : \mathrm{Fin}\ m \to \mathbb{R}$ satisfying `IsIneqKKT S f g xstar mu`. -/
theorem exists_isIneqKKT_of_convex_slater {m : ℕ} {S : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
    {xstar : E} (hf : IsConvexOn S f) (hg : ∀ i : Fin m, IsConvexOn S (g i))
    (hxstar : xstar ∈ S) (hprimal : ∀ i : Fin m, g i xstar ≤ 0)
    (hmin : ∀ x ∈ S, (∀ i : Fin m, g i x ≤ 0) → f xstar ≤ f x)
    (hslater : ∃ xhat ∈ S, ∀ i : Fin m, g i xhat < 0)
    (hf_diff : DifferentiableAt ℝ f xstar)
    (hg_diff : ∀ i : Fin m, DifferentiableAt ℝ (g i) xstar) :
    ∃ mu : Fin m → ℝ, IsIneqKKT S f g xstar mu := by
  classical
  have hS : Convex ℝ S := hf.1
  have hconv_f : ConvexOn ℝ S f := isConvexOn_iff_convexOn.mp hf
  have hconv_g : ∀ i : Fin m, ConvexOn ℝ S (g i) := fun i ↦ isConvexOn_iff_convexOn.mp (hg i)
  let U : Set (ℝ × (Fin m → ℝ)) :=
    {z | ∃ x ∈ S, f x - f xstar < z.1 ∧ ∀ i : Fin m, g i x < z.2 i}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋃ x ∈ S,
        (Ioi (f x - f xstar)) ×ˢ {u : Fin m → ℝ | ∀ i : Fin m, g i x < u i} := by
      ext ⟨t, u⟩
      constructor
      · rintro ⟨x, hx, ht, hu⟩
        exact mem_biUnion hx ⟨ht, hu⟩
      · intro h
        rcases mem_iUnion₂.mp h with ⟨x, hx, ht, hu⟩
        exact ⟨x, hx, ht, hu⟩
    rw [hU_eq]
    refine isOpen_biUnion fun x _ ↦ isOpen_Ioi.prod ?_
    have hpi : {u : Fin m → ℝ | ∀ i : Fin m, g i x < u i} =
        ⋂ i : Fin m, {u : Fin m → ℝ | g i x < u i} := by
      ext u
      simp
    rw [hpi]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  have hU_conv : Convex ℝ U := by
    rintro ⟨t₁, u₁⟩ ⟨x₁, hx₁, ht₁, hu₁⟩ ⟨t₂, u₂⟩ ⟨x₂, hx₂, ht₂, hu₂⟩ a b ha hb hab
    dsimp only at ht₁ hu₁ ht₂ hu₂
    refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, ?_, fun i ↦ ?_⟩
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      have hf_ab := hconv_f.2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul] at hf_ab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at hf_ab ⊢
        linarith
      · have h1 : a * (f x₁ - f xstar) < a * t₁ := mul_lt_mul_of_pos_left ht₁ ha_pos
        have h2 : b * (f x₂ - f xstar) ≤ b * t₂ := mul_le_mul_of_nonneg_left ht₂.le hb
        have hid : a * f x₁ + b * f x₂ - f xstar =
            a * (f x₁ - f xstar) + b * (f x₂ - f xstar) := by
          calc a * f x₁ + b * f x₂ - f xstar
              = a * f x₁ + b * f x₂ - (a + b) * f xstar := by rw [hab, one_mul]
            _ = a * (f x₁ - f xstar) + b * (f x₂ - f xstar) := by ring
        linarith
    · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hg_ab := (hconv_g i).2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul] at hg_ab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at hg_ab ⊢
        linarith [hu₂ i]
      · have h1 : a * g i x₁ < a * u₁ i := mul_lt_mul_of_pos_left (hu₁ i) ha_pos
        have h2 : b * g i x₂ ≤ b * u₂ i := mul_le_mul_of_nonneg_left (hu₂ i).le hb
        linarith
  have h0_not_mem : (0 : ℝ × (Fin m → ℝ)) ∉ U := by
    rintro ⟨x, hx, hfx, hgx⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hfx hgx
    have hfeas : ∀ i : Fin m, g i x ≤ 0 := fun i ↦ (hgx i).le
    linarith [hmin x hx hfeas]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hU_conv hU_open h0_not_mem
  have hL0 : L 0 = 0 := map_zero L
  set w₀ : ℝ := -L (1, 0)
  let w : Fin m → ℝ := fun i ↦ -L (0, Pi.single i 1)
  have hL_decomp : ∀ (t : ℝ) (u : Fin m → ℝ), -L (t, u) = w₀ * t + ∑ i : Fin m, w i * u i := by
    intro t u
    have hu_sum : u = ∑ i : Fin m, u i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    let inrMap : (Fin m → ℝ) →ₗ[ℝ] ℝ × (Fin m → ℝ) := LinearMap.inr ℝ ℝ (Fin m → ℝ)
    have hu_inr : ((0 : ℝ), u) = ∑ i : Fin m, u i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      calc ((0 : ℝ), u)
          = inrMap (∑ i : Fin m, u i • Pi.single i (1 : ℝ)) := by rw [← hu_sum]; rfl
        _ = ∑ i : Fin m, u i • inrMap (Pi.single i (1 : ℝ)) := by
            rw [map_sum]
            simp only [map_smul]
        _ = ∑ i : Fin m, u i • ((0 : ℝ), Pi.single i (1 : ℝ)) := rfl
    have hpair : (t, u) = t • ((1 : ℝ), (0 : Fin m → ℝ)) +
        ∑ i : Fin m, u i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      rw [← hu_inr]
      ext <;> simp
    rw [hpair, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, w₀, w]
    ring_nf
    rw [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpos_on_U : ∀ t : ℝ, ∀ u : Fin m → ℝ, (t, u) ∈ U →
      0 < w₀ * t + ∑ i : Fin m, w i * u i := by
    intro t u hmem
    rw [← hL_decomp t u]
    have hlt := hL (t, u) hmem
    linarith [hL0]
  have hw₀_nonneg : 0 ≤ w₀ := by
    by_contra hneg
    push Not at hneg
    set S_const : ℝ := ∑ i : Fin m, w i * (g i xstar + 1)
    set R : ℝ := max 1 ((|S_const| + 1) / (-w₀))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmem : (R, fun i ↦ g i xstar + 1) ∈ U :=
      ⟨xstar, hxstar, by linarith, fun i ↦ by linarith⟩
    have hpos := hpos_on_U R (fun i ↦ g i xstar + 1) hmem
    have hR_ge : (|S_const| + 1) / (-w₀) ≤ R := le_max_right _ _
    have hmul : |S_const| + 1 ≤ R * (-w₀) := (div_le_iff₀ (neg_pos.mpr hneg)).mp hR_ge
    have hle_abs : S_const ≤ |S_const| := le_abs_self S_const
    linarith
  have hw_nonneg : ∀ j : Fin m, 0 ≤ w j := fun j ↦ by
    by_contra hneg
    push Not at hneg
    let uBase : Fin m → ℝ := fun i ↦ g i xstar + 1
    set S_rest : ℝ := w₀ * 1 + ∑ i ∈ Finset.univ.erase j, w i * uBase i
    set R : ℝ := max 1 ((|S_rest| + |w j * g j xstar| + 1) / (-w j))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let uTest : Fin m → ℝ := Function.update uBase j (g j xstar + R)
    have hmem : ((1 : ℝ), uTest) ∈ U := by
      refine ⟨xstar, hxstar, by norm_num, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        simp only [uTest, Function.update_self]
        linarith
      · simp only [uTest, Function.update_of_ne hij, uBase]
        linarith
    have hpos := hpos_on_U 1 uTest hmem
    have hsum_split : w₀ * 1 + ∑ i : Fin m, w i * uTest i =
        S_rest + w j * g j xstar + w j * R := by
      have h1 : ∑ i : Fin m, w i * uTest i =
          w j * uTest j + ∑ i ∈ Finset.univ.erase j, w i * uTest i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have h2 : ∑ i ∈ Finset.univ.erase j, w i * uTest i =
          ∑ i ∈ Finset.univ.erase j, w i * uBase i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [uTest, hij]
      rw [h1, h2]
      simp only [uTest, Function.update_self, S_rest]
      ring
    rw [hsum_split] at hpos
    have hR_ge : (|S_rest| + |w j * g j xstar| + 1) / (-w j) ≤ R := le_max_right _ _
    have hmul : |S_rest| + |w j * g j xstar| + 1 ≤ R * (-w j) :=
      (div_le_iff₀ (neg_pos.mpr hneg)).mp hR_ge
    have h1 : S_rest ≤ |S_rest| := le_abs_self _
    have h2 : w j * g j xstar ≤ |w j * g j xstar| := le_abs_self _
    linarith
  have hw_sum_pos : 0 < w₀ + ∑ i : Fin m, w i := by
    have hmem : ((1 : ℝ), fun i ↦ g i xstar + 1) ∈ U :=
      ⟨xstar, hxstar, by norm_num, fun i ↦ by linarith⟩
    have hpos := hpos_on_U 1 (fun i ↦ g i xstar + 1) hmem
    have hle : ∑ i : Fin m, w i * (g i xstar + 1) ≤ ∑ i : Fin m, w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hgi : w i * g i xstar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw_nonneg i) (hprimal i)
      linarith
    linarith
  have hsaddle_w : ∀ x ∈ S, 0 ≤ w₀ * (f x - f xstar) + ∑ i : Fin m, w i * g i x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    set V : ℝ := w₀ * (f x - f xstar) + ∑ i : Fin m, w i * g i x
    set W : ℝ := w₀ + ∑ i : Fin m, w i
    set eps : ℝ := (-V) / (2 * W)
    have heps_pos : 0 < eps := div_pos (neg_pos.mpr hlt) (by positivity)
    have hmem : (f x - f xstar + eps, fun i ↦ g i x + eps) ∈ U :=
      ⟨x, hx, by linarith, fun i ↦ by linarith⟩
    have hpos := hpos_on_U (f x - f xstar + eps) (fun i ↦ g i x + eps) hmem
    have hid : w₀ * (f x - f xstar + eps) + ∑ i : Fin m, w i * (g i x + eps) =
        V + eps * W := by
      simp only [V, W, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hepsW : eps * W = -V / 2 := by
      simp only [eps]
      field_simp [hw_sum_pos.ne']
    linarith
  have hw₀_pos : 0 < w₀ := by
    rcases eq_or_lt_of_le hw₀_nonneg with hw0_eq | hw0_pos
    · obtain ⟨xhat, hxhat, hghat⟩ := hslater
      have hs := hsaddle_w xhat hxhat
      rw [← hw0_eq, zero_mul, zero_add] at hs
      have hw_zero : ∀ i : Fin m, w i = 0 := fun i ↦ by
        by_contra hne
        have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nonneg i) (Ne.symm hne)
        have hterm_neg : w i * g i xhat < 0 := mul_neg_of_pos_of_neg hwi_pos (hghat i)
        have hrest_nonpos : ∑ j ∈ Finset.univ.erase i, w j * g j xhat ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nonneg j) (hghat j).le
        have hsplit : ∑ j : Fin m, w j * g j xhat =
            w i * g i xhat + ∑ j ∈ Finset.univ.erase i, w j * g j xhat := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        linarith
      simp only [← hw0_eq, hw_zero, Finset.sum_const_zero, add_zero] at hw_sum_pos
      exact (lt_irrefl 0 hw_sum_pos).elim
    · exact hw0_pos
  let mu : Fin m → ℝ := fun i ↦ w i / w₀
  have hmu_nonneg : ∀ i : Fin m, 0 ≤ mu i := fun i ↦ div_nonneg (hw_nonneg i) hw₀_pos.le
  have hsaddle : ∀ x ∈ S, f xstar ≤ f x + ∑ i : Fin m, mu i * g i x := fun x hx ↦ by
    have hs := div_nonneg (hsaddle_w x hx) hw₀_pos.le
    have hid : (w₀ * (f x - f xstar) + ∑ i : Fin m, w i * g i x) / w₀ =
        (f x - f xstar) + ∑ i : Fin m, mu i * g i x := by
      rw [add_div, mul_div_cancel_left₀ _ hw₀_pos.ne', div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mu, div_eq_mul_inv]
      ring
    linarith
  have hcompl : ∀ i : Fin m, mu i * g i xstar = 0 := fun i ↦ by
    have hs0 := hsaddle xstar hxstar
    have hsum_nonneg : 0 ≤ ∑ j : Fin m, mu j * g j xstar := by linarith
    have hterms : ∀ j ∈ (Finset.univ : Finset (Fin m)), mu j * g j xstar ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hmu_nonneg j) (hprimal j)
    have hsum_zero : ∑ j : Fin m, mu j * g j xstar = 0 :=
      le_antisymm (Finset.sum_nonpos hterms) hsum_nonneg
    by_contra hne
    have hlt_i : mu i * g i xstar < 0 := lt_of_le_of_ne (hterms i (Finset.mem_univ i)) hne
    have hrest : ∑ j ∈ Finset.univ.erase i, mu j * g j xstar ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hterms j (Finset.mem_univ j)
    have hsplit : ∑ j : Fin m, mu j * g j xstar =
        mu i * g i xstar + ∑ j ∈ Finset.univ.erase i, mu j * g j xstar := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    linarith
  refine ⟨mu, hxstar, hprimal, hmu_nonneg, hcompl, fun x hx ↦ ?_⟩
  let Lfun : E → ℝ := fun z ↦ f z + ∑ i : Fin m, mu i * g i z
  have hL_min : ∀ z ∈ S, Lfun xstar ≤ Lfun z := fun z hz ↦ by
    have h0 : Lfun xstar = f xstar := by
      simp only [Lfun, hcompl, Finset.sum_const_zero, add_zero]
    rw [h0]
    exact hsaddle z hz
  have hsum_diff : DifferentiableAt ℝ (fun z ↦ ∑ i : Fin m, mu i * g i z) xstar := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        DifferentiableAt ℝ (fun z ↦ mu i * g i z) xstar :=
      fun i _ ↦ (differentiableAt_const (mu i)).fun_mul (hg_diff i)
    exact DifferentiableAt.fun_sum h1
  have hL_diff : DifferentiableAt ℝ Lfun xstar := hf_diff.add hsum_diff
  have hdir := fderiv_nonneg_of_isMinOn_convex (m := 0) (g := Fin.elim0) hS
    (fun i ↦ i.elim0) hxstar (fun i ↦ i.elim0) (fun z hz _ ↦ hL_min z hz)
    hL_diff x hx (fun i ↦ i.elim0)
  have hL_fderiv : HasFDerivAt Lfun
      (fderiv ℝ f xstar + ∑ i : Fin m, mu i • fderiv ℝ (g i) xstar) xstar := by
    have hsum_fd0 : HasFDerivAt (∑ i : Fin m, fun z ↦ mu i * g i z)
        (∑ i : Fin m, mu i • fderiv ℝ (g i) xstar) xstar :=
      HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        (hg_diff i).hasFDerivAt.const_mul (mu i)
    have hfn_eq : (∑ i : Fin m, fun z ↦ mu i * g i z) = (fun z ↦ ∑ i : Fin m, mu i * g i z) := by
      ext z
      simp [Finset.sum_apply]
    rw [hfn_eq] at hsum_fd0
    exact hf_diff.hasFDerivAt.add hsum_fd0
  rw [hL_fderiv.fderiv] at hdir
  simpa only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] using hdir

end GeneralizedConvexity

end Papers.arxiv_2303_04683
