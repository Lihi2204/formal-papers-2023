

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Ming Yan, Junjie Yu, "Sorted
   L1/L2 Minimization for Sparse Signal Recovery", arXiv:2308.04125,
   https://arxiv.org/abs/2308.04125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2308_04125.AuxiliaryProblem

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# DC Splittings, LP Transformation, and ADMM Subproblem Optimality

Formalizes Section 4 (`\label{section: algorithms}`) of `main.tex`,
together with counterexample-backed errata repairs:

1. **Noise-free DCA and LP reformulation (`\label{section:algorithm1}`, lines 648–770)**:
   indicator objective (`zeroIndicator`, `noiseFreeIndicatorObj`), `coordSign`, `hadamard`, DC
   splitting (`noiseFreeSplitG`, `noiseFreeSplitH`), convexity of $G$, unconditional non-convexity
   of $H$, Fréchet derivatives on the strictly decreasing nonzero chamber, disproof of
   $\mathrm{sign}(w \odot x)$, LP equivalence (`augMatrix`), and line-731 erratum.
2. **Noisy DCA and ADMM (`\label{section:algorithm2}`, lines 794–906)**: noisy DC splitting
   (`noisySplitG`, `noisySplitH`), convexity/non-convexity, Algorithm 2 gradient erratum,
   variable splitting equivalence, `noisyAugLagrangian`, positive definiteness of
   `admmNormalMatrix`, exact $x$- and $z$-subproblem optimality (`EuclideanSpace.softThreshold`),
   and sign/scaling errata.

## Main declarations

* `Papers.arxiv_2308_04125.zeroIndicator`, `Papers.arxiv_2308_04125.noiseFreeIndicatorObj`,
  `Papers.arxiv_2308_04125.coordSign`, `Papers.arxiv_2308_04125.hadamard`,
  `Papers.arxiv_2308_04125.mem_noiseFreeMinSet_iff_forall_noiseFreeIndicatorObj`,
  `Papers.arxiv_2308_04125.noiseFreeSplitG`, `Papers.arxiv_2308_04125.noiseFreeSplitH`,
  `Papers.arxiv_2308_04125.convexOn_l1Norm`,
  `Papers.arxiv_2308_04125.convexOn_noiseFreeSplitG_feasible`,
  `Papers.arxiv_2308_04125.not_convexOn_noiseFreeSplitH`,
  `Papers.arxiv_2308_04125.hasFDerivAt_sortedL1L2_of_strictAnti`,
  `Papers.arxiv_2308_04125.hasFDerivAt_noiseFreeSplitH_of_strictAnti`,
  `Papers.arxiv_2308_04125.coordSign_hadamard_ne_hadamard_coordSign`,
  `Papers.arxiv_2308_04125.not_hasFDerivAt_noiseFreeSplitH_paperSubgrad`,
  `Papers.arxiv_2308_04125.augMatrix`, `Papers.arxiv_2308_04125.splitPos`,
  `Papers.arxiv_2308_04125.splitNeg`, `Papers.arxiv_2308_04125.joinSplit`,
  `Papers.arxiv_2308_04125.diffSplit`,
  `Papers.arxiv_2308_04125.noiseFreeSubproblem_iff_nonnegLP`,
  `Papers.arxiv_2308_04125.not_lp_unit_cost_equiv_noiseFreeSubproblem`,
  `Papers.arxiv_2308_04125.noisySplitG`, `Papers.arxiv_2308_04125.noisySplitH`,
  `Papers.arxiv_2308_04125.convexOn_noisySplitG`,
  `Papers.arxiv_2308_04125.not_convexOn_noisySplitH`,
  `Papers.arxiv_2308_04125.hasFDerivAt_noisySplitH_of_strictAnti`,
  `Papers.arxiv_2308_04125.not_hasFDerivAt_noisySplitH_paperSubgrad`,
  `Papers.arxiv_2308_04125.noisySubproblem_iff_split`,
  `Papers.arxiv_2308_04125.noisyAugLagrangian`, `Papers.arxiv_2308_04125.admmNormalMatrix`,
  `Papers.arxiv_2308_04125.admmNormalMatrix_posDef`,
  `Papers.arxiv_2308_04125.isUnit_det_admmNormalMatrix`,
  `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_x_iff`,
  `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_z_iff`,
  `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_x_iff_eq_inv`,
  `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_x_paper`,
  `Papers.arxiv_2308_04125.euclideanSpace_softThreshold_eq_piecewise`,
  `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_z_paper_of_v_ne_zero`,
  `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_z_paper_of_delta_ne_one`

## Source correspondence

Read against `main.tex`:

* `\label{section:algorithm1}` (lines 648–770): `Papers.arxiv_2308_04125.zeroIndicator`..
  `Papers.arxiv_2308_04125.not_lp_unit_cost_equiv_noiseFreeSubproblem`.
* `\label{section:algorithm2}` (lines 794–906): `Papers.arxiv_2308_04125.noisySplitG`..
  `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_z_paper_of_delta_ne_one`.
-/

public section

namespace Papers.arxiv_2308_04125

open Filter Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Noise-free DCA, derivatives, and LP reformulation -/

section NoiseFreeDCA

/-- Extended-real zero indicator $I_0(t) = 0$ if $t = 0$ and $+\infty$ otherwise. -/
noncomputable def zeroIndicator {m : ℕ} (t : EuclideanSpace ℝ (Fin m)) : EReal :=
  if t = 0 then 0 else ⊤

lemma zeroIndicator_def {m : ℕ} (t : EuclideanSpace ℝ (Fin m)) :
    zeroIndicator t = if t = 0 then 0 else ⊤ := by rw [zeroIndicator]

@[simp, grind =] lemma zeroIndicator_zero {m : ℕ} :
    zeroIndicator (0 : EuclideanSpace ℝ (Fin m)) = 0 := by rw [zeroIndicator_def, ite_eq_left rfl]

/-- `SortedL1L2.zeroIndicator` equals $+\infty$ away from $0$. -/
lemma zeroIndicator_of_ne_zero {m : ℕ} {t : EuclideanSpace ℝ (Fin m)} (ht : t ≠ 0) :
    zeroIndicator t = ⊤ := by rw [zeroIndicator_def, ite_eq_right ht]

/-- Unconstrained extended-real indicator objective $R_\omega(x) + I_0(A x - b)$ for the
noise-free problem. -/
noncomputable def noiseFreeIndicatorObj {m n : ℕ} (ω : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((sortedL1L2 ω x : ℝ) : EReal) + zeroIndicator (A.toEuclideanLin x - b)

lemma noiseFreeIndicatorObj_def {m n : ℕ} (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    noiseFreeIndicatorObj ω A b x = ((sortedL1L2 ω x : ℝ) : EReal) +
      zeroIndicator (A.toEuclideanLin x - b) := by rw [noiseFreeIndicatorObj]

/-- On feasible points $A x = b$, `noiseFreeIndicatorObj` evaluates to `sortedL1L2 ω x`. -/
theorem noiseFreeIndicatorObj_eq_of_eq {m n : ℕ} (ω : Fin n → ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b) :
    noiseFreeIndicatorObj ω A b x = (sortedL1L2 ω x : EReal) := by
  rw [noiseFreeIndicatorObj_def, sub_eq_zero.mpr hx, zeroIndicator_zero, add_zero]

/-- On infeasible points $A x \ne b$, `noiseFreeIndicatorObj` equals $+\infty$. -/
theorem noiseFreeIndicatorObj_eq_top_of_ne {m n : ℕ} (ω : Fin n → ℝ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x ≠ b) :
    noiseFreeIndicatorObj ω A b x = ⊤ := by
  rw [noiseFreeIndicatorObj_def, zeroIndicator_of_ne_zero (sub_ne_zero.mpr hx), EReal.coe_add_top]

/-- Exact equivalence between `SortedL1L2.noiseFreeMinSet` and finite global minimizers of
`SortedL1L2.noiseFreeIndicatorObj`. -/
theorem mem_noiseFreeMinSet_iff_forall_noiseFreeIndicatorObj {m n : ℕ} {ω : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ noiseFreeMinSet ω A b ↔ noiseFreeIndicatorObj ω A b x < ⊤ ∧
      ∀ y, noiseFreeIndicatorObj ω A b x ≤ noiseFreeIndicatorObj ω A b y := by
  rw [mem_noiseFreeMinSet_iff]; constructor
  · rintro ⟨hx, hmin⟩; rw [noiseFreeIndicatorObj_eq_of_eq ω hx]
    refine ⟨EReal.coe_lt_top _, fun y ↦ ?_⟩; by_cases hy : A.toEuclideanLin y = b
    · rw [noiseFreeIndicatorObj_eq_of_eq ω hy]; exact EReal.coe_le_coe_iff.mpr (hmin y hy)
    · rw [noiseFreeIndicatorObj_eq_top_of_ne ω hy]; exact le_top
  · rintro ⟨hlt, hmin⟩; have hx : A.toEuclideanLin x = b := by
      by_contra hne; rw [noiseFreeIndicatorObj_eq_top_of_ne ω hne] at hlt; exact lt_irrefl ⊤ hlt
    refine ⟨hx, fun y hy ↦ EReal.coe_le_coe_iff.mp ?_⟩
    have hle := hmin y
    rwa [noiseFreeIndicatorObj_eq_of_eq ω hx, noiseFreeIndicatorObj_eq_of_eq ω hy] at hle

/-- Coordinatewise sign vector $\mathrm{sign}(v)_i \in \{-1, 0, 1\}$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordSign {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.sign (v i))

lemma coordSign_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    coordSign v = WithLp.toLp 2 (fun i ↦ Real.sign (v i)) := by rw [coordSign]

@[simp, grind =] lemma coordSign_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSign v i = Real.sign (v i) := by rw [coordSign_def]

/-- Every entry of `SortedL1L2.coordSign v` has absolute value at most $1$. -/
theorem abs_coordSign_le_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |coordSign v i| ≤ 1 := by
  rw [coordSign_apply]; rcases Real.sign_apply_eq (v i) with h | h | h <;> rw [h] <;> norm_num

/-- Inner product of `coordSign v` with `v` recovers `v.l1Norm`. -/
theorem inner_coordSign_self_eq_l1Norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪coordSign v, v⟫_ℝ = v.l1Norm := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordSign_apply, mul_comm]
  rcases lt_trichotomy (v i) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h, Real.sign_zero, abs_zero, mul_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

/-- Dual bound: any vector `g` with `|g i| ≤ 1` satisfies `⟪g, x⟫_ℝ ≤ x.l1Norm`. -/
theorem inner_le_l1Norm_of_abs_le_one {n : ℕ} {g x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i, |g i| ≤ 1) : ⟪g, x⟫_ℝ ≤ x.l1Norm := by
  rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial]
  exact (le_abs_self _).trans <| by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)).trans_eq (mul_one _)

/-- Subgradient inequality for `EuclideanSpace.l1Norm`: `coordSign x ∈ ∂‖x‖₁`. -/
theorem subgrad_l1Norm_coordSign {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪coordSign x, y - x⟫_ℝ ≤ y.l1Norm - x.l1Norm := by
  rw [inner_sub_right, inner_coordSign_self_eq_l1Norm]
  linarith [inner_le_l1Norm_of_abs_le_one (abs_coordSign_le_one x) (x := y)]

/-- Coordinatewise Hadamard product `w ⊙ x` of a weight vector `w` with `x`. -/
noncomputable def hadamard {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w i * x i)

lemma hadamard_def {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hadamard w x = WithLp.toLp 2 (fun i ↦ w i * x i) := by rw [hadamard]

@[simp, grind =] lemma hadamard_apply {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : hadamard w x i = w i * x i := by rw [hadamard_def]

/-- Convex DC component $G(x) = \alpha \|x\|_1 + I_0(A x - b)$ of the noise-free splitting. -/
noncomputable def noiseFreeSplitG {m n : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((α * x.l1Norm : ℝ) : EReal) + zeroIndicator (A.toEuclideanLin x - b)

lemma noiseFreeSplitG_def {m n : ℕ} (α : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    noiseFreeSplitG α A b x = ((α * x.l1Norm : ℝ) : EReal) +
      zeroIndicator (A.toEuclideanLin x - b) := by rw [noiseFreeSplitG]

/-- Second DC component $H(x) = \alpha \|x\|_1 - R_\omega(x)$ of the noise-free splitting. -/
noncomputable def noiseFreeSplitH {n : ℕ} (ω : Fin n → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := α * x.l1Norm - sortedL1L2 ω x

lemma noiseFreeSplitH_def {n : ℕ} (ω : Fin n → ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    noiseFreeSplitH ω α x = α * x.l1Norm - sortedL1L2 ω x := by rw [noiseFreeSplitH]

/-- Noise-free DC decomposition identity in $\mathrm{EReal}$:
`noiseFreeIndicatorObj ω A b x + noiseFreeSplitH ω α x = noiseFreeSplitG α A b x`. -/
theorem noiseFreeIndicatorObj_add_splitH_eq_splitG {m n : ℕ} (ω : Fin n → ℝ) (α : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    noiseFreeIndicatorObj ω A b x + (noiseFreeSplitH ω α x : EReal) = noiseFreeSplitG α A b x := by
  by_cases hx : A.toEuclideanLin x = b
  · rw [noiseFreeIndicatorObj_eq_of_eq ω hx, noiseFreeSplitH_def, noiseFreeSplitG_def,
      sub_eq_zero.mpr hx, zeroIndicator_zero, add_zero, ← EReal.coe_add]; congr 1; ring
  · rw [noiseFreeIndicatorObj_eq_top_of_ne ω hx, EReal.top_add_coe, noiseFreeSplitG_def,
      zeroIndicator_of_ne_zero (sub_ne_zero.mpr hx), EReal.coe_add_top]

/-- Global convexity of `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Norm {n : ℕ} :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨convex_univ, fun x _ y _ a c ha hc _ ↦ (EuclideanSpace.l1Norm_add_le (a • x) (c • y)).trans_eq
    (by rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha,
      abs_of_nonneg hc]; rfl)⟩

/-- Convexity of $x \mapsto \alpha \|x\|_1$ on $\{x \mid A x = b\}$ when $0 \le \alpha$. -/
theorem convexOn_noiseFreeSplitG_feasible {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin n) | A.toEuclideanLin x = b} (fun x ↦ α * x.l1Norm) := by
  refine (convexOn_l1Norm.smul hα).subset (Set.subset_univ _) fun x hx y hy a c _ _ hac ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hac, one_smul]

/-- Sublevel sets of `SortedL1L2.noiseFreeSplitG` are convex for $0 \le \alpha$. -/
theorem convex_sublevel_noiseFreeSplitG {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | noiseFreeSplitG α A b x ≤ (r : EReal)} := by
  intro x hx y hy a c ha hc hac; simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hunpack : ∀ z, noiseFreeSplitG α A b z ≤ (r : EReal) →
      A.toEuclideanLin z = b ∧ α * z.l1Norm ≤ r := fun z hz ↦ by
    by_cases hne : A.toEuclideanLin z = b
    · rw [noiseFreeSplitG_def, sub_eq_zero.mpr hne, zeroIndicator_zero, add_zero,
        EReal.coe_le_coe_iff] at hz; exact ⟨hne, hz⟩
    · rw [noiseFreeSplitG_def, zeroIndicator_of_ne_zero (sub_ne_zero.mpr hne),
        EReal.coe_add_top] at hz; exact ((EReal.coe_lt_top r).not_ge hz).elim
  obtain ⟨hx_eq, hxr⟩ := hunpack x hx; obtain ⟨hy_eq, hyr⟩ := hunpack y hy
  have hcomb : A.toEuclideanLin (a • x + c • y) = b := by
    rw [map_add, map_smul, map_smul, hx_eq, hy_eq, ← add_smul, hac, one_smul]
  rw [noiseFreeSplitG_def, sub_eq_zero.mpr hcomb, zeroIndicator_zero, add_zero,
    EReal.coe_le_coe_iff]
  have hconv := (convexOn_noiseFreeSplitG_feasible hα A b).2 hx_eq hy_eq ha hc hac
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hxr ha, mul_le_mul_of_nonneg_left hyr hc,
    show a * r + c * r = r by rw [← add_mul, hac, one_mul]]

private lemma not_convexOn_l1_sub_sorted {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : ¬ ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ α * x.l1Norm - lam * sortedL1L2 ω x) := by
  intro hconv; set e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hω.dim_pos⟩ (1 : ℝ)
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨0, hω.dim_pos⟩) h0; simp [e0] at h
  have hc_pos : 0 < lam * sortedL1L2 ω e0 := mul_pos hlam (sortedL1L2_pos_of_ne_zero hω he0_ne)
  obtain ⟨t, ht_pos, hgap⟩ : ∃ t : ℝ, 0 < t ∧ α * t < lam * sortedL1L2 ω e0 := by
    rcases le_or_gt α 0 with hα | hα
    · exact ⟨1, one_pos, (mul_nonpos_of_nonpos_of_nonneg hα zero_le_one).trans_lt hc_pos⟩
    · refine ⟨(lam * sortedL1L2 ω e0) / (2 * α), by positivity, ?_⟩
      rw [show α * (lam * sortedL1L2 ω e0 / (2 * α)) = lam * sortedL1L2 ω e0 / 2 by field_simp]
      linarith
  have hjensen := hconv.2 (Set.mem_univ (t • e0)) (Set.mem_univ (-t • e0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (t • e0) + (1 / 2 : ℝ) • (-t • e0) = 0 by module] at hjensen
  have hsm : ∀ c : ℝ, (c • e0).l1Norm = |c| := fun c ↦ by
    rw [EuclideanSpace.l1Norm_smul, show e0.l1Norm = 1 by simp [e0], mul_one]
  simp only [EuclideanSpace.l1Norm_zero, mul_zero, sortedL1L2_zero, sub_self, hsm, abs_neg,
    abs_of_pos ht_pos, sortedL1L2_smul ω ht_pos.ne' e0,
    sortedL1L2_smul ω (neg_ne_zero.mpr ht_pos.ne') e0, smul_eq_mul] at hjensen; linarith

/-- `SortedL1L2.noiseFreeSplitH ω α` is *never* globally convex on `Set.univ` for any
sorted weight `ω` and any `α : ℝ`. -/
theorem not_convexOn_noiseFreeSplitH {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω) (α : ℝ) :
    ¬ ConvexOn ℝ Set.univ (noiseFreeSplitH ω α) := by
  rw [show noiseFreeSplitH ω α = fun x ↦ α * x.l1Norm - 1 * sortedL1L2 ω x from
    funext fun x ↦ by rw [noiseFreeSplitH_def, one_mul]]
  exact not_convexOn_l1_sub_sorted hω one_pos α

private lemma eventually_strictAnti_chamber {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∀ i, x i ≠ 0) (hx_anti : StrictAnti (fun i ↦ |x i|)) :
    ∀ᶠ y in 𝓝 x, (∀ i, |y i| = Real.sign (x i) * y i) ∧
      Antitone (fun i ↦ |y i|) ∧ ∀ i, y i ≠ 0 := by
  have hsign : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, 0 < Real.sign (x i) * y i :=
    Filter.eventually_all.mpr fun i ↦ (isOpen_lt continuous_const
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))).mem_nhds
      (Real.sign_mul_pos_of_ne_zero (x i) (hx₀ i))
  have hord : ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, i < j → |y j| < |y i| :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      by_cases hij : i < j
      · exact Filter.eventually_of_mem ((isOpen_lt
            (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j))
            (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))).mem_nhds
            (hx_anti hij)) fun y hy _ ↦ hy
      · exact Filter.Eventually.of_forall fun _ h ↦ (hij h).elim
  filter_upwards [hsign, hord] with y hys hyo
  refine ⟨fun i ↦ ?_, fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun h ↦
      (hyo i j h).le, fun i hy0 ↦ lt_irrefl 0 (by simpa [hy0] using hys i)⟩
  have hi := hys i
  rcases lt_or_gt_of_ne (hx₀ i) with hx | hx
  · rw [Real.sign_of_neg hx] at hi ⊢; rw [abs_of_neg (by linarith)]; ring
  · rw [Real.sign_of_pos hx] at hi ⊢; rw [abs_of_pos (by linarith), one_mul]

private lemma l1Norm_eventuallyEq_innerSL {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∀ i, x i ≠ 0) (hx_anti : StrictAnti (fun i ↦ |x i|)) :
    EuclideanSpace.l1Norm =ᶠ[𝓝 x] fun y ↦ (innerSL ℝ (coordSign x)) y := by
  filter_upwards [eventually_strictAnti_chamber hx₀ hx_anti] with y ⟨hy_abs, _, _⟩
  rw [EuclideanSpace.l1Norm_def, innerSL_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordSign_apply, hy_abs i, mul_comm]

private lemma hadamard_hasFDerivAt_sq {n : ℕ} (w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (w i) ^ 2 * (y i) ^ 2)
      (2 • innerSL ℝ (hadamard (fun i ↦ (w i) ^ 2) x)) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap {
      toFun := hadamard w
      map_add' := fun u v ↦ by ext i; simp only [hadamard_apply, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by
        ext i; simp only [hadamard_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hnorm : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (w i) ^ 2 * (y i) ^ 2) =
      fun y ↦ ‖L y‖ ^ 2 := funext fun y ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (w i) ^ 2 * (y i) ^ 2 = (hadamard w y i) ^ 2; rw [hadamard_apply, mul_pow]
  rw [hnorm]; refine (L.hasFDerivAt.norm_sq).congr_fderiv ?_; ext v
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nsmul_eq_mul, Nat.cast_ofNat]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (w i * v i) * (w i * x i) = v i * (hadamard (fun j ↦ (w j) ^ 2) x i)
  rw [hadamard_apply]; ring

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg).congr_fderiv
      (by ext v; simp [smul_eq_mul])
  refine (hf.mul hinv).congr_fderiv ?_; ext v
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  field_simp [hgx]; ring

/-- Exact Fréchet derivative of `SortedL1L2.sortedDenom ω` on the open chamber of nonzero vectors
with strictly decreasing coordinate magnitudes. -/
theorem hasFDerivAt_sortedDenom_of_strictAnti {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, x i ≠ 0) (hx_anti : StrictAnti (fun i ↦ |x i|)) :
    HasFDerivAt (sortedDenom ω)
      (innerSL ℝ ((sortedDenom ω x)⁻¹ • hadamard (fun i ↦ (1 - ω i) ^ 2) x)) x := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx₀ ⟨0, hω.dim_pos⟩ (by rw [h0]; rfl)
  have hden_pos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω hx_ne
  have hden_sq : Real.sqrt (∑ i : Fin n, (1 - ω i) ^ 2 * (x i) ^ 2) = sortedDenom ω x := by
    rw [sortedDenom_eq_of_antitone ω hx_anti.antitone]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq_ne : (∑ i : Fin n, (1 - ω i) ^ 2 * (x i) ^ 2) ≠ 0 := fun h0 ↦ by
    rw [h0, Real.sqrt_zero] at hden_sq; linarith
  have hev : sortedDenom ω =ᶠ[𝓝 x]
      fun y ↦ Real.sqrt (∑ i : Fin n, (1 - ω i) ^ 2 * (y i) ^ 2) := by
    filter_upwards [eventually_strictAnti_chamber hx₀ hx_anti] with y ⟨_, hy_anti, _⟩
    rw [sortedDenom_eq_of_antitone ω hy_anti]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine (((hadamard_hasFDerivAt_sq (fun i ↦ 1 - ω i) x).sqrt hsq_ne).congr_of_eventuallyEq
    hev).congr_fderiv ?_; ext v
  simp only [_root_.smul_apply, innerSL_apply_apply, hden_sq, real_inner_smul_left,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hden_pos.ne']

/-- Exact Fréchet derivative of `SortedL1L2.sortedL1L2 ω` on the open chamber of nonzero vectors
with strictly decreasing coordinate magnitudes. -/
theorem hasFDerivAt_sortedL1L2_of_strictAnti {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, x i ≠ 0) (hx_anti : StrictAnti (fun i ↦ |x i|)) :
    HasFDerivAt (sortedL1L2 ω) (innerSL ℝ ((sortedDenom ω x)⁻¹ • hadamard ω (coordSign x) -
      (sortedNumerator ω x / sortedDenom ω x ^ 3) • hadamard (fun i ↦ (1 - ω i) ^ 2) x)) x := by
  have hx_ne : x ≠ 0 := fun h0 ↦ hx₀ ⟨0, hω.dim_pos⟩ (by rw [h0]; rfl)
  have hden_pos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω hx_ne
  have hnum_ev : sortedNumerator ω =ᶠ[𝓝 x] fun y ↦ (innerSL ℝ (hadamard ω (coordSign x))) y := by
    filter_upwards [eventually_strictAnti_chamber hx₀ hx_anti] with y ⟨hy_abs, hy_anti, _⟩
    rw [sortedNumerator_eq_sum_of_antitone ω hy_anti, innerSL_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hadamard_apply, coordSign_apply, hy_abs i]; ring
  have hR_ev : sortedL1L2 ω =ᶠ[𝓝 x] fun y ↦ sortedNumerator ω y / sortedDenom ω y := by
    filter_upwards [eventually_strictAnti_chamber hx₀ hx_anti] with y ⟨_, _, hy_ne⟩
    exact sortedL1L2_eq_div ω fun h0 ↦ hy_ne ⟨0, hω.dim_pos⟩ (by rw [h0]; rfl)
  have hnum_d := (innerSL ℝ (hadamard ω (coordSign x))).hasFDerivAt.congr_of_eventuallyEq hnum_ev
  refine ((hasFDerivAt_div_real hnum_d (hasFDerivAt_sortedDenom_of_strictAnti hω hx₀ hx_anti)
    hden_pos.ne').congr_of_eventuallyEq hR_ev).congr_fderiv ?_; ext v
  simp only [_root_.sub_apply, _root_.smul_apply, innerSL_apply_apply, inner_sub_left,
    real_inner_smul_left, smul_eq_mul]; field_simp [hden_pos.ne']

/-- Exact Fréchet derivative of `SortedL1L2.noiseFreeSplitH ω α` on the open chamber of nonzero
vectors with strictly decreasing coordinate magnitudes. -/
theorem hasFDerivAt_noiseFreeSplitH_of_strictAnti {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, x i ≠ 0)
    (hx_anti : StrictAnti (fun i ↦ |x i|)) :
    HasFDerivAt (noiseFreeSplitH ω α) (innerSL ℝ (α • coordSign x -
      (sortedDenom ω x)⁻¹ • hadamard ω (coordSign x) + (sortedNumerator ω x /
        sortedDenom ω x ^ 3) • hadamard (fun i ↦ (1 - ω i) ^ 2) x)) x := by
  have hl1 := ((innerSL ℝ (coordSign x)).hasFDerivAt.congr_of_eventuallyEq
    (l1Norm_eventuallyEq_innerSL hx₀ hx_anti)).const_mul α
  rw [show noiseFreeSplitH ω α = fun y ↦ α * y.l1Norm - sortedL1L2 ω y from
    funext fun y ↦ noiseFreeSplitH_def ω α y]
  refine (hl1.sub (hasFDerivAt_sortedL1L2_of_strictAnti hω hx₀ hx_anti)).congr_fderiv ?_; ext v
  simp only [_root_.sub_apply, _root_.smul_apply, innerSL_apply_apply, inner_add_left,
    inner_sub_left, real_inner_smul_left, smul_eq_mul]; ring

/-- Counterexample showing coordinatewise sign does not commute with positive Hadamard
weights: for $\omega = [1/2, 1]$ and $x = (2, 1)$,
$\mathrm{sign}(\omega \odot x) \ne \omega \odot \mathrm{sign}(x)$. -/
theorem coordSign_hadamard_ne_hadamard_coordSign :
    let ω : Fin 2 → ℝ := ![1 / 2, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    IsSortedWeight ω ∧ (∀ i, x i ≠ 0) ∧ StrictAnti (fun i ↦ |x i|) ∧
      coordSign (hadamard ω x) ≠ hadamard ω (coordSign x) := by
  intro ω x; refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [x], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x], fun h ↦ ?_⟩
  · rw [isSortedWeight_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [ω], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact le_rfl |
        norm_num [ω], fun i ↦ by fin_cases i <;> norm_num [ω],
      fun h ↦ by have h0 := congr_fun h 0; norm_num [ω] at h0⟩
  · have h0 := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h
    simp only [Fin.isValue, coordSign_apply, hadamard_apply, Matrix.cons_val_zero, x, ω] at h0
    rw [show Real.sign ((1 / 2 : ℝ) * 2) = 1 from Real.sign_of_pos (by norm_num),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)] at h0; norm_num at h0

/-- Counterexample showing that substituting $\mathrm{sign}(\omega \odot x)$ for
$\omega \odot \mathrm{sign}(x)$ fails to produce the Fréchet gradient of
`SortedL1L2.noiseFreeSplitH` at $(2, 1)$ with $\omega = [1/2, 1]$. -/
theorem not_hasFDerivAt_noiseFreeSplitH_paperSubgrad (α : ℝ) :
    let ω : Fin 2 → ℝ := ![1 / 2, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let yPaper : EuclideanSpace ℝ (Fin 2) :=
      α • coordSign x - (sortedDenom ω x)⁻¹ • coordSign (hadamard ω x) +
        (sortedNumerator ω x / sortedDenom ω x ^ 3) • hadamard (fun i ↦ (1 - ω i) ^ 2) x
    ¬ HasFDerivAt (noiseFreeSplitH ω α) (innerSL ℝ yPaper) x := by
  intro ω x yPaper hpaper
  obtain ⟨hω, hx₀, hx_anti, hne⟩ := coordSign_hadamard_ne_hadamard_coordSign
  have heq := innerSL_inj.mp
    (hpaper.unique (hasFDerivAt_noiseFreeSplitH_of_strictAnti hω α hx₀ hx_anti))
  have hden_pos : 0 < sortedDenom ω x := sortedDenom_pos_of_ne_zero hω
    fun h0 ↦ by have h := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0; norm_num [x] at h
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  simp only [yPaper, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0
  apply hne; ext i; fin_cases i
  · change coordSign (hadamard ω x) 0 = hadamard ω (coordSign x) 0
    exact mul_left_cancel₀ (inv_ne_zero hden_pos.ne') (by linarith)
  · simp [coordSign_apply, hadamard_apply]

/-- Augmented matrix $\bar{A} = [A, -A]$ for the nonnegative linear programming
transformation. -/
noncomputable def augMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n + n)) ℝ :=
  Matrix.of fun i j ↦ if h : j.1 < n then A i ⟨j.1, h⟩ else -A i ⟨j.1 - n, by omega⟩

lemma augMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    augMatrix A = Matrix.of fun i j ↦
      if h : j.1 < n then A i ⟨j.1, h⟩ else -A i ⟨j.1 - n, by omega⟩ := by rw [augMatrix]

/-- Positive part $x^+ = \max(x, 0)$ of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def splitPos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (x i) 0)

lemma splitPos_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    splitPos x = WithLp.toLp 2 (fun i ↦ max (x i) 0) := by rw [splitPos]

/-- Negative part $x^- = \max(-x, 0)$ of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (-x i) 0)

lemma splitNeg_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    splitNeg x = WithLp.toLp 2 (fun i ↦ max (-x i) 0) := by rw [splitNeg]

/-- Concatenation `[u; v] : EuclideanSpace ℝ (Fin (n + n))` of two vectors. -/
noncomputable def joinSplit {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (fun j ↦ if h : j.1 < n then u ⟨j.1, h⟩ else v ⟨j.1 - n, by omega⟩)

lemma joinSplit_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    joinSplit u v = WithLp.toLp 2 fun j ↦
      if h : j.1 < n then u ⟨j.1, h⟩ else v ⟨j.1 - n, by omega⟩ := by rw [joinSplit]

/-- Difference `w(0:n) - w(n:2n)` recovering $x = x^+ - x^-$ from a split vector
`w : EuclideanSpace ℝ (Fin (n + n))`. -/
noncomputable def diffSplit {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ w ⟨i.1, by omega⟩ - w ⟨n + i.1, by omega⟩)

lemma diffSplit_def {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + n))) :
    diffSplit w = WithLp.toLp 2 (fun i ↦ w ⟨i.1, by omega⟩ - w ⟨n + i.1, by omega⟩) := by
  rw [diffSplit]

/-- Every coordinate of `SortedL1L2.splitPos x` is nonnegative. -/
lemma splitPos_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 0 ≤ splitPos x i :=
  by rw [splitPos_def]; exact le_max_right _ _

/-- Every coordinate of `SortedL1L2.splitNeg x` is nonnegative. -/
lemma splitNeg_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : 0 ≤ splitNeg x i :=
  by rw [splitNeg_def]; exact le_max_right _ _

@[simp, grind =] lemma splitPos_sub_splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    splitPos x - splitNeg x = x := by
  ext i; simp only [PiLp.sub_apply, splitPos_def, splitNeg_def]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Sum of coordinates of `splitPos x` and `splitNeg x` equals `x.l1Norm`. -/
lemma sum_splitPos_add_sum_splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, splitPos x i + ∑ i : Fin n, splitNeg x i = x.l1Norm := by
  rw [← Finset.sum_add_distrib, EuclideanSpace.l1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [splitPos_def, splitNeg_def, PiLp.toLp_apply]
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]

@[simp, grind =] lemma diffSplit_joinSplit {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    diffSplit (joinSplit u v) = u - v := by
  ext i; rw [diffSplit_def, joinSplit_def, PiLp.sub_apply]
  simp only [i.2, ↓reduceDIte, show ¬ n + i.1 < n by omega, Nat.add_sub_cancel_left, Fin.eta]

/-- Concatenation `joinSplit u v` is coordinatewise nonnegative iff both `u` and `v` are. -/
lemma joinSplit_nonneg_iff {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    (∀ j : Fin (n + n), 0 ≤ joinSplit u v j) ↔ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) := by
  rw [joinSplit_def]; constructor
  · intro h; refine ⟨fun i ↦ by simpa [i.2] using h ⟨i.1, by omega⟩, fun i ↦ ?_⟩
    simpa [show ¬ n + i.1 < n by omega, Nat.add_sub_cancel_left] using h ⟨n + i.1, by omega⟩
  · rintro ⟨hu, hv⟩ j; rw [PiLp.toLp_apply]; split_ifs <;> [exact hu _; exact hv _]

private lemma sum_fin_add_eq {n : ℕ} (f : Fin (n + n) → ℝ) :
    ∑ j : Fin (n + n), f j =
      ∑ i : Fin n, f ⟨i.1, by omega⟩ + ∑ i : Fin n, f ⟨n + i.1, by omega⟩ :=
  Fin.sum_univ_add _

private lemma sum_joinSplit_splitPos_splitNeg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + n), joinSplit (splitPos x) (splitNeg x) j = x.l1Norm := by
  rw [sum_fin_add_eq, ← sum_splitPos_add_sum_splitNeg x]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp [joinSplit_def, i.2, show ¬ n + i.1 < n by omega]

/-- Action of `SortedL1L2.augMatrix A` equals `A` acting on `SortedL1L2.diffSplit`. -/
theorem augMatrix_toEuclideanLin_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin (n + n))) :
    (augMatrix A).toEuclideanLin w = A.toEuclideanLin (diffSplit w) := by
  ext i; rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.toLp_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_fin_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [augMatrix_def, diffSplit_def, Matrix.of_apply, Matrix.of_apply, PiLp.toLp_apply]
  simp only [k.2, ↓reduceDIte, show ¬ n + k.1 < n by omega, Fin.eta, Nat.add_sub_cancel_left]; ring

/-- Exact equivalence between the constrained $\ell_1$ subproblem
$\min_{A x = b} \alpha \|x\|_1 - \langle x, y \rangle$ (for $\alpha \ge 0$) and its nonnegative
linear programming reformulation on `SortedL1L2.augMatrix`. -/
theorem noiseFreeSubproblem_iff_nonnegLP {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin x = b ∧ ∀ x', A.toEuclideanLin x' = b →
        α * x.l1Norm - ⟪x, y⟫_ℝ ≤ α * x'.l1Norm - ⟪x', y⟫_ℝ) ↔
      ((∀ j, 0 ≤ joinSplit (splitPos x) (splitNeg x) j) ∧
        (augMatrix A).toEuclideanLin (joinSplit (splitPos x) (splitNeg x)) = b ∧
        ∀ w : EuclideanSpace ℝ (Fin (n + n)), (∀ j, 0 ≤ w j) →
          (augMatrix A).toEuclideanLin w = b →
          α * (∑ j, joinSplit (splitPos x) (splitNeg x) j) -
              ⟪diffSplit (joinSplit (splitPos x) (splitNeg x)), y⟫_ℝ ≤
            α * (∑ j, w j) - ⟪diffSplit w, y⟫_ℝ) := by
  have hsum_x := sum_joinSplit_splitPos_splitNeg x
  have hdiff_x : diffSplit (joinSplit (splitPos x) (splitNeg x)) = x := by simp
  have hA_x : (augMatrix A).toEuclideanLin (joinSplit (splitPos x) (splitNeg x)) =
      A.toEuclideanLin x := by rw [augMatrix_toEuclideanLin_eq, hdiff_x]
  constructor
  · rintro ⟨hx_feas, hx_min⟩
    refine ⟨(joinSplit_nonneg_iff _ _).mpr ⟨splitPos_nonneg x, splitNeg_nonneg x⟩,
      hA_x ▸ hx_feas, fun w hw_nn hw_feas ↦ ?_⟩
    rw [hsum_x, hdiff_x]
    have hle := hx_min (diffSplit w) (by rwa [← augMatrix_toEuclideanLin_eq])
    have hl1_le : (diffSplit w).l1Norm ≤ ∑ j, w j := by
      rw [EuclideanSpace.l1Norm_def, sum_fin_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [diffSplit_def, PiLp.toLp_apply]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hw_nn _), abs_of_nonneg (hw_nn _)])
    nlinarith
  · rintro ⟨_, hfeas_lp, hmin_lp⟩; refine ⟨hA_x ▸ hfeas_lp, fun x' hx' ↦ ?_⟩
    set w' := joinSplit (splitPos x') (splitNeg x')
    have hw'_diff : diffSplit w' = x' := by simp [w']
    have hle := hmin_lp w' ((joinSplit_nonneg_iff _ _).mpr ⟨splitPos_nonneg x', splitNeg_nonneg x'⟩)
      (by rw [augMatrix_toEuclideanLin_eq, hw'_diff, hx'])
    rwa [hsum_x, hdiff_x, sum_joinSplit_splitPos_splitNeg x', hw'_diff] at hle

/-- Counterexample showing that minimizing the unit linear cost $\mathbf{1}^\top w$ on
`{w ≥ 0 \mid augMatrix A w = b}` does *not* match the minimizers of
$\alpha \|x\|_1 - \langle x, y \rangle$ when $\alpha = 1$ and $y = (2, 0)$. -/
theorem not_lp_unit_cost_equiv_noiseFreeSubproblem :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 1))
      (y : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin (2 + 2))),
      (∀ j, 0 ≤ w j) ∧ (augMatrix A).toEuclideanLin w = b ∧
      (∀ w', (∀ j, 0 ≤ w' j) → (augMatrix A).toEuclideanLin w' = b → ∑ j, w j ≤ ∑ j, w' j) ∧
      ¬ ∀ x', A.toEuclideanLin x' = b →
        1 * (diffSplit w).l1Norm - ⟪diffSplit w, y⟫_ℝ ≤ 1 * x'.l1Norm - ⟪x', y⟫_ℝ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let w : EuclideanSpace ℝ (Fin (2 + 2)) := WithLp.toLp 2 ![0, 1, 0, 0]
  have hdiff_w : diffSplit w = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [diffSplit_def, w]
  have hA_eq : ∀ x : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin x = b ↔ x 0 + x 1 = 1 := fun x ↦
    ⟨fun hx ↦ by simpa [A, b, Matrix.mulVec, dotProduct] using
        congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hx,
      fun hs ↦ by ext i; fin_cases i; simpa [A, b, Matrix.mulVec, dotProduct] using hs⟩
  refine ⟨A, b, y, w, fun j ↦ by fin_cases j <;> norm_num [w],
    by rw [augMatrix_toEuclideanLin_eq, hA_eq, hdiff_w]; norm_num, fun w' hw'_nn hw'_feas ↦ ?_,
    fun hmin ↦ ?_⟩
  · rw [augMatrix_toEuclideanLin_eq, hA_eq] at hw'_feas
    have hle : diffSplit w' 0 + diffSplit w' 1 ≤ ∑ j, w' j := by
      rw [sum_fin_add_eq, Fin.sum_univ_two, Fin.sum_univ_two, diffSplit_def]
      have hnn : ∀ i : Fin 2, 0 ≤ w' ⟨2 + i.1, by omega⟩ := fun i ↦ hw'_nn _
      simp only [Fin.isValue]; linarith [hnn 0, hnn 1]
    have hw_sum : ∑ j, w j = 1 := by rw [Fin.sum_univ_four]; norm_num [w]
    linarith
  · let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hle := hmin x0 ((hA_eq x0).mpr (by norm_num [x0]))
    have hL : 1 * (diffSplit w).l1Norm - ⟪diffSplit w, y⟫_ℝ = 1 := by
      rw [hdiff_w, EuclideanSpace.l1Norm_def, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
      simp [y]
    have hR : 1 * x0.l1Norm - ⟪x0, y⟫_ℝ = -1 := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
      simp [x0, y]; norm_num
    linarith

end NoiseFreeDCA

/-! ### 2. Noisy DCA and ADMM subproblem optimality -/

section NoisyDCAAndADMM

/-- Convex DC component $G(x) = \alpha \|x\|_1 + \frac{1}{2} \|A x - b\|_2^2$ of the noisy
splitting. -/
noncomputable def noisySplitG {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * x.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2

lemma noisySplitG_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    noisySplitG A b α x = α * x.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [noisySplitG]

/-- Second DC component $H(x) = \alpha \|x\|_1 - \lambda R_\omega(x)$ of the noisy splitting. -/
noncomputable def noisySplitH {n : ℕ} (ω : Fin n → ℝ) (lam α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := α * x.l1Norm - lam * sortedL1L2 ω x

lemma noisySplitH_def {n : ℕ} (ω : Fin n → ℝ) (lam α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    noisySplitH ω lam α x = α * x.l1Norm - lam * sortedL1L2 ω x := by rw [noisySplitH]

/-- Noisy DC decomposition identity:
`noisyObj ω A b lam x = noisySplitG A b α x - noisySplitH ω lam α x`. -/
theorem noisyObj_eq_split {m n : ℕ} (ω : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    noisyObj ω A b lam x = noisySplitG A b α x - noisySplitH ω lam α x := by
  rw [noisyObj_def, noisySplitG_def, noisySplitH_def]; ring

/-- Global convexity of `SortedL1L2.noisySplitG` on `Set.univ` for $0 \le \alpha$. -/
theorem convexOn_noisySplitG {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (noisySplitG A b α) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  have hl1 : (a • x + c • y).l1Norm ≤ a * x.l1Norm + c * y.l1Norm :=
    convexOn_l1Norm.2 (Set.mem_univ x) (Set.mem_univ y) ha hc hac
  set ux := A.toEuclideanLin x - b; set uy := A.toEuclideanLin y - b
  have hlin : A.toEuclideanLin (a • x + c • y) - b = a • ux + c • uy := by
    rw [show b = (a + c) • b by rw [hac, one_smul], show ux = A.toEuclideanLin x - b from rfl,
      show uy = A.toEuclideanLin y - b from rfl, map_add, map_smul, map_smul]; module
  have hsq : ‖a • ux + c • uy‖ ^ 2 ≤ (a * ‖ux‖ + c * ‖uy‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ((norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]))
  have hq : (a * ‖ux‖ + c * ‖uy‖) ^ 2 ≤ a * ‖ux‖ ^ 2 + c * ‖uy‖ ^ 2 := by
    have hd : (a + c) * (a * ‖ux‖ ^ 2 + c * ‖uy‖ ^ 2) - (a * ‖ux‖ + c * ‖uy‖) ^ 2 =
        a * c * (‖ux‖ - ‖uy‖) ^ 2 := by ring
    rw [hac, one_mul] at hd; nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg (‖ux‖ - ‖uy‖))]
  rw [noisySplitG_def, noisySplitG_def, noisySplitG_def, hlin, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- `SortedL1L2.noisySplitH ω lam α` is *never* globally convex on `Set.univ` for any
sorted weight `ω`, any `0 < lam`, and any `α : ℝ`. -/
theorem not_convexOn_noisySplitH {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ) : ¬ ConvexOn ℝ Set.univ (noisySplitH ω lam α) := by
  rw [show noisySplitH ω lam α = fun x ↦ α * x.l1Norm - lam * sortedL1L2 ω x from
    funext (noisySplitH_def ω lam α)]
  exact not_convexOn_l1_sub_sorted hω hlam α

/-- Exact Fréchet derivative of `SortedL1L2.noisySplitH ω lam α` on the open chamber of nonzero
vectors with strictly decreasing coordinate magnitudes. -/
theorem hasFDerivAt_noisySplitH_of_strictAnti {n : ℕ} {ω : Fin n → ℝ} (hω : IsSortedWeight ω)
    (lam α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, x i ≠ 0)
    (hx_anti : StrictAnti (fun i ↦ |x i|)) :
    HasFDerivAt (noisySplitH ω lam α) (innerSL ℝ (α • coordSign x - (lam * (sortedDenom ω x)⁻¹) •
      hadamard ω (coordSign x) + (lam * (sortedNumerator ω x / sortedDenom ω x ^ 3)) •
        hadamard (fun i ↦ (1 - ω i) ^ 2) x)) x := by
  have h1 := (hasFDerivAt_noiseFreeSplitH_of_strictAnti hω 0 hx₀ hx_anti).const_mul lam
  have hl1 := ((innerSL ℝ (coordSign x)).hasFDerivAt.congr_of_eventuallyEq
    (l1Norm_eventuallyEq_innerSL hx₀ hx_anti)).const_mul α
  rw [show noisySplitH ω lam α = fun y ↦ α * y.l1Norm + lam * noiseFreeSplitH ω 0 y by
    funext y; rw [noisySplitH_def, noiseFreeSplitH_def, zero_mul, zero_sub]; ring]
  refine (hl1.add h1).congr_fderiv ?_; ext v
  simp only [_root_.add_apply, _root_.smul_apply, innerSL_apply_apply, zero_smul, zero_sub,
    inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left, smul_eq_mul]; ring

/-- Counterexample showing that substituting $\mathrm{sign}(\omega \odot x)$ for
$\omega \odot \mathrm{sign}(x)$ fails to produce the Fréchet gradient of `SortedL1L2.noisySplitH`
at $(2, 1)$ with $\omega = [1/2, 1]$ and $\lambda = 1$. -/
theorem not_hasFDerivAt_noisySplitH_paperSubgrad (α : ℝ) :
    let ω : Fin 2 → ℝ := ![1 / 2, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let yPaper : EuclideanSpace ℝ (Fin 2) :=
      α • coordSign x - (sortedDenom ω x)⁻¹ • coordSign (hadamard ω x) +
        (sortedNumerator ω x / sortedDenom ω x ^ 3) • hadamard (fun i ↦ (1 - ω i) ^ 2) x
    ¬ HasFDerivAt (noisySplitH ω 1 α) (innerSL ℝ yPaper) x := by
  intro ω x yPaper; rw [show noisySplitH ω 1 α = noiseFreeSplitH ω α from
    funext fun z ↦ by rw [noisySplitH_def, noiseFreeSplitH_def, one_mul]]
  exact not_hasFDerivAt_noiseFreeSplitH_paperSubgrad α

/-- Variable-splitting equivalence between the unconstrained noisy DCA subproblem and its
equality-constrained reformulation under $x = z$. -/
theorem noisySubproblem_iff_split {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (x z : EuclideanSpace ℝ (Fin n)) :
    (x = z ∧ ∀ x', α * x.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 - ⟪x, y⟫_ℝ ≤
        α * x'.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x' - b‖ ^ 2 - ⟪x', y⟫_ℝ) ↔
      (x = z ∧ ∀ x' z', x' = z' → α * z.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 -
        ⟪z, y⟫_ℝ ≤ α * z'.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x' - b‖ ^ 2 - ⟪z', y⟫_ℝ) :=
  ⟨fun ⟨hxz, h⟩ ↦ ⟨hxz, fun x' _ h' ↦ hxz ▸ h' ▸ h x'⟩,
    fun ⟨hxz, h⟩ ↦ ⟨hxz, fun x' ↦ hxz ▸ h x' x' rfl⟩⟩

/-- Augmented Lagrangian
$L_\delta(x, z; v) = \alpha \|z\|_1 + \frac{1}{2} \|A x - b\|_2^2 - \langle z, y \rangle +
\frac{\delta}{2} \|x - z + v\|_2^2$ for ADMM on the noisy DCA subproblem. -/
noncomputable def noisyAugLagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α δ : ℝ)
    (x z v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α * z.l1Norm + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 - ⟪z, y⟫_ℝ +
    (δ / 2 : ℝ) * ‖x - z + v‖ ^ 2

lemma noisyAugLagrangian_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α δ : ℝ)
    (x z v : EuclideanSpace ℝ (Fin n)) :
    noisyAugLagrangian A b y α δ x z v = α * z.l1Norm + (1 / 2 : ℝ) *
      ‖A.toEuclideanLin x - b‖ ^ 2 - ⟪z, y⟫_ℝ + (δ / 2 : ℝ) * ‖x - z + v‖ ^ 2 := by
  rw [noisyAugLagrangian]

/-- Positive definite ADMM normal matrix $A^\top A + \delta I$. -/
noncomputable def admmNormalMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + δ • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma admmNormalMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    admmNormalMatrix A δ = Aᵀ * A + δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [admmNormalMatrix]

private lemma toEuclideanLin_transpose_inner_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  rw [show Aᵀ = Aᴴ from (Matrix.conjTranspose_eq_transpose_of_trivial A).symm,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Quadratic form identity for `SortedL1L2.admmNormalMatrix`:
`⟪x, (admmNormalMatrix A δ).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 + δ * ‖x‖ ^ 2`. -/
theorem inner_admmNormalMatrix_self_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (admmNormalMatrix A δ).toEuclideanLin x⟫_ℝ = ‖A.toEuclideanLin x‖ ^ 2 + δ * ‖x‖ ^ 2 := by
  rw [admmNormalMatrix_def, map_add, map_smul, Matrix.toLpLin_mul_same 2, Matrix.toLpLin_one 2,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm,
    toEuclideanLin_transpose_inner_eq, real_inner_self_eq_norm_sq]

/-- Positive definiteness of `SortedL1L2.admmNormalMatrix A δ` for $0 < \delta$. -/
theorem admmNormalMatrix_posDef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (admmNormalMatrix A δ).PosDef :=
  admmNormalMatrix_def A δ ▸ Matrix.PosDef.posSemidef_add
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A) (Matrix.PosDef.one.smul hδ)

/-- Invertibility (`IsUnit det`) of `SortedL1L2.admmNormalMatrix A δ` for $0 < \delta$. -/
theorem isUnit_det_admmNormalMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ}
    (hδ : 0 < δ) : IsUnit (admmNormalMatrix A δ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (admmNormalMatrix_posDef A hδ).isUnit

private lemma noisyAugLagrangian_x_diff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α δ : ℝ)
    (x x' z v : EuclideanSpace ℝ (Fin n)) :
    noisyAugLagrangian A b y α δ x' z v - noisyAugLagrangian A b y α δ x z v =
      (1 / 2 : ℝ) * (‖A.toEuclideanLin (x' - x)‖ ^ 2 + δ * ‖x' - x‖ ^ 2) +
        ⟪x' - x, (admmNormalMatrix A δ).toEuclideanLin x -
          (Aᵀ.toEuclideanLin b + δ • (z - v))⟫_ℝ := by
  rw [noisyAugLagrangian_def, noisyAugLagrangian_def]; set d := x' - x
  have hnormA : ‖A.toEuclideanLin x' - b‖ ^ 2 = ‖A.toEuclideanLin d‖ ^ 2 +
      2 * ⟪A.toEuclideanLin d, A.toEuclideanLin x - b⟫_ℝ + ‖A.toEuclideanLin x - b‖ ^ 2 := by
    rw [show A.toEuclideanLin x' - b = A.toEuclideanLin d + (A.toEuclideanLin x - b) by
      rw [show d = x' - x from rfl, map_sub]; abel, norm_add_sq_real]
  have hnormzv : ‖x' - z + v‖ ^ 2 = ‖d‖ ^ 2 + 2 * ⟪d, x - z + v⟫_ℝ + ‖x - z + v‖ ^ 2 := by
    rw [show x' - z + v = d + (x - z + v) by rw [show d = x' - x from rfl]; abel,
      norm_add_sq_real]
  have hinner : ⟪d, (admmNormalMatrix A δ).toEuclideanLin x -
        (Aᵀ.toEuclideanLin b + δ • (z - v))⟫_ℝ =
      ⟪A.toEuclideanLin d, A.toEuclideanLin x - b⟫_ℝ + δ * ⟪d, x - z + v⟫_ℝ := by
    rw [admmNormalMatrix_def, map_add, map_smul, Matrix.toLpLin_mul_same 2, Matrix.toLpLin_one 2]
    change ⟪d, Aᵀ.toEuclideanLin (A.toEuclideanLin x) + δ • x -
      (Aᵀ.toEuclideanLin b + δ • (z - v))⟫_ℝ = _
    rw [show Aᵀ.toEuclideanLin (A.toEuclideanLin x) + δ • x -
      (Aᵀ.toEuclideanLin b + δ • (z - v)) = Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) +
      δ • (x - z + v) by rw [map_sub]; module, inner_add_right, real_inner_smul_right,
      real_inner_comm (Aᵀ.toEuclideanLin _) d, toEuclideanLin_transpose_inner_eq,
      real_inner_comm]
  rw [hnormA, hnormzv, hinner]; ring

/-- Necessary and sufficient normal-equation optimality for the $x$-subproblem of
`SortedL1L2.noisyAugLagrangian` when $0 < \delta$: $x$ minimizes $x' \mapsto L_\delta(x', z; v)$
iff $(A^\top A + \delta I) x = A^\top b + \delta (z - v)$. -/
theorem isMinOn_noisyAugLagrangian_x_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x z v : EuclideanSpace ℝ (Fin n)) :
    (∀ x', noisyAugLagrangian A b y α δ x z v ≤ noisyAugLagrangian A b y α δ x' z v) ↔
      (admmNormalMatrix A δ).toEuclideanLin x = Aᵀ.toEuclideanLin b + δ • (z - v) := by
  set M := admmNormalMatrix A δ; set r := Aᵀ.toEuclideanLin b + δ • (z - v); constructor
  · intro hmin; by_contra hne
    set w := M.toEuclideanLin x - r; set s := ‖A.toEuclideanLin w‖ ^ 2 + δ * ‖w‖ ^ 2
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hs_pos : 0 < s := by positivity
    set t := ‖w‖ ^ 2 / s; have ht_pos : 0 < t := div_pos hw_pos hs_pos
    have hdiff := noisyAugLagrangian_x_diff A b y α δ x (x - t • w) z v
    rw [show x - t • w - x = (-t) • w by module, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos ht_pos, real_inner_smul_left, real_inner_self_eq_norm_sq] at hdiff
    have hts : t * s = ‖w‖ ^ 2 := div_mul_cancel₀ _ hs_pos.ne'
    have hle := sub_nonneg.mpr (hmin (x - t • w))
    rw [hdiff, show (t * ‖A.toEuclideanLin w‖) ^ 2 + δ * (t * ‖w‖) ^ 2 = t * (t * s) by ring,
      hts] at hle; linarith [mul_pos ht_pos hw_pos]
  · intro heq x'; have hdiff := noisyAugLagrangian_x_diff A b y α δ x x' z v
    rw [heq, sub_self, inner_zero_right, add_zero] at hdiff
    nlinarith [sq_nonneg (‖A.toEuclideanLin (x' - x)‖), sq_nonneg (‖x' - x‖)]

/-- Explicit matrix-inverse characterization of $x$-subproblem optimality for
`SortedL1L2.noisyAugLagrangian` when $0 < \delta$:
$x = (A^\top A + \delta I)^{-1} (A^\top b + \delta(z - v))$. -/
theorem isMinOn_noisyAugLagrangian_x_iff_eq_inv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x z v : EuclideanSpace ℝ (Fin n)) :
    (∀ x', noisyAugLagrangian A b y α δ x z v ≤ noisyAugLagrangian A b y α δ x' z v) ↔
      x = (admmNormalMatrix A δ)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b + δ • (z - v)) := by
  rw [isMinOn_noisyAugLagrangian_x_iff A b y α hδ x z v]
  have hu := isUnit_det_admmNormalMatrix A hδ
  constructor <;> intro h <;> [rw [← h]; rw [h]] <;>
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2] <;>
    simp only [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu,
      Matrix.toLpLin_one 2, LinearMap.id_apply]

/-- Counterexample showing that $(A^\top A + \delta I)^{-1} (A^\top b + \delta (z + v))$
(with $+v$ instead of $-v$) fails $x$-subproblem optimality for `SortedL1L2.noisyAugLagrangian`
whenever $0 < \delta$ and $v \ne 0$. -/
theorem not_isMinOn_noisyAugLagrangian_x_paper {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (z : EuclideanSpace ℝ (Fin n)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) :
    let xPaper := (admmNormalMatrix A δ)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b + δ • (z + v))
    ¬ ∀ x', noisyAugLagrangian A b y α δ xPaper z v ≤ noisyAugLagrangian A b y α δ x' z v := by
  intro xPaper hmin; rw [isMinOn_noisyAugLagrangian_x_iff A b y α hδ xPaper z v] at hmin
  have hLHS : (admmNormalMatrix A δ).toEuclideanLin xPaper = Aᵀ.toEuclideanLin b + δ • (z + v) := by
    rw [show xPaper = _ from rfl, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2,
      Matrix.mul_nonsing_inv _ (isUnit_det_admmNormalMatrix A hδ),
      Matrix.toLpLin_one 2, LinearMap.id_apply]
  have hzero : (2 * δ) • v = 0 := by
    rw [show (2 * δ) • v = (Aᵀ.toEuclideanLin b + δ • (z + v)) -
      (Aᵀ.toEuclideanLin b + δ • (z - v)) by module, ← hLHS, hmin, sub_self]
  rcases smul_eq_zero.mp hzero with h2δ | hv0 <;> [linarith; exact hv hv0]

/-- Exact closed-form soft-thresholding optimality for the $z$-subproblem of
`SortedL1L2.noisyAugLagrangian` when $0 < \delta$ and $0 \le \alpha$:
$z$ minimizes $z' \mapsto L_\delta(x, z'; v)$ iff
$z = \mathrm{softThreshold}(\alpha / \delta, x + v + \delta^{-1} y)$. -/
theorem isMinOn_noisyAugLagrangian_z_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (x z v : EuclideanSpace ℝ (Fin n)) :
    (∀ z', noisyAugLagrangian A b y α δ x z v ≤ noisyAugLagrangian A b y α δ x z' v) ↔
      z = EuclideanSpace.softThreshold (α / δ) (x + v + δ⁻¹ • y) := by
  set w := x + v + δ⁻¹ • y
  set C : ℝ := (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 - ⟪x + v, y⟫_ℝ - (2 * δ)⁻¹ * ‖y‖ ^ 2
  have hid : ∀ z' : EuclideanSpace ℝ (Fin n),
      noisyAugLagrangian A b y α δ x z' v =
        δ * ((1 / 2 : ℝ) * ‖w - z'‖ ^ 2 + (α / δ) * ∑ i : Fin n, |z' i|) + C := fun z' ↦ by
    have hnorm : ‖w - z'‖ ^ 2 =
        ‖x - z' + v‖ ^ 2 + 2 * δ⁻¹ * ⟪x - z' + v, y⟫_ℝ + (δ⁻¹) ^ 2 * ‖y‖ ^ 2 := by
      rw [show w - z' = (x - z' + v) + δ⁻¹ • y by rw [show w = x + v + δ⁻¹ • y from rfl]; abel,
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
        real_inner_smul_right]; ring
    rw [noisyAugLagrangian_def, EuclideanSpace.l1Norm_def, hnorm,
      show ⟪x - z' + v, y⟫_ℝ = ⟪x + v, y⟫_ℝ - ⟪z', y⟫_ℝ by
        rw [show x - z' + v = (x + v) - z' by abel, inner_sub_left],
      show C = (1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 - ⟪x + v, y⟫_ℝ -
        (2 * δ)⁻¹ * ‖y‖ ^ 2 from rfl]
    field_simp [hδ.ne']; ring
  simp_rw [hid, add_le_add_iff_right, mul_le_mul_iff_right₀ hδ]
  exact EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (div_nonneg hα hδ.le) w z

/-- Coordinatewise piecewise formula for `EuclideanSpace.softThreshold a x i` when $0 \le a$. -/
theorem euclideanSpace_softThreshold_eq_piecewise {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    EuclideanSpace.softThreshold a x i =
      if x i < -a then x i + a else if x i ≤ a then 0 else x i - a := by
  rw [EuclideanSpace.softThreshold_apply]; split_ifs with hlt hle
  · exact Real.softThreshold_of_le_neg ha hlt.le
  · exact Real.softThreshold_of_abs_le (abs_le.mpr ⟨not_lt.mp hlt, hle⟩)
  · exact Real.softThreshold_of_ge ha (not_le.mp hle).le

/-- Counterexample showing that the dual-sign variant
`EuclideanSpace.softThreshold (α / δ) (x - v + y)` fails $z$-subproblem optimality for
`SortedL1L2.noisyAugLagrangian` at $A = 0, b = 0, x = 0, y = 0, v = (2), \alpha = \delta = 1$. -/
theorem not_isMinOn_noisyAugLagrangian_z_paper_of_v_ne_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let b : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := 0; let x : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let zPaper := EuclideanSpace.softThreshold (1 / 1) (x - v + y)
    ¬ ∀ z', noisyAugLagrangian A b y 1 1 x zPaper v ≤ noisyAugLagrangian A b y 1 1 x z' v := by
  intro A b y x v zPaper hmin
  rw [isMinOn_noisyAugLagrangian_z_iff A b y (by norm_num) (by norm_num) x zPaper v] at hmin
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hmin
  dsimp only [zPaper] at h0
  rw [euclideanSpace_softThreshold_eq_piecewise (by norm_num),
    euclideanSpace_softThreshold_eq_piecewise (by norm_num)] at h0
  simp [x, y, v] at h0; norm_num at h0

/-- Counterexample showing that omitting the $\delta^{-1}$ factor on $y$ in
`EuclideanSpace.softThreshold (α / δ) (x - v + y)` fails $z$-subproblem optimality for
`SortedL1L2.noisyAugLagrangian` even when $v = 0$ (at $\delta = 2$, $y = (2)$, $\alpha = 1$). -/
theorem not_isMinOn_noisyAugLagrangian_z_paper_of_delta_ne_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let b : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]; let x : EuclideanSpace ℝ (Fin 1) := 0
    let v : EuclideanSpace ℝ (Fin 1) := 0
    let zPaper := EuclideanSpace.softThreshold (1 / 2) (x - v + y)
    ¬ ∀ z', noisyAugLagrangian A b y 1 2 x zPaper v ≤ noisyAugLagrangian A b y 1 2 x z' v := by
  intro A b y x v zPaper hmin
  rw [isMinOn_noisyAugLagrangian_z_iff A b y (by norm_num) (by norm_num) x zPaper v] at hmin
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hmin
  dsimp only [zPaper] at h0
  rw [euclideanSpace_softThreshold_eq_piecewise (by norm_num),
    euclideanSpace_softThreshold_eq_piecewise (by norm_num)] at h0
  simp [x, y, v] at h0; norm_num at h0

end NoisyDCAAndADMM

end Papers.arxiv_2308_04125

end
