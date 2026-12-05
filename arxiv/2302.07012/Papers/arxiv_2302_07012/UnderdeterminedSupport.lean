/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07012.BayesianInverseProblems

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Polyhedral Support Geometry, Cone Closure, and Counterexamples for Underdetermined Problems

This module formalizes Corollary 3.2, the Subsection 5.3
regularization-scale invariance remark, and the 3D Lasso counterexamples to the subspace and
convexity claims of Corollary 3.2 Part 2 from Jasper M. Everink, Yiqiu Dong, and Martin S.
Andersen, *Sparse Bayesian Inference with Regularized Gaussian Distributions*
(`arXiv:2302.07012v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_07012.subdiff_inter_range_nonempty_iff_of_mem_polyhedralPartition`: cell
  invariance
  of the source condition `∂f(x) ∩ range Aᵀ ≠ ∅` on each cell `F ∈ polyhedralPartition f`.
* `Papers.arxiv_2302_07012.support_underdeterminedSol_eq_biUnion_closure`: finite cell-closure
  union
  decomposition `(μq.map (underdeterminedSol A f)).support = ⋃ F ∈ activeCells, closure F`.
* `Papers.arxiv_2302_07012.support_underdeterminedSol_isCone_of_posHomog`,
  `Papers.arxiv_2302_07012.support_underdeterminedSol_smul_of_symm_posHomog`, and
  `Papers.arxiv_2302_07012.support_underdeterminedSol_indicator_cone_add_posHomog`: positive-cone
  and
  symmetric-cone closure properties of the underdetermined support under positive homogeneity,
  symmetry, and cone-indicator splitting `f = χ_C + g`.
* `Papers.arxiv_2302_07012.support_underdeterminedSol_scale_invariant`: invariance of the
  underdetermined
  support under positive rescaling `γ • f` (`0 < γ`).
* `Papers.arxiv_2302_07012.underdetermined_lasso_support_not_convex_fin_three`: concrete `Fin 3`
  rank-deficient operator `A = ![![3, 0, 2], ![0, 3, 2]]` with Gaussian data `μq = N(0, I₂)`
  showing that for both `f₁(x) = ‖x‖₁` (symmetric and positively homogeneous) and
  `f₂(x) = χ_{ℝ_+³}(x) + ‖x‖₁` (`HasPolyhedralEpigraph` and `IsWellPosedUnderdetermined`),
  `e₀, e₁ ∈ supp(x⋆)` whereas `(1/2) • e₀ + (1/2) • e₁ ∉ supp(x⋆)`, refuting both convexity and
  linear-subspace structure.

## Source correspondence

Read against `arXiv:2302.07012v1` (`main.tex`, lines 701–714, 973):
* `\label{cor:support}` Part 1 (`main.tex:701–706`):
  `Papers.arxiv_2302_07012.subdiff_inter_range_nonempty_iff_of_mem_polyhedralPartition`,
  `Papers.arxiv_2302_07012.support_underdeterminedSol_eq_biUnion_closure`.
* `\label{cor:support}` Part 2 (`main.tex:708–709`):
  `Papers.arxiv_2302_07012.support_underdeterminedSol_isCone_of_posHomog`,
  `Papers.arxiv_2302_07012.support_underdeterminedSol_smul_of_symm_posHomog`,
  `Papers.arxiv_2302_07012.support_underdeterminedSol_indicator_cone_add_posHomog`,
  `Papers.arxiv_2302_07012.underdetermined_lasso_support_not_convex_fin_three`.
* Subsection 5.3 regularization-scale invariance (`main.tex:973`):
  `Papers.arxiv_2302_07012.support_underdeterminedSol_scale_invariant`.

## Formalization Notes

1. **Support geometry under positive homogeneity and symmetry (`arXiv:2302.07012v1`,
   `main.tex:708–709`)**: Corollary 3.2 Part 2 asserts that if $f$ is symmetric and positively
   homogeneous then $\mathrm{supp}(x^\star)$ is a linear subspace, and if $f = \chi_C + g$ with
   closed convex $C$ and symmetric positively homogeneous $g$ then $\mathrm{supp}(x^\star)$ is
   convex. On $\mathbb{R}^3$ with $A = \begin{pmatrix} 3 & 0 & 2 \\ 0 & 3 & 2 \end{pmatrix}$ and
   $\hat{q} \sim \mathcal{N}(0, I_2)$, both $f_1(x) = \|x\|_1$ and
   $f_2(x) = \chi_{\mathbb{R}_+^3}(x) + \|x\|_1$ satisfy Assumption 2.5 and Hadamard
   well-posedness, have $(1, 0, 0), (0, 1, 0) \in \mathrm{supp}(x^\star)$, yet
   $(\tfrac{1}{2}, \tfrac{1}{2}, 0) \notin \mathrm{supp}(x^\star)$
   (`Papers.arxiv_2302_07012.underdetermined_lasso_support_not_convex_fin_three`). The
   unconditional
   geometric properties are positive-cone closure under positive homogeneity, full scalar-cone
   closure when $f$ is also symmetric, and nonnegative-cone closure when $C$ is a convex cone
   containing $0$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Matrix InnerProductSpace RealInnerProductSpace Pointwise Topology

namespace Papers.arxiv_2302_07012

open ProbabilityTheory

private lemma coe_mul_ereal_ne_bot {γ : ℝ} (hγ : 0 < γ) {a : EReal} :
    ((γ : EReal) * a ≠ ⊥) ↔ a ≠ ⊥ := by
  cases a with
  | bot => simp [EReal.coe_mul_bot_of_pos hγ]
  | top => simp [EReal.coe_mul_top_of_pos hγ]
  | coe r => simp [← EReal.coe_mul]

private lemma coe_mul_ereal_ne_top {γ : ℝ} (hγ : 0 < γ) {a : EReal} :
    ((γ : EReal) * a ≠ ⊤) ↔ a ≠ ⊤ := by
  cases a with
  | bot => simp [EReal.coe_mul_bot_of_pos hγ]
  | top => simp [EReal.coe_mul_top_of_pos hγ]
  | coe r => simp [← EReal.coe_mul]

/-! ### Polyhedral cell invariance, cones, and scale invariance (Corollary 3.2 & Subsection 5.3) -/

section PolyhedralUnderdeterminedSupport
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Cell invariance of the range source condition** (Corollary 3.2, Part 1a).
If `F ∈ polyhedralPartition f` and `x, y ∈ F`, then `∂f(x) ∩ range Aᵀ` is nonempty if and only
if `∂f(y) ∩ range Aᵀ` is nonempty. -/
theorem subdiff_inter_range_nonempty_iff_of_mem_polyhedralPartition
    (A : Matrix κ ι ℝ) {f : EuclideanSpace ℝ ι → EReal}
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ F) (hy : y ∈ F) :
    (by classical exact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
      Set.range Aᵀ.toEuclideanLin).Nonempty) ↔
    (by classical exact (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y ∩
      Set.range Aᵀ.toEuclideanLin).Nonempty) := by
  classical
  rw [← cellSubdiff_eq_subdifferential hF hx, ← cellSubdiff_eq_subdifferential hF hy]

/-- **Finite polyhedral union formula for underdetermined support** (Corollary 3.2, Part 1b).
Under `HasPolyhedralEpigraph f`, `IsWellPosedUnderdetermined A f`, and `μq.support = univ`, the
support of `μq.map (underdeterminedSol A f)` is the finite union `⋃ F ∈ activeCells, closure F`,
where `activeCells = {F ∈ polyhedralPartition f | (cellSubdiff f F ∩ range Aᵀ).Nonempty}`. -/
theorem support_underdeterminedSol_eq_biUnion_closure {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    (hwp : IsWellPosedUnderdetermined A f) {μq : Measure (EuclideanSpace ℝ κ)}
    (hsupp : μq.support = Set.univ) :
    let activeCells : Set (Set (EuclideanSpace ℝ ι)) :=
      {F ∈ polyhedralPartition f |
        by classical exact (cellSubdiff f F ∩ Set.range Aᵀ.toEuclideanLin).Nonempty}
    activeCells ⊆ polyhedralPartition f ∧
      (μq.map (underdeterminedSol A f)).support = ⋃ F ∈ activeCells, closure F := by
  classical
  dsimp only
  let activeCells : Set (Set (EuclideanSpace ℝ ι)) :=
    {F ∈ polyhedralPartition f | (cellSubdiff f F ∩ Set.range Aᵀ.toEuclideanLin).Nonempty}
  have hact_sub : activeCells ⊆ polyhedralPartition f := fun _ h ↦ h.1
  refine ⟨hact_sub, ?_⟩
  have hγ := hf.inGamma0
  rw [support_underdeterminedSol_eq_closure hγ.isProper hγ.convex_epigraph hwp hsupp]
  have hset_eq : {x ∈ erealDom f |
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
        Set.range Aᵀ.toEuclideanLin).Nonempty} = ⋃ F ∈ activeCells, F := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, activeCells]
    constructor
    · rintro ⟨hx_dom, hne⟩
      have hcell_mem : polyhedralCell f x ∈ polyhedralPartition f :=
        mem_polyhedralPartition_iff.mpr ⟨x, hx_dom, rfl⟩
      refine ⟨polyhedralCell f x, ⟨hcell_mem, ?_⟩, mem_polyhedralCell_self hx_dom⟩
      rwa [cellSubdiff_eq_subdifferential hcell_mem (mem_polyhedralCell_self hx_dom)]
    · rintro ⟨F, ⟨hF, hne⟩, hxF⟩
      have hx_dom : x ∈ erealDom f := by
        obtain ⟨y, -, rfl⟩ := mem_polyhedralPartition_iff.mp hF
        exact polyhedralCell_subset_erealDom f y hxF
      refine ⟨hx_dom, ?_⟩
      rwa [← cellSubdiff_eq_subdifferential hF hxF]
  rw [hset_eq, (hf.finite_polyhedralPartition.subset hact_sub).closure_biUnion]

private lemma subdifferential_smul_arg_eq {f : EuclideanSpace ℝ ι → EReal}
    (hpos : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = (c : EReal) * f x)
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ ι) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (c • x) =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
  have hiff (u : EuclideanSpace ℝ ι) :
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (c • u) ⊆
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f u := by
    intro v hv
    have hcu_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hv
    have hcu_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv
    have hbot : f u ≠ ⊥ := (coe_mul_ereal_ne_bot hc).mp (hpos c hc u ▸ hcu_bot)
    have htop : f u ≠ ⊤ := (coe_mul_ereal_ne_top hc).mp (hpos c hc u ▸ hcu_top)
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hbot, htop, fun z ↦ ?_⟩
    have hz' := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hv (c • z)
    rw [hpos c hc u, hpos c hc z, ← smul_sub, innerₗ_apply_apply, real_inner_smul_left] at hz'
    rw [innerₗ_apply_apply]
    rcases eq_or_ne (f z) ⊤ with hzt | hzt
    · rw [hzt]; exact le_top
    · have hz_bot : f z ≠ ⊥ := by
        have hbot' := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ _) hv (c • z)
        rw [hpos c hc z] at hbot'
        exact (coe_mul_ereal_ne_bot hc).mp hbot'
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hzt hz_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hzt hz_bot,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
      have hmul : c * ((f u).toReal + ⟪z - u, v⟫_ℝ) ≤ c * (f z).toReal := by linarith
      exact le_of_mul_le_mul_left hmul hc
  ext v; constructor
  · exact fun hv ↦ hiff x hv
  · intro hv
    have hbot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hv
    have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv
    have hx_bot : f (c • x) ≠ ⊥ := by rw [hpos c hc x]; exact (coe_mul_ereal_ne_bot hc).mpr hbot
    have hx_top : f (c • x) ≠ ⊤ := by rw [hpos c hc x]; exact (coe_mul_ereal_ne_top hc).mpr htop
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hx_bot, hx_top, fun z ↦ ?_⟩
    have hz' := TauCeti.add_le_of_mem_subdifferential (innerₗ _) hv (c⁻¹ • z)
    rw [innerₗ_apply_apply] at hz'
    rw [hpos c hc x, innerₗ_apply_apply]
    rcases eq_or_ne (f z) ⊤ with hzt | hzt
    · rw [hzt]; exact le_top
    · have hz_bot : f z ≠ ⊥ := by
        have hbot' := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ _) hv (c⁻¹ • z)
        rw [hpos c⁻¹ (inv_pos.mpr hc) z] at hbot'
        exact (coe_mul_ereal_ne_bot (inv_pos.mpr hc)).mp hbot'
      rw [hpos c⁻¹ (inv_pos.mpr hc) z, ← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hzt hz_bot,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hzt hz_bot,
        ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsub_eq : c⁻¹ • z - x = c⁻¹ • (z - c • x) := by
        rw [smul_sub, inv_smul_smul₀ hc.ne']
      rw [hsub_eq, real_inner_smul_left] at hz'
      have hmul := mul_le_mul_of_nonneg_left hz' hc.le
      have hid : c * (c⁻¹ * ⟪z - c • x, v⟫_ℝ) = ⟪z - c • x, v⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      have hid2 : c * (c⁻¹ * (f z).toReal) = (f z).toReal := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      linarith

private lemma subdifferential_neg_arg_eq {f : EuclideanSpace ℝ ι → EReal}
    (hsym : ∀ x, f (-x) = f x) (x : EuclideanSpace ℝ ι) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (-x) =
      -TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
  ext v; simp only [TauCeti.mem_subdifferential_iff, hsym x, Set.mem_neg, innerₗ_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · have hz := h (-z)
    rw [hsym z, show -z - -x = -(z - x) by abel, inner_neg_left, ← inner_neg_right] at hz
    exact hz
  · have hz := h (-z)
    rw [hsym z, show -z - x = -(z - -x) by abel, inner_neg_left, inner_neg_right, neg_neg] at hz
    exact hz

/-- **Cone closure of underdetermined support under positive homogeneity** (repaired Corollary 3.2,
Part 2a). If `f` is positively homogeneous (`f (c • x) = c * f x` for `c > 0`), then the
underdetermined support is closed under multiplication by positive scalars `c > 0`, and under
`0 ≤ c` when `0` belongs to the support (which holds whenever `0 ∈ ∂f(0)`). -/
theorem support_underdeterminedSol_isCone_of_posHomog {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hwp : IsWellPosedUnderdetermined A f)
    (hpos : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = (c : EReal) * f x)
    {μq : Measure (EuclideanSpace ℝ κ)} (hsupp : μq.support = Set.univ) :
    (∀ c : ℝ, 0 < c → ∀ x ∈ (μq.map (underdeterminedSol A f)).support,
      c • x ∈ (μq.map (underdeterminedSol A f)).support) ∧
    ((0 : EuclideanSpace ℝ ι) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f 0 →
      ∀ c : ℝ, 0 ≤ c → ∀ x ∈ (μq.map (underdeterminedSol A f)).support,
        c • x ∈ (μq.map (underdeterminedSol A f)).support) := by
  classical
  rw [support_underdeterminedSol_eq_closure hprop hconv hwp hsupp]
  let D := {x ∈ erealDom f |
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
      Set.range Aᵀ.toEuclideanLin).Nonempty}
  have hD_pos (c : ℝ) (hc : 0 < c) : ∀ x ∈ D, c • x ∈ D := fun x ⟨hx_dom, v, hv_sub, q, hq⟩ ↦ by
    refine ⟨?_, v, ?_, q, hq⟩
    · rw [mem_erealDom_iff, hpos c hc x]
      exact (coe_mul_ereal_ne_top hc).mpr (mem_erealDom_iff.mp hx_dom)
    · rwa [subdifferential_smul_arg_eq hpos hc x]
  have hcl_pos (c : ℝ) (hc : 0 < c) : ∀ x ∈ closure D, c • x ∈ closure D := fun x hx ↦ by
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    obtain ⟨y, hyD, hyx⟩ := hx (ε / c) (div_pos hε hc)
    refine ⟨c • y, hD_pos c hc y hyD, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    rw [dist_eq_norm] at hyx
    exact (mul_lt_mul_of_pos_left hyx hc).trans_eq (mul_div_cancel₀ ε hc.ne')
  refine ⟨hcl_pos, fun h0sub c hc x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcp
  · rw [zero_smul]
    exact subset_closure
      ⟨mem_erealDom_iff.mpr (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) h0sub),
        0, h0sub, 0, map_zero _⟩
  · exact hcl_pos c hcp x hx

/-- **Symmetric cone closure of underdetermined support under symmetry and positive homogeneity**
(repaired Corollary 3.2, Part 2b). If `f` is symmetric (`f (-x) = f x`) and positively homogeneous
(`f (c • x) = c * f x` for `c > 0`), then the underdetermined support is closed under scaling by
every nonzero `c : ℝ` (and every `c : ℝ` when `0 ∈ ∂f(0)`). -/
theorem support_underdeterminedSol_smul_of_symm_posHomog {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hwp : IsWellPosedUnderdetermined A f)
    (hsym : ∀ x, f (-x) = f x)
    (hpos : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = (c : EReal) * f x)
    {μq : Measure (EuclideanSpace ℝ κ)} (hsupp : μq.support = Set.univ) :
    (∀ c : ℝ, c ≠ 0 → ∀ x ∈ (μq.map (underdeterminedSol A f)).support,
      c • x ∈ (μq.map (underdeterminedSol A f)).support) ∧
    ((0 : EuclideanSpace ℝ ι) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f 0 →
      ∀ c : ℝ, ∀ x ∈ (μq.map (underdeterminedSol A f)).support,
        c • x ∈ (μq.map (underdeterminedSol A f)).support) := by
  classical
  have hpos_cone :=
    support_underdeterminedSol_isCone_of_posHomog hprop hconv hwp hpos hsupp
  rw [support_underdeterminedSol_eq_closure hprop hconv hwp hsupp] at hpos_cone ⊢
  let D := {x ∈ erealDom f |
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
      Set.range Aᵀ.toEuclideanLin).Nonempty}
  have hD_neg : ∀ x ∈ D, -x ∈ D := fun x ⟨hx_dom, v, hv_sub, q, hq⟩ ↦ by
    refine ⟨?_, -v, ?_, -q, ?_⟩
    · rw [mem_erealDom_iff, hsym x]; exact mem_erealDom_iff.mp hx_dom
    · rw [subdifferential_neg_arg_eq hsym x]; exact Set.neg_mem_neg.mpr hv_sub
    · rw [map_neg, hq]
  have hcl_neg : ∀ x ∈ closure D, -x ∈ closure D := fun x hx ↦ by
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε; obtain ⟨y, hyD, hyx⟩ := hx ε hε
    refine ⟨-y, hD_neg y hyD, ?_⟩
    rwa [dist_neg_neg]
  have hne0 : ∀ c : ℝ, c ≠ 0 → ∀ x ∈ closure D, c • x ∈ closure D := fun c hc x hx ↦ by
    rcases lt_or_gt_of_ne hc with hneg | hpos'
    · rw [show c • x = -((-c) • x) by rw [neg_smul, neg_neg]]
      exact hcl_neg _ (hpos_cone.1 (-c) (neg_pos.mpr hneg) x hx)
    · exact hpos_cone.1 c hpos' x hx
  refine ⟨hne0, fun h0sub c x hx ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    exact subset_closure
      ⟨mem_erealDom_iff.mpr (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) h0sub),
        0, h0sub, 0, map_zero _⟩
  · exact hne0 c hc x hx

/-- **Cone closure for indicator of a closed convex cone plus convex positively homogeneous `g`**
(repaired Corollary 3.2, Part 2c). When `f = χ_C + g` where `C` is a closed convex cone (`0 ∈ C`
and `∀ c ≥ 0, c • C ⊆ C`) and `g` is convex, symmetric (`g (-x) = g x`), and positively
homogeneous (`g (c • x) = c * g x` for `c ≥ 0`), the underdetermined support is closed under
nonnegative scalar multiplication `0 ≤ c`. -/
theorem support_underdeterminedSol_indicator_cone_add_posHomog {A : Matrix κ ι ℝ}
    {C : Set (EuclideanSpace ℝ ι)} (hC_conv : Convex ℝ C) (hC_zero : (0 : EuclideanSpace ℝ ι) ∈ C)
    (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_conv : ConvexOn ℝ univ g)
    (hg_sym : ∀ x, g (-x) = g x) (hg_pos : ∀ c : ℝ, 0 ≤ c → ∀ x, g (c • x) = c * g x)
    {f : EuclideanSpace ℝ ι → EReal}
    (hf : ∀ x, f x = by classical exact if x ∈ C then (g x : EReal) else ⊤)
    (hwp : IsWellPosedUnderdetermined A f) {μq : Measure (EuclideanSpace ℝ κ)}
    (hsupp : μq.support = Set.univ) :
    ∀ c : ℝ, 0 ≤ c → ∀ x ∈ (μq.map (underdeterminedSol A f)).support,
      c • x ∈ (μq.map (underdeterminedSol A f)).support := by
  classical
  have hprop : TauCeti.IsProper f := by
    rw [funext hf]; exact TauCeti.isProper_ite ⟨0, hC_zero⟩ g
  have hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rw [funext hf]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (hg_conv.subset (subset_univ _) hC_conv)
  have hf_pos : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = (c : EReal) * f x := fun c hc x ↦ by
    rw [hf (c • x), hf x]
    by_cases hxC : x ∈ C
    · have hcxC : c • x ∈ C := hC_cone c hc.le x hxC
      simp only [hcxC, hxC, ↓reduceIte, hg_pos c hc.le x, EReal.coe_mul]
    · have hcxC : c • x ∉ C := fun h ↦ hxC (by
        simpa only [inv_smul_smul₀ hc.ne'] using hC_cone c⁻¹ (inv_nonneg.mpr hc.le) (c • x) h)
      simp only [hcxC, hxC, ↓reduceIte, EReal.coe_mul_top_of_pos hc]
  have h0sub :
      (0 : EuclideanSpace ℝ ι) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f 0 := by
    rw [funext hf, TauCeti.mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ ι)) hC_zero]
    intro z _
    have hg0 : g 0 = 0 := by simpa only [zero_smul, zero_mul] using hg_pos 0 le_rfl 0
    have hgnn : 0 ≤ g z := by
      have hmid := hg_conv.2 (mem_univ z) (mem_univ (-z)) (show (0 : ℝ) ≤ 2⁻¹ by positivity)
        (show (0 : ℝ) ≤ 2⁻¹ by positivity) (by norm_num)
      have hzero : (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • (-z) = 0 := by module
      rw [hzero, hg0] at hmid
      simp only [smul_eq_mul, hg_sym z] at hmid
      linarith
    simpa [hg0] using hgnn
  exact (support_underdeterminedSol_isCone_of_posHomog hprop hconv hwp hf_pos hsupp).2 h0sub

/-- **Scale invariance of underdetermined support** (Subsection 5.3, `main.tex:973`).
For proper convex `f` and any positive regularization weights `0 < gam1`, `0 < gam2`, scaling
`f` by `gam1` or `gam2` preserves the source-condition support closure identically. -/
theorem support_underdeterminedSol_scale_invariant {A : Matrix κ ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)})
    {gam1 gam2 : ℝ} (hgam1 : 0 < gam1) (hgam2 : 0 < gam2)
    (hwp₁ : IsWellPosedUnderdetermined A (fun x ↦ (gam1 : EReal) * f x))
    (hwp₂ : IsWellPosedUnderdetermined A (fun x ↦ (gam2 : EReal) * f x))
    {μq : Measure (EuclideanSpace ℝ κ)} (hsupp : μq.support = Set.univ) :
    (μq.map (underdeterminedSol A (fun x ↦ (gam1 : EReal) * f x))).support =
      (μq.map (underdeterminedSol A (fun x ↦ (gam2 : EReal) * f x))).support := by
  classical
  have hsc (γ : ℝ) (hγ : 0 < γ) :
      TauCeti.IsProper (fun x ↦ (γ : EReal) * f x) ∧
      Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | (γ : EReal) * f p.1 ≤ (p.2 : EReal)} := by
    refine ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ (coe_mul_ereal_ne_bot hγ).mpr (hprop.ne_bot x), ?_⟩,
      (TauCeti.convex_epigraph_coe_mul_iff hγ f).mpr hconv⟩
    obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
    exact ⟨x₀, (coe_mul_ereal_ne_top hγ).mpr hx₀⟩
  have h1 := hsc gam1 hgam1; have h2 := hsc gam2 hgam2
  rw [support_underdeterminedSol_eq_closure h1.1 h1.2 hwp₁ hsupp,
    support_underdeterminedSol_eq_closure h2.1 h2.2 hwp₂ hsupp]
  have hsub_sc (γ : ℝ) (hγ : 0 < γ) (x : EuclideanSpace ℝ ι) :
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun z ↦ (γ : EReal) * f z) x =
        (γ : ℝ) • TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
    ext v; simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, Set.mem_smul_set]
    constructor
    · rintro ⟨hb, ht, hall⟩
      have hfx_b := (coe_mul_ereal_ne_bot hγ).mp hb
      have hfx_t := (coe_mul_ereal_ne_top hγ).mp ht
      refine ⟨γ⁻¹ • v, ⟨hfx_b, hfx_t, fun z ↦ ?_⟩, smul_inv_smul₀ hγ.ne' v⟩
      have hz := hall z
      rcases eq_or_ne (f z) ⊤ with hzt | hzt
      · rw [hzt]; exact le_top
      · have hfz_b := hprop.ne_bot z
        rw [← EReal.coe_toReal hfx_t hfx_b, ← EReal.coe_toReal hzt hfz_b,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_toReal hfx_t hfx_b, ← EReal.coe_toReal hzt hfz_b,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
        rw [real_inner_smul_right]
        have hmul := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hγ.le)
        rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul, one_mul] at hmul
        exact hmul
    · rintro ⟨u, ⟨hb, ht, hall⟩, rfl⟩
      refine ⟨(coe_mul_ereal_ne_bot hγ).mpr hb, (coe_mul_ereal_ne_top hγ).mpr ht, fun z ↦ ?_⟩
      have hz := hall z
      rcases eq_or_ne (f z) ⊤ with hzt | hzt
      · rw [hzt, EReal.coe_mul_top_of_pos hγ]; exact le_top
      · have hfz_b := hprop.ne_bot z
        rw [← EReal.coe_toReal ht hb, ← EReal.coe_toReal hzt hfz_b,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_toReal ht hb, ← EReal.coe_toReal hzt hfz_b,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hz
        rw [real_inner_smul_right]; linarith [mul_le_mul_of_nonneg_left hz hγ.le]
  have hset_eq (γ : ℝ) (hγ : 0 < γ) :
      {x ∈ erealDom (fun z ↦ (γ : EReal) * f z) |
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) (fun z ↦ (γ : EReal) * f z) x ∩
          Set.range Aᵀ.toEuclideanLin).Nonempty} =
        {x ∈ erealDom f |
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ∩
            Set.range Aᵀ.toEuclideanLin).Nonempty} := by
    ext x; simp only [mem_ofPred_eq, mem_erealDom_iff, hsub_sc γ hγ x, coe_mul_ereal_ne_top hγ]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨w, ⟨u, hu, rfl⟩, q, hq⟩
      refine ⟨u, hu, γ⁻¹ • q, by rw [map_smul, hq, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]⟩
    · rintro ⟨u, hu, q, hq⟩
      exact ⟨γ • u, ⟨u, hu, rfl⟩, γ • q, by rw [map_smul, hq]⟩
  rw [hset_eq gam1 hgam1, hset_eq gam2 hgam2]

/-! ### Counterexample to subspace and convexity claims in Corollary 3.2 -/

private lemma lasso_f1_subdiff_coord {x v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun z ↦ ((∑ i : Fin 3, ‖z i‖ : ℝ) : EReal)) x) (i : Fin 3) :
    |v i| ≤ 1 ∧ (0 < x i → v i = 1) ∧ (x i < 0 → v i = -1) := by
  classical
  have hv_coe := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin 3)))
    (fun z : EuclideanSpace ℝ (Fin 3) ↦ ∑ j : Fin 3, ‖z j‖)).mp hv
  have hstep (s : ℝ) : s * v i ≤ |x i + s| - |x i| := by
    have h := hv_coe (x + EuclideanSpace.single i s)
    rw [innerₗ_apply_apply, add_sub_cancel_left] at h
    have hinner : ⟪EuclideanSpace.single i s, v⟫_ℝ = s * v i := by
      simp [EuclideanSpace.inner_single_left]
    have hsum : ∑ j : Fin 3, ‖(x + EuclideanSpace.single i s) j‖ - ∑ j : Fin 3, ‖x j‖ =
        |x i + s| - |x i| := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [Real.norm_eq_abs, PiLp.add_apply, EuclideanSpace.single]
      · intro j _ hj; simp [PiLp.add_apply, EuclideanSpace.single, hj]
      · simp
    linarith
  have habs : |v i| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := hstep (-1)
      linarith [abs_add_le (x i) (-1), show |(-1 : ℝ)| = 1 by norm_num]
    · have h := hstep 1
      linarith [abs_add_le (x i) 1, show |(1 : ℝ)| = 1 by norm_num]
  refine ⟨habs, fun hx_pos ↦ ?_, fun hx_neg ↦ ?_⟩
  · have h := hstep (-x i)
    rw [add_neg_cancel, abs_zero, zero_sub, abs_of_pos hx_pos] at h
    exact le_antisymm (abs_le.mp habs).2 (by nlinarith)
  · have h := hstep (-x i)
    rw [add_neg_cancel, abs_zero, zero_sub, abs_of_neg hx_neg] at h
    exact le_antisymm (by nlinarith) (abs_le.mp habs).1

private lemma lasso_f2_subdiff_coord {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ j : Fin 3, 0 ≤ x j)
    (hv : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun z ↦ by classical exact if ∀ j : Fin 3, 0 ≤ z j then
        ((∑ j : Fin 3, ‖z j‖ : ℝ) : EReal) else ⊤) x) (i : Fin 3) :
    v i ≤ 1 ∧ (0 < x i → v i = 1) := by
  classical
  have hv_ite := (TauCeti.mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ (Fin 3)))
    (Ω := {z : EuclideanSpace ℝ (Fin 3) | ∀ j, 0 ≤ z j}) hx).mp hv
  have hstep (s : ℝ) (hs : 0 ≤ x i + s) : s * v i ≤ |x i + s| - |x i| := by
    have hz_dom : ∀ j : Fin 3, 0 ≤ (x + EuclideanSpace.single i s) j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [PiLp.add_apply, EuclideanSpace.single] using hs
      · simpa [PiLp.add_apply, EuclideanSpace.single, hj] using hx j
    have h := hv_ite (x + EuclideanSpace.single i s) hz_dom
    rw [innerₗ_apply_apply, add_sub_cancel_left] at h
    have hinner : ⟪EuclideanSpace.single i s, v⟫_ℝ = s * v i := by
      simp [EuclideanSpace.inner_single_left]
    have hsum : ∑ j : Fin 3, ‖(x + EuclideanSpace.single i s) j‖ - ∑ j : Fin 3, ‖x j‖ =
        |x i + s| - |x i| := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [Real.norm_eq_abs, PiLp.add_apply, EuclideanSpace.single]
      · intro j _ hj; simp [PiLp.add_apply, EuclideanSpace.single, hj]
      · simp
    linarith
  have hle1 : v i ≤ 1 := by
    have h := hstep 1 (by linarith [hx i])
    rw [abs_of_nonneg (by linarith [hx i]), abs_of_nonneg (hx i)] at h; linarith
  refine ⟨hle1, fun hx_pos ↦ ?_⟩
  have h := hstep (-x i) (by linarith)
  rw [add_neg_cancel, abs_zero, zero_sub, abs_of_pos hx_pos] at h
  exact le_antisymm hle1 (by nlinarith)

private lemma matrixA_fin3_transpose_eval (q : EuclideanSpace ℝ (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 0, 2], ![0, 3, 2]]
    Aᵀ.toEuclideanLin q 0 = 3 * q 0 ∧ Aᵀ.toEuclideanLin q 1 = 3 * q 1 ∧
      Aᵀ.toEuclideanLin q 2 = 2 * q 0 + 2 * q 1 := by
  intro A
  have h0 : Aᵀ.toEuclideanLin q 0 = 3 * q 0 := by
    change (Aᵀ *ᵥ q.ofLp) 0 = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : Aᵀ.toEuclideanLin q 1 = 3 * q 1 := by
    change (Aᵀ *ᵥ q.ofLp) 1 = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : Aᵀ.toEuclideanLin q 2 = 2 * q 0 + 2 * q 1 := by
    change (Aᵀ *ᵥ q.ofLp) 2 = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨h0, h1, h2⟩

private lemma matrixA_fin3_range_transpose_eq (v : EuclideanSpace ℝ (Fin 3)) :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 0, 2], ![0, 3, 2]]
    v ∈ Set.range Aᵀ.toEuclideanLin ↔ 2 * v 0 + 2 * v 1 - 3 * v 2 = 0 := by
  intro A; constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨h0, h1, h2⟩ := matrixA_fin3_transpose_eval q
    rw [h0, h1, h2]; ring
  · intro heq; refine ⟨WithLp.toLp 2 ![v 0 / 3, v 1 / 3], ?_⟩
    obtain ⟨h0, h1, h2⟩ := matrixA_fin3_transpose_eval (WithLp.toLp 2 ![v 0 / 3, v 1 / 3])
    ext i; fin_cases i
    · change (Aᵀ.toEuclideanLin (WithLp.toLp 2 ![v 0 / 3, v 1 / 3])) 0 = v 0
      rw [h0]; simp; ring
    · change (Aᵀ.toEuclideanLin (WithLp.toLp 2 ![v 0 / 3, v 1 / 3])) 1 = v 1
      rw [h1]; simp; ring
    · change (Aᵀ.toEuclideanLin (WithLp.toLp 2 ![v 0 / 3, v 1 / 3])) 2 = v 2
      rw [h2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      change 2 * (v 0 / 3) + 2 * (v 1 / 3) = v 2
      linarith

private lemma matrixA_fin3_ker (z : EuclideanSpace ℝ (Fin 3)) :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 0, 2], ![0, 3, 2]]
    A.toEuclideanLin z = 0 ↔ z 0 = (-2 / 3) * z 2 ∧ z 1 = (-2 / 3) * z 2 := by
  intro A
  have h0 : A.toEuclideanLin z 0 = 3 * z 0 + 2 * z 2 := by
    change (A *ᵥ z.ofLp) 0 = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : A.toEuclideanLin z 1 = 3 * z 1 + 2 * z 2 := by
    change (A *ᵥ z.ofLp) 1 = _
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  constructor
  · intro h
    have hz0 : A.toEuclideanLin z 0 = 0 := by rw [h]; rfl
    have hz1 : A.toEuclideanLin z 1 = 0 := by rw [h]; rfl
    rw [h0] at hz0; rw [h1] at hz1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e0, e1⟩; ext i; fin_cases i
    · change A.toEuclideanLin z 0 = 0; rw [h0, e0]; ring
    · change A.toEuclideanLin z 1 = 0; rw [h1, e1]; ring

private lemma lasso_fin3_uniq_of_odd {f : EuclideanSpace ℝ (Fin 3) → EReal}
    (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 3) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hodd : ∀ z v : EuclideanSpace ℝ (Fin 3), (∀ i : Fin 3, z i ≠ 0) →
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f z →
      2 * v 0 + 2 * v 1 - 3 * v 2 ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) (x y : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ underdeterminedMinSet (Matrix.of ![![3, 0, 2], ![0, 3, 2]]) q f)
    (hy : y ∈ underdeterminedMinSet (Matrix.of ![![3, 0, 2], ![0, 3, 2]]) q f) : x = y := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 0, 2], ![0, 3, 2]]
  have hker_imp : A.toEuclideanLin x = A.toEuclideanLin y := by
    have hxy_min : underdeterminedObj A q f x = underdeterminedObj A q f y :=
      le_antisymm (mem_underdeterminedMinSet_iff.mp hx y) (mem_underdeterminedMinSet_iff.mp hy x)
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _)
      ((mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mp hx)
    have hy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _)
      ((mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mp hy)
    have hx_bot := hprop.ne_bot x; have hy_bot := hprop.ne_bot y
    let mid := (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y
    have hconv_mid : f mid ≤ (((2⁻¹ : ℝ) * (f x).toReal + (2⁻¹ : ℝ) * (f y).toReal : ℝ) : EReal) :=
      hconv (show (x, (f x).toReal) ∈ _ from EReal.le_coe_toReal hx_top)
        (show (y, (f y).toReal) ∈ _ from EReal.le_coe_toReal hy_top)
        (by positivity) (by positivity) (by norm_num)
    have hle_mid : (((f x).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) ≤
        f mid + (((1 / 2 : ℝ) * ‖A.toEuclideanLin mid - q‖ ^ 2 : ℝ) : EReal) := by
      have h := mem_underdeterminedMinSet_iff.mp hx mid
      rwa [underdeterminedObj_def, underdeterminedObj_def, ← EReal.coe_toReal hx_top hx_bot,
        ← EReal.coe_add] at h
    have hmid_ub : f mid + (((1 / 2 : ℝ) * ‖A.toEuclideanLin mid - q‖ ^ 2 : ℝ) : EReal) ≤
        (((2⁻¹ : ℝ) * (f x).toReal + (2⁻¹ : ℝ) * (f y).toReal +
          (1 / 2 : ℝ) * ‖A.toEuclideanLin mid - q‖ ^ 2 : ℝ) : EReal) := by
      rw [EReal.coe_add]; exact add_le_add_left hconv_mid _
    have hineq : (f x).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 ≤
        (2⁻¹ : ℝ) * (f x).toReal + (2⁻¹ : ℝ) * (f y).toReal +
          (1 / 2 : ℝ) * ‖A.toEuclideanLin mid - q‖ ^ 2 :=
      EReal.coe_le_coe_iff.mp (hle_mid.trans hmid_ub)
    have hobj_eq : (f x).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 =
        (f y).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin y - q‖ ^ 2 := by
      rw [underdeterminedObj_def, underdeterminedObj_def, ← EReal.coe_toReal hx_top hx_bot,
        ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff] at hxy_min
      exact hxy_min
    have hmid_norm : A.toEuclideanLin mid - q =
        (2⁻¹ : ℝ) • ((A.toEuclideanLin x - q) + (A.toEuclideanLin y - q)) := by
      dsimp only [mid]; rw [map_add, map_smul, map_smul]; module
    have hpar : ‖A.toEuclideanLin mid - q‖ ^ 2 =
        (2⁻¹ : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 + (2⁻¹ : ℝ) * ‖A.toEuclideanLin y - q‖ ^ 2 -
          (4⁻¹ : ℝ) * ‖A.toEuclideanLin x - A.toEuclideanLin y‖ ^ 2 := by
      rw [hmid_norm, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hpid := parallelogram_law_with_norm ℝ (A.toEuclideanLin x - q) (A.toEuclideanLin y - q)
      have hdiff : (A.toEuclideanLin x - q) - (A.toEuclideanLin y - q) =
          A.toEuclideanLin x - A.toEuclideanLin y := by abel
      rw [hdiff] at hpid; linarith
    have hsq_le : ‖A.toEuclideanLin x - A.toEuclideanLin y‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
  by_contra hne
  have hker_sub : A.toEuclideanLin (y - x) = 0 := by rw [map_sub, hker_imp, sub_self]
  have hcoords := (matrixA_fin3_ker (y - x)).mp hker_sub
  have hc0_eq : y 0 - x 0 = (-2 / 3) * (y 2 - x 2) := hcoords.1
  have hc1_eq : y 1 - x 1 = (-2 / 3) * (y 2 - x 2) := hcoords.2
  have hyx2 : y 2 - x 2 ≠ 0 := fun h2 ↦ hne (by
    ext i; fin_cases i
    · rw [h2, mul_zero] at hc0_eq; exact (sub_eq_zero.mp hc0_eq).symm
    · rw [h2, mul_zero] at hc1_eq; exact (sub_eq_zero.mp hc1_eq).symm
    · exact (sub_eq_zero.mp h2).symm)
  have h_nz (i : Fin 3) : y i - x i ≠ 0 := by
    fin_cases i
    · change y 0 - x 0 ≠ 0; rw [hc0_eq]; exact mul_ne_zero (by norm_num) hyx2
    · change y 1 - x 1 ≠ 0; rw [hc1_eq]; exact mul_ne_zero (by norm_num) hyx2
    · exact hyx2
  let avoid : Set ℝ := {t : ℝ | ∃ i : Fin 3, x i + t * (y i - x i) = 0}
  have havoid_fin : avoid.Finite := by
    rw [show avoid = ⋃ i : Fin 3, {t : ℝ | x i + t * (y i - x i) = 0} by ext t; simp [avoid]]
    refine Set.finite_iUnion fun i ↦ ?_
    have heq_i : {t : ℝ | x i + t * (y i - x i) = 0} = {-(x i) / (y i - x i)} := by
      ext t; simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h
      · field_simp [h_nz i]; linarith
      · rw [h]; field_simp [h_nz i]; ring
    rw [heq_i]; exact Set.finite_singleton _
  obtain ⟨t, ht_Ioo, ht_not⟩ := ((Ioo_infinite zero_lt_one).sdiff havoid_fin).nonempty
  let z := (1 - t) • x + t • y
  have hz_min : z ∈ underdeterminedMinSet A q f := by
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _)
      ((mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mp hx)
    have hy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _)
      ((mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mp hy)
    have hconv_z : f z ≤ (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) :=
      hconv (show (x, (f x).toReal) ∈ _ from EReal.le_coe_toReal hx_top)
        (show (y, (f y).toReal) ∈ _ from EReal.le_coe_toReal hy_top)
        (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le (by ring)
    have hAz : A.toEuclideanLin z = A.toEuclideanLin x := by
      dsimp only [z]; rw [map_add, map_smul, map_smul, ← hker_imp]; match_scalars; ring
    rw [mem_underdeterminedMinSet_iff]; intro w
    have hxy_comb : (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) +
        (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) =
        ((1 - t : ℝ) : EReal) * (underdeterminedObj A q f x) +
          ((t : ℝ) : EReal) * (underdeterminedObj A q f y) := by
      have hox : underdeterminedObj A q f x =
          (((f x).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) := by
        rw [underdeterminedObj_def, EReal.coe_add]
        congr 1
        exact (EReal.coe_toReal hx_top (hprop.ne_bot x)).symm
      have hoy : underdeterminedObj A q f y =
          (((f y).toReal + (1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) := by
        rw [underdeterminedObj_def, EReal.coe_add]
        congr 1
        · exact (EReal.coe_toReal hy_top (hprop.ne_bot y)).symm
        · congr 5
          calc (@Matrix.toEuclideanLin ℝ _ (Fin 2) (Fin 3) _ (Classical.typeDecidableEq _) A) y
              = A.toEuclideanLin y := by congr!
            _ = A.toEuclideanLin x := hker_imp.symm
      rw [hox, hoy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]; ring
    have hw_comb : ((1 - t : ℝ) : EReal) * (underdeterminedObj A q f w) +
        ((t : ℝ) : EReal) * (underdeterminedObj A q f w) = underdeterminedObj A q f w := by
      rcases eq_or_ne (f w) ⊤ with hfw | hfw
      · rw [underdeterminedObj_def, hfw, EReal.top_add_coe]
        rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (sub_pos.mpr ht_Ioo.2)),
          EReal.mul_top_of_pos (EReal.coe_pos.mpr ht_Ioo.1), EReal.top_add_top]
      · rw [underdeterminedObj_def, ← EReal.coe_toReal hfw (hprop.ne_bot w), ← EReal.coe_add,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    have hstep1 : underdeterminedObj A q f z =
        f z + (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) := by
      rw [underdeterminedObj_def]
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦
          f z + (((1 / 2 : ℝ) * ‖u - q‖ ^ 2 : ℝ) : EReal))
        ((by congr! : _ = A.toEuclideanLin z).trans hAz)
    calc underdeterminedObj A q f z
        = f z + (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) := hstep1
      _ ≤ (((1 - t) * (f x).toReal + t * (f y).toReal : ℝ) : EReal) +
            (((1 / 2 : ℝ) * ‖A.toEuclideanLin x - q‖ ^ 2 : ℝ) : EReal) := add_le_add_left hconv_z _
      _ = ((1 - t : ℝ) : EReal) * (underdeterminedObj A q f x) +
            ((t : ℝ) : EReal) * (underdeterminedObj A q f y) := hxy_comb
      _ ≤ ((1 - t : ℝ) : EReal) * (underdeterminedObj A q f w) +
            ((t : ℝ) : EReal) * (underdeterminedObj A q f w) := add_le_add
            (mul_le_mul_of_nonneg_left (mem_underdeterminedMinSet_iff.mp hx w)
              (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht_Ioo.2.le)))
            (mul_le_mul_of_nonneg_left (mem_underdeterminedMinSet_iff.mp hy w)
              (EReal.coe_nonneg.mpr ht_Ioo.1.le))
      _ = underdeterminedObj A q f w := hw_comb
  have hz_sub := (mem_underdeterminedMinSet_iff_mem_subdifferential hprop hconv).mp hz_min
  have hz_nz : ∀ i : Fin 3, z i ≠ 0 := fun i hzi ↦ ht_not ⟨i, by
    dsimp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hzi; linarith⟩
  exact hodd z (Aᵀ.toEuclideanLin (q - A.toEuclideanLin z)) hz_nz hz_sub
    ((matrixA_fin3_range_transpose_eq _).mp ⟨_, rfl⟩)

/-- **Counterexample to the subspace and convexity claims of Corollary 3.2 Part 2** (`main.tex`).
On `EuclideanSpace ℝ (Fin 3)` with `A = ![![3, 0, 2], ![0, 3, 2]]` and `μq = N(0, I₂)`, both
`f₁(x) = ‖x‖₁` (symmetric and positively homogeneous) and `f₂(x) = χ_{ℝ_+³}(x) + ‖x‖₁` are
well-posed (`IsWellPosedUnderdetermined`), have `e₀, e₁ ∈ supp(x⋆)`, yet
`(1/2) • e₀ + (1/2) • e₁ ∉ supp(x⋆)`. Hence `supp(x⋆)` for `f₁` is neither convex nor a linear
subspace, and `supp(x⋆)` for `f₂` is not convex. -/
theorem underdetermined_lasso_support_not_convex_fin_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 0, 2], ![0, 3, 2]]
    let μq : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let f₁ : EuclideanSpace ℝ (Fin 3) → EReal := fun x ↦ ((∑ i : Fin 3, ‖x i‖ : ℝ) : EReal)
    let f₂ : EuclideanSpace ℝ (Fin 3) → EReal := fun x ↦ by
      classical exact if ∀ i : Fin 3, 0 ≤ x i then ((∑ i : Fin 3, ‖x i‖ : ℝ) : EReal) else ⊤
    let S₁ := (μq.map (underdeterminedSol A f₁)).support
    let S₂ := (μq.map (underdeterminedSol A f₂)).support
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    HasPolyhedralEpigraph f₁ ∧ HasPolyhedralEpigraph f₂ ∧
      (∀ x, f₁ (-x) = f₁ x) ∧ (∀ c : ℝ, 0 < c → ∀ x, f₁ (c • x) = (c : EReal) * f₁ x) ∧
      IsWellPosedUnderdetermined A f₁ ∧ IsWellPosedUnderdetermined A f₂ ∧
      e₀ ∈ S₁ ∧ e₁ ∈ S₁ ∧ (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∉ S₁ ∧
      e₀ ∈ S₂ ∧ e₁ ∈ S₂ ∧ (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∉ S₂ ∧
      ¬ Convex ℝ S₁ ∧ ¬ (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), S₁ = (W : Set _)) ∧
      ¬ Convex ℝ S₂ := by
  classical
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![3, 0, 2], ![0, 3, 2]]
  let μq : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let f₁ : EuclideanSpace ℝ (Fin 3) → EReal := fun x ↦ ((∑ i : Fin 3, ‖x i‖ : ℝ) : EReal)
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, 0 ≤ x i}
  let f₂ : EuclideanSpace ℝ (Fin 3) → EReal := fun x ↦ if x ∈ C then f₁ x else ⊤
  have hf₁_poly : HasPolyhedralEpigraph f₁ := by
    simpa only [one_mul, LinearMap.id_apply] using
      hasPolyhedralEpigraph_l1_comp (ι := Fin 3) (κ := Fin 3) zero_le_one LinearMap.id
  have hC_poly : TauCeti.IsConvexPolyhedron C := by
    let gC : Fin 3 → EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ :=
      fun i ↦ -(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousAffineMap
    convert TauCeti.isConvexPolyhedron_setOf_forall gC using 1
    ext x; simp [C, gC]
  have hf₂_poly : HasPolyhedralEpigraph f₂ := by
    have hC_ind := hasPolyhedralEpigraph_indicator_polyhedron hC_poly ⟨0, fun _ ↦ le_rfl⟩
    have hdom_ne : (erealDom (fun x ↦ @ite EReal (x ∈ C) (Classical.propDecidable (x ∈ C)) 0 ⊤) ∩
        erealDom f₁).Nonempty := ⟨0, by simp [C, f₁]⟩
    have hadd := hasPolyhedralEpigraph_add hC_ind hf₁_poly hdom_ne
    convert hadd using 2 with x
    by_cases hx : x ∈ C <;> simp [f₂, f₁, hx]
  have hf₁_sym : ∀ x, f₁ (-x) = f₁ x := fun x ↦ by simp [f₁]
  have hf₁_pos : ∀ c : ℝ, 0 < c → ∀ x, f₁ (c • x) = (c : EReal) * f₁ x := fun c hc x ↦ by
    dsimp only [f₁]
    rw [← EReal.coe_mul, EReal.coe_eq_coe_iff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_of_nonneg hc.le]
  have hcoer₁ : ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → (M : EReal) < f₁ x :=
    fun M ↦ ⟨max M 0 + 1, fun x hx ↦ by
      rw [EReal.coe_lt_coe_iff]
      have hnorm_le : ‖x‖ ≤ ∑ i : Fin 3, ‖x i‖ := by
        have hx_decomp : x = ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) := by
          ext j
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          fin_cases j <;> simp [Fin.sum_univ_three]
        calc ‖x‖ = ‖∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ)‖ := congrArg norm hx_decomp
          _ ≤ ∑ i : Fin 3, ‖x i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
          _ = ∑ i : Fin 3, ‖x i‖ := Finset.sum_congr rfl fun i _ ↦ by
              simp [norm_smul, PiLp.norm_single]
      linarith [le_max_left M 0]⟩
  have hcoer₂ : ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), R ≤ ‖x‖ → (M : EReal) < f₂ x :=
    fun M ↦ let ⟨R, hR⟩ := hcoer₁ M; ⟨R, fun x hx ↦ by
      by_cases hxC : x ∈ C
      · simp only [f₂, hxC, ↓reduceIte]; exact hR x hx
      · simp only [f₂, hxC, ↓reduceIte]; exact EReal.coe_lt_top M⟩
  have hwp₁ : IsWellPosedUnderdetermined A f₁ := by
    have hf₁_g := hf₁_poly.inGamma0
    refine wellPosed_underdetermined_of_coercive_unique hf₁_g.isProper hf₁_g.convex_epigraph
      hf₁_g.lowerSemicontinuous hcoer₁
      (lasso_fin3_uniq_of_odd hf₁_g.isProper hf₁_g.convex_epigraph fun z v hz_nz hv ↦ ?_)
    have hc := fun i ↦ lasso_f1_subdiff_coord hv i
    have h0 : v 0 = 1 ∨ v 0 = -1 := by
      rcases lt_or_gt_of_ne (hz_nz 0) with h | h <;> [exact Or.inr ((hc 0).2.2 h);
        exact Or.inl ((hc 0).2.1 h)]
    have h1 : v 1 = 1 ∨ v 1 = -1 := by
      rcases lt_or_gt_of_ne (hz_nz 1) with h | h <;> [exact Or.inr ((hc 1).2.2 h);
        exact Or.inl ((hc 1).2.1 h)]
    have h2 : v 2 = 1 ∨ v 2 = -1 := by
      rcases lt_or_gt_of_ne (hz_nz 2) with h | h <;> [exact Or.inr ((hc 2).2.2 h);
        exact Or.inl ((hc 2).2.1 h)]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> norm_num
  have hwp₂ : IsWellPosedUnderdetermined A f₂ := by
    have hf₂_g := hf₂_poly.inGamma0
    refine wellPosed_underdetermined_of_coercive_unique hf₂_g.isProper hf₂_g.convex_epigraph
      hf₂_g.lowerSemicontinuous hcoer₂
      (lasso_fin3_uniq_of_odd hf₂_g.isProper hf₂_g.convex_epigraph fun z v hz_nz hv ↦ ?_)
    have hzC : z ∈ C := by
      by_contra hnot
      have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv
      simp [f₂, hnot] at htop
    have hc := fun i ↦ lasso_f2_subdiff_coord hzC hv i
    rw [(hc 0).2 (lt_of_le_of_ne (hzC 0) (hz_nz 0).symm),
      (hc 1).2 (lt_of_le_of_ne (hzC 1) (hz_nz 1).symm),
      (hc 2).2 (lt_of_le_of_ne (hzC 2) (hz_nz 2).symm)]; norm_num
  have hsupp_q : μq.support = Set.univ := by
    rw [TauCeti.Probability.support_multivariateGaussian Matrix.PosDef.one.posSemidef 0]
    ext y; simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_range,
      mem_univ, iff_true]
    exact ⟨y, by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]⟩
  let S₁ := (μq.map (underdeterminedSol A f₁)).support
  let S₂ := (μq.map (underdeterminedSol A f₂)).support
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have he₀_sub₁ : (WithLp.toLp 2 ![1, 0, 2 / 3] : EuclideanSpace ℝ (Fin 3)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f₁ e₀ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    have hnorm : ∑ i : Fin 3, ‖e₀ i‖ = 1 := by simp [e₀, Fin.sum_univ_three]
    have hinner : innerₗ (EuclideanSpace ℝ (Fin 3)) (z - e₀)
        (WithLp.toLp 2 ![1, 0, 2 / 3] : EuclideanSpace ℝ (Fin 3)) =
        (z 0 - 1) * 1 + z 1 * 0 + z 2 * (2 / 3) := by
      rw [innerₗ_apply_apply]; simp [e₀, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have hz_sum : ∑ i : Fin 3, ‖z i‖ = |z 0| + |z 1| + |z 2| := by
      simp [Fin.sum_univ_three, Real.norm_eq_abs]
    rw [hnorm, hinner, hz_sum]
    linarith [le_abs_self (z 0), abs_nonneg (z 1), le_abs_self (z 2), abs_nonneg (z 2)]
  have he₁_sub₁ : (WithLp.toLp 2 ![0, 1, 2 / 3] : EuclideanSpace ℝ (Fin 3)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f₁ e₁ := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    have hnorm : ∑ i : Fin 3, ‖e₁ i‖ = 1 := by simp [e₁, Fin.sum_univ_three]
    have hinner : innerₗ (EuclideanSpace ℝ (Fin 3)) (z - e₁)
        (WithLp.toLp 2 ![0, 1, 2 / 3] : EuclideanSpace ℝ (Fin 3)) =
        z 0 * 0 + (z 1 - 1) * 1 + z 2 * (2 / 3) := by
      rw [innerₗ_apply_apply]; simp [e₁, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have hz_sum : ∑ i : Fin 3, ‖z i‖ = |z 0| + |z 1| + |z 2| := by
      simp [Fin.sum_univ_three, Real.norm_eq_abs]
    rw [hnorm, hinner, hz_sum]
    linarith [abs_nonneg (z 0), le_abs_self (z 1), le_abs_self (z 2), abs_nonneg (z 2)]
  have he₀C : e₀ ∈ C := fun i ↦ by fin_cases i <;> simp [e₀]
  have he₁C : e₁ ∈ C := fun i ↦ by fin_cases i <;> simp [e₁]
  have he₀_sub₂ : (WithLp.toLp 2 ![1, 0, 2 / 3] : EuclideanSpace ℝ (Fin 3)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f₂ e₀ := by
    have hf₂_eq : f₂ = fun z ↦ if z ∈ C then ((∑ i : Fin 3, ‖z i‖ : ℝ) : EReal) else ⊤ := rfl
    rw [hf₂_eq, TauCeti.mem_subdifferential_ite_iff (innerₗ _) he₀C]
    intro z _
    have := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, ‖w i‖)).mp he₀_sub₁ z
    simpa [f₁] using this
  have he₁_sub₂ : (WithLp.toLp 2 ![0, 1, 2 / 3] : EuclideanSpace ℝ (Fin 3)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3))) f₂ e₁ := by
    have hf₂_eq : f₂ = fun z ↦ if z ∈ C then ((∑ i : Fin 3, ‖z i‖ : ℝ) : EReal) else ⊤ := rfl
    rw [hf₂_eq, TauCeti.mem_subdifferential_ite_iff (innerₗ _) he₁C]
    intro z _
    have := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin 3)))
      (fun w : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, ‖w i‖)).mp he₁_sub₁ z
    simpa [f₁] using this
  have he₀_mem₁ : e₀ ∈ S₁ := by
    change e₀ ∈ (μq.map (underdeterminedSol A f₁)).support
    rw [support_underdeterminedSol_eq_closure hf₁_poly.inGamma0.isProper
      hf₁_poly.inGamma0.convex_epigraph hwp₁ hsupp_q]
    refine subset_closure ⟨by simp [f₁], (WithLp.toLp 2 ![1, 0, 2 / 3] : EuclideanSpace ℝ (Fin 3)),
      he₀_sub₁, (matrixA_fin3_range_transpose_eq _).mpr (by simp; norm_num)⟩
  have he₁_mem₁ : e₁ ∈ S₁ := by
    change e₁ ∈ (μq.map (underdeterminedSol A f₁)).support
    rw [support_underdeterminedSol_eq_closure hf₁_poly.inGamma0.isProper
      hf₁_poly.inGamma0.convex_epigraph hwp₁ hsupp_q]
    refine subset_closure ⟨by simp [f₁], (WithLp.toLp 2 ![0, 1, 2 / 3] : EuclideanSpace ℝ (Fin 3)),
      he₁_sub₁, (matrixA_fin3_range_transpose_eq _).mpr (by simp; norm_num)⟩
  have he₀_mem₂ : e₀ ∈ S₂ := by
    change e₀ ∈ (μq.map (underdeterminedSol A f₂)).support
    rw [support_underdeterminedSol_eq_closure hf₂_poly.inGamma0.isProper
      hf₂_poly.inGamma0.convex_epigraph hwp₂ hsupp_q]
    refine subset_closure ⟨by simp [f₂, he₀C, f₁],
      (WithLp.toLp 2 ![1, 0, 2 / 3] : EuclideanSpace ℝ (Fin 3)), he₀_sub₂,
      (matrixA_fin3_range_transpose_eq _).mpr (by simp; norm_num)⟩
  have he₁_mem₂ : e₁ ∈ S₂ := by
    change e₁ ∈ (μq.map (underdeterminedSol A f₂)).support
    rw [support_underdeterminedSol_eq_closure hf₂_poly.inGamma0.isProper
      hf₂_poly.inGamma0.convex_epigraph hwp₂ hsupp_q]
    refine subset_closure ⟨by simp [f₂, he₁C, f₁],
      (WithLp.toLp 2 ![0, 1, 2 / 3] : EuclideanSpace ℝ (Fin 3)), he₁_sub₂,
      (matrixA_fin3_range_transpose_eq _).mpr (by simp; norm_num)⟩
  let mid : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
  let U_mid : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 2 < 1}
  have hU_open : IsOpen U_mid :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 3)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const))
  have hmid_U : mid ∈ U_mid := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [mid, e₀, e₁]
  have hmid_nmem₁ : mid ∉ S₁ := by
    change mid ∉ (μq.map (underdeterminedSol A f₁)).support
    rw [support_underdeterminedSol_eq_closure hf₁_poly.inGamma0.isProper
      hf₁_poly.inGamma0.convex_epigraph hwp₁ hsupp_q]
    intro hcl
    have hmem_nhds := mem_closure_iff_nhds.mp hcl U_mid (hU_open.mem_nhds hmid_U)
    rcases hmem_nhds with ⟨x, hxU, hdom_ne⟩
    have hU : 0 < x 0 ∧ 0 < x 1 ∧ x 2 < 1 := hxU
    rcases hdom_ne.2 with ⟨v, hv_sub, hv_rng⟩
    have hc0 := (lasso_f1_subdiff_coord hv_sub 0).2.1 hU.1
    have hc1 := (lasso_f1_subdiff_coord hv_sub 1).2.1 hU.2.1
    have hc2 := (abs_le.mp (lasso_f1_subdiff_coord hv_sub 2).1).2
    have hlin := (matrixA_fin3_range_transpose_eq v).mp hv_rng
    linarith
  have hmid_nmem₂ : mid ∉ S₂ := by
    change mid ∉ (μq.map (underdeterminedSol A f₂)).support
    rw [support_underdeterminedSol_eq_closure hf₂_poly.inGamma0.isProper
      hf₂_poly.inGamma0.convex_epigraph hwp₂ hsupp_q]
    intro hcl
    have hmem_nhds := mem_closure_iff_nhds.mp hcl U_mid (hU_open.mem_nhds hmid_U)
    rcases hmem_nhds with ⟨x, hxU, hx_dom, hv_ne⟩
    have hU : 0 < x 0 ∧ 0 < x 1 ∧ x 2 < 1 := hxU
    rcases hv_ne with ⟨v, hv_sub, hv_rng⟩
    have hxC : x ∈ C := by
      by_contra hnot; apply mem_erealDom_iff.mp hx_dom; simp [f₂, hnot]
    have hc0 := (lasso_f2_subdiff_coord hxC hv_sub 0).2 hU.1
    have hc1 := (lasso_f2_subdiff_coord hxC hv_sub 1).2 hU.2.1
    have hc2 := (lasso_f2_subdiff_coord hxC hv_sub 2).1
    have hlin := (matrixA_fin3_range_transpose_eq v).mp hv_rng
    linarith
  have hnot_conv₁ : ¬ Convex ℝ S₁ := fun hc ↦
    hmid_nmem₁ (hc he₀_mem₁ he₁_mem₁ (by positivity) (by positivity) (by norm_num))
  have hnot_sub₁ : ¬ ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), S₁ = (W : Set _) := by
    rintro ⟨W, hW⟩; exact hnot_conv₁ (hW ▸ W.convex)
  have hnot_conv₂ : ¬ Convex ℝ S₂ := fun hc ↦
    hmid_nmem₂ (hc he₀_mem₂ he₁_mem₂ (by positivity) (by positivity) (by norm_num))
  exact ⟨hf₁_poly, hf₂_poly, hf₁_sym, hf₁_pos, hwp₁, hwp₂, he₀_mem₁, he₁_mem₁, hmid_nmem₁,
    he₀_mem₂, he₁_mem₂, hmid_nmem₂, hnot_conv₁, hnot_sub₁, hnot_conv₂⟩

end PolyhedralUnderdeterminedSupport

end Papers.arxiv_2302_07012

