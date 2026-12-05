module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2301_13177.SubspaceRKHS

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Infinite-Variate Weighted RKHS $H_{\boldsymbol{\gamma}}$ and Orthogonal Decomposition

This module formalizes the infinite-variate weighted domain $\mathfrak{X}$, the reproducing kernel
$K_{\boldsymbol{\gamma}}(\mathbf{x}, \mathbf{y}) = \sum_{\mathbf{u} \in
\mathcal{U}_{\boldsymbol{\gamma}}} \gamma_{\mathbf{u}} k_{\mathbf{u}}(\mathbf{x}, \mathbf{y})$
(`eq:Kg_decomp`), the reproducing kernel Hilbert space $H_{\boldsymbol{\gamma}}$, and its isometric
orthogonal decomposition $H_{\boldsymbol{\gamma}} \cong \bigoplus_{\mathbf{u} \in
\mathcal{U}_{\boldsymbol{\gamma}}} H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$ (`eq:Hg_decomp`,
`eq:fn_decomp`) under the standing condition $H(1) \cap H(k) = \{0\}$ (`arXiv:2301.13177`,
Section 2.1).

## Main declarations

- `Papers.«arxiv-2301.13177».DomainXSet`, `DomainX`: infinite-variate domain $\mathfrak{X}$.
- `Papers.«arxiv-2301.13177».weightedKernel`, `WeightedRKHS`: weighted kernel
  $K_{\boldsymbol{\gamma}}$ and RKHS $H_{\boldsymbol{\gamma}}$.
- `Papers.«arxiv-2301.13177».WeightedOrthoSum`, `decompEquiv`: isometric isomorphism
  $H_{\boldsymbol{\gamma}} \simeq \bigoplus_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}}
  H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$.
- `Papers.«arxiv-2301.13177».compProj`, `compIncl`: canonical subspace projection $f_{\mathbf{u}}$
  and inclusion $H_{\mathbf{u}} \hookrightarrow H_{\boldsymbol{\gamma}}$, with norm identity and
  pointwise sum formula `weightedRKHS_hasSum_eval`.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.1
  (`\label{subsed:weighted_fct_spaces}`, `\label{eq:Kg_decomp}`, `\label{eq:Hg_decomp}`,
  `\label{eq:fn_decomp}`).

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Infinite-Variate Domain $\mathfrak{X}$ and Weighted Kernel $K_{\boldsymbol{\gamma}}$ -/

section WeightedKernel

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

variable (H₁) in
/-- Subset $\mathfrak{X} \subseteq D^{\mathbb{N}^+}$ where the weighted kernel series converges. -/
def DomainXSet (w : ProductWeights) : Set (ℕ+ → D) :=
  {x | Summable fun u : ActiveSubsets w ↦
    weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x)}

theorem domainXSet_def (w : ProductWeights) (x : ℕ+ → D) :
    x ∈ DomainXSet H₁ w ↔ Summable fun u : ActiveSubsets w ↦
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x) := by
  unfold DomainXSet; rfl

variable (H₁) in
/-- Domain $\mathfrak{X}$ equipped with the subtype type of `DomainXSet`. -/
abbrev DomainX (w : ProductWeights) :=
  {x : ℕ+ → D // x ∈ DomainXSet H₁ w}

theorem summable_weightedKernel_term {w : ProductWeights} (x y : DomainX H₁ w) :
    Summable fun u : ActiveSubsets w ↦
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1) := by
  have hnorm : Summable fun u : ActiveSubsets w ↦
      ‖weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1)‖ := by
    have hx : Summable fun u : ActiveSubsets w ↦
        weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1) := x.2
    have hy : Summable fun u : ActiveSubsets w ↦
        weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict y.1) (u.1.restrict y.1) := y.2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) ((hx.add hy).div_const 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weightSubset_nonneg w u.1)]
    have hcs : |prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1)| ≤
        Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1)) *
          Real.sqrt (prodKernel H₁ u.1 (u.1.restrict y.1) (u.1.restrict y.1)) := by
      simpa only [scalarKernel_subspaceRKHS] using
        scalarKernel_abs_le (H := SubspaceRKHS H₁ u.1) (u.1.restrict x.1) (u.1.restrict y.1)
    have ham : Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1)) *
        Real.sqrt (prodKernel H₁ u.1 (u.1.restrict y.1) (u.1.restrict y.1)) ≤
        (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1) +
          prodKernel H₁ u.1 (u.1.restrict y.1) (u.1.restrict y.1)) / 2 := by
      have hsq : 0 ≤ (Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1)) -
          Real.sqrt (prodKernel H₁ u.1 (u.1.restrict y.1) (u.1.restrict y.1))) ^ 2 := sq_nonneg _
      have hxnn := prodKernel_diag_nonneg (H₁ := H₁) u.1 (u.1.restrict x.1)
      have hynn := prodKernel_diag_nonneg (H₁ := H₁) u.1 (u.1.restrict y.1)
      nlinarith [Real.sq_sqrt hxnn, Real.sq_sqrt hynn]
    have hmul := mul_le_mul_of_nonneg_left (hcs.trans ham) (weightSubset_nonneg w u.1)
    linarith
  exact hnorm.of_norm

variable (H₁) in
/-- Equation `eq:Kg_decomp`: weighted reproducing kernel $K_{\boldsymbol{\gamma}}(\mathbf{x},
\mathbf{y}) = \sum_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}} \gamma_{\mathbf{u}}
k_{\mathbf{u}}(\mathbf{x}, \mathbf{y})$ on $\mathfrak{X}$. -/
def weightedKernel (w : ProductWeights) (x y : DomainX H₁ w) : ℝ :=
  ∑' u : ActiveSubsets w,
    weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1)

theorem weightedKernel_def {w : ProductWeights} (x y : DomainX H₁ w) :
    weightedKernel H₁ w x y = ∑' u : ActiveSubsets w,
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1) := by
  unfold weightedKernel; rfl

theorem weightedKernel_symm {w : ProductWeights} (x y : DomainX H₁ w) :
    weightedKernel H₁ w y x = weightedKernel H₁ w x y := by
  simp only [weightedKernel_def, prodKernel_symm]

theorem weightedKernel_diag_nonneg {w : ProductWeights} (x : DomainX H₁ w) :
    0 ≤ weightedKernel H₁ w x x := by
  rw [weightedKernel_def]
  exact tsum_nonneg fun u ↦ mul_nonneg (weightSubset_nonneg w u.1)
    (prodKernel_diag_nonneg u.1 (u.1.restrict x.1))

variable (H₁) in
/-- Positive semidefiniteness of the weighted kernel matrix $K_{\boldsymbol{\gamma}}$. -/
theorem posSemidef_weightedKernel (w : ProductWeights) :
    Matrix.PosSemidef (weightedKernel H₁ w) := by
  refine ⟨Matrix.ext fun x y ↦ ?_, fun vv ↦ ?_⟩
  · change star (weightedKernel H₁ w y x) = weightedKernel H₁ w x y
    rw [star_trivial, weightedKernel_symm]
  · change 0 ≤ vv.sum fun x a ↦ vv.sum fun y b ↦ a * weightedKernel H₁ w x y * b
    have hhs : HasSum (fun u : ActiveSubsets w ↦ weightSubset w u.1 *
        vv.sum fun x a ↦ vv.sum fun y b ↦
          a * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1) * b)
        (vv.sum fun x a ↦ vv.sum fun y b ↦ a * weightedKernel H₁ w x y * b) := by
      have hterm : ∀ x ∈ vv.support, ∀ y ∈ vv.support,
          HasSum (fun u : ActiveSubsets w ↦ vv x *
              (weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1)) *
              vv y)
            (vv x * weightedKernel H₁ w x y * vv y) := fun x _ y _ ↦ by
        simpa only [mul_assoc, weightedKernel_def] using
          ((summable_weightedKernel_term x y).hasSum.mul_left (vv x)).mul_right (vv y)
      have hsum2 : HasSum (fun u : ActiveSubsets w ↦ ∑ x ∈ vv.support, ∑ y ∈ vv.support,
            vv x * (weightSubset w u.1 *
              prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1)) * vv y)
          (∑ x ∈ vv.support, ∑ y ∈ vv.support, vv x * weightedKernel H₁ w x y * vv y) :=
        hasSum_sum fun x hx ↦ hasSum_sum fun y hy ↦ hterm x hx y hy
      refine hsum2.congr_fun fun u ↦ ?_
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [← hhs.tsum_eq]
    refine tsum_nonneg fun u ↦ mul_nonneg (weightSubset_nonneg w u.1) ?_
    let ww : (u.1 → D) →₀ ℝ := vv.mapDomain (fun x : DomainX H₁ w ↦ u.1.restrict x.1)
    have hquad := (posSemidef_prodKernel H₁ u.1).2 ww
    have heq : (ww.sum fun x a ↦ ww.sum fun y b ↦
          a * prodKernel H₁ u.1 x y * b) =
        vv.sum fun x a ↦ vv.sum fun y b ↦
          a * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1) * b := by
      dsimp only [ww]
      rw [Finsupp.sum_mapDomain_index
        (fun _ ↦ by simp only [zero_mul, Finsupp.sum, Finset.sum_const_zero])
        (fun _ _ _ ↦ by
          simp only [Finsupp.sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring)]
      change ∑ x ∈ vv.support,
          ww.sum (fun y b ↦ vv x * prodKernel H₁ u.1 (u.1.restrict x.1) y * b) =
        ∑ x ∈ vv.support, ∑ y ∈ vv.support,
          vv x * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict y.1) * vv y
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    simpa only [star_trivial, heq] using hquad

instance instFactPosSemidefWeightedKernel (w : ProductWeights) :
    Fact (TauCeti.positiveDefiniteKernelOperator (weightedKernel H₁ w)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_weightedKernel H₁ w)⟩

variable (H₁) in
/-- Infinite-variate weighted RKHS $H_{\boldsymbol{\gamma}} = H(K_{\boldsymbol{\gamma}})$ on
$\mathfrak{X}$. -/
abbrev WeightedRKHS (w : ProductWeights) :=
  (posSemidef_weightedKernel H₁ w).KolmogorovSpace

@[simp]
theorem scalarKernel_weightedRKHS {w : ProductWeights} (x y : DomainX H₁ w) :
    scalarKernel (WeightedRKHS H₁ w) x y = weightedKernel H₁ w x y := by
  rw [scalarKernel_def, RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
    mul_one]

end WeightedKernel

/-! ### Orthogonal Direct Sum $\bigoplus_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}}
H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$ and Coordinate Slicing -/

section OrthoSum

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

variable (H₁) in
/-- Orthogonal Hilbert-space direct sum $\ell^2$-model for
$\bigoplus_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}}
H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$. -/
abbrev WeightedOrthoSum (w : ProductWeights) :=
  lp (fun u : ActiveSubsets w ↦ SubspaceRKHS H₁ u.1) 2

private lemma memLp2_weightedFeature {w : ProductWeights} (x : DomainX H₁ w) :
    Memℓp (fun u : ActiveSubsets w ↦
      Real.sqrt (weightSubset w u.1) • RKHS.kerFun (SubspaceRKHS H₁ u.1) (u.1.restrict x.1) 1)
      2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hx : Summable fun u : ActiveSubsets w ↦
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1) := x.2
  refine hx.congr fun u ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (weightSubset_nonneg w u.1), ← real_inner_self_eq_norm_sq,
    ← scalarKernel_eq_inner, scalarKernel_subspaceRKHS]

variable (H₁) in
private def weightedFeature (w : ProductWeights) (x : DomainX H₁ w) :
    WeightedOrthoSum H₁ w :=
  ⟨fun u ↦
      Real.sqrt (weightSubset w u.1) • RKHS.kerFun (SubspaceRKHS H₁ u.1) (u.1.restrict x.1) 1,
    memLp2_weightedFeature x⟩

@[simp]
private lemma weightedFeature_apply {w : ProductWeights} (x : DomainX H₁ w)
    (u : ActiveSubsets w) :
    weightedFeature H₁ w x u =
      Real.sqrt (weightSubset w u.1) • RKHS.kerFun (SubspaceRKHS H₁ u.1) (u.1.restrict x.1) 1 :=
  rfl

private lemma inner_weightedFeature {w : ProductWeights} (x y : DomainX H₁ w) :
    ⟪weightedFeature H₁ w x, weightedFeature H₁ w y⟫ = weightedKernel H₁ w x y := by
  rw [lp.inner_eq_tsum, weightedKernel_def]
  refine tsum_congr fun u ↦ ?_
  rw [weightedFeature_apply, weightedFeature_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, ← mul_assoc, Real.mul_self_sqrt (weightSubset_nonneg w u.1),
    ← scalarKernel_eq_inner, scalarKernel_subspaceRKHS, prodKernel_symm]

private lemma inner_weightedFeature_eq_tsum {w : ProductWeights} (x : DomainX H₁ w)
    (z : WeightedOrthoSum H₁ w) :
    ⟪weightedFeature H₁ w x, z⟫ =
      ∑' u : ActiveSubsets w, Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1) := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun u ↦ ?_
  rw [weightedFeature_apply, inner_smul_left, RCLike.conj_to_real]
  congr 1
  simp

private lemma summable_weightedEval {w : ProductWeights} (x : DomainX H₁ w)
    (z : WeightedOrthoSum H₁ w) :
    Summable fun u : ActiveSubsets w ↦
      Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hx : Summable fun u : ActiveSubsets w ↦
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1) := x.2
  have hz : Summable fun u : ActiveSubsets w ↦ ‖z u‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using (lp.memℓp z).summable hp
  refine Summable.of_norm_bounded ((hx.add hz).div_const 2) fun u ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have habs : |(z u) (u.1.restrict x.1)| ≤
      ‖z u‖ * Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1)) := by
    simpa only [scalarKernel_subspaceRKHS] using abs_apply_le (z u) (u.1.restrict x.1)
  have hle1 : Real.sqrt (weightSubset w u.1) * |(z u) (u.1.restrict x.1)| ≤
      (Real.sqrt (weightSubset w u.1) *
        Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1))) * ‖z u‖ := by
    nlinarith [Real.sqrt_nonneg (weightSubset w u.1)]
  have hsq_nn : 0 ≤ prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1) :=
    prodKernel_diag_nonneg u.1 (u.1.restrict x.1)
  have ham : (Real.sqrt (weightSubset w u.1) *
      Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1))) * ‖z u‖ ≤
      (weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1) +
        ‖z u‖ ^ 2) / 2 := by
    have h0 : 0 ≤ (Real.sqrt (weightSubset w u.1) *
        Real.sqrt (prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1)) - ‖z u‖) ^ 2 :=
      sq_nonneg _
    nlinarith [Real.sq_sqrt (weightSubset_nonneg w u.1), Real.sq_sqrt hsq_nn]
  exact hle1.trans ham

theorem domainX_update_mem {w : ProductWeights} {x : ℕ+ → D} (hx : x ∈ DomainXSet H₁ w)
    (j : ℕ+) (y : D) : Function.update x j y ∈ DomainXSet H₁ w := by
  classical
  rw [domainXSet_def] at hx ⊢
  let term : (ℕ+ → D) → ActiveSubsets w → ℝ := fun z u ↦
    weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict z) (u.1.restrict z)
  let g₁ : ActiveSubsets w → ℝ := fun u ↦ if j ∈ u.1 then 0 else term x u
  let g₂ : ActiveSubsets w → ℝ := fun u ↦
    if hj : j ∈ u.1 then
      (w.γ j * univKernel H₁ y y) *
        term x ⟨u.1.erase j, active_subset_pos (Finset.erase_subset j u.1)⟩
    else 0
  have hg₁ : Summable g₁ := by
    refine Summable.of_nonneg_of_le (fun u ↦ ?_) (fun u ↦ ?_) hx
    · dsimp only [g₁]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (weightSubset_nonneg w u.1) (prodKernel_diag_nonneg u.1 _)
    · dsimp only [g₁]
      split_ifs
      · exact mul_nonneg (weightSubset_nonneg w u.1) (prodKernel_diag_nonneg u.1 _)
      · exact le_rfl
  have hg₂ : Summable g₂ := by
    let eraseAct : {u : ActiveSubsets w // j ∈ u.1} → ActiveSubsets w := fun u ↦
      ⟨u.1.1.erase j, active_subset_pos (Finset.erase_subset j u.1.1)⟩
    have hinj : Function.Injective eraseAct := fun a b h ↦ by
      have h1 : a.1.1.erase j = b.1.1.erase j := congrArg (fun v : ActiveSubsets w ↦ v.1) h
      have h2 : a.1.1 = b.1.1 := by
        rw [← Finset.insert_erase a.2, ← Finset.insert_erase b.2, h1]
      exact Subtype.ext (Subtype.ext h2)
    have hsub : Summable fun u : {u : ActiveSubsets w // j ∈ u.1} ↦
        (w.γ j * univKernel H₁ y y) * term x (eraseAct u) :=
      (hx.comp_injective hinj).mul_left (w.γ j * univKernel H₁ y y)
    refine (summable_subtype_and_compl (s := {u : ActiveSubsets w | j ∈ u.1})).mp ⟨?_, ?_⟩
    · refine hsub.congr fun u ↦ ?_
      dsimp only [g₂, eraseAct]
      split_ifs with h
      · rfl
      · exact absurd u.2 h
    · refine summable_zero.congr fun u ↦ ?_
      dsimp only [g₂]
      split_ifs with h
      · exact absurd h u.2
      · rfl
  refine (hg₁.add hg₂).congr fun u ↦ ?_
  change g₁ u + g₂ u = term (Function.update x j y) u
  by_cases hj : j ∈ u.1
  · simp only [g₁, g₂, hj, ite_true, dite_true, zero_add, term]
    have hw_eq : weightSubset w u.1 = w.γ j * weightSubset w (u.1.erase j) := by
      simp only [weightSubset_def]
      exact (Finset.mul_prod_erase u.1 w.γ hj).symm
    have hk_eq : prodKernel H₁ u.1 (u.1.restrict (Function.update x j y))
          (u.1.restrict (Function.update x j y)) =
        univKernel H₁ y y * prodKernel H₁ (u.1.erase j)
          ((u.1.erase j).restrict x) ((u.1.erase j).restrict x) := by
      simp only [prodKernel_def]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : u.1))]
      congr 1
      · simp
      · refine Finset.prod_bij (fun i hi ↦ (⟨i.1, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩⟩ : u.1.erase j))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ a₂ _ h ↦ Subtype.ext (congrArg (fun z : u.1.erase j ↦ z.1) h))
          (fun b _ ↦ ⟨⟨b.1, Finset.erase_subset j u.1 b.2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩)
          fun i hi ↦ ?_
        have hne : i.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
        simp [hne]
    rw [hw_eq, hk_eq]
    ring
  · simp only [g₁, g₂, hj, ite_false, dite_false, add_zero, term]
    have hres : u.1.restrict (Function.update x j y) = u.1.restrict x := by
      ext i
      have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
      simp [hne]
    rw [hres]

theorem domainX_replace_mem {w : ProductWeights} {x₀ : ℕ+ → D} (hx₀ : x₀ ∈ DomainXSet H₁ w)
    (v : Finset ℕ+) (y : v → D) :
    (fun j : ℕ+ ↦ if hj : j ∈ v then y ⟨j, hj⟩ else x₀ j) ∈ DomainXSet H₁ w := by
  classical
  revert y
  induction v using Finset.induction_on with
  | empty =>
    intro y
    simpa only [Finset.notMem_empty, dite_false] using hx₀
  | insert a s ha ih =>
    intro y
    let y_s : s → D := fun i ↦ y ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    have hxs : (fun j : ℕ+ ↦ if hj : j ∈ s then y_s ⟨j, hj⟩ else x₀ j) ∈ DomainXSet H₁ w :=
      ih y_s
    have hupd := domainX_update_mem hxs a (y ⟨a, Finset.mem_insert_self a s⟩)
    refine Set.mem_of_eq_of_mem ?_ hupd
    ext j
    by_cases hj : j = a
    · subst hj
      simp
    · simp [hj, y_s]

private def sliceEquiv (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u) :
    (u → ℕ+) ≃ ℕ+ × (↥(u.erase j) → ℕ+) where
  toFun k := (k ⟨j, hj⟩, fun i ↦ k ⟨i.1, Finset.erase_subset j u i.2⟩)
  invFun p i := if hi : i.1 = j then p.1 else p.2 ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
  left_inv k := by
    ext i
    by_cases hi : i.1 = j
    · have hi' : i = ⟨j, hj⟩ := Subtype.ext hi
      subst hi'
      simp
    · simp [hi]
  right_inv p := by
    ext
    · simp
    · rename_i i
      have hne : i.1 ≠ j := (Finset.mem_erase.mp i.2).1
      simp [hne]

private def sliceRow [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u) (f : SubspaceRKHS H₁ u) (n : ℕ+) :
    lp (fun _ : ↥(u.erase j) → ℕ+ ↦ ℝ) 2 :=
  ⟨fun k' ↦ (prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm (n, k')), by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (fun k' ↦ (prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm (n, k'))) 2
    rw [memℓp_gen_iff hp]
    have hsum_all := (lp.memℓp ((prodEtaBasis hk u).repr f)).summable hp
    have hsum_prod : Summable fun p : ℕ+ × (↥(u.erase j) → ℕ+) ↦
        ‖(prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm p)‖ ^ (2 : ℝ≥0∞).toReal :=
      ((sliceEquiv u hj).symm.summable_iff).mpr hsum_all
    exact hsum_prod.comp_injective fun k₁ k₂ h ↦ (Prod.mk.inj h).2⟩

@[simp]
private lemma sliceRow_apply [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u) (f : SubspaceRKHS H₁ u) (n : ℕ+)
    (k' : ↥(u.erase j) → ℕ+) :
    sliceRow hk u hj f n k' = (prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm (n, k')) :=
  rfl

private lemma tsum_sliceRow_norm_sq [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u)
    (f : SubspaceRKHS H₁ u) :
    ∑' n : ℕ+, ‖sliceRow hk u hj f n‖ ^ 2 = ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_all : Summable fun k : u → ℕ+ ↦ ‖(prodEtaBasis hk u).repr f k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((prodEtaBasis hk u).repr f)).summable hp
  have hsum_prod : Summable fun p : ℕ+ × (↥(u.erase j) → ℕ+) ↦
      ‖(prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm p)‖ ^ 2 :=
    ((sliceEquiv u hj).symm.summable_iff).mpr hsum_all
  have hrow : ∀ n : ℕ+, ‖sliceRow hk u hj f n‖ ^ 2 =
      ∑' k' : ↥(u.erase j) → ℕ+,
        ‖(prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm (n, k'))‖ ^ 2 :=
    fun n ↦ by
      have hlp := lp.norm_rpow_eq_tsum hp (sliceRow hk u hj f n)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, sliceRow_apply] at hlp
      exact hlp
  simp_rw [hrow]
  rw [← hsum_prod.tsum_prod, Equiv.tsum_eq (sliceEquiv u hj).symm
    (fun k ↦ ‖(prodEtaBasis hk u).repr f k‖ ^ 2)]
  have hnorm_f : ‖f‖ ^ 2 = ‖(prodEtaBasis hk u).repr f‖ ^ 2 := by
    rw [(prodEtaBasis hk u).repr.norm_map]
  rw [hnorm_f]
  have hlp2 := lp.norm_rpow_eq_tsum hp ((prodEtaBasis hk u).repr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp2
  exact hlp2.symm

private lemma memLp2_sliceInner [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u)
    (wVec : lp (fun _ : ↥(u.erase j) → ℕ+ ↦ ℝ) 2) (f : SubspaceRKHS H₁ u) :
    Memℓp (fun n : ℕ+ ↦ ⟪sliceRow hk u hj f n, wVec⟫) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  change Memℓp (fun n : ℕ+ ↦ ⟪sliceRow hk u hj f n, wVec⟫) 2
  rw [memℓp_gen_iff hp]
  have hsum_n : Summable fun n : ℕ+ ↦ ‖sliceRow hk u hj f n‖ ^ 2 := by
    have hsum_all : Summable fun k : u → ℕ+ ↦ ‖(prodEtaBasis hk u).repr f k‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((prodEtaBasis hk u).repr f)).summable hp
    have hsum_prod : Summable fun p : ℕ+ × (↥(u.erase j) → ℕ+) ↦
        ‖(prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm p)‖ ^ 2 :=
      ((sliceEquiv u hj).symm.summable_iff).mpr hsum_all
    refine hsum_prod.prod.congr fun n ↦ ?_
    have hlp := lp.norm_rpow_eq_tsum hp (sliceRow hk u hj f n)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, sliceRow_apply] at hlp
    exact hlp.symm
  refine (hsum_n.mul_right (‖wVec‖ ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hcs := abs_real_inner_le_norm (sliceRow hk u hj f n) wVec
  have hsq : |⟪sliceRow hk u hj f n, wVec⟫| ^ 2 ≤ (‖sliceRow hk u hj f n‖ * ‖wVec‖) ^ 2 := by
    gcongr
  simpa [Real.norm_eq_abs, mul_pow] using hsq

private def subspaceSlice [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u) (x : u → D) :
    SubspaceRKHS H₁ u →L[ℝ] H₁ :=
  let v := u.erase j
  let x' : v → D := fun i ↦ x ⟨i.1, Finset.erase_subset j u i.2⟩
  let wVec : lp (fun _ : v → ℕ+ ↦ ℝ) 2 :=
    (prodEtaBasis hk v).repr (RKHS.kerFun (SubspaceRKHS H₁ v) x' 1)
  have hw_sq : ‖wVec‖ ^ 2 = prodKernel H₁ v x' x' := by
    rw [show ‖wVec‖ = ‖RKHS.kerFun (SubspaceRKHS H₁ v) x' (1 : ℝ)‖ from
      (prodEtaBasis hk v).repr.norm_map _, ← real_inner_self_eq_norm_sq, ← scalarKernel_eq_inner,
      scalarKernel_subspaceRKHS]
  let toLpSlice : SubspaceRKHS H₁ u →ₗ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
    { toFun := fun f ↦
        ⟨fun n ↦ ⟪sliceRow hk u hj f n, wVec⟫, memLp2_sliceInner hk u hj wVec f⟩
      map_add' := fun f g ↦ by
        ext n
        change ⟪sliceRow hk u hj (f + g) n, wVec⟫ =
          ⟪sliceRow hk u hj f n, wVec⟫ + ⟪sliceRow hk u hj g n, wVec⟫
        have hrow : sliceRow hk u hj (f + g) n = sliceRow hk u hj f n + sliceRow hk u hj g n := by
          ext k'; simp [sliceRow_apply]
        rw [hrow, inner_add_left]
      map_smul' := fun c f ↦ by
        ext n
        change ⟪sliceRow hk u hj (c • f) n, wVec⟫ = c * ⟪sliceRow hk u hj f n, wVec⟫
        have hrow : sliceRow hk u hj (c • f) n = c • sliceRow hk u hj f n := by
          ext k'; simp [sliceRow_apply]
        rw [hrow, inner_smul_left, RCLike.conj_to_real] }
  let L : SubspaceRKHS H₁ u →L[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
    toLpSlice.mkContinuous (Real.sqrt (prodKernel H₁ v x' x')) fun f ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      have hsum_n : Summable fun n : ℕ+ ↦ ‖sliceRow hk u hj f n‖ ^ 2 := by
        have hsum_all : Summable fun k : u → ℕ+ ↦ ‖(prodEtaBasis hk u).repr f k‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp ((prodEtaBasis hk u).repr f)).summable hp
        have hsum_prod : Summable fun p : ℕ+ × (v → ℕ+) ↦
            ‖(prodEtaBasis hk u).repr f ((sliceEquiv u hj).symm p)‖ ^ 2 :=
          ((sliceEquiv u hj).symm.summable_iff).mpr hsum_all
        refine hsum_prod.prod.congr fun n ↦ ?_
        have hlp := lp.norm_rpow_eq_tsum hp (sliceRow hk u hj f n)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, sliceRow_apply] at hlp
        exact hlp.symm
      have hnorm_lp : ‖toLpSlice f‖ ^ 2 = ∑' n : ℕ+, ⟪sliceRow hk u hj f n, wVec⟫ ^ 2 := by
        have hlp := lp.norm_rpow_eq_tsum hp (toLpSlice f)
        dsimp only [toLpSlice] at hlp
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
        exact hlp
      have hsum_toLp : Summable fun n : ℕ+ ↦ ⟪sliceRow hk u hj f n, wVec⟫ ^ 2 := by
        have hlp := (lp.memℓp (toLpSlice f)).summable hp
        dsimp only [toLpSlice, LinearMap.coe_mk, AddHom.coe_mk] at hlp
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
        exact hlp.congr fun _ ↦ rfl
      have hle_tsum : ∑' n : ℕ+, ⟪sliceRow hk u hj f n, wVec⟫ ^ 2 ≤
          ∑' n : ℕ+, ‖sliceRow hk u hj f n‖ ^ 2 * ‖wVec‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_toLp (hsum_n.mul_right (‖wVec‖ ^ 2))
        have hcs := abs_real_inner_le_norm (sliceRow hk u hj f n) wVec
        have hsq : |⟪sliceRow hk u hj f n, wVec⟫| ^ 2 ≤
            (‖sliceRow hk u hj f n‖ * ‖wVec‖) ^ 2 := by gcongr
        simpa [sq_abs, mul_pow] using hsq
      rw [hnorm_lp, mul_pow, Real.sq_sqrt (prodKernel_diag_nonneg v x'), ← hw_sq]
      refine hle_tsum.trans_eq ?_
      rw [tsum_mul_right, tsum_sliceRow_norm_sq hk u hj f, mul_comm]
  ((univEigfun hk).repr.symm.toLinearIsometry.toContinuousLinearMap).comp L

private lemma norm_subspaceSlice_le [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u) (x : u → D)
    (f : SubspaceRKHS H₁ u) :
    ‖subspaceSlice hk u hj x f‖ ≤
      Real.sqrt (prodKernel H₁ (u.erase j) (fun i ↦ x ⟨i.1, Finset.erase_subset j u i.2⟩)
        (fun i ↦ x ⟨i.1, Finset.erase_subset j u i.2⟩)) * ‖f‖ := by
  unfold subspaceSlice
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _)
      (norm_nonneg f))

private lemma subspaceSlice_apply [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) {j : ℕ+} (hj : j ∈ u) (x : u → D)
    (f : SubspaceRKHS H₁ u) (y : D) :
    subspaceSlice hk u hj x f y = f (Function.update x ⟨j, hj⟩ y) := by
  let ell₁ : SubspaceRKHS H₁ u →L[ℝ] ℝ :=
    (innerSL ℝ (RKHS.kerFun H₁ y (1 : ℝ))).comp (subspaceSlice hk u hj x)
  let ell₂ : SubspaceRKHS H₁ u →L[ℝ] ℝ :=
    innerSL ℝ (RKHS.kerFun (SubspaceRKHS H₁ u) (Function.update x ⟨j, hj⟩ y) (1 : ℝ))
  have hell₁ : ∀ g, ell₁ g = subspaceSlice hk u hj x g y := fun g ↦ by
    simp [ell₁, innerSL_apply_apply]
  have hell₂ : ∀ g, ell₂ g = g (Function.update x ⟨j, hj⟩ y) := fun g ↦ by
    simp [ell₂, innerSL_apply_apply]
  have hbasis : ∀ k : u → ℕ+, ell₁ (prodEtaBasis hk u k) = ell₂ (prodEtaBasis hk u k) := fun k ↦ by
    rw [hell₁, hell₂, prodEtaBasis_apply_eval]
    unfold subspaceSlice
    dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    let v := u.erase j
    let x' : v → D := fun i ↦ x ⟨i.1, Finset.erase_subset j u i.2⟩
    let wVec : lp (fun _ : v → ℕ+ ↦ ℝ) 2 :=
      (prodEtaBasis hk v).repr (RKHS.kerFun (SubspaceRKHS H₁ v) x' 1)
    let k_v : v → ℕ+ := fun i ↦ k ⟨i.1, Finset.erase_subset j u i.2⟩
    have hcoeff : (⟨fun n ↦ ⟪sliceRow hk u hj (prodEtaBasis hk u k) n, wVec⟫,
          memLp2_sliceInner hk u hj wVec (prodEtaBasis hk u k)⟩ : lp (fun _ : ℕ+ ↦ ℝ) 2) =
        lp.single 2 (k ⟨j, hj⟩) (wVec k_v) := by
      ext n
      rw [lp.coeFn_single]
      by_cases hn : n = k ⟨j, hj⟩
      · subst hn
        simp only [Pi.single_eq_same]
        have hrow : sliceRow hk u hj (prodEtaBasis hk u k) (k ⟨j, hj⟩) =
            lp.single 2 k_v (1 : ℝ) := by
          ext k'
          simp only [sliceRow_apply, (prodEtaBasis hk u).repr_self, lp.coeFn_single]
          by_cases hk' : k' = k_v
          · subst hk'
            have hinv : (sliceEquiv u hj).symm (k ⟨j, hj⟩, k_v) = k :=
              (sliceEquiv u hj).left_inv k
            rw [hinv, Pi.single_eq_same, Pi.single_eq_same]
          · have hne : (sliceEquiv u hj).symm (k ⟨j, hj⟩, k') ≠ k := fun heq ↦ by
              have h2 := congrArg (fun z ↦ (sliceEquiv u hj z).2) heq
              rw [(sliceEquiv u hj).apply_symm_apply] at h2
              exact hk' h2
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk']
        rw [hrow, lp.inner_single_left]
        simp
      · simp only [Pi.single_eq_of_ne hn]
        have hrow0 : sliceRow hk u hj (prodEtaBasis hk u k) n = 0 := by
          ext k'
          simp only [sliceRow_apply, (prodEtaBasis hk u).repr_self, lp.coeFn_single, lp.coeFn_zero,
            Pi.zero_apply]
          have hne : (sliceEquiv u hj).symm (n, k') ≠ k := fun heq ↦ by
            have h1 := congrArg (fun z ↦ (sliceEquiv u hj z).1) heq
            rw [(sliceEquiv u hj).apply_symm_apply] at h1
            exact hn h1
          exact Pi.single_eq_of_ne hne 1
        rw [hrow0, inner_zero_left]
    rw [hcoeff]
    have hsymm : ((univEigfun hk).repr.symm (lp.single 2 (k ⟨j, hj⟩) (wVec k_v))) =
        wVec k_v • univEigfun hk (k ⟨j, hj⟩) := by
      have hsm : lp.single 2 (k ⟨j, hj⟩) (wVec k_v) =
          wVec k_v • (univEigfun hk).repr (univEigfun hk (k ⟨j, hj⟩)) := by
        rw [(univEigfun hk).repr_self]
        ext n
        simp [lp.coeFn_single, Pi.single_apply]
      rw [hsm, map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [hsymm, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hw_val : wVec k_v = ∏ i : v, univEigfun hk (k_v i) (x' i) := by
      rw [show wVec k_v = ⟪wVec, lp.single 2 k_v 1⟫ by simp [lp.inner_single_right]]
      rw [← (prodEtaBasis hk v).repr_self k_v]
      change ⟪(prodEtaBasis hk v).repr (RKHS.kerFun (SubspaceRKHS H₁ v) x' 1),
        (prodEtaBasis hk v).repr (prodEtaBasis hk v k_v)⟫ = _
      rw [(prodEtaBasis hk v).repr.inner_map_map, real_inner_comm]
      have hker_ev : ⟪prodEtaBasis hk v k_v, RKHS.kerFun (SubspaceRKHS H₁ v) x' 1⟫ =
          prodEtaBasis hk v k_v x' := by simp
      rw [hker_ev, prodEtaBasis_apply_eval]
    rw [hw_val, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : u))]
    have hupd_self : Function.update x ⟨j, hj⟩ y ⟨j, hj⟩ = y := Function.update_self _ _ _
    rw [hupd_self, mul_comm (univEigfun hk (k ⟨j, hj⟩) y)]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ (⟨i.1, Finset.erase_subset j u i.2⟩ : u))
      (fun i _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp i.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun a₁ _ a₂ _ h ↦ Subtype.ext (congrArg (fun z : u ↦ z.1) h))
      (fun b hb ↦ ⟨⟨b.1, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h), b.2⟩⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ ?_
    have hne : (⟨i.1, Finset.erase_subset j u i.2⟩ : u) ≠ ⟨j, hj⟩ := fun h ↦
      (Finset.mem_erase.mp i.2).1 (congrArg Subtype.val h)
    rw [Function.update_of_ne hne]
  have heq : ell₁ = ell₂ := by
    ext g
    have hmem : g ∈ LinearMap.ker ((ell₁ - ell₂ : SubspaceRKHS H₁ u →L[ℝ] ℝ) :
        SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
      have hsub : Submodule.span ℝ (Set.range (prodEtaBasis hk u)) ≤
          LinearMap.ker ((ell₁ - ell₂ : SubspaceRKHS H₁ u →L[ℝ] ℝ) :
            SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        simp [hbasis k]
      have hclosed : IsClosed (LinearMap.ker ((ell₁ - ell₂ : SubspaceRKHS H₁ u →L[ℝ] ℝ) :
          SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) : Set (SubspaceRKHS H₁ u)) :=
        isClosed_singleton.preimage (ell₁ - ell₂).continuous
      have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
      rw [(prodEtaBasis hk u).dense_span] at htop
      exact htop trivial
    have hzero : (ell₁ - ell₂) g = 0 := hmem
    exact sub_eq_zero.mp hzero
  rw [← hell₁, ← hell₂, heq]

private lemma summable_if {α : Type*} {f : α → ℝ} (P : α → Prop) [DecidablePred P]
    (h : Summable f) : Summable fun a ↦ if P a then f a else 0 :=
  (h.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ by
    by_cases ha : P a
    · simp only [ha, ite_true, le_rfl]
    · simp only [ha, ite_false, norm_zero, norm_nonneg]).of_norm

private def filterOrthoSum (w : ProductWeights) (P : ActiveSubsets w → Prop)
    [DecidablePred P] (z : WeightedOrthoSum H₁ w) : WeightedOrthoSum H₁ w :=
  ⟨fun u ↦ if P u then z u else 0, by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    change Memℓp (fun u : ActiveSubsets w ↦ if P u then z u else 0) 2
    rw [memℓp_gen_iff hp]
    refine ((lp.memℓp z).summable hp).of_nonneg_of_le (fun _ ↦ by positivity) fun u ↦ ?_
    split_ifs <;> simp⟩

@[simp]
private lemma filterOrthoSum_apply (w : ProductWeights) (P : ActiveSubsets w → Prop)
    [DecidablePred P] (z : WeightedOrthoSum H₁ w) (u : ActiveSubsets w) :
    filterOrthoSum w P z u = if P u then z u else 0 :=
  rfl

private lemma weightedOrthoSum_filter_not_mem [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (z : WeightedOrthoSum H₁ w)
    (hz : ∀ x : DomainX H₁ w, ⟪weightedFeature H₁ w x, z⟫ = 0) (j : ℕ+)
    (x : DomainX H₁ w) :
    ⟪weightedFeature H₁ w x, filterOrthoSum w (fun u ↦ j ∉ u.1) z⟫ = 0 := by
  classical
  let term : ActiveSubsets w → ℝ := fun u ↦
    weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x.1) (u.1.restrict x.1)
  let sliceTerm : {u : ActiveSubsets w // j ∈ u.1} → H₁ := fun u ↦
    subspaceSlice hk u.1.1 u.2 (u.1.1.restrict x.1) (Real.sqrt (weightSubset w u.1.1) • z u.1)
  have hnorm_sum : Summable fun u : {u : ActiveSubsets w // j ∈ u.1} ↦ ‖sliceTerm u‖ := by
    let eraseAct : {u : ActiveSubsets w // j ∈ u.1} → ActiveSubsets w := fun u ↦
      ⟨u.1.1.erase j, active_subset_pos (Finset.erase_subset j u.1.1)⟩
    have hinj : Function.Injective eraseAct := fun a b h ↦ by
      have h1 : a.1.1.erase j = b.1.1.erase j := congrArg (fun v : ActiveSubsets w ↦ v.1) h
      exact Subtype.ext (Subtype.ext
        (by rw [← Finset.insert_erase a.2, ← Finset.insert_erase b.2, h1]))
    have hterm_sub : Summable fun u : {u : ActiveSubsets w // j ∈ u.1} ↦ term (eraseAct u) :=
      x.2.comp_injective hinj
    have hz_sub : Summable fun u : {u : ActiveSubsets w // j ∈ u.1} ↦ ‖z u.1‖ ^ 2 := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hzp : Summable fun u : ActiveSubsets w ↦ ‖z u‖ ^ 2 := by
        simpa using (lp.memℓp z).summable hp
      exact hzp.comp_injective Subtype.val_injective
    refine ((hterm_sub.add hz_sub).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun u ↦ ?_
    have hle1 := norm_subspaceSlice_le hk u.1.1 u.2 (u.1.1.restrict x.1)
      (Real.sqrt (weightSubset w u.1.1) • z u.1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc] at hle1
    have hprod_le :
        Real.sqrt (prodKernel H₁ (u.1.1.erase j)
            (fun i ↦ (u.1.1.restrict x.1) ⟨i.1, Finset.erase_subset j u.1.1 i.2⟩)
            (fun i ↦ (u.1.1.restrict x.1) ⟨i.1, Finset.erase_subset j u.1.1 i.2⟩)) *
          Real.sqrt (weightSubset w u.1.1) ≤ Real.sqrt (term (eraseAct u)) := by
      rw [← Real.sqrt_mul (prodKernel_diag_nonneg _ _)]
      refine Real.sqrt_le_sqrt ?_
      have hw_le : weightSubset w u.1.1 ≤ weightSubset w (u.1.1.erase j) :=
        weightSubset_anti_of_subset w (Finset.erase_subset j u.1.1)
      have hk_eq : prodKernel H₁ (u.1.1.erase j)
          (fun i ↦ (u.1.1.restrict x.1) ⟨i.1, Finset.erase_subset j u.1.1 i.2⟩)
          (fun i ↦ (u.1.1.restrict x.1) ⟨i.1, Finset.erase_subset j u.1.1 i.2⟩) =
          prodKernel H₁ (u.1.1.erase j) ((u.1.1.erase j).restrict x.1)
            ((u.1.1.erase j).restrict x.1) := rfl
      rw [hk_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hw_le (prodKernel_diag_nonneg _ _)
    have hle2 : ‖sliceTerm u‖ ≤ Real.sqrt (term (eraseAct u)) * ‖z u.1‖ :=
      hle1.trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
    have ham : Real.sqrt (term (eraseAct u)) * ‖z u.1‖ ≤
        (term (eraseAct u) + ‖z u.1‖ ^ 2) / 2 := by
      have h0 : 0 ≤ (Real.sqrt (term (eraseAct u)) - ‖z u.1‖) ^ 2 := sq_nonneg _
      have htnn : 0 ≤ term (eraseAct u) :=
        mul_nonneg (weightSubset_nonneg w _) (prodKernel_diag_nonneg _ _)
      nlinarith [Real.sq_sqrt htnn]
    exact hle2.trans ham
  have hsum_G : Summable sliceTerm := hnorm_sum.of_norm
  let G : H₁ := ∑' u : {u : ActiveSubsets w // j ∈ u.1}, sliceTerm u
  let S₂ : ℝ := ∑' u : ActiveSubsets w,
    if j ∈ u.1 then 0 else Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1)
  let c : ℝ := -S₂
  have hG_const : ∀ y : D, G y = c := fun y ↦ by
    have heval : G y = ∑' u : {u : ActiveSubsets w // j ∈ u.1}, sliceTerm u y := by
      have hker_eval : ∀ f : H₁, f y = innerSL ℝ (RKHS.kerFun H₁ y (1 : ℝ)) f := fun f ↦ by
        simp [innerSL_apply_apply]
      rw [hker_eval G, (innerSL ℝ (RKHS.kerFun H₁ y (1 : ℝ))).map_tsum hsum_G]
      refine tsum_congr fun u ↦ ?_
      exact (hker_eval (sliceTerm u)).symm
    let x_upd : DomainX H₁ w := ⟨Function.update x.1 j y, domainX_update_mem x.2 j y⟩
    have hslice_y : ∀ u : {u : ActiveSubsets w // j ∈ u.1},
        sliceTerm u y = Real.sqrt (weightSubset w u.1.1) * (z u.1) (u.1.1.restrict x_upd.1) :=
      fun u ↦ by
        dsimp only [sliceTerm]
        rw [subspaceSlice_apply hk u.1.1 u.2 (u.1.1.restrict x.1) _ y, RKHS.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        congr 2
        ext i
        by_cases hi : i.1 = j
        · have hi' : i = ⟨j, u.2⟩ := Subtype.ext hi
          subst hi'
          rw [Function.update_self]
          simp [x_upd]
        · have hi' : i ≠ ⟨j, u.2⟩ := fun h ↦ hi (congrArg Subtype.val h)
          rw [Function.update_of_ne hi']
          simp [x_upd, hi]
    have hx_upd_0 : ⟪weightedFeature H₁ w x_upd, z⟫ = 0 := hz x_upd
    rw [inner_weightedFeature_eq_tsum] at hx_upd_0
    have hsplit : (∑' u : ActiveSubsets w,
        Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x_upd.1)) =
        (∑' u : ActiveSubsets w, if j ∈ u.1 then
          Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x_upd.1) else 0) + S₂ := by
      have h1 : Summable fun u : ActiveSubsets w ↦ if j ∈ u.1 then
          Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x_upd.1) else 0 :=
        summable_if (fun u : ActiveSubsets w ↦ j ∈ u.1) (summable_weightedEval x_upd z)
      have h2 : Summable fun u : ActiveSubsets w ↦ if j ∉ u.1 then
          Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1) else 0 :=
        summable_if (fun u : ActiveSubsets w ↦ j ∉ u.1) (summable_weightedEval x z)
      have h2' : Summable fun u : ActiveSubsets w ↦ if j ∈ u.1 then 0 else
          Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1) :=
        h2.congr fun u ↦ by by_cases hu : j ∈ u.1 <;> simp [hu]
      change _ = _ + ∑' u : ActiveSubsets w,
        if j ∈ u.1 then 0 else Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1)
      rw [← h1.tsum_add h2']
      refine tsum_congr fun u ↦ ?_
      by_cases hu : j ∈ u.1
      · simp [hu]
      · have hres : u.1.restrict x_upd.1 = u.1.restrict x.1 := by
          ext i
          have hne : i.1 ≠ j := fun h ↦ hu (h ▸ i.2)
          simp [x_upd, hne]
        simp [hu, hres]
    have hextend : (∑' u : {u : ActiveSubsets w // j ∈ u.1}, sliceTerm u y) =
        ∑' u : ActiveSubsets w, if j ∈ u.1 then
          Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x_upd.1) else 0 := by
      simp_rw [hslice_y]
      have hind : (∑' u : {u : ActiveSubsets w // j ∈ u.1},
          Real.sqrt (weightSubset w u.1.1) * (z u.1) (u.1.1.restrict x_upd.1)) =
          ∑' u : ↥{u : ActiveSubsets w | j ∈ u.1},
            Real.sqrt (weightSubset w u.1.1) * (z u.1) (u.1.1.restrict x_upd.1) := rfl
      rw [hind, tsum_subtype {u : ActiveSubsets w | j ∈ u.1}
        (fun u ↦ Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x_upd.1))]
      refine tsum_congr fun u ↦ ?_
      by_cases hu : j ∈ u.1 <;> simp [hu]
    rw [heval, hextend]
    rw [hsplit] at hx_upd_0
    exact eq_neg_of_add_eq_zero_left hx_upd_0
  have hc0 : c = 0 := hk.disjoint_const c ⟨G, hG_const⟩
  have hS2 : S₂ = 0 := neg_eq_zero.mp hc0
  rw [inner_weightedFeature_eq_tsum]
  have heq : (∑' u : ActiveSubsets w,
      Real.sqrt (weightSubset w u.1) *
        (filterOrthoSum w (fun u ↦ j ∉ u.1) z u) (u.1.restrict x.1)) = S₂ := by
    refine tsum_congr fun u ↦ ?_
    by_cases hu : j ∈ u.1 <;> simp [hu]
  exact heq.trans hS2

private lemma weightedOrthoSum_eval_eq_zero_imp [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (z : WeightedOrthoSum H₁ w)
    (hz : ∀ x : DomainX H₁ w, ⟪weightedFeature H₁ w x, z⟫ = 0) : z = 0 := by
  classical
  have hPQ : ∀ (Q P : Finset ℕ+),
      ∀ x : DomainX H₁ w, ⟪weightedFeature H₁ w x,
        filterOrthoSum w (fun u ↦ P ⊆ u.1 ∧ Disjoint Q u.1) z⟫ = 0 := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro P
      induction P using Finset.induction_on with
      | empty =>
        intro x
        convert hz x using 2
        ext u
        simp
      | @insert a P' _ ih =>
        intro x
        let z' := filterOrthoSum w (fun u ↦ P' ⊆ u.1) z
        have hz' : ∀ x' : DomainX H₁ w, ⟪weightedFeature H₁ w x', z'⟫ = 0 := by
          intro x'
          convert ih x' using 2
          ext u
          simp [z']
        have hnot := weightedOrthoSum_filter_not_mem hk z' hz' a x
        have hdiff : filterOrthoSum w (fun u ↦ insert a P' ⊆ u.1 ∧ Disjoint ∅ u.1) z =
            z' - filterOrthoSum w (fun u ↦ a ∉ u.1) z' := by
          ext u
          by_cases hu : P' ⊆ u.1 <;> by_cases hua : a ∈ u.1 <;>
            simp [z', hu, hua, Finset.insert_subset_iff]
        rw [hdiff, inner_sub_right, hz' x, hnot, sub_zero]
    | @insert a Q' _ ih =>
      intro P x
      let z' := filterOrthoSum w (fun u ↦ P ⊆ u.1 ∧ Disjoint Q' u.1) z
      have hz' : ∀ x' : DomainX H₁ w, ⟪weightedFeature H₁ w x', z'⟫ = 0 := ih P
      have hnot := weightedOrthoSum_filter_not_mem hk z' hz' a x
      convert hnot using 2
      ext u
      by_cases hu : P ⊆ u.1 <;> by_cases hq : Disjoint Q' u.1 <;> by_cases hua : a ∈ u.1 <;>
        simp [z', hu, hq, hua, Finset.disjoint_insert_left]
  refine lp.ext (funext fun v ↦ ?_)
  change z v = 0
  have heval_v : ∀ x : DomainX H₁ w, (z v) (v.1.restrict x.1) = 0 := fun x ↦ by
    let term : ActiveSubsets w → ℝ := fun u ↦
      Real.sqrt (weightSubset w u.1) * (z u) (u.1.restrict x.1)
    have hsum : Summable term := summable_weightedEval x z
    have hnorm : Summable fun u : ActiveSubsets w ↦ ‖term u‖ := hsum.norm
    have hlt_eps : ∀ ε : ℝ, 0 < ε → |term v| < ε := fun ε hε ↦ by
      have hev : ∀ᶠ s : Finset (ActiveSubsets w) in atTop,
          dist (∑ u ∈ s, ‖term u‖) (∑' u : ActiveSubsets w, ‖term u‖) < ε :=
        Metric.tendsto_nhds.mp hnorm.hasSum ε hε
      obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp hev
      have hs₀' := hs₀ s₀ le_rfl
      have hle_sum : ∑ u ∈ s₀, ‖term u‖ ≤ ∑' u : ActiveSubsets w, ‖term u‖ :=
        sum_le_hasSum s₀ (fun _ _ ↦ norm_nonneg _) hnorm.hasSum
      have hdiff_lt : (∑' u : ActiveSubsets w, ‖term u‖) - ∑ u ∈ s₀, ‖term u‖ < ε := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_sum)] at hs₀'
        exact hs₀'
      let I : Finset ℕ+ := v.1 ∪ s₀.biUnion (fun u ↦ u.1)
      let P : Finset ℕ+ := v.1
      let Q : Finset ℕ+ := I \ v.1
      let R : ActiveSubsets w → Prop := fun u ↦ u ≠ v ∧ P ⊆ u.1 ∧ Disjoint Q u.1
      have hnot_s₀ : ∀ u ∈ s₀, ¬ R u := fun u hu hRu ↦ by
        rcases hRu with ⟨hne, hPu, hQu⟩
        have huI : u.1 ⊆ I := Finset.Subset.trans
          (Finset.subset_biUnion_of_mem (fun u : ActiveSubsets w ↦ u.1) hu)
          Finset.subset_union_right
        have huv : u.1 ⊆ v.1 := fun k hk ↦ by
          by_contra hnv
          have hQ : k ∈ Q := Finset.mem_sdiff.mpr ⟨huI hk, hnv⟩
          exact (Finset.disjoint_left.mp hQu hQ) hk
        exact hne (Subtype.ext (Finset.Subset.antisymm huv hPu))
      have hsplit_fun : (fun u : ActiveSubsets w ↦
            if P ⊆ u.1 ∧ Disjoint Q u.1 then term u else 0) =
          fun u ↦ (if u = v then term v else 0) + (if R u then term u else 0) := by
        ext u
        by_cases huv : u = v
        · subst huv
          have hvQ : Disjoint Q u.1 := Finset.sdiff_disjoint
          simp [P, R, hvQ]
        · simp [R, huv]
      have hsum_v : Summable fun u : ActiveSubsets w ↦ if u = v then term v else 0 :=
        summable_of_ne_finset_zero (s := {v}) fun u hu ↦ by
          simp [Finset.mem_singleton.not.mp hu]
      have hsum_R : Summable fun u : ActiveSubsets w ↦ if R u then term u else 0 :=
        summable_if R hsum
      have hsum_eq0 : term v + (∑' u : ActiveSubsets w, if R u then term u else 0) = 0 := by
        have h0 := hPQ Q P x
        rw [inner_weightedFeature_eq_tsum] at h0
        have heq_f : (fun u : ActiveSubsets w ↦ Real.sqrt (weightSubset w u.1) *
              (filterOrthoSum w (fun u ↦ P ⊆ u.1 ∧ Disjoint Q u.1) z u) (u.1.restrict x.1)) =
            fun u ↦ if P ⊆ u.1 ∧ Disjoint Q u.1 then term u else 0 := by
          ext u
          by_cases h : P ⊆ u.1 ∧ Disjoint Q u.1 <;> simp [h, term]
        rw [heq_f, hsplit_fun, hsum_v.tsum_add hsum_R, tsum_ite_eq] at h0
        exact h0
      have hterm_eq : |term v| = |∑' u : ActiveSubsets w, if R u then term u else 0| := by
        have h1 : term v = -(∑' u : ActiveSubsets w, if R u then term u else 0) :=
          eq_neg_of_add_eq_zero_left hsum_eq0
        rw [h1, abs_neg]
      have hR_norm : Summable fun u : ActiveSubsets w ↦ ‖if R u then term u else 0‖ := hsum_R.norm
      have htail_le : |∑' u : ActiveSubsets w, if R u then term u else 0| ≤
          ∑' u : ActiveSubsets w, ‖if R u then term u else 0‖ :=
        Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hR_norm
      have htsum_bound : (∑' u : ActiveSubsets w, ‖if R u then term u else 0‖) ≤
          (∑' u : ActiveSubsets w, ‖term u‖) - ∑ u ∈ s₀, ‖term u‖ := by
        refine Real.tsum_le_of_sum_le (fun u ↦ norm_nonneg _) fun t ↦ ?_
        have hfin_eq : ∑ u ∈ t, ‖if R u then term u else 0‖ = ∑ u ∈ t.filter R, ‖term u‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp
        rw [hfin_eq]
        have hdisj : Disjoint s₀ (t.filter R) := Finset.disjoint_left.mpr fun u hus hut ↦
          hnot_s₀ u hus (Finset.mem_filter.mp hut).2
        have hunion : (∑ u ∈ s₀, ‖term u‖) + ∑ u ∈ t.filter R, ‖term u‖ ≤
            ∑' u : ActiveSubsets w, ‖term u‖ := by
          rw [← Finset.sum_union hdisj]
          exact sum_le_hasSum _ (fun _ _ ↦ norm_nonneg _) hnorm.hasSum
        linarith
      exact (hterm_eq.trans_le (htail_le.trans htsum_bound)).trans_lt hdiff_lt
    have hle0 : |term v| ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using (hlt_eps ε hε).le
    have hv0 : term v = 0 := abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
    exact (mul_eq_zero.mp hv0).resolve_left (Real.sqrt_pos.mpr v.2).ne'
  obtain ⟨x₀, hx₀⟩ := hx₀
  refine RKHS.ext fun y ↦ ?_
  let xy : ℕ+ → D := fun j ↦ if hj : j ∈ v.1 then y ⟨j, hj⟩ else x₀ j
  have hxy : xy ∈ DomainXSet H₁ w := domainX_replace_mem hx₀ v.1 y
  have hres : v.1.restrict xy = y := by
    ext i
    simp [xy, i.2]
  have h0 := heval_v ⟨xy, hxy⟩
  rw [hres] at h0
  simpa using h0

private lemma weightedFeature_dense [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) :
    (Submodule.span ℝ (Set.range (weightedFeature H₁ w))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro z hz
  exact weightedOrthoSum_eval_eq_zero_imp hk hx₀ z fun x ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp hz _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, rfl⟩))

end OrthoSum

/-! ### Isometric Isomorphism $H_{\boldsymbol{\gamma}} \simeq
\bigoplus_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}}
H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$ and Projections -/

section Decomp

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma weighted_kerFun_dense (w : ProductWeights) :
    DenseRange (Finsupp.linearCombination ℝ
      (fun x : DomainX H₁ w ↦ RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ))) := by
  change Dense (Set.range (Finsupp.linearCombination ℝ
    (fun x : DomainX H₁ w ↦ RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ))))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_
  rw [eq_top_iff, ← RKHS.kerFun_dense (𝕜 := ℝ) (H := WeightedRKHS H₁ w)
    (X := DomainX H₁ w) (V := ℝ)]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, v, rfl⟩
  have hv : RKHS.kerFun (WeightedRKHS H₁ w) x v =
      v • RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hv]
  exact Submodule.smul_mem (Submodule.span ℝ (Set.range fun x : DomainX H₁ w ↦
    RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ))) v (Submodule.subset_span (Set.mem_range_self x))

private lemma inner_weighted_kerFun {w : ProductWeights} (x y : DomainX H₁ w) :
    ⟪RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ),
      RKHS.kerFun (WeightedRKHS H₁ w) y (1 : ℝ)⟫ = weightedKernel H₁ w x y := by
  rw [← scalarKernel_eq_inner, scalarKernel_weightedRKHS, weightedKernel_symm]

private lemma weighted_norm_linearCombination_eq (w : ProductWeights)
    (c : DomainX H₁ w →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (weightedFeature H₁ w) c‖ =
      ‖Finsupp.linearCombination ℝ
        (fun x : DomainX H₁ w ↦ RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ)) c‖ :=
  c.norm_linearCombination_eq_of_inner_eq fun x y ↦
    (inner_weightedFeature x y).trans (inner_weighted_kerFun x y).symm

variable (H₁) in
/-- Canonical isometric embedding $H_{\boldsymbol{\gamma}} \to
\bigoplus_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}}
H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$ mapping $K_{\boldsymbol{\gamma}}(\cdot, \mathbf{x})$
to $(\sqrt{\gamma_{\mathbf{u}}} k_{\mathbf{u}}(\cdot, \mathbf{x}))_{\mathbf{u}}$. -/
def weightedIsometry (w : ProductWeights) :
    WeightedRKHS H₁ w →ₗᵢ[ℝ] WeightedOrthoSum H₁ w :=
  LinearIsometry.mk
    ((Finsupp.linearCombination ℝ (weightedFeature H₁ w)).extendOfNorm
      (Finsupp.linearCombination ℝ
        (fun x : DomainX H₁ w ↦ RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ)))).toLinearMap
    fun f ↦ by
      let canonical := Finsupp.linearCombination ℝ
        (fun x : DomainX H₁ w ↦ RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ))
      let target := Finsupp.linearCombination ℝ (weightedFeature H₁ w)
      have hdense : DenseRange canonical := weighted_kerFun_dense w
      have hbound : ∃ C, ∀ g, ‖target g‖ ≤ C * ‖canonical g‖ :=
        ⟨1, fun g ↦ by rw [one_mul]; exact (weighted_norm_linearCombination_eq w g).le⟩
      refine hdense.induction_on f
        (isClosed_eq (target.extendOfNorm canonical).continuous.norm continuous_norm) ?_
      intro c
      exact calc
        ‖target.extendOfNorm canonical (canonical c)‖ = ‖target c‖ :=
          congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)
        _ = ‖canonical c‖ := weighted_norm_linearCombination_eq w c

private lemma weightedIsometry_kerFun {w : ProductWeights} (x : DomainX H₁ w) :
    weightedIsometry H₁ w (RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ)) =
      weightedFeature H₁ w x := by
  let canonical := Finsupp.linearCombination ℝ
    (fun y : DomainX H₁ w ↦ RKHS.kerFun (WeightedRKHS H₁ w) y (1 : ℝ))
  let target := Finsupp.linearCombination ℝ (weightedFeature H₁ w)
  have hdense : DenseRange canonical := weighted_kerFun_dense w
  have hbound : ∃ C, ∀ g, ‖target g‖ ≤ C * ‖canonical g‖ :=
    ⟨1, fun g ↦ by rw [one_mul]; exact (weighted_norm_linearCombination_eq w g).le⟩
  have happ := LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)
  change (target.extendOfNorm canonical) (RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ)) =
    weightedFeature H₁ w x
  simpa only [canonical, target, Finsupp.linearCombination_single, one_smul] using happ

private lemma weightedIsometry_surjective [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) :
    Function.Surjective (weightedIsometry H₁ w) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← weightedFeature_dense hk hx₀]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ), weightedIsometry_kerFun x⟩
  · exact (weightedIsometry H₁ w).isometry.isClosedEmbedding.isClosed_range

/-- Equations `eq:Hg_decomp` and `eq:fn_decomp`: isometric isomorphism between
$H_{\boldsymbol{\gamma}}$ and the $\ell^2$-direct sum of weighted component RKHSs. -/
def decompEquiv [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) :
    WeightedRKHS H₁ w ≃ₗᵢ[ℝ] WeightedOrthoSum H₁ w :=
  LinearIsometryEquiv.ofSurjective (weightedIsometry H₁ w) (weightedIsometry_surjective hk hx₀)

private lemma decompEquiv_eq_weightedIsometry [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (f : WeightedRKHS H₁ w) :
    decompEquiv hk hx₀ f = weightedIsometry H₁ w f :=
  rfl

/-- Canonical projection $f \mapsto f_{\mathbf{u}} \in H_{\mathbf{u}}$ extracting the
$\mathbf{u}$-component in the decomposition `eq:fn_decomp`. -/
def compProj {w : ProductWeights} (u : ActiveSubsets w) :
    WeightedRKHS H₁ w →L[ℝ] SubspaceRKHS H₁ u.1 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ Real.sqrt (weightSubset w u.1) • (weightedIsometry H₁ w f u)
      map_add' := fun f g ↦ by simp [smul_add]
      map_smul' := fun c f ↦ by simp [smul_smul, mul_comm] }
    (Real.sqrt (weightSubset w u.1))
    fun f ↦ by
      change ‖Real.sqrt (weightSubset w u.1) • (weightedIsometry H₁ w f u)‖ ≤
        Real.sqrt (weightSubset w u.1) * ‖f‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (lp.norm_apply_le_norm (by simp) (weightedIsometry H₁ w f) u).trans_eq
        ((weightedIsometry H₁ w).norm_map f)

theorem compProj_def {w : ProductWeights} (u : ActiveSubsets w) (f : WeightedRKHS H₁ w) :
    compProj u f = Real.sqrt (weightSubset w u.1) • (weightedIsometry H₁ w f u) := by
  unfold compProj; rfl

@[simp]
theorem compProj_kerFun {w : ProductWeights} (u : ActiveSubsets w) (x : DomainX H₁ w) :
    compProj u (RKHS.kerFun (WeightedRKHS H₁ w) x (1 : ℝ)) =
      weightSubset w u.1 • RKHS.kerFun (SubspaceRKHS H₁ u.1) (u.1.restrict x.1) (1 : ℝ) := by
  rw [compProj_def, weightedIsometry_kerFun, weightedFeature_apply, smul_smul,
    Real.mul_self_sqrt (weightSubset_nonneg w u.1)]

theorem summable_compProj_norm_sq {w : ProductWeights} (f : WeightedRKHS H₁ w) :
    Summable fun u : ActiveSubsets w ↦ (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := (lp.memℓp (weightedIsometry H₁ w f)).summable hp
  refine hsum.congr fun u ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [compProj_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (weightSubset_nonneg w u.1), ← mul_assoc, inv_mul_cancel₀ u.2.ne', one_mul]

/-- Norm decomposition formula $\|f\|_{H_{\boldsymbol{\gamma}}}^2 = \sum_{\mathbf{u} \in
\mathcal{U}_{\boldsymbol{\gamma}}} \gamma_{\mathbf{u}}^{-1} \|f_{\mathbf{u}}\|_{H_{\mathbf{u}}}^2$
(`eq:Hg_decomp`). -/
theorem weightedRKHS_norm_sq_eq_tsum {w : ProductWeights} (f : WeightedRKHS H₁ w) :
    ‖f‖ ^ 2 = ∑' u : ActiveSubsets w, (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← (weightedIsometry H₁ w).norm_map f]
  have hlp : ‖weightedIsometry H₁ w f‖ ^ (2 : ℝ≥0∞).toReal =
      ∑' u : ActiveSubsets w, ‖weightedIsometry H₁ w f u‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp (weightedIsometry H₁ w f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  refine hlp.trans (tsum_congr fun u ↦ ?_)
  rw [compProj_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (weightSubset_nonneg w u.1), ← mul_assoc, inv_mul_cancel₀ u.2.ne', one_mul]

theorem weightedRKHS_inner_eq_tsum {w : ProductWeights} (f g : WeightedRKHS H₁ w) :
    ⟪f, g⟫ = ∑' u : ActiveSubsets w, (weightSubset w u.1)⁻¹ * ⟪compProj u f, compProj u g⟫ := by
  rw [← (weightedIsometry H₁ w).inner_map_map f g, lp.inner_eq_tsum]
  refine tsum_congr fun u ↦ ?_
  rw [compProj_def, compProj_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    ← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (weightSubset_nonneg w u.1), ← mul_assoc,
    inv_mul_cancel₀ u.2.ne', one_mul]

theorem summable_compProj_eval {w : ProductWeights} (f : WeightedRKHS H₁ w) (x : DomainX H₁ w) :
    Summable fun u : ActiveSubsets w ↦ compProj u f (u.1.restrict x.1) := by
  have heq : (fun u : ActiveSubsets w ↦ compProj u f (u.1.restrict x.1)) =
      fun u ↦ Real.sqrt (weightSubset w u.1) * (weightedIsometry H₁ w f u) (u.1.restrict x.1) := by
    ext u
    rw [compProj_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact summable_weightedEval x (weightedIsometry H₁ w f)

/-- Equation `eq:fn_decomp`: pointwise decomposition
$f(\mathbf{x}) = \sum_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}}
f_{\mathbf{u}}(\mathbf{x}_{\mathbf{u}})$ for all $f \in H_{\boldsymbol{\gamma}}$ and
$\mathbf{x} \in \mathfrak{X}$. -/
theorem weightedRKHS_hasSum_eval {w : ProductWeights} (f : WeightedRKHS H₁ w)
    (x : DomainX H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦ compProj u f (u.1.restrict x.1)) (f x) := by
  have heval : f x = ⟪weightedFeature H₁ w x, weightedIsometry H₁ w f⟫ := by
    rw [← weightedIsometry_kerFun x, (weightedIsometry H₁ w).inner_map_map]
    simp
  have heq_tsum : (∑' u : ActiveSubsets w, compProj u f (u.1.restrict x.1)) =
      ∑' u : ActiveSubsets w,
        Real.sqrt (weightSubset w u.1) * (weightedIsometry H₁ w f u) (u.1.restrict x.1) := by
    refine tsum_congr fun u ↦ ?_
    rw [compProj_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [heval, inner_weightedFeature_eq_tsum, ← heq_tsum]
  exact (summable_compProj_eval f x).hasSum

theorem weightedRKHS_ext_of_compProj {w : ProductWeights} {f g : WeightedRKHS H₁ w}
    (h : ∀ u : ActiveSubsets w, compProj u f = compProj u g) : f = g := by
  apply (weightedIsometry H₁ w).injective
  refine lp.ext (funext fun u ↦ ?_)
  have hu := h u
  rw [compProj_def, compProj_def] at hu
  exact smul_right_injective (SubspaceRKHS H₁ u.1) (Real.sqrt_pos.mpr u.2).ne' hu

/-- Canonical isometric-up-to-weight inclusion $H_{\mathbf{u}} \hookrightarrow
H_{\boldsymbol{\gamma}}$ realizing $H(\gamma_{\mathbf{u}} k_{\mathbf{u}})$ inside
$H_{\boldsymbol{\gamma}}$. -/
def compIncl [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w) :
    SubspaceRKHS H₁ u.1 →L[ℝ] WeightedRKHS H₁ w :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        (decompEquiv hk hx₀).symm (lp.single 2 u ((Real.sqrt (weightSubset w u.1))⁻¹ • g))
      map_add' := fun g₁ g₂ ↦ by
        rw [smul_add, lp.single_add, map_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, smul_comm, lp.single_smul, map_smul] }
    (Real.sqrt (weightSubset w u.1))⁻¹
    fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [(decompEquiv hk hx₀).symm.norm_map,
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem compIncl_def [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w)
    (g : SubspaceRKHS H₁ u.1) :
    compIncl hk hx₀ u g =
      (decompEquiv hk hx₀).symm (lp.single 2 u ((Real.sqrt (weightSubset w u.1))⁻¹ • g)) := by
  unfold compIncl; rfl

theorem compProj_compIncl [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u v : ActiveSubsets w)
    (g : SubspaceRKHS H₁ u.1) :
    compProj v (compIncl hk hx₀ u g) =
      if h : v = u then h ▸ g else 0 := by
  rw [compProj_def, compIncl_def, ← decompEquiv_eq_weightedIsometry hk hx₀,
    LinearIsometryEquiv.apply_symm_apply, lp.coeFn_single]
  by_cases hvu : v = u
  · subst hvu
    simp only [Pi.single_eq_same, dite_true, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr v.2).ne', one_smul]
  · simp [hvu]

@[simp]
theorem compProj_compIncl_self [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w)
    (g : SubspaceRKHS H₁ u.1) :
    compProj u (compIncl hk hx₀ u g) = g := by
  rw [compProj_compIncl]
  simp

theorem compProj_compIncl_of_ne [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {u v : ActiveSubsets w} (hvu : v ≠ u)
    (g : SubspaceRKHS H₁ u.1) :
    compProj v (compIncl hk hx₀ u g) = 0 := by
  rw [compProj_compIncl]
  simp [hvu]

theorem compIncl_apply_eval [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w)
    (g : SubspaceRKHS H₁ u.1) (x : DomainX H₁ w) :
    compIncl hk hx₀ u g x = g (u.1.restrict x.1) := by
  classical
  have hsum := (weightedRKHS_hasSum_eval (compIncl hk hx₀ u g) x).tsum_eq
  rw [← hsum]
  have hterm : ∀ v : ActiveSubsets w,
      compProj v (compIncl hk hx₀ u g) (v.1.restrict x.1) =
        if v = u then g (u.1.restrict x.1) else 0 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu
      simp
    · simp [compProj_compIncl_of_ne hk hx₀ hvu g, hvu]
  simp_rw [hterm]
  exact tsum_ite_eq u _

theorem norm_compIncl [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w)
    (g : SubspaceRKHS H₁ u.1) :
    ‖compIncl hk hx₀ u g‖ = (Real.sqrt (weightSubset w u.1))⁻¹ * ‖g‖ := by
  rw [compIncl_def, (decompEquiv hk hx₀).symm.norm_map,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem norm_compIncl_sq [MeasurableSpace D] {ρ : Measure D} (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w)
    (g : SubspaceRKHS H₁ u.1) :
    ‖compIncl hk hx₀ u g‖ ^ 2 = (weightSubset w u.1)⁻¹ * ‖g‖ ^ 2 := by
  rw [norm_compIncl, mul_pow, inv_pow, Real.sq_sqrt (weightSubset_nonneg w u.1)]

theorem inner_compIncl_eq_zero [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    {u v : ActiveSubsets w} (huv : u ≠ v) (g : SubspaceRKHS H₁ u.1)
    (h : SubspaceRKHS H₁ v.1) :
    ⟪compIncl hk hx₀ u g, compIncl hk hx₀ v h⟫ = 0 := by
  rw [compIncl_def, compIncl_def, (decompEquiv hk hx₀).symm.inner_map_map, lp.inner_eq_tsum]
  have hzero : ∀ z : ActiveSubsets w,
      ⟪lp.single (E := fun z : ActiveSubsets w ↦ SubspaceRKHS H₁ z.1) 2 u
          ((Real.sqrt (weightSubset w u.1))⁻¹ • g) z,
        lp.single (E := fun z : ActiveSubsets w ↦ SubspaceRKHS H₁ z.1) 2 v
          ((Real.sqrt (weightSubset w v.1))⁻¹ • h) z⟫ = (0 : ℝ) := fun z ↦ by
    simp only [lp.coeFn_single]
    by_cases hzu : z = u
    · subst hzu
      simp [huv]
    · simp [hzu]
  simp_rw [hzero]
  exact tsum_zero

theorem inner_compIncl_self [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (u : ActiveSubsets w) (g h : SubspaceRKHS H₁ u.1) :
    ⟪compIncl hk hx₀ u g, compIncl hk hx₀ u h⟫ = (weightSubset w u.1)⁻¹ * ⟪g, h⟫ := by
  rw [compIncl_def, compIncl_def, (decompEquiv hk hx₀).symm.inner_map_map,
    lp.inner_single_left, lp.coeFn_single, Pi.single_eq_same, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  calc
    (Real.sqrt (weightSubset w u.1))⁻¹ * ((Real.sqrt (weightSubset w u.1))⁻¹ * ⟪g, h⟫)
      = ((Real.sqrt (weightSubset w u.1))⁻¹ * (Real.sqrt (weightSubset w u.1))⁻¹) * ⟪g, h⟫ := by
          ring
    _ = (weightSubset w u.1)⁻¹ * ⟪g, h⟫ := by
          rw [← mul_inv, Real.mul_self_sqrt (weightSubset_nonneg w u.1)]

theorem inner_compIncl_left [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (u : ActiveSubsets w) (f : WeightedRKHS H₁ w) (g : SubspaceRKHS H₁ u.1) :
    ⟪f, compIncl hk hx₀ u g⟫ = (weightSubset w u.1)⁻¹ * ⟪compProj u f, g⟫ := by
  rw [compIncl_def, ← (decompEquiv hk hx₀).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, lp.inner_single_right,
    decompEquiv_eq_weightedIsometry hk hx₀, inner_smul_right, compProj_def, inner_smul_left,
    RCLike.conj_to_real]
  calc
    (Real.sqrt (weightSubset w u.1))⁻¹ * ⟪weightedIsometry H₁ w f u, g⟫
      = ((Real.sqrt (weightSubset w u.1))⁻¹ * (Real.sqrt (weightSubset w u.1))⁻¹) *
          (Real.sqrt (weightSubset w u.1) * ⟪weightedIsometry H₁ w f u, g⟫) := by
          have hne : Real.sqrt (weightSubset w u.1) ≠ 0 := (Real.sqrt_pos.mpr u.2).ne'
          field_simp
    _ = (weightSubset w u.1)⁻¹ *
          (Real.sqrt (weightSubset w u.1) * ⟪weightedIsometry H₁ w f u, g⟫) := by
          rw [← mul_inv, Real.mul_self_sqrt (weightSubset_nonneg w u.1)]

theorem hasSum_compIncl_compProj [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (f : WeightedRKHS H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦ compIncl hk hx₀ u (compProj u f)) f := by
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hhas : HasSum (fun u : ActiveSubsets w ↦
      lp.single 2 u (decompEquiv hk hx₀ f u)) (decompEquiv hk hx₀ f) :=
    lp.hasSum_single hp (decompEquiv hk hx₀ f)
  have hmap : HasSum (fun u : ActiveSubsets w ↦
      (decompEquiv hk hx₀).symm (lp.single 2 u (decompEquiv hk hx₀ f u))) f := by
    have hm := hhas.map (decompEquiv hk hx₀).symm.toLinearEquiv.toLinearMap.toAddMonoidHom
      (decompEquiv hk hx₀).symm.continuous
    change HasSum (fun u : ActiveSubsets w ↦
        (decompEquiv hk hx₀).symm (lp.single 2 u (decompEquiv hk hx₀ f u)))
      ((decompEquiv hk hx₀).symm (decompEquiv hk hx₀ f)) at hm
    rwa [(decompEquiv hk hx₀).symm_apply_apply] at hm
  refine hmap.congr_fun fun u ↦ ?_
  rw [compIncl_def, compProj_def, ← decompEquiv_eq_weightedIsometry hk hx₀, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr u.2).ne', one_smul]

end Decomp

end Papers.arxiv_2301_13177
