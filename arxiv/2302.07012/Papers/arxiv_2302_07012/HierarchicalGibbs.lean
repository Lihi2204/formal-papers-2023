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

public import Papers.arxiv_2302_07012.FaceDimension
public import Papers.arxiv_2302_07012.PolyhedralDecomposition
public import TauCeti.Probability.Distributions.Gamma.Basic

import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bayesian Hierarchical Model, Scaled Conditional Priors, and Gibbs Sampling

Section 4 (`\label{sec:bayes_hierarch}`, lines 716–826) and the 2D nonnegative total-variation
benchmark (`\label{fig:NNTV-penalization}`, lines 572–604) of Jasper M. Everink, Yiqiu Dong, and
Martin S. Andersen, *Sparse Bayesian Inference with Regularized Gaussian Distributions*
(`arXiv:2302.07012v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_07012.IsPosHomogeneousEReal`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_and_isPosHomogeneous_iff_cone`,
  `Papers.arxiv_2302_07012.not_isPosHomogeneousEReal_const_one`,
  `Papers.arxiv_2302_07012.subdifferential_smul_of_pos`,
  `Papers.arxiv_2302_07012.smul_mem_polyhedralCell_iff`,
  `Papers.arxiv_2302_07012.zero_mem_affineSpan_of_mem_polyhedralPartition`: degree-`1` positive
  homogeneity, polyhedral-cone epigraph equivalence, and cell dilation invariance.
* `Papers.arxiv_2302_07012.scaledCondPriorKernel`,
  `Papers.arxiv_2302_07012.setLIntegral_scaledCondPriorKernel`,
  `Papers.arxiv_2302_07012.scaledCondPriorBaseIntegral_pos`,
  `Papers.arxiv_2302_07012.scaledCondPriorBaseIntegral_ne_top_of_ker_inf_eq_bot`,
  `Papers.arxiv_2302_07012.exists_normalizedCondPriorDensity`,
  `Papers.arxiv_2302_07012.not_exists_const_neg_exp_scaledCondPrior_fin_one`: Lemma 4.1 integral
  scaling,
  repaired $+\dim(\mathcal{F})/2$ normalized prior density, and `Fin 1` counterexample.
* `Papers.arxiv_2302_07012.normalizeOnIoi`, `Papers.arxiv_2302_07012.hierarchicalJointKernel`,
  `Papers.arxiv_2302_07012.hierarchicalJointKernel_eq_mul_factors`,
  `Papers.arxiv_2302_07012.normalizeOnIoi_hierarchicalJointKernel_lam`,
  `Papers.arxiv_2302_07012.normalizeOnIoi_hierarchicalJointKernel_del_of_eq_zero`,
  `Papers.arxiv_2302_07012.setLIntegral_altPriorKernel`,
  `Papers.arxiv_2302_07012.normalizeOnIoi_altGammaKernel`,
  `Papers.arxiv_2302_07012.altHierarchicalGibbsStep`,
  `Papers.arxiv_2302_07012.isProbabilityMeasure_altHierarchicalGibbsStep`,
  `Papers.arxiv_2302_07012.altHierarchicalGibbsStep_apply`,
  `Papers.arxiv_2302_07012.nonnegTV2D_joint_benchmark`: Gamma hyperparameter conditionals,
  one-step
  Gibbs transition, and Figure 3 2D NNTV benchmark.

## Source correspondence

Read against `main.tex` (`arXiv:2302.07012v1`):
* `\label{lemma:conditional_prior_scaled}`, `\eqref{eq:conditional_prior_scaled}` (lines 733–753):
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_and_isPosHomogeneous_iff_cone`,
  `Papers.arxiv_2302_07012.setLIntegral_scaledCondPriorKernel`,
  `Papers.arxiv_2302_07012.exists_normalizedCondPriorDensity`,
  `Papers.arxiv_2302_07012.not_exists_const_neg_exp_scaledCondPrior_fin_one`.
* `\eqref{eq:full_hyperparameter_dependency}`–`\eqref{pi_delta}` (lines 758–805):
  `Papers.arxiv_2302_07012.hierarchicalJointKernel_eq_mul_factors`,
  `Papers.arxiv_2302_07012.normalizeOnIoi_hierarchicalJointKernel_lam`,
  `Papers.arxiv_2302_07012.normalizeOnIoi_hierarchicalJointKernel_del_of_eq_zero`.
* `\eqref{eq:regularized_linear_inverse_problem_scaled_alt}`–`\eqref{eq:conditional_gamma}`,
  `\label{sampler:PCEHGS}` (lines 774–823): `Papers.arxiv_2302_07012.setLIntegral_altPriorKernel`,
  `Papers.arxiv_2302_07012.normalizeOnIoi_altGammaKernel`,
  `Papers.arxiv_2302_07012.altHierarchicalGibbsStep`,
  `Papers.arxiv_2302_07012.isProbabilityMeasure_altHierarchicalGibbsStep`,
  `Papers.arxiv_2302_07012.altHierarchicalGibbsStep_apply`.
* `\label{fig:NNTV-penalization}` (lines 572–604):
  `Papers.arxiv_2302_07012.nonnegTV2D_joint_benchmark`.

## Formalization Notes

1. **Additive constant in Lemma 4.1 (`main.tex:734–735`)**: Nonzero vertical shifts ($f \equiv 1$)
   violate $f(0) = 0$ (`not_isPosHomogeneousEReal_const_one`); positive homogeneity requires an
   unshifted cone at the origin (`hasPolyhedralEpigraph_and_isPosHomogeneous_iff_cone`). On `EReal`,
   `0 * ⊤ = 0`, so `IsPosHomogeneousEReal` states `f 0 = 0` and `f (c • x) = c * f x` for `0 < c`.
2. **Exponent sign in `\eqref{eq:conditional_prior_scaled}` (`main.tex:736` vs. `main.tex:751`)**:
   Line 736 writes $\delta^{-\dim(\mathcal{F}_j)/2}$, whereas solving
   $1 = K \delta^{-\dim(\mathcal{F}_j)/2} Z_1$ (line 747) gives $K \propto
   \delta^{+\dim(\mathcal{F}_j)/2}$ (line 751; `exists_normalizedCondPriorDensity`,
   `not_exists_const_neg_exp_scaledCondPrior_fin_one`).
3. **Minor typographical slip (`main.tex:814`)**: writes $\alpha\gamma$ for $\alpha_\gamma$.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Metric Module Set Topology
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder InnerProductSpace
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2302_07012

open ProbabilityTheory

section PosHomogeneousAndCones
/-- Positive homogeneity of degree `1` for `f : E → EReal`: `f 0 = 0` and `f (c • x) = c * f x`
for all `0 < c` and `x : E`. -/
def IsPosHomogeneousEReal {E : Type*} [SMul ℝ E] [Zero E] (f : E → EReal) : Prop :=
  f 0 = 0 ∧ ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = (c : EReal) * f x
theorem isPosHomogeneousEReal_def {E : Type*} [SMul ℝ E] [Zero E] (f : E → EReal) :
    IsPosHomogeneousEReal f ↔
      f 0 = 0 ∧ ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = (c : EReal) * f x := Iff.rfl
@[simp, grind =] theorem isPosHomogeneousEReal_iff {E : Type*} [SMul ℝ E] [Zero E] {f : E → EReal} :
    IsPosHomogeneousEReal f ↔
      f 0 = 0 ∧ ∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = (c : EReal) * f x := Iff.rfl
/-- For `0 < c`, `IsPosHomogeneousEReal f` gives `(f (c • x)).toReal = c * (f x).toReal`. -/
theorem IsPosHomogeneousEReal.toReal_smul {E : Type*} [SMul ℝ E] [Zero E] {f : E → EReal}
    (hph : IsPosHomogeneousEReal f) {c : ℝ} (hc : 0 < c) (x : E) :
    (f (c • x)).toReal = c * (f x).toReal := by
  rw [hph.2 c hc x]; cases f x with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]; simp
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]; simp
  | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
/-- On a real module, `IsPosHomogeneousEReal f` gives `f (c • x) = c * f x` for all `0 ≤ c`. -/
theorem IsPosHomogeneousEReal.apply_smul_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hph : IsPosHomogeneousEReal f) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    f (c • x) = (c : EReal) * f x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul, hph.1, EReal.coe_zero, zero_mul]
  · exact hph.2 c hc_pos x
/-- The identically zero functional satisfies `IsPosHomogeneousEReal`. -/
theorem isPosHomogeneousEReal_zero {E : Type*} [SMul ℝ E] [Zero E] :
    IsPosHomogeneousEReal (fun _ : E ↦ (0 : EReal)) := ⟨rfl, fun _ _ _ ↦ (mul_zero _).symm⟩
/-- Sharpness witness for Lemma 4.1: `f ≡ 1` has polyhedral epigraph yet `¬ IsPosHomogeneousEReal`.
-/
theorem not_isPosHomogeneousEReal_const_one {ι : Type*} [Finite ι] :
    HasPolyhedralEpigraph (fun _ : EuclideanSpace ℝ ι ↦ (1 : EReal)) ∧
      ¬ IsPosHomogeneousEReal (fun _ : EuclideanSpace ℝ ι ↦ (1 : EReal)) := by
  cases nonempty_fintype ι
  exact ⟨hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mpr ⟨univ, 0, fun _ ↦ 0, fun _ ↦ 1,
    TauCeti.isConvexPolyhedron_univ, univ_nonempty, fun _ ↦ by simp⟩, fun ⟨h0, _⟩ ↦ one_ne_zero h0⟩
/-- Sum closure of `IsPosHomogeneousEReal` for functionals never taking the value `⊥`. -/
theorem IsPosHomogeneousEReal.add_of_ne_bot {E : Type*} [SMul ℝ E] [Zero E] {f₁ f₂ : E → EReal}
    (h₁ : IsPosHomogeneousEReal f₁) (h₂ : IsPosHomogeneousEReal f₂)
    (hb₁ : ∀ x, f₁ x ≠ ⊥) (hb₂ : ∀ x, f₂ x ≠ ⊥) :
    IsPosHomogeneousEReal (fun x ↦ f₁ x + f₂ x) := by
  refine ⟨by dsimp only; rw [h₁.1, h₂.1, add_zero], fun c hc x ↦ ?_⟩
  dsimp only; rw [h₁.2 c hc x, h₂.2 c hc x]
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  have hmul_ne_bot {z : EReal} (hz : z ≠ ⊥) : (c : EReal) * z ≠ ⊥ := by
    rcases eq_or_ne z ⊤ with rfl | hzt
    · rw [EReal.mul_top_of_pos hc_pos]; exact top_ne_bot
    · rw [← EReal.coe_toReal hzt hz, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  rcases eq_or_ne (f₁ x) ⊤ with ht₁ | ht₁
  · rw [ht₁, EReal.top_add_of_ne_bot (hb₂ x), EReal.mul_top_of_pos hc_pos,
      EReal.top_add_of_ne_bot (hmul_ne_bot (hb₂ x))]
  · rcases eq_or_ne (f₂ x) ⊤ with ht₂ | ht₂
    · rw [ht₂, EReal.add_top_of_ne_bot (hb₁ x), EReal.mul_top_of_pos hc_pos,
        EReal.add_top_of_ne_bot (hmul_ne_bot (hb₁ x))]
    · rw [← EReal.coe_toReal ht₁ (hb₁ x), ← EReal.coe_toReal ht₂ (hb₂ x), ← EReal.coe_add,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring
/-- `nonnegOrthantIndicator ι` is positively homogeneous of degree `1`. -/
theorem isPosHomogeneousEReal_nonnegOrthantIndicator (ι : Type*) :
    IsPosHomogeneousEReal (nonnegOrthantIndicator ι) := by
  refine ⟨nonnegOrthantIndicator_of_forall_nonneg fun _ ↦ le_rfl, fun c hc x ↦ ?_⟩
  have hiff : (∀ i : ι, 0 ≤ (c • x) i) ↔ ∀ i : ι, 0 ≤ x i :=
    forall_congr' fun i ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hc]
  by_cases hx : ∀ i : ι, 0 ≤ x i
  · rw [nonnegOrthantIndicator_of_forall_nonneg (hiff.mpr hx),
      nonnegOrthantIndicator_of_forall_nonneg hx, mul_zero]
  · have hnx : ∃ i : ι, x i < 0 := by push Not at hx; exact hx
    have hncx : ∃ i : ι, (c • x) i < 0 := by have hnc := mt hiff.mp hx; push Not at hnc; exact hnc
    rw [nonnegOrthantIndicator_of_exists_neg hncx, nonnegOrthantIndicator_of_exists_neg hnx,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
/-- Every scaled composite `ℓ₁` functional `x ↦ (γ * ∑ j, ‖T x j‖ : EReal)` is positively
homogeneous of degree `1`. -/
theorem isPosHomogeneousEReal_l1_comp {ι κ : Type*} [Fintype κ] (γ : ℝ)
    (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    IsPosHomogeneousEReal (fun x ↦ ((γ * ∑ j : κ, ‖T x j‖ : ℝ) : EReal)) := by
  refine ⟨by simp, fun c hc x ↦ ?_⟩; rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
  have hsum : (∑ j : κ, ‖T (c • x) j‖) = c * ∑ j : κ, ‖T x j‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [T.map_smul, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
  rw [hsum]; ring
/-- `scaledL1Reg γ` is positively homogeneous of degree `1`. -/
theorem isPosHomogeneousEReal_scaledL1Reg {ι : Type*} [Fintype ι] (γ : ℝ) :
    IsPosHomogeneousEReal (scaledL1Reg (ι := ι) γ) := isPosHomogeneousEReal_l1_comp γ LinearMap.id
/-- `scaledMatrixL1Reg D γ` is positively homogeneous of degree `1`. -/
theorem isPosHomogeneousEReal_scaledMatrixL1Reg {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ) (γ : ℝ) :
    IsPosHomogeneousEReal (scaledMatrixL1Reg D γ) :=
  isPosHomogeneousEReal_l1_comp γ D.toEuclideanLin
/-- `anisotropicTV G γ` is positively homogeneous of degree `1`. -/
theorem isPosHomogeneousEReal_anisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V) (γ : ℝ) :
    IsPosHomogeneousEReal (anisotropicTV G γ) := by
  classical
  refine ⟨anisotropicTV_zero_right G γ, fun c hc x ↦ ?_⟩
  rw [anisotropicTV_def, anisotropicTV_def, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  have hsum : ∑ e ∈ G.edgeSet.toFinset, edgeAbsDiff e (c • x).ofLp =
      c * ∑ e ∈ G.edgeSet.toFinset, edgeAbsDiff e x.ofLp := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun u v ↦ ?_) e
    simp only [edgeAbsDiff_mk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos hc]
  rw [hsum]; ring
/-- Nonnegative anisotropic total variation is positively homogeneous of degree `1`. -/
theorem isPosHomogeneousEReal_nonnegAnisotropicTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    (γ : ℝ) :
    IsPosHomogeneousEReal (fun z ↦ anisotropicTV G γ z + nonnegOrthantIndicator V z) := by
  refine (isPosHomogeneousEReal_anisotropicTV G γ).add_of_ne_bot
    (isPosHomogeneousEReal_nonnegOrthantIndicator V) (fun x ↦ ?_)
    (fun x ↦ (hasPolyhedralEpigraph_nonnegOrthantIndicator V).inGamma0.isProper.ne_bot x)
  rw [anisotropicTV_def]; exact EReal.coe_ne_bot _
/-- **Polyhedral cone epigraph characterization** (`\label{lemma:conditional_prior_scaled}`,
`main.tex:734–735`). -/
theorem hasPolyhedralEpigraph_and_isPosHomogeneous_iff_cone {ι : Type*}
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f) :
    IsPosHomogeneousEReal f ↔
      ((0 : EuclideanSpace ℝ ι), (0 : ℝ)) ∈ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        ∀ c : ℝ, 0 ≤ c → ∀ p ∈ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)},
          c • p ∈ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} := by
  have hprop := (hasPolyhedralEpigraph_iff.mp hf).1; constructor
  · rintro ⟨h0, hhom⟩; refine ⟨by simp [h0], fun c hc ⟨x, t⟩ hp ↦ ?_⟩
    change f x ≤ (t : EReal) at hp; change f (c • x) ≤ ((c * t : ℝ) : EReal)
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [h0]
    · rw [hhom c hc_pos x, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr hc_pos.le)
  · rintro ⟨h0, hcone⟩; change f 0 ≤ (0 : EReal) at h0
    have hf0 : f 0 = 0 := by
      refine le_antisymm h0 ?_; by_contra hlt; push Not at hlt
      have hcoe := EReal.coe_toReal (ne_top_of_lt hlt) (hprop.ne_bot 0)
      set r := (f 0).toReal; have hr_neg : r < 0 := EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ hlt)
      have h2 := hcone 2 (by norm_num) (0, r) (by change f 0 ≤ (r : EReal); rw [hcoe])
      change f (2 • 0) ≤ (((2 : ℝ) * r : ℝ) : EReal) at h2
      rw [smul_zero, ← hcoe, EReal.coe_le_coe_iff] at h2; linarith
    have hle_hom : ∀ {c : ℝ}, 0 < c → ∀ x, f (c • x) ≤ (c : EReal) * f x := fun {c} hc x ↦ by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]; exact le_top
      · have hcoe := EReal.coe_toReal htop (hprop.ne_bot x)
        have hmem := hcone c hc.le (x, (f x).toReal) (by change f x ≤ _; rw [hcoe])
        change f (c • x) ≤ ((c * (f x).toReal : ℝ) : EReal) at hmem
        rwa [EReal.coe_mul, hcoe] at hmem
    refine ⟨hf0, fun c hc x ↦ le_antisymm (hle_hom hc x) ?_⟩
    rcases eq_or_ne (f (c • x)) ⊤ with hctop | hctop
    · rw [hctop]; exact le_top
    · have hinv := hle_hom (inv_pos.mpr hc) (c • x); rw [inv_smul_smul₀ hc.ne'] at hinv
      have hxtop : f x ≠ ⊤ := ne_top_of_le_ne_top (by
        rw [← EReal.coe_toReal hctop (hprop.ne_bot _), ← EReal.coe_mul]
        exact EReal.coe_ne_top _) hinv
      rw [← EReal.coe_toReal hctop (hprop.ne_bot _), ← EReal.coe_toReal hxtop (hprop.ne_bot x)]
        at hinv ⊢
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hinv ⊢; exact (le_inv_mul_iff₀ hc).mp hinv
/-- **Zero-degree homogeneity of the Hilbert subdifferential**: `∂f(c • x) = ∂f(x)` for `0 < c`. -/
theorem subdifferential_smul_of_pos {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → EReal}
    (hprop : TauCeti.IsProper f) (hph : IsPosHomogeneousEReal f) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ ι) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (c • x) =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
  have hsub : ∀ {a : ℝ}, 0 < a → ∀ y : EuclideanSpace ℝ ι,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y ⊆
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f (a • y) := by
    intro a ha y v hv
    have hy_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hv
    have hy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hv
    have hay : f (a • y) = ((a * (f y).toReal : ℝ) : EReal) := by
      conv_lhs => rw [hph.2 a ha y, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_mul]
    refine (TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ ι))).mpr
      ⟨by rw [hay]; exact EReal.coe_ne_bot _, by rw [hay]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
    rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
    · rw [hz_top]; exact le_top
    · have hz_coe := EReal.coe_toReal hz_top (hprop.ne_bot z)
      have haz_top : f (a⁻¹ • z) ≠ ⊤ := by
        rw [hph.2 a⁻¹ (inv_pos.mpr ha) z, ← hz_coe, ← EReal.coe_mul]; exact EReal.coe_ne_top _
      have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hv haz_top
      rw [hph.toReal_smul (inv_pos.mpr ha) z, innerₗ_apply_apply] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq ha.le
      have hinn : a * ⟪a⁻¹ • z - y, v⟫_ℝ = ⟪z - a • y, v⟫_ℝ := by
        rw [← real_inner_smul_left, smul_sub, smul_inv_smul₀ ha.ne']
      rw [hay, ← hz_coe, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [mul_inv_cancel_left₀ ha.ne' (f z).toReal]
  refine Subset.antisymm ?_ (hsub hc x)
  simpa only [inv_smul_smul₀ hc.ne'] using hsub (inv_pos.mpr hc) (c • x)
/-- **Positive-scaling invariance of polyhedral cells**: `c • y ∈ polyhedralCell f x ↔ y ∈ ...`. -/
theorem smul_mem_polyhedralCell_iff {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → EReal}
    (hprop : TauCeti.IsProper f) (hph : IsPosHomogeneousEReal f) {c : ℝ} (hc : 0 < c)
    (x y : EuclideanSpace ℝ ι) : c • y ∈ polyhedralCell f x ↔ y ∈ polyhedralCell f x := by
  rw [mem_polyhedralCell_iff, mem_polyhedralCell_iff, subdifferential_smul_of_pos hprop hph hc y,
    mem_erealDom_iff, mem_erealDom_iff, hph.2 c hc y]
  refine and_congr_left fun _ ↦ not_iff_not.mpr
    ⟨fun hctop ↦ by_contra fun hytop ↦ ?_, fun hytop ↦ ?_⟩
  · rw [← EReal.coe_toReal hytop (hprop.ne_bot y), ← EReal.coe_mul] at hctop
    exact EReal.coe_ne_top _ hctop
  · rw [hytop]; exact EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)
/-- Every cell `F ∈ polyhedralPartition f` is invariant under positive scalar multiplication. -/
theorem smul_mem_iff_of_mem_polyhedralPartition {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f) (hph : IsPosHomogeneousEReal f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ ι) : c • y ∈ F ↔ y ∈ F := by
  obtain ⟨x, -, rfl⟩ := mem_polyhedralPartition_iff.mp hF
  exact smul_mem_polyhedralCell_iff hprop hph hc x y
/-- For proper, positively homogeneous `f` and `F ∈ polyhedralPartition f`, `0 ∈ closure F` and
`0 ∈ affineSpan ℝ F`. -/
theorem zero_mem_affineSpan_of_mem_polyhedralPartition {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → EReal} (hprop : TauCeti.IsProper f) (hph : IsPosHomogeneousEReal f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    (0 : EuclideanSpace ℝ ι) ∈ closure F ∧ (0 : EuclideanSpace ℝ ι) ∈ affineSpan ℝ F := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_polyhedralPartition hF
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • x₀) atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x₀
  have h0_cl : (0 : EuclideanSpace ℝ ι) ∈ closure F := by
    refine mem_closure_of_tendsto hlim ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    exact (smul_mem_iff_of_mem_polyhedralPartition hprop hph hF
      (inv_pos.mpr (Nat.cast_pos.mpr hn)) x₀).mpr hx₀
  exact ⟨h0_cl, closure_minimal (subset_affineSpan ℝ F)
    (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ F)) h0_cl⟩
end PosHomogeneousAndCones

section ScaledConditionalPrior
variable {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ι]
/-- Unnormalized conditional prior kernel `exp (-(δ / 2) * ‖L x‖ ^ 2 - √δ * (f x).toReal)`. -/
def scaledCondPriorKernel (L : Matrix ν ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (δ : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-(δ / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt δ * (f x).toReal)
theorem scaledCondPriorKernel_def (L : Matrix ν ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (δ x) :
    scaledCondPriorKernel L f δ x =
      Real.exp (-(δ / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt δ * (f x).toReal) := rfl
@[simp] theorem scaledCondPriorKernel_one (L : Matrix ν ι ℝ) (f : EuclideanSpace ℝ ι → EReal) (x) :
    scaledCondPriorKernel L f 1 x =
      Real.exp (-(1 / 2 : ℝ) * ‖L.toEuclideanLin x‖ ^ 2 - (f x).toReal) := by
  rw [scaledCondPriorKernel_def, Real.sqrt_one, one_mul]
/-- Under `IsPosHomogeneousEReal f` and `0 < δ`, `scaledCondPriorKernel L f δ x` equals the
unit-scale kernel evaluated at `Real.sqrt δ • x`. -/
theorem scaledCondPriorKernel_eq_one_smul (L : Matrix ν ι ℝ) {f : EuclideanSpace ℝ ι → EReal}
    (hph : IsPosHomogeneousEReal f) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ ι) :
    scaledCondPriorKernel L f δ x = scaledCondPriorKernel L f 1 (Real.sqrt δ • x) := by
  rw [scaledCondPriorKernel_def, scaledCondPriorKernel_one, map_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg δ), mul_pow, Real.sq_sqrt hδ.le,
    hph.toReal_smul (Real.sqrt_pos.mpr hδ) x]; congr 1; ring
private lemma measurable_indicator_scaledCondPriorKernel (L : Matrix ν ι ℝ)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) (δ : ℝ) :
    Measurable (F.indicator fun x ↦ ENNReal.ofReal (scaledCondPriorKernel L f δ x)) := by
  have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
  obtain ⟨d, -, b₀, hf_aff, -, -⟩ := exists_active_grad_orthogonal_on_cell hf hF
  have heq : (F.indicator fun x ↦ ENNReal.ofReal (scaledCondPriorKernel L f δ x)) =
      F.indicator fun x ↦ ENNReal.ofReal
        (Real.exp (-(δ / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt δ * (⟪d, x⟫_ℝ + b₀))) := by
    ext x; by_cases hx : x ∈ F
    · rw [indicator_of_mem hx, indicator_of_mem hx, scaledCondPriorKernel_def, hf_aff x hx,
        EReal.toReal_coe]
    · simp [hx]
  rw [heq]; exact Measurable.indicator (by fun_prop) hF_meas
/-- **Lemma 4.1 unconditional integral scaling law** (`main.tex:744–748`). -/
theorem setLIntegral_scaledCondPriorKernel (L : Matrix ν ι ℝ) {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) (hph : IsPosHomogeneousEReal f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    (hF_ne : (affineSpan ℝ F : Set (EuclideanSpace ℝ ι)).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f δ x)
        ∂affineVolume (affineSpan ℝ F) hF_ne =
      ENNReal.ofReal (δ ^ (-(polyhedralCellDim F : ℝ) / 2)) *
        ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f 1 x)
          ∂affineVolume (affineSpan ℝ F) hF_ne := by
  have hprop := (hasPolyhedralEpigraph_iff.mp hf).1
  have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
  have hg_meas := measurable_indicator_scaledCondPriorKernel L hf hF 1
  have h0_aff := (zero_mem_affineSpan_of_mem_polyhedralPartition hprop hph hF).2
  have hc_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hscale := lintegral_comp_smul_affineVolume (affineSpan ℝ F) hF_ne h0_aff hc_pos hg_meas
  have hcomp : (fun x ↦ (F.indicator fun y ↦ ENNReal.ofReal (scaledCondPriorKernel L f 1 y))
      (Real.sqrt δ • x)) = F.indicator fun x ↦ ENNReal.ofReal (scaledCondPriorKernel L f δ x) := by
    ext x; by_cases hx : x ∈ F
    · have hcx := (smul_mem_iff_of_mem_polyhedralPartition hprop hph hF hc_pos x).mpr hx
      simp only [indicator_of_mem hx, indicator_of_mem hcx,
        scaledCondPriorKernel_eq_one_smul L hph hδ x]
    · have hcx : Real.sqrt δ • x ∉ F := fun hm ↦
        hx ((smul_mem_iff_of_mem_polyhedralPartition hprop hph hF hc_pos x).mp hm)
      simp [hx, hcx]
  have hrpow : (Real.sqrt δ) ^ (-(finrank ℝ (affineSpan ℝ F).direction : ℝ)) =
      δ ^ (-(polyhedralCellDim F : ℝ) / 2) := by
    rw [direction_affineSpan, ← polyhedralCellDim_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]
    congr 1; ring
  rw [hcomp, lintegral_indicator hF_meas, lintegral_indicator hF_meas, hrpow] at hscale
  exact hscale
/-- Unconditional strict positivity of the unit-scale conditional prior integral over `F`. -/
theorem scaledCondPriorBaseIntegral_pos (L : Matrix ν ι ℝ) {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    (hF_ne : (affineSpan ℝ F : Set (EuclideanSpace ℝ ι)).Nonempty) :
    0 < ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f 1 x)
      ∂affineVolume (affineSpan ℝ F) hF_ne := by
  obtain ⟨x_j, hx_j⟩ := nonempty_of_mem_polyhedralPartition hF
  obtain ⟨d, -, b₀, hf_aff, -, -⟩ := exists_active_grad_orthogonal_on_cell hf hF
  obtain ⟨U, hU_open, hFU⟩ := hf.exists_isOpen_inter_affineSpan_of_mem_polyhedralPartition hF
  have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
  let A := affineSpan ℝ F; let W := A.direction; have hx_j_A : x_j ∈ A := subset_affineSpan ℝ F hx_j
  have hUW_open : IsOpen {w : W | x_j + (w : EuclideanSpace ℝ ι) ∈ U} :=
    hU_open.preimage (continuous_const.add continuous_subtype_val)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hUW_open 0 (by simpa using (hFU ▸ hx_j).1)
  let r : ℝ := ε / 2; have hr_pos : 0 < r := half_pos hε_pos
  have hcb_pre : closedBall (0 : W) r ⊆ (fun w : W ↦ x_j + (w : EuclideanSpace ℝ ι)) ⁻¹' F :=
    fun w hw ↦ by
      rw [mem_preimage, hFU]; refine ⟨(closedBall_subset_ball (half_lt_self hε_pos)).trans hball hw,
        by rw [add_comm]; exact SetLike.mem_coe.mpr (by
          simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction w.2 hx_j_A)⟩
  let g_aff : EuclideanSpace ℝ ι → ℝ := fun z ↦
    Real.exp (-(1 / 2 : ℝ) * ‖L.toEuclideanLin z‖ ^ 2 - (⟪d, z⟫_ℝ + b₀))
  have hg_cont : Continuous (fun w : W ↦ g_aff (x_j + (w : EuclideanSpace ℝ ι))) := by fun_prop
  obtain ⟨w_min, -, hw_min⟩ := (isCompact_closedBall (0 : W) r).exists_isMinOn
    (nonempty_closedBall.mpr hr_pos.le) hg_cont.continuousOn
  have hg_pos : 0 < g_aff (x_j + (w_min : EuclideanSpace ℝ ι)) := Real.exp_pos _
  rw [setLIntegral_congr_fun hF_meas fun z hz ↦ by
    rw [scaledCondPriorKernel_one, hf_aff z hz, EReal.toReal_coe]]
  have hemb_meas : Measurable (fun w : W ↦ x_j + (w : EuclideanSpace ℝ ι)) :=
    (continuous_const.add continuous_subtype_val).measurable
  rw [affineVolume_eq_map_add A hF_ne hx_j_A, Measure.restrict_map hemb_meas hF_meas,
    lintegral_map (show Measurable fun z ↦ ENNReal.ofReal (g_aff z) by fun_prop) hemb_meas]
  refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hg_pos).ne'
    (measure_closedBall_pos volume (0 : W) hr_pos).ne').trans_le ?_
  calc ENNReal.ofReal (g_aff (x_j + (w_min : EuclideanSpace ℝ ι))) * volume (closedBall (0 : W) r)
      = ∫⁻ _ in closedBall (0 : W) r,
          ENNReal.ofReal (g_aff (x_j + (w_min : EuclideanSpace ℝ ι))) ∂volume := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ w in closedBall (0 : W) r,
          ENNReal.ofReal (g_aff (x_j + (w : EuclideanSpace ℝ ι))) ∂volume :=
          setLIntegral_mono' measurableSet_closedBall fun w hw ↦
            ENNReal.ofReal_le_ofReal (hw_min hw)
    _ ≤ _ := lintegral_mono_set hcb_pre
private lemma submodule_exp_quad_lintegral_lt_top (L : Matrix ν ι ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (hker : LinearMap.ker L.toEuclideanLin ⊓ W = ⊥)
    (d : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    ∫⁻ w : W, ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) *
      ‖L.toEuclideanLin (w : EuclideanSpace ℝ ι)‖ ^ 2 - (⟪d, (w : EuclideanSpace ℝ ι)⟫_ℝ + b₀)))
      ∂volume < ⊤ := by
  have hcoer_ex : ∃ α > 0, ∀ w : W,
      α * ‖w‖ ^ 2 ≤ ‖L.toEuclideanLin (w : EuclideanSpace ℝ ι)‖ ^ 2 := by
    by_cases hnt : Nontrivial W
    · have hcont_q : Continuous (fun w : W ↦ ‖L.toEuclideanLin (w : EuclideanSpace ℝ ι)‖ ^ 2) :=
        by fun_prop
      obtain ⟨w₀, hw₀_sp, hw₀_min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
        (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont_q.continuousOn
      have hw₀_norm : ‖w₀‖ = 1 := by simpa using hw₀_sp
      have hw₀_ne : (w₀ : EuclideanSpace ℝ ι) ≠ 0 := fun h0 ↦ by
        have : w₀ = 0 := Subtype.ext h0; simp [this] at hw₀_norm
      have hLw₀_ne : L.toEuclideanLin (w₀ : EuclideanSpace ℝ ι) ≠ 0 := fun hL0 ↦ hw₀_ne <| by
        have hm : (w₀ : EuclideanSpace ℝ ι) ∈ LinearMap.ker L.toEuclideanLin ⊓ W := ⟨hL0, w₀.2⟩
        rwa [hker, Submodule.mem_bot] at hm
      refine ⟨‖L.toEuclideanLin (w₀ : EuclideanSpace ℝ ι)‖ ^ 2,
        sq_pos_of_pos (norm_pos_iff.mpr hLw₀_ne), fun w ↦ ?_⟩
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hu_sp : ‖w‖⁻¹ • w ∈ sphere (0 : W) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
            inv_mul_cancel₀ hw_pos.ne']
        have hle : ‖L.toEuclideanLin (w₀ : EuclideanSpace ℝ ι)‖ ^ 2 ≤
            ‖L.toEuclideanLin ((‖w‖⁻¹ • w : W) : EuclideanSpace ℝ ι)‖ ^ 2 :=
          isMinOn_iff.mp hw₀_min _ hu_sp
        rw [Submodule.coe_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          mul_pow, inv_pow] at hle
        rw [mul_comm]; exact (le_inv_mul_iff₀ (sq_pos_of_pos hw_pos)).mp hle
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨1, zero_lt_one, fun w ↦ by rw [Subsingleton.elim w 0]; simp⟩
  obtain ⟨α, hα_pos, hcoer⟩ := hcoer_ex
  let σ : ℝ := Real.sqrt (α / 2); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
  let C₀ : ℝ := Real.exp (‖d‖ ^ 2 / α - b₀)
  have hbound (w : W) : Real.exp (-(1 / 2 : ℝ) * ‖L.toEuclideanLin (w : EuclideanSpace ℝ ι)‖ ^ 2 -
      (⟪d, (w : EuclideanSpace ℝ ι)⟫_ℝ + b₀)) ≤ C₀ * Real.exp (-‖σ • w‖ ^ 2 / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hd_le : -⟪d, (w : EuclideanSpace ℝ ι)⟫_ℝ ≤ ‖d‖ * ‖w‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm d w.1)
    have hL_lb := hcoer w
    have hsmul_sq : ‖σ • w‖ ^ 2 / 2 = (α / 4) * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hσ_pos.le, mul_pow, hσ_sq]; ring
    rw [neg_div, hsmul_sq]; have hsq : 0 ≤ (α * ‖w‖ - 2 * ‖d‖) ^ 2 := sq_nonneg _
    have hα_inv : α * (‖d‖ ^ 2 / α) = ‖d‖ ^ 2 := mul_div_cancel₀ _ hα_pos.ne'
    change _ ≤ (‖d‖ ^ 2 / α - b₀) + _; nlinarith
  have hg_std_meas : Measurable (fun v : W ↦ ENNReal.ofReal (Real.exp (-‖v‖ ^ 2 / 2))) := by
    fun_prop
  have hgauss_fin : ∫⁻ w : W, ENNReal.ofReal (Real.exp (-‖σ • w‖ ^ 2 / 2)) ∂volume < ⊤ := by
    let Z : ℝ := (2 * Real.pi) ^ (-(finrank ℝ W : ℝ) / 2)
    have hZ_pos : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
    have hstd : ∫⁻ v : W, ENNReal.ofReal (Z * Real.exp (-‖v‖ ^ 2 / 2)) ∂volume = 1 := by
      have h1 := congrArg (fun μ : Measure W ↦ μ univ)
        (TauCeti.Probability.stdGaussian_eq_withDensity_norm W)
      simpa only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        using h1.symm
    have hZ_meas : Measurable (fun v : W ↦ ENNReal.ofReal (Z * Real.exp (-‖v‖ ^ 2 / 2))) := by
      fun_prop
    calc ∫⁻ w : W, ENNReal.ofReal (Real.exp (-‖σ • w‖ ^ 2 / 2)) ∂volume
        = ∫⁻ v : W, ENNReal.ofReal (Real.exp (-‖v‖ ^ 2 / 2))
            ∂((volume : Measure W).map (fun w ↦ σ • w)) :=
          (lintegral_map hg_std_meas (continuous_const_smul σ).measurable).symm
      _ = ENNReal.ofReal |(σ ^ finrank ℝ W)⁻¹| * (ENNReal.ofReal Z⁻¹ *
            ∫⁻ v : W, ENNReal.ofReal (Z * Real.exp (-‖v‖ ^ 2 / 2)) ∂volume) := by
          rw [map_addHaar_smul (volume : Measure W) hσ_pos.ne', lintegral_smul_measure,
            smul_eq_mul]; congr 1; rw [← lintegral_const_mul _ hZ_meas]
          exact lintegral_congr fun v ↦ by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel_left₀ hZ_pos.ne']
      _ < ⊤ := by
          rw [hstd, mul_one]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hσ_meas : Measurable (fun w : W ↦ ENNReal.ofReal (Real.exp (-‖σ • w‖ ^ 2 / 2))) :=
    hg_std_meas.comp (continuous_const_smul σ).measurable
  calc _ ≤ ∫⁻ w : W, ENNReal.ofReal (C₀ * Real.exp (-‖σ • w‖ ^ 2 / 2)) ∂volume :=
        lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hbound w)
    _ = ENNReal.ofReal C₀ * ∫⁻ w : W, ENNReal.ofReal (Real.exp (-‖σ • w‖ ^ 2 / 2)) ∂volume := by
        have hC₀_nn : 0 ≤ C₀ := Real.exp_nonneg _
        simp_rw [ENNReal.ofReal_mul hC₀_nn]; exact lintegral_const_mul _ hσ_meas
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgauss_fin
/-- Whenever `LinearMap.ker L.toEuclideanLin ⊓ vectorSpan ℝ F = ⊥`, the unit-scale conditional
prior integral over `F` is finite. -/
theorem scaledCondPriorBaseIntegral_ne_top_of_ker_inf_eq_bot {L : Matrix ν ι ℝ}
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    (hph : IsPosHomogeneousEReal f) {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    (hF_ne : (affineSpan ℝ F : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hker : LinearMap.ker L.toEuclideanLin ⊓ vectorSpan ℝ F = ⊥) :
    ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f 1 x)
      ∂affineVolume (affineSpan ℝ F) hF_ne ≠ ⊤ := by
  have hprop := (hasPolyhedralEpigraph_iff.mp hf).1
  have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
  obtain ⟨d, -, b₀, hf_aff, -, -⟩ := exists_active_grad_orthogonal_on_cell hf hF
  have h0_aff := (zero_mem_affineSpan_of_mem_polyhedralPartition hprop hph hF).2
  let g_aff : EuclideanSpace ℝ ι → ℝ := fun z ↦
    Real.exp (-(1 / 2 : ℝ) * ‖L.toEuclideanLin z‖ ^ 2 - (⟪d, z⟫_ℝ + b₀))
  rw [setLIntegral_congr_fun hF_meas fun z hz ↦ by
    rw [scaledCondPriorKernel_one, hf_aff z hz, EReal.toReal_coe]]
  have hvol : affineVolume (affineSpan ℝ F) hF_ne =
      (volume : Measure (affineSpan ℝ F).direction).map Subtype.val := by
    simpa only [zero_add] using affineVolume_eq_map_add (affineSpan ℝ F) hF_ne h0_aff
  have hval : Measurable (Subtype.val : (affineSpan ℝ F).direction → EuclideanSpace ℝ ι) :=
    continuous_subtype_val.measurable
  rw [hvol, Measure.restrict_map hval hF_meas,
    lintegral_map (show Measurable fun z ↦ ENNReal.ofReal (g_aff z) by fun_prop) hval]
  refine ne_of_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  exact submodule_exp_quad_lintegral_lt_top L (affineSpan ℝ F).direction
    (by rwa [direction_affineSpan]) d b₀
/-- **Lemma 4.1 normalized conditional prior density** (`main.tex:751` repaired $+\dim(F)/2$
exponent). -/
theorem exists_normalizedCondPriorDensity (L : Matrix ν ι ℝ) {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) (hph : IsPosHomogeneousEReal f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    (hF_ne : (affineSpan ℝ F : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hfin : ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f 1 x)
      ∂affineVolume (affineSpan ℝ F) hF_ne ≠ ⊤) :
    ∃ K₁ > 0, ∀ {δ : ℝ}, 0 < δ →
      ∫⁻ x in F, ENNReal.ofReal
          (K₁ * δ ^ ((polyhedralCellDim F : ℝ) / 2) * scaledCondPriorKernel L f δ x)
          ∂affineVolume (affineSpan ℝ F) hF_ne = 1 ∧
      IsProbabilityMeasure (((affineVolume (affineSpan ℝ F) hF_ne).restrict F).withDensity
        (fun x ↦ ENNReal.ofReal
          (K₁ * δ ^ ((polyhedralCellDim F : ℝ) / 2) * scaledCondPriorKernel L f δ x))) := by
  let Z₁ := ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f 1 x)
    ∂affineVolume (affineSpan ℝ F) hF_ne
  have hZ₁_real_pos : 0 < Z₁.toReal :=
    ENNReal.toReal_pos (scaledCondPriorBaseIntegral_pos L hf hF hF_ne).ne' hfin
  let K₁ : ℝ := Z₁.toReal⁻¹; have hK₁_pos : 0 < K₁ := inv_pos.mpr hZ₁_real_pos
  refine ⟨K₁, hK₁_pos, fun {δ} hδ ↦ ?_⟩
  have hInt : ∫⁻ x in F, ENNReal.ofReal
      (K₁ * δ ^ ((polyhedralCellDim F : ℝ) / 2) * scaledCondPriorKernel L f δ x)
      ∂affineVolume (affineSpan ℝ F) hF_ne = 1 := by
    have hF_meas := hf.measurableSet_of_mem_polyhedralPartition hF
    have hmeas_δ := measurable_indicator_scaledCondPriorKernel L hf hF δ
    let c_δ : ℝ := K₁ * δ ^ ((polyhedralCellDim F : ℝ) / 2)
    have hc_δ_pos : 0 < c_δ := mul_pos hK₁_pos (Real.rpow_pos_of_pos hδ _)
    have hpull : ∫⁻ x in F, ENNReal.ofReal (c_δ * scaledCondPriorKernel L f δ x)
        ∂affineVolume (affineSpan ℝ F) hF_ne =
        ENNReal.ofReal c_δ * ∫⁻ x in F, ENNReal.ofReal (scaledCondPriorKernel L f δ x)
          ∂affineVolume (affineSpan ℝ F) hF_ne := by
      simp_rw [ENNReal.ofReal_mul hc_δ_pos.le, ← lintegral_indicator hF_meas]
      rw [← lintegral_const_mul _ hmeas_δ]; congr 1; ext x; by_cases hx : x ∈ F <;> simp [hx]
    rw [hpull, setLIntegral_scaledCondPriorKernel L hf hph hF hF_ne hδ, ← mul_assoc,
      ← ENNReal.ofReal_mul hc_δ_pos.le]
    have hprod : c_δ * δ ^ (-(polyhedralCellDim F : ℝ) / 2) = K₁ := by
      dsimp only [c_δ]; rw [mul_assoc, ← Real.rpow_add hδ]
      rw [show (polyhedralCellDim F : ℝ) / 2 + -(polyhedralCellDim F : ℝ) / 2 = 0 by ring,
        Real.rpow_zero, mul_one]
    rw [hprod]; change ENNReal.ofReal K₁ * Z₁ = 1
    rw [show Z₁ = ENNReal.ofReal Z₁.toReal from (ENNReal.ofReal_toReal hfin).symm,
      ← ENNReal.ofReal_mul hK₁_pos.le, inv_mul_cancel₀ hZ₁_real_pos.ne', ENNReal.ofReal_one]
  exact ⟨hInt, ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hInt]⟩⟩
/-- **Discrepancy 3 Counterexample** (`\eqref{eq:conditional_prior_scaled}`, `main.tex:736`). -/
theorem not_exists_const_neg_exp_scaledCondPrior_fin_one :
    HasPolyhedralEpigraph (scaledL1Reg (ι := Fin 1) 0) ∧
      IsPosHomogeneousEReal (scaledL1Reg (ι := Fin 1) 0) ∧
      (univ : Set (EuclideanSpace ℝ (Fin 1))) ∈
        polyhedralPartition (scaledL1Reg (ι := Fin 1) 0) ∧
      polyhedralCellDim (univ : Set (EuclideanSpace ℝ (Fin 1))) = 1 ∧
      ¬ ∃ K : ℝ, ∀ {δ : ℝ}, 0 < δ →
        ∫⁻ x in (univ : Set (EuclideanSpace ℝ (Fin 1))), ENNReal.ofReal
            (K * δ ^ (-(polyhedralCellDim (univ : Set (EuclideanSpace ℝ (Fin 1))) : ℝ) / 2) *
              scaledCondPriorKernel (1 : Matrix (Fin 1) (Fin 1) ℝ) (scaledL1Reg 0) δ x)
            ∂affineVolume (affineSpan ℝ (univ : Set (EuclideanSpace ℝ (Fin 1))))
              ⟨0, subset_affineSpan ℝ _ (mem_univ 0)⟩ = 1 := by
  set f : EuclideanSpace ℝ (Fin 1) → EReal := scaledL1Reg 0
  set L : Matrix (Fin 1) (Fin 1) ℝ := 1; set U : Set (EuclideanSpace ℝ (Fin 1)) := univ
  have hf_zero (x : EuclideanSpace ℝ (Fin 1)) : f x = 0 := by simp [f, scaledL1Reg_def]
  have hf : HasPolyhedralEpigraph f := hasPolyhedralEpigraph_scaledL1Reg le_rfl
  have hph : IsPosHomogeneousEReal f := isPosHomogeneousEReal_scaledL1Reg 0
  have hsub_zero (y : EuclideanSpace ℝ (Fin 1)) :
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) f y = {0} := by
    ext v; rw [TauCeti.mem_subdifferential_iff (innerₗ _), hf_zero y, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun hv ↦ ?_⟩
    · have hv0 := h (y + v)
      rw [hf_zero, zero_add, add_sub_cancel_left, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
        EReal.coe_nonpos] at hv0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _)))
    · subst hv; exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun z ↦ by simp [hf_zero]⟩
  have hU_part : U ∈ polyhedralPartition f :=
    mem_polyhedralPartition_iff.mpr ⟨0, by simp [mem_erealDom_iff, hf_zero], by
      ext y; rw [mem_polyhedralCell_iff, mem_erealDom_iff, hf_zero y, hsub_zero y, hsub_zero 0]
      exact ⟨fun _ ↦ mem_univ y, fun _ ↦ ⟨EReal.coe_ne_top 0, rfl⟩⟩⟩
  have hdim_U : polyhedralCellDim U = 1 := by
    have hd := polyhedralCellDim_eq_finrank_of_isOpen_inter_submodule (F := U) (U := U) (W := ⊤)
      (x := (0 : EuclideanSpace ℝ (Fin 1))) isOpen_univ (mem_univ 0) Submodule.mem_top
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ Submodule.mem_top)
    rw [hd, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  refine ⟨hf, hph, hU_part, hdim_U, ?_⟩; rintro ⟨K, hK⟩
  let h_ne : (affineSpan ℝ U : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨0, subset_affineSpan ℝ U (mem_univ 0)⟩
  let μ := affineVolume (affineSpan ℝ U) h_ne
  let Z₁ := ∫⁻ x in U, ENNReal.ofReal (scaledCondPriorKernel L f 1 x) ∂μ
  have hK_pos : 0 < K := by
    by_contra hK_le; push Not at hK_le; have h1 := hK zero_lt_one
    have h0 : ∀ x : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal
        (K * (1 : ℝ) ^ (-(polyhedralCellDim U : ℝ) / 2) * scaledCondPriorKernel L f 1 x) = 0 :=
      fun x ↦ by
        rw [Real.one_rpow, mul_one]; exact ENNReal.ofReal_eq_zero.mpr
          (mul_nonpos_of_nonpos_of_nonneg hK_le (by rw [scaledCondPriorKernel_def]; positivity))
    have h1_zero : ∫⁻ x in U, ENNReal.ofReal (K * (1 : ℝ) ^ (-(polyhedralCellDim U : ℝ) / 2) *
        scaledCondPriorKernel L f 1 x) ∂μ = 0 := by simp_rw [h0]; simp
    exact zero_ne_one (h1_zero.symm.trans h1)
  have hm_δ (δ : ℝ) : Measurable (fun x ↦ ENNReal.ofReal (scaledCondPriorKernel L f δ x)) := by
    simpa only [U, indicator_univ] using measurable_indicator_scaledCondPriorKernel L hf hU_part δ
  have h1_pull : ENNReal.ofReal K * Z₁ = 1 := by
    have h1 := hK zero_lt_one
    have h1_eq : ∫⁻ x in U, ENNReal.ofReal (K * (1 : ℝ) ^ (-(polyhedralCellDim U : ℝ) / 2) *
        scaledCondPriorKernel L f 1 x) ∂μ = ENNReal.ofReal K * Z₁ := by
      simp_rw [Real.one_rpow, mul_one, ENNReal.ofReal_mul hK_pos.le]
      exact lintegral_const_mul _ (hm_δ 1)
    exact h1_eq.symm.trans h1
  have h4 := hK (by norm_num : (0 : ℝ) < 4)
  have h4_pow : (4 : ℝ) ^ (-(polyhedralCellDim U : ℝ) / 2) = 1 / 2 := by
    rw [hdim_U, Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have h4_eq : ∫⁻ x in U, ENNReal.ofReal
      (K * (4 : ℝ) ^ (-(polyhedralCellDim U : ℝ) / 2) * scaledCondPriorKernel L f 4 x) ∂μ =
      ENNReal.ofReal (K * (1 / 2)) * (ENNReal.ofReal (1 / 2) * Z₁) := by
    simp_rw [h4_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ K * (1 / 2))]
    rw [lintegral_const_mul _ (hm_δ 4),
      setLIntegral_scaledCondPriorKernel L hf hph hU_part h_ne (by norm_num : (0 : ℝ) < 4), h4_pow]
  have hcalc : ENNReal.ofReal (K * (1 / 2)) * (ENNReal.ofReal (1 / 2) * Z₁) =
      ENNReal.ofReal (1 / 4) := by
    calc ENNReal.ofReal (K * (1 / 2)) * (ENNReal.ofReal (1 / 2) * Z₁)
        = (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)) * (ENNReal.ofReal K * Z₁) := by
            rw [ENNReal.ofReal_mul hK_pos.le]; ring
      _ = ENNReal.ofReal (1 / 4) := by
            rw [h1_pull, mul_one, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h4' := (h4_eq.trans hcalc).symm.trans h4; rw [← ENNReal.ofReal_one] at h4'
  have hbad := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp h4'; norm_num at hbad
end ScaledConditionalPrior

section HierarchicalConditionalsAndGibbs
/-- Normalization of a positive-half-line density kernel `k : ℝ → ℝ` against Lebesgue measure on
`Set.Ioi 0`. -/
def normalizeOnIoi (k : ℝ → ℝ) : Measure ℝ :=
  (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k t) ∂volume)⁻¹ •
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (k t))
theorem normalizeOnIoi_def (k : ℝ → ℝ) :
    normalizeOnIoi k = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k t) ∂volume)⁻¹ •
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (k t)) := rfl
/-- Any positive scalar multiple of `t ^ (a - 1) * exp (-(r * t))` on `Ioi 0` (`0 < a`, `0 < r`,
`0 < C`) normalizes via `normalizeOnIoi` to `gammaMeasure a r`. -/
theorem normalizeOnIoi_eq_gammaMeasure {a r C : ℝ} (ha : 0 < a) (hr : 0 < r) (hC : 0 < C)
    {k : ℝ → ℝ} (hk : ∀ t > 0, k t = C * t ^ (a - 1) * Real.exp (-(r * t))) :
    normalizeOnIoi k = gammaMeasure a r := by
  let N : ℝ := r ^ a / Real.Gamma a
  have hN_pos : 0 < N := div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha)
  let c : ℝ := C / N; have hc_pos : 0 < c := div_pos hC hN_pos
  have hcongr : (fun t ↦ ENNReal.ofReal (k t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ ENNReal.ofReal c * gammaPDF a r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hk t ht, gammaPDF_of_nonneg (le_of_lt ht), ← ENNReal.ofReal_mul hc_pos.le]
    congr 1; dsimp only [c, N]
    have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hra : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
    field_simp
  have hg_meas : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hwd : (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (k t)) =
      ENNReal.ofReal c • gammaMeasure a r := by
    rw [withDensity_congr_ae hcongr, TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]
    ext B hB
    simp only [withDensity_apply _ hB, smul_apply, smul_eq_mul, lintegral_const_mul _ hg_meas]
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hZ : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k t) ∂volume = ENNReal.ofReal c := by
    have h1 := congrArg (fun ν : Measure ℝ ↦ ν univ) hwd
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
      measure_univ, smul_eq_mul, mul_one] using h1
  rw [normalizeOnIoi_def, hZ, hwd, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top, one_smul]

section JointHyperparameters
variable {κ ν ι : Type*} [Fintype κ] [Fintype ν] [Fintype ι] [DecidableEq ι]
  (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (L : Matrix ν ι ℝ)
/-- Unnormalized joint hyperparameter density kernel `\eqref{eq:full_hyperparameter_dependency}`
(`main.tex:759–762`) on `(x, lam, del)` restricted to a cell `F`. -/
def hierarchicalJointKernel (f : EuclideanSpace ℝ ι → EReal) (F : Set (EuclideanSpace ℝ ι))
    (αLam βLam αDel βDel : ℝ) (x : EuclideanSpace ℝ ι) (lam del : ℝ) : ℝ := by
  classical exact if x ∈ F then
    lam ^ ((Fintype.card κ : ℝ) / 2 + αLam - 1) *
      del ^ ((polyhedralCellDim F : ℝ) / 2 + αDel - 1) *
      Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
        (del / 2) * ‖L.toEuclideanLin x‖ ^ 2 -
        Real.sqrt del * (f x).toReal - βLam * lam - βDel * del)
  else 0
theorem hierarchicalJointKernel_def (f F αLam βLam αDel βDel x lam del) :
    hierarchicalJointKernel A b L f F αLam βLam αDel βDel x lam del = by
      classical exact if x ∈ F then
        lam ^ ((Fintype.card κ : ℝ) / 2 + αLam - 1) *
          del ^ ((polyhedralCellDim F : ℝ) / 2 + αDel - 1) *
          Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
            (del / 2) * ‖L.toEuclideanLin x‖ ^ 2 -
            Real.sqrt del * (f x).toReal - βLam * lam - βDel * del)
      else 0 := rfl
/-- **Bayes product factorization of `hierarchicalJointKernel`** (`main.tex:759–762`). -/
theorem hierarchicalJointKernel_eq_mul_factors (f : EuclideanSpace ℝ ι → EReal)
    (F : Set (EuclideanSpace ℝ ι)) {αLam βLam αDel βDel K₁ : ℝ}
    (hαL : 0 < αLam) (hβL : 0 < βLam) (hαD : 0 < αDel) (hβD : 0 < βDel) (hK₁ : 0 < K₁) :
    ∃ C > 0, ∀ {x : EuclideanSpace ℝ ι}, x ∈ F → ∀ {lam del : ℝ}, 0 < lam → 0 < del →
      hierarchicalJointKernel A b L f F αLam βLam αDel βDel x lam del =
        C * ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * lam ^ ((Fintype.card κ : ℝ) / 2) *
              Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2)) *
          (K₁ * del ^ ((polyhedralCellDim F : ℝ) / 2) * scaledCondPriorKernel L f del x) *
          gammaPDFReal αLam βLam lam * gammaPDFReal αDel βDel del := by
  let C : ℝ := (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) * K₁⁻¹ *
    (Real.Gamma αLam / βLam ^ αLam) * (Real.Gamma αDel / βDel ^ αDel)
  have hGl : 0 < Real.Gamma αLam := Real.Gamma_pos_of_pos hαL
  have hGd : 0 < Real.Gamma αDel := Real.Gamma_pos_of_pos hαD
  have hbl : 0 < βLam ^ αLam := Real.rpow_pos_of_pos hβL _
  have hbd : 0 < βDel ^ αDel := Real.rpow_pos_of_pos hβD _
  have h2pi : 0 < (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, by positivity, fun {x} hx {lam del} hlam hdel ↦ ?_⟩
  rw [hierarchicalJointKernel_def]; simp only [hx, ↓reduceIte, scaledCondPriorKernel_def,
    TauCeti.Probability.gammaPDFReal_of_nonneg hlam.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hdel.le]
  have h2pi_c : (2 * Real.pi) ^ ((Fintype.card κ : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (Fintype.card κ : ℝ) / 2 +
      -(Fintype.card κ : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hlam_p : lam ^ ((Fintype.card κ : ℝ) / 2 + αLam - 1) =
      lam ^ ((Fintype.card κ : ℝ) / 2) * lam ^ (αLam - 1) := by
    rw [← Real.rpow_add hlam]; congr 1; ring
  have hdel_p : del ^ ((polyhedralCellDim F : ℝ) / 2 + αDel - 1) =
      del ^ ((polyhedralCellDim F : ℝ) / 2) * del ^ (αDel - 1) := by
    rw [← Real.rpow_add hdel]; congr 1; ring
  have hexps : Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
        (del / 2) * ‖L.toEuclideanLin x‖ ^ 2 -
        Real.sqrt del * (f x).toReal - βLam * lam - βDel * del) =
      Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2) *
        Real.exp (-(del / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt del * (f x).toReal) *
        Real.exp (-(βLam * lam)) * Real.exp (-(βDel * del)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hlam_p, hdel_p, hexps]; dsimp only [C]
  calc _ = 1 * (K₁⁻¹ * K₁) * ((Real.Gamma αLam / βLam ^ αLam) * (βLam ^ αLam / Real.Gamma αLam)) *
          ((Real.Gamma αDel / βDel ^ αDel) * (βDel ^ αDel / Real.Gamma αDel)) *
          (lam ^ ((Fintype.card κ : ℝ) / 2) * lam ^ (αLam - 1)) *
          (del ^ ((polyhedralCellDim F : ℝ) / 2) * del ^ (αDel - 1)) *
          (Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2) *
            Real.exp (-(del / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt del * (f x).toReal) *
            Real.exp (-(βLam * lam)) * Real.exp (-(βDel * del))) := by
        rw [inv_mul_cancel₀ hK₁.ne', div_mul_div_cancel₀ hbl.ne', div_self hGl.ne',
          div_mul_div_cancel₀ hbd.ne', div_self hGd.ne']; ring
    _ = _ := by rw [← h2pi_c]; ring
/-- **Exact Gamma conditional law of `λ | x, b`** (`\eqref{pi_lambda}`, `main.tex:767, 818`). -/
theorem normalizeOnIoi_hierarchicalJointKernel_lam (f : EuclideanSpace ℝ ι → EReal)
    {F : Set (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} (hx : x ∈ F) {αLam βLam : ℝ}
    (hαL : 0 < αLam) (hβL : 0 < βLam) (αDel βDel : ℝ) {del : ℝ} (hdel : 0 < del) :
    normalizeOnIoi (fun lam ↦ hierarchicalJointKernel A b L f F αLam βLam αDel βDel x lam del) =
      gammaMeasure ((Fintype.card κ : ℝ) / 2 + αLam)
        ((1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + βLam) := by
  let cDel : ℝ := del ^ ((polyhedralCellDim F : ℝ) / 2 + αDel - 1) *
    Real.exp (-(del / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt del * (f x).toReal - βDel * del)
  have hc_pos : 0 < cDel := mul_pos (Real.rpow_pos_of_pos hdel _) (Real.exp_pos _)
  refine normalizeOnIoi_eq_gammaMeasure (by positivity) (by positivity) hc_pos fun lam _ ↦ ?_
  rw [hierarchicalJointKernel_def]; simp only [hx, ↓reduceIte, cDel]
  have hexp : Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
        (del / 2) * ‖L.toEuclideanLin x‖ ^ 2 -
        Real.sqrt del * (f x).toReal - βLam * lam - βDel * del) =
      Real.exp (-(del / 2) * ‖L.toEuclideanLin x‖ ^ 2 - Real.sqrt del * (f x).toReal - βDel * del) *
        Real.exp (-(((1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2 + βLam) * lam)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring
/-- **Exact Gamma conditional law of `δ | x, b` for polyhedral-cone indicators**
(`main.tex:800–803`). -/
theorem normalizeOnIoi_hierarchicalJointKernel_del_of_eq_zero {f : EuclideanSpace ℝ ι → EReal}
    {x : EuclideanSpace ℝ ι} (hfx : f x = 0) (αLam βLam : ℝ) {αDel βDel : ℝ}
    (hαD : 0 < αDel) (hβD : 0 < βDel) {lam : ℝ} (hlam : 0 < lam) :
    normalizeOnIoi (fun del ↦
      hierarchicalJointKernel A b L f (polyhedralCell f x) αLam βLam αDel βDel x lam del) =
      gammaMeasure ((polyhedralCellDim (polyhedralCell f x) : ℝ) / 2 + αDel)
        ((1 / 2 : ℝ) * ‖L.toEuclideanLin x‖ ^ 2 + βDel) := by
  have hx_cell : x ∈ polyhedralCell f x :=
    mem_polyhedralCell_self (by rw [mem_erealDom_iff, hfx]; exact EReal.coe_ne_top 0)
  let cLam : ℝ := lam ^ ((Fintype.card κ : ℝ) / 2 + αLam - 1) *
    Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - βLam * lam)
  have hc_pos : 0 < cLam := mul_pos (Real.rpow_pos_of_pos hlam _) (Real.exp_pos _)
  refine normalizeOnIoi_eq_gammaMeasure (by positivity) (by positivity) hc_pos fun del _ ↦ ?_
  rw [hierarchicalJointKernel_def]
  simp only [hx_cell, ↓reduceIte, hfx, EReal.toReal_zero, mul_zero, sub_zero, cLam]
  have hexp : Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
        (del / 2) * ‖L.toEuclideanLin x‖ ^ 2 - βLam * lam - βDel * del) =
      Real.exp (-(lam / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - βLam * lam) *
        Real.exp (-(((1 / 2 : ℝ) * ‖L.toEuclideanLin x‖ ^ 2 + βDel) * del)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring
end JointHyperparameters

/-- **Alternative `(λ, γ)` model prior integral scaling law** (`main.tex:806–816`). -/
theorem setLIntegral_altPriorKernel {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) (hph : IsPosHomogeneousEReal f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    (hF_ne : (affineSpan ℝ F : Set (EuclideanSpace ℝ ι)).Nonempty) {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ x in F, ENNReal.ofReal (Real.exp (-γ * (f x).toReal))
        ∂affineVolume (affineSpan ℝ F) hF_ne =
      ENNReal.ofReal (γ ^ (-(polyhedralCellDim F : ℝ))) *
        ∫⁻ x in F, ENNReal.ofReal (Real.exp (-(f x).toReal))
          ∂affineVolume (affineSpan ℝ F) hF_ne := by
  classical
  have h := setLIntegral_scaledCondPriorKernel (0 : Matrix Empty ι ℝ) hf hph hF hF_ne
    (sq_pos_of_pos hγ)
  have hk1 (x : EuclideanSpace ℝ ι) :
      scaledCondPriorKernel (0 : Matrix Empty ι ℝ) f 1 x = Real.exp (-(f x).toReal) := by
    simp [scaledCondPriorKernel_one]
  have hkγ (x : EuclideanSpace ℝ ι) :
      scaledCondPriorKernel (0 : Matrix Empty ι ℝ) f (γ ^ 2) x =
        Real.exp (-γ * (f x).toReal) := by
    rw [scaledCondPriorKernel_def, Real.sqrt_sq hγ.le]; simp [neg_mul]
  have hpow : (γ ^ 2) ^ (-(polyhedralCellDim F : ℝ) / 2) = γ ^ (-(polyhedralCellDim F : ℝ)) := by
    rw [← Real.rpow_natCast γ 2, ← Real.rpow_mul hγ.le]; congr 1; push_cast; ring
  simpa only [hk1, hkγ, hpow] using h
/-- **Exact Gamma conditional law of `γ | x, b`** (`\eqref{eq:conditional_gamma}`, `main.tex:819`).
-/
theorem normalizeOnIoi_altGammaKernel {ι : Type*} [Fintype ι] (f : EuclideanSpace ℝ ι → EReal)
    {x : EuclideanSpace ℝ ι} (hfx : 0 ≤ (f x).toReal) {αGam βGam : ℝ}
    (hαG : 0 < αGam) (hβG : 0 < βGam) :
    normalizeOnIoi (fun gam ↦ gam ^ ((polyhedralCellDim (polyhedralCell f x) : ℝ) + αGam - 1) *
      Real.exp (-((f x).toReal + βGam) * gam)) =
      gammaMeasure ((polyhedralCellDim (polyhedralCell f x) : ℝ) + αGam)
        ((f x).toReal + βGam) := by
  refine normalizeOnIoi_eq_gammaMeasure (by positivity) (by linarith) zero_lt_one fun gam _ ↦ ?_
  rw [one_mul, neg_mul]
private lemma inGamma0_const_mul_of_posHom {ι : Type*} [Finite ι] {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.InGamma0 f) (hph : IsPosHomogeneousEReal f) {gam : ℝ} (hgam : 0 < gam) :
    TauCeti.InGamma0 (fun z ↦ (gam : EReal) * f z) := by
  cases nonempty_fintype ι
  rw [show (fun z ↦ (gam : EReal) * f z) = fun z ↦ f (gam • z) from
    funext fun z ↦ (hph.2 gam hgam z).symm]
  have hprop' : TauCeti.IsProper (fun z ↦ f (gam • z)) :=
    TauCeti.isProper_iff.mpr ⟨fun z ↦ hf.isProper.ne_bot (gam • z),
      ⟨0, by rw [smul_zero, hph.1]; exact EReal.coe_ne_top 0⟩⟩
  have hconv' : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | f (gam • p.1) ≤ (p.2 : EReal)} :=
    hf.convex_epigraph.linear_preimage
      (LinearMap.prodMap (gam • (LinearMap.id : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  exact TauCeti.inGamma0_iff.mpr ⟨hprop', hconv',
    hf.lowerSemicontinuous.comp (continuous_const_smul gam)⟩
/-- **Scaling identity for `variableMetricProx` under positive homogeneity**. -/
theorem variableMetricProx_smul_of_isPosHomogeneous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {f : EuclideanSpace ℝ ι → EReal}
    (hf : TauCeti.InGamma0 f) (hph : IsPosHomogeneousEReal f) {lam gam : ℝ}
    (hlam : 0 < lam) (hgam : 0 < gam) (y : EuclideanSpace ℝ ι) :
    TauCeti.variableMetricProx (lam • M) (fun z ↦ (gam : EReal) * f z) y =
      (gam / lam) • TauCeti.variableMetricProx M f ((lam / gam) • y) := by
  let s : ℝ := lam / gam; have hs : 0 < s := div_pos hlam hgam
  let u := TauCeti.variableMetricProx M f (s • y)
  have hu_sub : M.toEuclideanLin (s • y - u) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f u :=
    TauCeti.toEuclideanLin_sub_variableMetricProx_mem_subdifferential hM
      hf.isProper hf.convex_epigraph hf.lowerSemicontinuous (s • y)
  let w : EuclideanSpace ℝ ι := (gam / lam) • u
  have hsw : s • w = u := by
    dsimp only [s, w]; rw [smul_smul, div_mul_div_cancel₀ hgam.ne', div_self hlam.ne', one_smul]
  have hw_sub_f : M.toEuclideanLin (s • y - u) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f w := by
    have hsub_eq := subdifferential_smul_of_pos hf.isProper hph hs w
    rw [hsw] at hsub_eq; exact hsub_eq ▸ hu_sub
  have hlamM : (lam • M).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm] at *; exact hM.1.smul lam, fun x hx ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hlam (hM.2 hx)
  have hgf := inGamma0_const_mul_of_posHom hf hph hgam; symm
  refine (TauCeti.eq_variableMetricProx_iff_mem_subdifferential hlamM hgf.isProper
    hgf.convex_epigraph hgf.lowerSemicontinuous).mpr ?_
  have hvec : (lam • M).toEuclideanLin (y - w) = gam • M.toEuclideanLin (s • y - u) := by
    rw [← hsw, ← smul_sub, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    dsimp only [s]; rw [mul_div_cancel₀ _ hgam.ne']
  rw [hvec]
  obtain ⟨hw_bot, hw_top, hw_ineq⟩ :=
    (TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ ι))).mp hw_sub_f
  refine (TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ ι))).mpr ⟨hgf.isProper.ne_bot w,
    by rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_mul]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩
  rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
  · rw [hz_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hgam)]; exact le_top
  · have h1 := hw_ineq z
    rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_toReal hz_top (hf.isProper.ne_bot z),
      innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_toReal hz_top (hf.isProper.ne_bot z),
      innerₗ_apply_apply, real_inner_smul_right, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

section AltGibbs
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
/-- One-step transition probability measure of the alternative `(λ, γ)` hierarchical Gibbs sampler
(`\label{sampler:PCEHGS}` with `\eqref{eq:conditional_gamma}`, `main.tex:774–823`). -/
def altHierarchicalGibbsStep (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (f : EuclideanSpace ℝ ι → EReal) (αLam βLam αGam βGam : ℝ) (xPrev : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  let μLam := gammaMeasure ((Fintype.card κ : ℝ) / 2 + αLam)
    ((1 / 2 : ℝ) * ‖A.toEuclideanLin xPrev - b‖ ^ 2 + βLam)
  let μGam := gammaMeasure ((polyhedralCellDim (polyhedralCell f xPrev) : ℝ) + αGam)
    ((f xPrev).toReal + βGam)
  let μ₀ := (Aᵀ * A)⁻¹.toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp))
  ((μLam.prod μGam).prod (multivariateGaussian 0 (Aᵀ * A)⁻¹)).map
    fun p : (ℝ × ℝ) × EuclideanSpace ℝ ι ↦
      if 0 < p.1.1 ∧ 0 < p.1.2 then (p.1.2 / p.1.1) • TauCeti.variableMetricProx (Aᵀ * A) f
        ((p.1.1 / p.1.2) • (μ₀ + (Real.sqrt p.1.1)⁻¹ • p.2)) else 0
theorem altHierarchicalGibbsStep_def (A : Matrix κ ι ℝ) (b) (f : EuclideanSpace ℝ ι → EReal)
    (αLam βLam αGam βGam xPrev) : altHierarchicalGibbsStep A b f αLam βLam αGam βGam xPrev =
      let μLam := gammaMeasure ((Fintype.card κ : ℝ) / 2 + αLam)
        ((1 / 2 : ℝ) * ‖A.toEuclideanLin xPrev - b‖ ^ 2 + βLam)
      let μGam := gammaMeasure ((polyhedralCellDim (polyhedralCell f xPrev) : ℝ) + αGam)
        ((f xPrev).toReal + βGam)
      let μ₀ := (Aᵀ * A)⁻¹.toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp))
      ((μLam.prod μGam).prod (multivariateGaussian 0 (Aᵀ * A)⁻¹)).map
        fun p : (ℝ × ℝ) × EuclideanSpace ℝ ι ↦
          if 0 < p.1.1 ∧ 0 < p.1.2 then (p.1.2 / p.1.1) • TauCeti.variableMetricProx (Aᵀ * A) f
            ((p.1.1 / p.1.2) • (μ₀ + (Real.sqrt p.1.1)⁻¹ • p.2)) else 0 := rfl
private lemma measurable_altGibbsMap {A : Matrix κ ι ℝ} (hker : LinearMap.ker A.toEuclideanLin = ⊥)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f) (b : EuclideanSpace ℝ κ) :
    let μ₀ := (Aᵀ * A)⁻¹.toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp))
    Measurable fun p : (ℝ × ℝ) × EuclideanSpace ℝ ι ↦
      if 0 < p.1.1 ∧ 0 < p.1.2 then (p.1.2 / p.1.1) • TauCeti.variableMetricProx (Aᵀ * A) f
        ((p.1.1 / p.1.2) • (μ₀ + (Real.sqrt p.1.1)⁻¹ • p.2)) else 0 := by
  intro μ₀
  have hM : (Aᵀ * A).PosDef := by
    simpa only [one_smul] using posDef_smul_transpose_mul_self_of_ker_eq_bot hker zero_lt_one
  have hprox_cont := continuous_variableMetricProx hM hf.inGamma0
  have hS : MeasurableSet {p : (ℝ × ℝ) × EuclideanSpace ℝ ι | 0 < p.1.1 ∧ 0 < p.1.2} :=
    (measurableSet_Ioi.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_Ioi.preimage (measurable_snd.comp measurable_fst))
  refine Measurable.ite hS ?_ measurable_const
  have harg : Measurable (fun p : (ℝ × ℝ) × EuclideanSpace ℝ ι ↦
      (p.1.1 / p.1.2) • (μ₀ + (Real.sqrt p.1.1)⁻¹ • p.2)) := by fun_prop
  exact ((measurable_snd.comp measurable_fst).div (measurable_fst.comp measurable_fst)).smul
    (hprox_cont.measurable.comp harg)
/-- **Probability-measure soundness of `altHierarchicalGibbsStep`**. -/
theorem isProbabilityMeasure_altHierarchicalGibbsStep {A : Matrix κ ι ℝ}
    (hker : LinearMap.ker A.toEuclideanLin = ⊥) (b : EuclideanSpace ℝ κ)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f) {αLam βLam αGam βGam : ℝ}
    (hαL : 0 < αLam) (hβL : 0 < βLam) (hαG : 0 < αGam) (hβG : 0 < βGam)
    {xPrev : EuclideanSpace ℝ ι} (hxPrev : 0 ≤ (f xPrev).toReal) :
    IsProbabilityMeasure (altHierarchicalGibbsStep A b f αLam βLam αGam βGam xPrev) := by
  rw [altHierarchicalGibbsStep_def]
  have : IsProbabilityMeasure (gammaMeasure ((Fintype.card κ : ℝ) / 2 + αLam)
      ((1 / 2 : ℝ) * ‖A.toEuclideanLin xPrev - b‖ ^ 2 + βLam)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
  have : IsProbabilityMeasure (gammaMeasure
      ((polyhedralCellDim (polyhedralCell f xPrev) : ℝ) + αGam)
      ((f xPrev).toReal + βGam)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by linarith)
  exact ⟨by rw [Measure.map_apply (measurable_altGibbsMap hker hf b) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩
/-- **Exact conditional mixture decomposition of `altHierarchicalGibbsStep`**
(`\label{sampler:PCEHGS}` with `\eqref{eq:conditional_gamma}`). -/
theorem altHierarchicalGibbsStep_apply {A : Matrix κ ι ℝ}
    (hker : LinearMap.ker A.toEuclideanLin = ⊥) (b : EuclideanSpace ℝ κ)
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f) (hph : IsPosHomogeneousEReal f)
    {αLam βLam αGam βGam : ℝ} (xPrev : EuclideanSpace ℝ ι) {B : Set (EuclideanSpace ℝ ι)}
    (hB : MeasurableSet B) :
    let μLam := gammaMeasure ((Fintype.card κ : ℝ) / 2 + αLam)
      ((1 / 2 : ℝ) * ‖A.toEuclideanLin xPrev - b‖ ^ 2 + βLam)
    let μGam := gammaMeasure ((polyhedralCellDim (polyhedralCell f xPrev) : ℝ) + αGam)
      ((f xPrev).toReal + βGam)
    let μ₀ := (Aᵀ * A)⁻¹.toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp))
    altHierarchicalGibbsStep A b f αLam βLam αGam βGam xPrev B =
      ∫⁻ p : ℝ × ℝ, regularizedGaussian μ₀ (p.1 • (Aᵀ * A))⁻¹ (fun w ↦ (p.2 : EReal) * f w) B
        ∂(μLam.prod μGam) := by
  intro μLam μGam μ₀
  have hM : (Aᵀ * A).PosDef := by
    simpa only [one_smul] using posDef_smul_transpose_mul_self_of_ker_eq_bot hker zero_lt_one
  let Φ : (ℝ × ℝ) × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦
    if 0 < p.1.1 ∧ 0 < p.1.2 then (p.1.2 / p.1.1) • TauCeti.variableMetricProx (Aᵀ * A) f
      ((p.1.1 / p.1.2) • (μ₀ + (Real.sqrt p.1.1)⁻¹ • p.2)) else 0
  have hΦ_meas : Measurable Φ := measurable_altGibbsMap hker hf b
  rw [altHierarchicalGibbsStep_def, Measure.map_apply hΦ_meas hB, Measure.prod_apply (hΦ_meas hB)]
  refine lintegral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with ⟨lam, gam⟩ ⟨hlam, hgam⟩
  replace hlam : 0 < lam := hlam; replace hgam : 0 < gam := hgam
  have hlamM : (lam • (Aᵀ * A)).PosDef := posDef_smul_transpose_mul_self_of_ker_eq_bot hker hlam
  have hinv_smul : (lam • (Aᵀ * A))⁻¹ = lam⁻¹ • (Aᵀ * A)⁻¹ := by
    have hunit_M : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
      Matrix.mul_nonsing_inv _ hunit_M]
  have hinv_inv : ((lam • (Aᵀ * A))⁻¹)⁻¹ = lam • (Aᵀ * A) :=
    Matrix.nonsing_inv_nonsing_inv (lam • (Aᵀ * A))
      ((Matrix.isUnit_iff_isUnit_det _).mp hlamM.isUnit)
  have hgauss_map : (multivariateGaussian 0 (Aᵀ * A)⁻¹).map (fun z ↦ μ₀ + (Real.sqrt lam)⁻¹ • z) =
      multivariateGaussian μ₀ (lam • (Aᵀ * A))⁻¹ := by
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 hM.inv.posSemidef μ₀
      (Real.sqrt lam)⁻¹, smul_zero, add_zero, inv_pow, Real.sq_sqrt hlam.le, hinv_smul]
  have hslice (z : EuclideanSpace ℝ ι) : Φ ((lam, gam), z) =
      TauCeti.variableMetricProx ((lam • (Aᵀ * A))⁻¹)⁻¹ (fun w ↦ (gam : EReal) * f w)
        (μ₀ + (Real.sqrt lam)⁻¹ • z) := by
    dsimp only [Φ]; rw [ite_eq_left ⟨hlam, hgam⟩, hinv_inv,
      variableMetricProx_smul_of_isPosHomogeneous hM hf.inGamma0 hph hlam hgam]
  have hpre : Prod.mk (lam, gam) ⁻¹' (Φ ⁻¹' B) =
      (fun z ↦ μ₀ + (Real.sqrt lam)⁻¹ • z) ⁻¹' ((TauCeti.variableMetricProx
        ((lam • (Aᵀ * A))⁻¹)⁻¹ (fun w ↦ (gam : EReal) * f w)) ⁻¹' B) := by ext z; simp [hslice]
  have hgf := inGamma0_const_mul_of_posHom hf.inGamma0 hph hgam
  rw [regularizedGaussian_def, ← hgauss_map,
    Measure.map_apply (measurable_variableMetricProx hlamM.inv.inv hgf) hB,
    Measure.map_apply (by fun_prop)
      ((measurable_variableMetricProx hlamM.inv.inv hgf) hB), hpre]
end AltGibbs
end HierarchicalConditionalsAndGibbs

section JointBenchmark
/-- **Joint intended-domain benchmark** on Figure 3's two-dimensional nonnegative anisotropic
total-variation model `fNNTV(z) = |z₀ - z₁| + χ_{ℝ_+²}(z)` with `S = 1`. -/
theorem nonnegTV2D_joint_benchmark :
    let fNNTV : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦
      anisotropicTV (⊤ : SimpleGraph (Fin 2)) 1 z + nonnegOrthantIndicator (Fin 2) z
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    S.PosDef ∧ HasPolyhedralEpigraph fNNTV ∧ IsPosHomogeneousEReal fNNTV ∧
      polyhedralCellDim (polyhedralCell fNNTV (WithLp.toLp 2 ![2, 1])) = 2 ∧
      polyhedralCellDim (polyhedralCell fNNTV (WithLp.toLp 2 ![1, 1])) = 1 ∧
      polyhedralCellDim (polyhedralCell fNNTV 0) = 0 ∧
      0 < regularizedGaussian 0 S fNNTV (polyhedralCell fNNTV (WithLp.toLp 2 ![1, 1])) ∧
      0 < regularizedGaussian 0 S fNNTV (polyhedralCell fNNTV 0) := by
  dsimp only; let G : SimpleGraph (Fin 2) := ⊤
  let fNNTV : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦
    anisotropicTV G 1 z + nonnegOrthantIndicator (Fin 2) z
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1; have hS : S.PosDef := Matrix.PosDef.one
  have hf : HasPolyhedralEpigraph fNNTV := hasPolyhedralEpigraph_nonnegAnisotropicTV G zero_le_one
  have hph : IsPosHomogeneousEReal fNNTV := isPosHomogeneousEReal_nonnegAnisotropicTV G 1
  have hdim2 : polyhedralCellDim (polyhedralCell fNNTV (WithLp.toLp 2 ![2, 1])) = 2 := by
    rw [polyhedralCellDim_nonnegAnisotropicTV G zero_lt_one (fun v ↦ by fin_cases v <;> norm_num),
      nonzeroFlatRegionCount_def]
    let H := flatSubgraph G (![2, 1] : Fin 2 → ℝ)
    have hH_bot : H = ⊥ := by
      ext u v; rw [flatSubgraph_adj, SimpleGraph.bot_adj]
      exact ⟨fun ⟨hne, heq⟩ ↦ by fin_cases u <;> fin_cases v <;> simp_all, False.elim⟩
    let e : Fin 2 ≃ {c : H.ConnectedComponent // ∃ v ∈ c.supp, (![2, 1] : Fin 2 → ℝ) v ≠ 0} :=
      Equiv.ofBijective (fun i ↦ ⟨H.connectedComponentMk i, ⟨i, rfl, by fin_cases i <;> norm_num⟩⟩)
        ⟨fun i j hij ↦ by
          have hc := congrArg Subtype.val hij
          rw [SimpleGraph.ConnectedComponent.eq, hH_bot, SimpleGraph.reachable_bot] at hc; exact hc,
        fun ⟨c, _⟩ ↦ by induction c using Quot.ind with | _ i => exact ⟨i, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdim1 : polyhedralCellDim (polyhedralCell fNNTV (WithLp.toLp 2 ![1, 1])) = 1 := by
    rw [polyhedralCellDim_nonnegAnisotropicTV G zero_lt_one (fun v ↦ by fin_cases v <;> norm_num),
      nonzeroFlatRegionCount_def]
    let H := flatSubgraph G (![1, 1] : Fin 2 → ℝ)
    have hH_top : H = ⊤ := by
      ext u v; simp only [H, flatSubgraph_adj, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, by fin_cases u <;> fin_cases v <;> rfl⟩⟩
    have hsub : Subsingleton {c : H.ConnectedComponent //
        ∃ v ∈ c.supp, (![1, 1] : Fin 2 → ℝ) v ≠ 0} :=
      ⟨fun ⟨c₁, _⟩ ⟨c₂, _⟩ ↦ Subtype.ext <| by
        induction c₁ using Quot.ind with
        | _ u => induction c₂ using Quot.ind with
          | _ v =>
            exact SimpleGraph.ConnectedComponent.eq.mpr (hH_top.symm ▸ SimpleGraph.reachable_top)⟩
    have hne_c : Nonempty {c : H.ConnectedComponent //
        ∃ v ∈ c.supp, (![1, 1] : Fin 2 → ℝ) v ≠ 0} :=
      ⟨⟨H.connectedComponentMk 0, ⟨0, rfl, by norm_num⟩⟩⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne_c⟩
  have hdim0 : polyhedralCellDim (polyhedralCell fNNTV 0) = 0 := by
    rw [polyhedralCellDim_nonnegAnisotropicTV G zero_lt_one (fun _ ↦ le_rfl)]
    exact nonzeroFlatRegionCount_zero G
  have hmem11 : polyhedralCell fNNTV (WithLp.toLp 2 ![1, 1]) ∈ polyhedralPartition fNNTV := by
    refine mem_polyhedralPartition_iff.mpr ⟨WithLp.toLp 2 ![1, 1], ?_, rfl⟩
    rw [mem_erealDom_iff]; dsimp only [fNNTV]
    rw [nonnegOrthantIndicator_of_forall_nonneg (fun v ↦ by fin_cases v <;> norm_num), add_zero,
      anisotropicTV_def]; exact EReal.coe_ne_top _
  have hmem0 : polyhedralCell fNNTV 0 ∈ polyhedralPartition fNNTV := by
    refine mem_polyhedralPartition_iff.mpr ⟨0, ?_, rfl⟩
    rw [mem_erealDom_iff]; dsimp only [fNNTV]
    rw [anisotropicTV_zero_right, nonnegOrthantIndicator_of_forall_nonneg (fun _ ↦ le_rfl),
      add_zero]; exact EReal.coe_ne_top 0
  exact ⟨hS, hf, hph, hdim2, hdim1, hdim0,
    (regularizedGaussian_cell_pos 0 hS hf hmem11).1,
    (regularizedGaussian_cell_pos 0 hS hf hmem0).1⟩
end JointBenchmark

end Papers.arxiv_2302_07012
end
end
