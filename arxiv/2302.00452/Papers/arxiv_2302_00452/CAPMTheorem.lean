/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v1),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00452.PortfolioOptimization
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Necessary Optimality Conditions and the $f$-Beta Capital Asset Pricing Model

This module formalizes Section 4 (`main_revised.tex` L255--L370, Theorem 1 and its proof equations
\eqref{CAPMeq}, \eqref{beta}, \eqref{fbeta2}, \eqref{fbeta_3}, \eqref{neces}--\eqref{equ1}) and
Section 5's Hellinger-Beta specialization (\eqref{hbeta}, L401--L410) of Rui Ding, *"f-Betas and
Portfolio Optimization with f-Divergence induced Risk Measures"* (`arXiv:2302.00452v1`).

## Main declarations

* `Papers.arxiv_2302_00452.expectedReturnVec`, `inner_expectedReturnVec`: Euclidean gradient
  vector of the expected portfolio return functional (`main_revised.tex` eq. \eqref{grfdr}).
* `Papers.arxiv_2302_00452.perturbLossVec`, `inner_perturbLossVec`,
  `subdifferential_multiPathPortfolioRisk_eq`: active perturbation loss vector and exact
  convex-hull-free subdifferential identity
  $\partial_x \rho_{\phi,\delta}(l(x^\star)) = \{g(q^\star) \mid q^\star \in \arg\max\}$
  (`main_revised.tex` eq. \eqref{inclu}), proved via
  `Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull` and convexity of the active set.
* `Papers.arxiv_2302_00452.multiPath_capm_kkt_multiplier`: automatic Slater regularity
  (`2 • x*`), Uzawa--Slater Lagrange multiplier $\lambda^\star$, subgradient condition
  \eqref{neces}, coordinatewise stationarity \eqref{equ}, and multiplier ratio \eqref{equ1}.
* `Papers.arxiv_2302_00452.thm1_multiPath_capm`, `fdrmax_multiPath_capm`: Multi-Scenario
  $f$-Beta CAPM (`Theorem 1`, eqs. \eqref{CAPMeq} and \eqref{fbeta2}) for both the
  risk-minimization problem \eqref{fdrmin} and the return-maximization problem \eqref{fdrmax}.
* `Papers.arxiv_2302_00452.thm1_singlePath_capm`, `hellingerBeta_capm`: Single-Path
  $f$-Beta CAPM (\eqref{fbeta_3}) and Squared-Hellinger-Beta CAPM (\eqref{hbeta}).
* `Papers.arxiv_2302_00452.capm_two_asset_tv_witness`,
  `capm_nonunique_qStar_counterexample`: concrete 2-asset total-variation market witness
  verifying all CAPM hypotheses simultaneously, and a concrete 2-asset, 3-period sharpness
  counterexample proving that existential selection $\exists q^\star \in \arg\max$ in Theorem 1
  cannot be strengthened to $\forall q^\star \in \arg\max$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Optimization Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2302_00452

/-! ### Private Convex-Envelope Subdifferential and Uzawa--Slater CAPM Engine -/

private lemma subdifferential_innerₗ_inner_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (g x₀ : H) :
    TauCeti.subdifferential (innerₗ H) (fun y ↦ (⟪y, g⟫ : EReal)) x₀ = {g} := by
  ext u
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hu y ↦ ?_⟩
  · have h1 := h (x₀ + (u - g))
    rw [add_sub_cancel_left, innerₗ_apply_apply, inner_add_left] at h1
    have hsq : ‖u - g‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (u - g)]) (norm_nonneg _)))
  · subst hu; rw [innerₗ_apply_apply, inner_sub_left]; linarith

private lemma subdifferential_supEnvelope_linear_eq_image {α : Type*} [AddCommMonoid α]
    [Module ℝ α] [TopologicalSpace α] {I : ℕ} {P : Set α}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    (L : α →ₗ[ℝ] EuclideanSpace ℝ (Fin I))
    (hL_cont : ∀ x : EuclideanSpace ℝ (Fin I), ContinuousOn (fun q ↦ ⟪x, L q⟫) P)
    (x₀ : EuclideanSpace ℝ (Fin I)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun x ↦ (supEnvelope P (fun q y ↦ ⟪y, L q⟫) x : EReal)) x₀ =
      L '' activeSupSet P (fun q y ↦ ⟪y, L q⟫) x₀ := by
  have hconv_each : ∀ q ∈ P, ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin I) ↦ ⟪y, L q⟫) :=
    fun q _ ↦ ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul])⟩
  rw [subdifferential_innerₗ_supEnvelope_eq_convexHull hP_ne hP_comp hconv_each hL_cont x₀]
  have hu_eq : (⋃ q ∈ activeSupSet P (fun q y ↦ ⟪y, L q⟫) x₀,
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
        (fun y ↦ (⟪y, L q⟫ : EReal)) x₀) =
      L '' activeSupSet P (fun q y ↦ ⟪y, L q⟫) x₀ := by
    ext g
    simp only [Set.mem_iUnion, subdifferential_innerₗ_inner_right, Set.mem_singleton_iff,
      Set.mem_image]
    exact ⟨fun ⟨q, hq, hg⟩ ↦ ⟨q, hq, hg.symm⟩, fun ⟨q, hq, hg⟩ ↦ ⟨q, hq, hg.symm⟩⟩
  rw [hu_eq]
  have hact_conv : Convex ℝ (activeSupSet P (fun q y ↦ ⟪y, L q⟫) x₀) := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    rw [mem_activeSupSet_iff] at hq₁ hq₂ ⊢
    refine ⟨hP_conv hq₁.1 hq₂.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hq₁.2, hq₂.2, ← add_mul, hab, one_mul]
  exact (hact_conv.linear_image L).convexHull_eq

private lemma kkt_supEnvelope_linear {α : Type*} [AddCommMonoid α] [Module ℝ α]
    [TopologicalSpace α] {I : ℕ} {P : Set α}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    (L : α →ₗ[ℝ] EuclideanSpace ℝ (Fin I))
    (hL_cont : ∀ x : EuclideanSpace ℝ (Fin I), ContinuousOn (fun q ↦ ⟪x, L q⟫) P)
    (μ : EuclideanSpace ℝ (Fin I)) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)} (hfeas : rBar ≤ ⟪xStar, μ⟫)
    (hmin : IsMinOn (supEnvelope P (fun q y ↦ ⟪y, L q⟫))
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ ⟪x, μ⟫} xStar) :
    ∃ (lamStar : ℝ) (qStar : α),
      0 ≤ lamStar ∧
      lamStar * (rBar - ⟪xStar, μ⟫) = 0 ∧
      lamStar • μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
        (fun x ↦ (supEnvelope P (fun q y ↦ ⟪y, L q⟫) x : EReal)) xStar ∧
      qStar ∈ P ∧
      IsMaxOn (fun q ↦ ⟪xStar, L q⟫) P qStar ∧
      supEnvelope P (fun q y ↦ ⟪y, L q⟫) xStar = ⟪xStar, L qStar⟫ ∧
      L qStar = lamStar • μ ∧
      lamStar = supEnvelope P (fun q y ↦ ⟪y, L q⟫) xStar / ⟪xStar, μ⟫ := by
  set f₀ : EuclideanSpace ℝ (Fin I) → ℝ := supEnvelope P (fun q y ↦ ⟪y, L q⟫)
  let g : Unit → EuclideanSpace ℝ (Fin I) → ℝ := fun _ x ↦ rBar - ⟪x, μ⟫
  have hf₀_conv : ConvexOn ℝ Set.univ f₀ :=
    convexOn_supEnvelope convex_univ hP_ne hP_comp
      (fun q _ ↦ ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
        simp only [inner_add_left, real_inner_smul_left, smul_eq_mul])⟩)
      (fun x _ ↦ hL_cont x)
  have hg_conv : ∀ i : Unit, ConvexOn ℝ Set.univ (g i) := fun _ ↦
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ le_of_eq (by
      simp only [g, inner_add_left, real_inner_smul_left, smul_eq_mul]
      linear_combination rBar * hab.symm)⟩
  have hsl : TauCeti.HasSlaterCondition Set.univ g := by
    rw [TauCeti.hasSlaterCondition_iff]
    refine ⟨(2 : ℝ) • xStar, Set.mem_univ _, fun _ ↦ ?_⟩
    dsimp [g]; rw [real_inner_smul_left]; linarith
  have hset_eq : TauCeti.ineqFeasibleSet Set.univ g =
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ ⟪x, μ⟫} := by
    ext x
    simp only [TauCeti.mem_ineqFeasibleSet_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq, g]
    exact ⟨fun h ↦ by linarith [h ()], fun h _ ↦ by linarith⟩
  obtain ⟨lamVec, hsad⟩ :=
    TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition convex_univ hf₀_conv hg_conv
      hsl (by rw [hset_eq]; exact hfeas) (by rwa [hset_eq])
  obtain ⟨_, hlam_nn, hcompl, hlag_min⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hsad
  set lamStar : ℝ := lamVec ()
  have hsub : lamStar • μ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun x ↦ (f₀ x : EReal)) xStar := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    have hly := hlag_min y (Set.mem_univ y)
    simp only [TauCeti.ineqLagrangian_def, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, g] at hly
    rw [innerₗ_apply_apply, real_inner_smul_right, inner_sub_left]; linarith
  have hmem_img : lamStar • μ ∈ L '' activeSupSet P (fun q y ↦ ⟪y, L q⟫) xStar := by
    rwa [← subdifferential_supEnvelope_linear_eq_image hP_ne hP_comp hP_conv L hL_cont xStar]
  rcases hmem_img with ⟨qStar, hq_act, hLq⟩
  have hq_max := (mem_activeSupSet_iff_isMaxOn hP_ne hP_comp (hL_cont xStar)).mp hq_act
  have hval_eq : f₀ xStar = ⟪xStar, L qStar⟫ := (mem_activeSupSet_iff.mp hq_act).2.symm
  have hret_pos : 0 < ⟪xStar, μ⟫ := lt_of_lt_of_le hrBar hfeas
  have hlam_eq : lamStar = f₀ xStar / ⟪xStar, μ⟫ := by
    rw [hval_eq, hLq, real_inner_smul_right, mul_div_cancel_right₀ _ hret_pos.ne']
  exact ⟨lamStar, qStar, hlam_nn (), hcompl (), hsub, hq_max.1, hq_max.2, hval_eq, hLq, hlam_eq⟩

/-! ### Section 4 Proof Equations \eqref{grfdr}--\eqref{equ1}: Gradients, Subdifferentials, KKT -/

/-- Euclidean expected-return vector $(\mathbb{E}[r^1], \ldots, \mathbb{E}[r^I])$ representing the
linear constraint gradient of the portfolio risk-minimization problem. -/
noncomputable def expectedReturnVec {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) : EuclideanSpace ℝ (Fin I) :=
  WithLp.toLp 2 (expectedAssetReturn p r)

/-- Definitional equality for `expectedReturnVec`. -/
lemma expectedReturnVec_def {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) :
    expectedReturnVec p r = WithLp.toLp 2 (expectedAssetReturn p r) := by rfl

/-- Coordinatewise evaluation of `expectedReturnVec`. -/
@[simp, grind =]
lemma expectedReturnVec_ofLp {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (i : Fin I) :
    (expectedReturnVec p r).ofLp i = expectedAssetReturn p r i := by rfl

/-- Inner product of any portfolio `x` with `expectedReturnVec p r` equals
`expectedPortfolioReturn p r x`. -/
theorem inner_expectedReturnVec {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    ⟪x, expectedReturnVec p r⟫ = expectedPortfolioReturn p r x := by
  rw [PiLp.inner_apply, expectedPortfolioReturn_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Perturbed asset-loss vector $g(q) \in \mathbb{R}^I$ with coordinates
$g^i(q) = \sum_{s=1}^S \sum_{t=1}^T p_s q_{st} l_{st}^i$. -/
def perturbLossVec {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (q : Fin S → Fin T → ℝ) : EuclideanSpace ℝ (Fin I) :=
  WithLp.toLp 2 (fun i ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * assetLoss r s t i)

/-- Definitional equality for `perturbLossVec`. -/
lemma perturbLossVec_def {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (q : Fin S → Fin T → ℝ) :
    perturbLossVec p r q =
      WithLp.toLp 2 (fun i ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * assetLoss r s t i) := by
  rfl

/-- Coordinatewise evaluation of `perturbLossVec`. -/
@[simp, grind =]
lemma perturbLossVec_ofLp {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (q : Fin S → Fin T → ℝ) (i : Fin I) :
    (perturbLossVec p r q).ofLp i =
      ∑ s : Fin S, ∑ t : Fin T, p s * q s t * assetLoss r s t i := by rfl

private def perturbLossLinearMap {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) :
    (Fin S → Fin T → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin I) where
  toFun := perturbLossVec p r
  map_add' q₁ q₂ := by
    ext i; simp only [PiLp.add_apply, perturbLossVec_ofLp, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  map_smul' c q := by
    ext i; simp only [PiLp.smul_apply, perturbLossVec_ofLp, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

@[simp]
private lemma perturbLossLinearMap_apply {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (q : Fin S → Fin T → ℝ) :
    perturbLossLinearMap p r q = perturbLossVec p r q := by rfl

/-- Inner product of any portfolio `x` with `perturbLossVec p r q` equals the `q`-perturbed
expected portfolio loss $\sum_{s,t} p_s q_{st} l_{st}(x)$. -/
theorem inner_perturbLossVec {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (q : Fin S → Fin T → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    ⟪x, perturbLossVec p r q⟫ =
      ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r x s t := by
  rw [PiLp.inner_apply]
  calc ∑ i : Fin I, ⟪x.ofLp i, (perturbLossVec p r q).ofLp i⟫
      = ∑ i : Fin I, ∑ s : Fin S, ∑ t : Fin T, x.ofLp i * (p s * q s t * assetLoss r s t i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [perturbLossVec_ofLp, RCLike.inner_apply, conj_trivial, mul_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    _ = ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r x s t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [portfolioLoss_eq_sum_assetLoss, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuousOn_inner_perturbLoss {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (P : Set (Fin S → Fin T → ℝ))
    (x : EuclideanSpace ℝ (Fin I)) :
    ContinuousOn (fun q ↦ ⟪x, perturbLossLinearMap p r q⟫) P := by
  have heq : (fun q ↦ ⟪x, perturbLossLinearMap p r q⟫) =
      fun q : Fin S → Fin T → ℝ ↦
        ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r x s t :=
    funext fun q ↦ inner_perturbLossVec p r q x
  rw [heq]
  exact (by fun_prop : Continuous
    (fun q : Fin S → Fin T → ℝ ↦
      ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r x s t)).continuousOn

private lemma multiPathPortfolioRisk_eq_supEnvelope_linear {S T I : ℕ} {p : Fin S → ℝ}
    (hp : IsProbDist p) (hT : 0 < T) {φ : ℝ → EReal}
    (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) :
    multiPathPortfolioRisk hp hT φ δ r =
      supEnvelope (multiPathPerturbSet p φ δ) (fun q y ↦ ⟪y, perturbLossLinearMap p r q⟫) := by
  ext x
  rw [multiPathPortfolioRisk_eq_supEnvelope hp hT hconv hlsc hbot hneg h1 hδ r x]
  have hinner : (fun q y ↦ ⟪y, perturbLossLinearMap p r q⟫) =
      fun q y ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r y s t :=
    funext fun q ↦ funext fun y ↦ inner_perturbLossVec p r q y
  rw [hinner]

/-- **Exact Subdifferential of Multi-Scenario Portfolio Risk** (without convex-hull wrapping):
because `multiPathPerturbSet p φ δ` is nonempty, compact, and convex and the perturbed portfolio
loss is bilinear in `(q, x)`, the active maximizer set is already convex, so the convex
subdifferential of `multiPathPortfolioRisk` at `xStar` coincides with the direct image of the
active maximizer set under `perturbLossVec p r`. -/
theorem subdifferential_multiPathPortfolioRisk_eq {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
      (fun x ↦ (multiPathPortfolioRisk hp hT φ δ r x : EReal)) xStar =
      perturbLossVec p r ''
        activeSupSet (multiPathPerturbSet p φ δ)
          (fun q y ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r y s t) xStar := by
  have hfun_eq : (fun x ↦ (multiPathPortfolioRisk hp hT φ δ r x : EReal)) =
      fun x ↦ (supEnvelope (multiPathPerturbSet p φ δ)
        (fun q y ↦ ⟪y, perturbLossLinearMap p r q⟫) x : EReal) := by
    rw [multiPathPortfolioRisk_eq_supEnvelope_linear hp hT hconv hlsc hbot hneg h1 hδ r]
  have hact_eq : activeSupSet (multiPathPerturbSet p φ δ)
        (fun q y ↦ ⟪y, perturbLossLinearMap p r q⟫) xStar =
      activeSupSet (multiPathPerturbSet p φ δ)
        (fun q y ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r y s t) xStar := by
    have hinner : (fun q y ↦ ⟪y, perturbLossLinearMap p r q⟫) =
        fun q y ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r y s t :=
      funext fun q ↦ funext fun y ↦ inner_perturbLossVec p r q y
    rw [hinner]
  rw [hfun_eq, subdifferential_supEnvelope_linear_eq_image
    (nonempty_multiPathPerturbSet hp hT h1 hδ)
    (isCompact_multiPathPerturbSet hp hT hlsc hbot δ)
    (convex_multiPathPerturbSet hp hT hconv hbot δ)
    (perturbLossLinearMap p r)
    (fun x ↦ continuousOn_inner_perturbLoss p r (multiPathPerturbSet p φ δ) x) xStar, hact_eq]
  rfl

/-- **Karush--Kuhn--Tucker Multiplier and Active Perturbation Theorem**: for any feasible
minimizer `xStar` of `multiPathPortfolioRisk` at positive target return `rBar > 0`, Slater's
condition holds automatically via `2 • xStar`, yielding a nonnegative Lagrange multiplier
`lamStar` and a single optimal perturbation `qStar ∈ multiPathPerturbSet p φ δ` satisfying the
subdifferential optimality inclusion, complementary slackness, coordinatewise stationarity, and
the closed-form multiplier ratio `lamStar = multiPathPortfolioRisk ... xStar /
expectedPortfolioReturn p r xStar`. -/
theorem multiPath_capm_kkt_multiplier {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hfeas : xStar ∈ fdrMinFeasible p r rBar)
    (hmin : IsMinOn (multiPathPortfolioRisk hp hT φ δ r) (fdrMinFeasible p r rBar) xStar) :
    ∃ (lamStar : ℝ) (qStar : Fin S → Fin T → ℝ),
      0 ≤ lamStar ∧
      lamStar * (expectedPortfolioReturn p r xStar - rBar) = 0 ∧
      lamStar • expectedReturnVec p r ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin I)))
          (fun x ↦ (multiPathPortfolioRisk hp hT φ δ r x : EReal)) xStar ∧
      qStar ∈ multiPathPerturbSet p φ δ ∧
      IsMaxOn (fun q ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r xStar s t)
        (multiPathPerturbSet p φ δ) qStar ∧
      multiPathPortfolioRisk hp hT φ δ r xStar =
        ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * portfolioLoss r xStar s t ∧
      (∀ i : Fin I,
        ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * assetLoss r s t i =
          lamStar * expectedAssetReturn p r i) ∧
      lamStar =
        multiPathPortfolioRisk hp hT φ δ r xStar / expectedPortfolioReturn p r xStar := by
  have hobj_eq := multiPathPortfolioRisk_eq_supEnvelope_linear hp hT hconv hlsc hbot hneg h1 hδ r
  have hset_eq : fdrMinFeasible p r rBar =
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ ⟪x, expectedReturnVec p r⟫} := by
    ext x; rw [mem_fdrMinFeasible_iff, Set.mem_ofPred_eq, inner_expectedReturnVec]
  have hfeas' : rBar ≤ ⟪xStar, expectedReturnVec p r⟫ := by
    rw [inner_expectedReturnVec, ← mem_fdrMinFeasible_iff]; exact hfeas
  obtain ⟨lamStar, qStar, hlam_nn, hcompl, hsub, hqP, hqMax, hval, hLq, hlam_eq⟩ :=
    kkt_supEnvelope_linear (nonempty_multiPathPerturbSet hp hT h1 hδ)
      (isCompact_multiPathPerturbSet hp hT hlsc hbot δ)
      (convex_multiPathPerturbSet hp hT hconv hbot δ)
      (perturbLossLinearMap p r)
      (fun x ↦ continuousOn_inner_perturbLoss p r (multiPathPerturbSet p φ δ) x)
      (expectedReturnVec p r) hrBar hfeas' (by rwa [← hobj_eq, ← hset_eq])
  rw [inner_expectedReturnVec] at hcompl hlam_eq
  rw [← hobj_eq] at hsub hval hlam_eq
  have hqMax' : IsMaxOn
      (fun q ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r xStar s t)
      (multiPathPerturbSet p φ δ) qStar := by
    have heq : (fun q ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r xStar s t) =
        fun q ↦ ⟪xStar, perturbLossLinearMap p r q⟫ :=
      funext fun q ↦ (inner_perturbLossVec p r q xStar).symm
    rwa [heq]
  have hcoord (i : Fin I) :
      ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * assetLoss r s t i =
        lamStar * expectedAssetReturn p r i := by
    simpa only [perturbLossLinearMap_apply, perturbLossVec_ofLp, PiLp.smul_apply,
      expectedReturnVec_ofLp, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v.ofLp i) hLq
  exact ⟨lamStar, qStar, hlam_nn, by linarith, hsub, hqP, hqMax',
    hval.trans (inner_perturbLossVec p r qStar xStar), hcoord, hlam_eq⟩

/-! ### Section 4 Main Result: Multi-Scenario and Return-Maximization $f$-Beta CAPM -/

/-- **Multi-Scenario $f$-Beta Capital Asset Pricing Model**: if `xStar` solves the risk-minimization
problem `IsFDRMinOptimal hp hT φ δ r rBar xStar` with `0 < rBar` and strictly positive optimal
market risk `0 < multiPathPortfolioRisk ... xStar`, then there exists an optimal perturbation
`qStar ∈ multiPathPerturbSet p φ δ` attaining the market risk such that the target-return
constraint binds (`expectedPortfolioReturn p r xStar = rBar`), every security `i` satisfies the
`fBeta` CAPM pricing relation, and the portfolio-weighted `fBeta` sum equals `1`. -/
theorem thm1_multiPath_capm {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hopt : IsFDRMinOptimal hp hT φ δ r rBar xStar)
    (hrisk_pos : 0 < multiPathPortfolioRisk hp hT φ δ r xStar) :
    ∃ qStar ∈ multiPathPerturbSet p φ δ,
      IsMaxOn (fun q ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r xStar s t)
        (multiPathPerturbSet p φ δ) qStar ∧
      multiPathPortfolioRisk hp hT φ δ r xStar =
        ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * portfolioLoss r xStar s t ∧
      expectedPortfolioReturn p r xStar = rBar ∧
      (∀ i : Fin I, expectedAssetReturn p r i =
        fBeta hp hT φ δ r xStar qStar i * expectedPortfolioReturn p r xStar) ∧
      ∑ i : Fin I, xStar.ofLp i * fBeta hp hT φ δ r xStar qStar i = 1 := by
  obtain ⟨hfeas, hmin⟩ := isFDRMinOptimal_iff.mp hopt
  obtain ⟨lamStar, qStar, _, hcompl, _, hqP, hqMax, hval, hcoord, hlam_eq⟩ :=
    multiPath_capm_kkt_multiplier hp hT hconv hlsc hbot hneg h1 hδ r hrBar hfeas hmin
  have hret_pos : 0 < expectedPortfolioReturn p r xStar :=
    lt_of_lt_of_le hrBar (mem_fdrMinFeasible_iff.mp hfeas)
  have hlam_pos : 0 < lamStar := by rw [hlam_eq]; exact div_pos hrisk_pos hret_pos
  have hret_eq : expectedPortfolioReturn p r xStar = rBar := by
    rcases mul_eq_zero.mp hcompl with h0 | hdiff
    · exact absurd h0 hlam_pos.ne'
    · linarith
  refine ⟨qStar, hqP, hqMax, hval, hret_eq, fun i ↦ ?_,
    sum_mul_fBeta_eq_one hp hT φ δ r xStar qStar hval hrisk_pos.ne'⟩
  have hci := hcoord i; rw [hlam_eq] at hci; rw [fBeta_def, hci]
  field_simp [hrisk_pos.ne', hret_pos.ne']

private lemma not_risk_lt_of_fdrMaxOptimal {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) {v : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin I)}
    (hmax : IsMaxOn (fun y ↦ -expectedPortfolioLoss p r y)
      (fdrMaxFeasible hp hT φ δ r v) xStar)
    (hret_pos : 0 < expectedPortfolioReturn p r xStar)
    (hret : expectedPortfolioReturn p r xStar ≤ expectedPortfolioReturn p r x) :
    v ≤ multiPathPortfolioRisk hp hT φ δ r x := by
  by_contra hlt_not
  have hlt : multiPathPortfolioRisk hp hT φ δ r x < v := not_le.mp hlt_not
  rcases le_or_gt (multiPathPortfolioRisk hp hT φ δ r x) 0 with hnp | hpos
  · have hge : -expectedPortfolioLoss p r ((2 : ℝ) • x) ≤ -expectedPortfolioLoss p r xStar :=
      hmax (show (2 : ℝ) • x ∈ fdrMaxFeasible hp hT φ δ r v by
        rw [mem_fdrMaxFeasible_iff, multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg
          h1 hδ r (by norm_num)]; linarith)
    simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, expectedPortfolioReturn_smul] at hge
    linarith
  · set c := v / multiPathPortfolioRisk hp hT φ δ r x
    have hc_pos : 0 < c := zero_lt_one.trans ((one_lt_div hpos).mpr hlt)
    have hge : -expectedPortfolioLoss p r (c • x) ≤ -expectedPortfolioLoss p r xStar :=
      hmax (show c • x ∈ fdrMaxFeasible hp hT φ δ r v by
        rw [mem_fdrMaxFeasible_iff, multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg
          h1 hδ r hc_pos.le]; exact le_of_eq (div_mul_cancel₀ v hpos.ne'))
    simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, expectedPortfolioReturn_smul] at hge
    nlinarith [show 1 < c from (one_lt_div hpos).mpr hlt]

/-- **Return-Maximization Multi-Scenario $f$-Beta CAPM**: if `xStar` solves the return-maximization
problem `IsFDRMaxOptimal hp hT φ δ r v xStar` with positive risk budget `0 < v` and positive
optimal expected return `0 < expectedPortfolioReturn p r xStar`, then the risk budget binds
(`multiPathPortfolioRisk ... xStar = v`) and the `fBeta` CAPM equations hold. -/
theorem fdrmax_multiPath_capm {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) {v : ℝ} (hv : 0 < v)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hopt : IsFDRMaxOptimal hp hT φ δ r v xStar)
    (hret_pos : 0 < expectedPortfolioReturn p r xStar) :
    ∃ qStar ∈ multiPathPerturbSet p φ δ,
      IsMaxOn (fun q ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r xStar s t)
        (multiPathPerturbSet p φ δ) qStar ∧
      multiPathPortfolioRisk hp hT φ δ r xStar = v ∧
      multiPathPortfolioRisk hp hT φ δ r xStar =
        ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * portfolioLoss r xStar s t ∧
      (∀ i : Fin I, expectedAssetReturn p r i =
        fBeta hp hT φ δ r xStar qStar i * expectedPortfolioReturn p r xStar) ∧
      ∑ i : Fin I, xStar.ofLp i * fBeta hp hT φ δ r xStar qStar i = 1 := by
  obtain ⟨hfeas, hmax⟩ := isFDRMaxOptimal_iff.mp hopt
  have hrisk_eq : multiPathPortfolioRisk hp hT φ δ r xStar = v :=
    le_antisymm (mem_fdrMaxFeasible_iff.mp hfeas)
      (not_risk_lt_of_fdrMaxOptimal hp hT hconv hlsc hbot hneg h1 hδ r hmax hret_pos le_rfl)
  have hmin : IsMinOn (multiPathPortfolioRisk hp hT φ δ r)
      (fdrMinFeasible p r (expectedPortfolioReturn p r xStar)) xStar := fun x hx ↦ by
    change multiPathPortfolioRisk hp hT φ δ r xStar ≤ multiPathPortfolioRisk hp hT φ δ r x
    rw [hrisk_eq]
    exact not_risk_lt_of_fdrMaxOptimal hp hT hconv hlsc hbot hneg h1 hδ r hmax hret_pos
      (mem_fdrMinFeasible_iff.mp hx)
  obtain ⟨qStar, hqP, hqMax, hval, _, hcapm, hsum⟩ :=
    thm1_multiPath_capm hp hT hconv hlsc hbot hneg h1 hδ r hret_pos
      (isFDRMinOptimal_iff.mpr ⟨by rw [mem_fdrMinFeasible_iff], hmin⟩) (hrisk_eq.symm ▸ hv)
  exact ⟨qStar, hqP, hqMax, hrisk_eq, hval, hcapm, hsum⟩

/-! ### Section 4 & 5 Corollaries: Single-Path $f$-Beta CAPM and Hellinger-Beta CAPM -/

private def singlePathLossLinearMap {T I : ℕ} (r : Fin T → Fin I → ℝ) :
    (Fin T → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin I) where
  toFun q := WithLp.toLp 2 (fun i ↦ ∑ t : Fin T, q t * (-r t i))
  map_add' q₁ q₂ := by
    ext i; simp only [PiLp.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  map_smul' c q := by
    ext i; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma inner_singlePathLossLinearMap {T I : ℕ} (r : Fin T → Fin I → ℝ)
    (q : Fin T → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    ⟪x, singlePathLossLinearMap r q⟫ =
      ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * x.ofLp j) := by
  rw [PiLp.inner_apply]
  calc ∑ i : Fin I, ⟪x.ofLp i, (singlePathLossLinearMap r q).ofLp i⟫
      = ∑ i : Fin I, ∑ t : Fin T, x.ofLp i * (q t * (-r t i)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          change ⟪x.ofLp i, ∑ t : Fin T, q t * (-r t i)⟫ = _
          rw [RCLike.inner_apply, conj_trivial, mul_comm, Finset.mul_sum]
    _ = ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * x.ofLp j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Single-Path $f$-Beta Capital Asset Pricing Model**: on a single historic path of length `T`
with uniform nominal distribution `uniformDist (Fin T)`, if `xStar` minimizes the empirical
risk `singlePathFDivRisk φ δ` subject to sample-mean return `(T : ℝ)⁻¹ * ∑ t, ∑ j, r t j * x_j ≥
rBar > 0` and has positive optimal risk, then there exists an optimal perturbation distribution
`qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ` attaining the market risk such that the
return constraint binds, every security satisfies the single-path `singlePathFBeta` CAPM equation,
and the portfolio-weighted beta sum equals `1`. -/
theorem thm1_singlePath_capm {T I : ℕ} [NeZero T] {φ : ℝ → EReal}
    (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hfeas : rBar ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j)
    (hmin : IsMinOn
      (fun x : EuclideanSpace ℝ (Fin I) ↦
        singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * x.ofLp j))
      {x : EuclideanSpace ℝ (Fin I) |
        rBar ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * x.ofLp j} xStar)
    (hrisk_pos : 0 < singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) φ δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * xStar.ofLp j))
        (fDivProbBall (uniformDist (Fin T)) φ δ) qStar ∧
      singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j) =
        ∑ t : Fin T, qStar t * (-∑ j : Fin I, r t j * xStar.ofLp j) ∧
      (T : ℝ)⁻¹ * (∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j) = rBar ∧
      (∀ i : Fin I, (T : ℝ)⁻¹ * (∑ t : Fin T, r t i) =
        singlePathFBeta φ δ r xStar qStar i *
          ((T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j)) ∧
      ∑ i : Fin I, xStar.ofLp i * singlePathFBeta φ δ r xStar qStar i = 1 := by
  have : Nonempty (Fin T) := ⟨⟨0, NeZero.pos T⟩⟩
  set pU := uniformDist (Fin T)
  have hpU : IsProbDist pU := isProbDist_uniformDist (Fin T)
  set μ : EuclideanSpace ℝ (Fin I) := WithLp.toLp 2 (fun i ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, r t i)
  have hinner_μ (x : EuclideanSpace ℝ (Fin I)) :
      ⟪x, μ⟫ = (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * x.ofLp j := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    calc ∑ i : Fin I, ⟪x.ofLp i, μ.ofLp i⟫
        = ∑ i : Fin I, ∑ t : Fin T, (T : ℝ)⁻¹ * (r t i * x.ofLp i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            change ⟪x.ofLp i, (T : ℝ)⁻¹ * ∑ t : Fin T, r t i⟫ = _
            rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ t : Fin T, (T : ℝ)⁻¹ * ∑ j : Fin I, r t j * x.ofLp j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
  have hobj_eq : (fun x : EuclideanSpace ℝ (Fin I) ↦
      singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * x.ofLp j)) =
      supEnvelope (fDivProbBall pU φ δ) (fun q y ↦ ⟪y, singlePathLossLinearMap r q⟫) := by
    ext x
    rw [singlePathFDivRisk_def,
      fDivRisk_toMeasure_eq_supEnvelope hpU hconv hlsc hbot hneg h1 hδ]
    simp only [supEnvelope_def, inner_singlePathLossLinearMap]
  have hset_eq : {x : EuclideanSpace ℝ (Fin I) |
      rBar ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * x.ofLp j} =
      {x : EuclideanSpace ℝ (Fin I) | rBar ≤ ⟪x, μ⟫} := by ext x; simp [hinner_μ]
  have hcont : ∀ x : EuclideanSpace ℝ (Fin I),
      ContinuousOn (fun q ↦ ⟪x, singlePathLossLinearMap r q⟫) (fDivProbBall pU φ δ) := fun x ↦ by
    have heq : (fun q ↦ ⟪x, singlePathLossLinearMap r q⟫) =
        fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * x.ofLp j) :=
      funext fun q ↦ inner_singlePathLossLinearMap r q x
    rw [heq]; exact (by fun_prop : Continuous fun q : Fin T → ℝ ↦
      ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * x.ofLp j)).continuousOn
  have hfeas' : rBar ≤ ⟪xStar, μ⟫ := by rwa [hinner_μ]
  obtain ⟨lamStar, qStar, _, hcompl, _, hqP, hqMax, hval, hLq, hlam_eq⟩ :=
    kkt_supEnvelope_linear (nonempty_fDivProbBall hpU h1 hδ)
      (isCompact_fDivProbBall hpU hlsc hbot δ) (convex_fDivProbBall hpU hconv hbot δ)
      (singlePathLossLinearMap r) hcont μ hrBar hfeas' (by rwa [← hobj_eq, ← hset_eq])
  rw [← hobj_eq] at hval hlam_eq
  dsimp only at hval hlam_eq
  have hret_pos : 0 < ⟪xStar, μ⟫ := lt_of_lt_of_le hrBar hfeas'
  have hlam_pos : 0 < lamStar := by rw [hlam_eq]; exact div_pos hrisk_pos hret_pos
  have hret_eq : (T : ℝ)⁻¹ * (∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j) = rBar := by
    rw [← hinner_μ]
    rcases mul_eq_zero.mp hcompl with h0 | hdiff
    · exact absurd h0 hlam_pos.ne'
    · linarith
  have hqMax' : IsMaxOn
      (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * xStar.ofLp j))
      (fDivProbBall pU φ δ) qStar := by
    simpa only [inner_singlePathLossLinearMap] using hqMax
  have hval' : singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j) =
      ∑ t : Fin T, qStar t * (-∑ j : Fin I, r t j * xStar.ofLp j) :=
    hval.trans (inner_singlePathLossLinearMap r qStar xStar)
  refine ⟨qStar, hqP, hqMax', hval', hret_eq, fun i ↦ ?_, ?_⟩
  · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin I) ↦ v.ofLp i) hLq
    change ∑ t : Fin T, qStar t * (-r t i) = lamStar * ((T : ℝ)⁻¹ * ∑ t : Fin T, r t i) at hi
    rw [hlam_eq, hinner_μ] at hi
    rw [singlePathFBeta_def, hi]
    have hret_ne : (T : ℝ)⁻¹ * (∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j) ≠ 0 := by
      rw [← hinner_μ]; exact hret_pos.ne'
    have halg (R M A : ℝ) (hR : R ≠ 0) (hM : M ≠ 0) : A = (R / M * A) / R * M := by
      field_simp [hR, hM]
    exact halg _ _ _ hrisk_pos.ne' hret_ne
  · simp only [singlePathFBeta_def, mul_div_assoc', ← Finset.sum_div]
    have hnum : (∑ i : Fin I, xStar.ofLp i * ∑ t : Fin T, qStar t * (-r t i)) =
        singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j) := by
      rw [hval', ← inner_singlePathLossLinearMap, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change xStar.ofLp i * ∑ t : Fin T, qStar t * (-r t i) =
        ⟪xStar.ofLp i, ∑ t : Fin T, qStar t * (-r t i)⟫
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hnum, div_self hrisk_pos.ne']

/-- **Squared-Hellinger-Beta Capital Asset Pricing Model**: specializing the single-path CAPM
to `hellingerHalfGen` yields an optimal Hellinger-ball perturbation `qStar` pricing every
security via `hellingerBeta δ r xStar qStar i` without auxiliary regularity hypotheses. -/
theorem hellingerBeta_capm {T I : ℕ} [NeZero T] {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin T → Fin I → ℝ) {rBar : ℝ} (hrBar : 0 < rBar)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hfeas : rBar ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j)
    (hmin : IsMinOn
      (fun x : EuclideanSpace ℝ (Fin I) ↦
        singlePathFDivRisk hellingerHalfGen δ (fun t ↦ -∑ j : Fin I, r t j * x.ofLp j))
      {x : EuclideanSpace ℝ (Fin I) |
        rBar ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * x.ofLp j} xStar)
    (hrisk_pos :
      0 < singlePathFDivRisk hellingerHalfGen δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j)) :
    ∃ qStar ∈ fDivProbBall (uniformDist (Fin T)) hellingerHalfGen δ,
      IsMaxOn (fun q : Fin T → ℝ ↦ ∑ t : Fin T, q t * (-∑ j : Fin I, r t j * xStar.ofLp j))
        (fDivProbBall (uniformDist (Fin T)) hellingerHalfGen δ) qStar ∧
      singlePathFDivRisk hellingerHalfGen δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j) =
        ∑ t : Fin T, qStar t * (-∑ j : Fin I, r t j * xStar.ofLp j) ∧
      (T : ℝ)⁻¹ * (∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j) = rBar ∧
      (∀ i : Fin I, (T : ℝ)⁻¹ * (∑ t : Fin T, r t i) =
        hellingerBeta δ r xStar qStar i *
          ((T : ℝ)⁻¹ * ∑ t : Fin T, ∑ j : Fin I, r t j * xStar.ofLp j)) ∧
      ∑ i : Fin I, xStar.ofLp i * hellingerBeta δ r xStar qStar i = 1 := by
  obtain ⟨hconv, hlsc, hbot, hneg, h1⟩ := hellingerHalfGen_reg
  obtain ⟨qStar, hqP, hqMax, hval, hret, hcapm, hsum⟩ :=
    thm1_singlePath_capm hconv hlsc hbot hneg h1 hδ r hrBar hfeas hmin hrisk_pos
  exact ⟨qStar, hqP, hqMax, hval, hret, fun i ↦ by rw [hellingerBeta_def]; exact hcapm i,
    by simp_rw [hellingerBeta_def]; exact hsum⟩

/-! ### Non-Vacuity Witness and Non-Unique $q^\star$ Sharpness Counterexample -/

/-- **Concrete Two-Asset Market Witness**: on a 2-asset, 3-period market with total-variation
generator $\phi(z) = |z - 1|/2$ (`z ≥ 0`), radius $\delta = 1/3$, non-collinear returns
$r_0 = (4, 0)$, $r_1 = (0, 6)$, $r_2 = (-2, -3)$ (distinct empirical means $2/3 \ne 1$), target
return $\bar{r} = 4/5 > 0$, and portfolio $x^\star = (3/5, 2/5)$, every hypothesis of
`thm1_singlePath_capm` holds simultaneously with positive optimal risk $4/5 > 0$, optimal
perturbation $q^\star = (1/6, 1/6, 2/3)$, distinct theoretical betas $\beta^0 = 5/6$ and
$\beta^1 = 5/4$, the CAPM equation for every asset, and portfolio-weighted beta sum `1`. -/
theorem capm_two_asset_tv_witness :
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let r : Fin 3 → Fin 2 → ℝ := fun t ↦
      if t = 0 then ![4, 0] else if t = 1 then ![0, 6] else ![-2, -3]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 2 / 5]
    let qStar : Fin 3 → ℝ := ![1 / 6, 1 / 6, 2 / 3]
    (3 : ℝ)⁻¹ * (∑ t : Fin 3, r t 0) = 2 / 3 ∧
      (3 : ℝ)⁻¹ * (∑ t : Fin 3, r t 1) = 1 ∧
      (3 : ℝ)⁻¹ * (∑ t : Fin 3, ∑ j : Fin 2, r t j * xStar.ofLp j) = 4 / 5 ∧
      singlePathFDivRisk φ (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * xStar.ofLp j) = 4 / 5 ∧
      IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
          singlePathFDivRisk φ (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * x.ofLp j))
        {x : EuclideanSpace ℝ (Fin 2) |
          4 / 5 ≤ (3 : ℝ)⁻¹ * ∑ t : Fin 3, ∑ j : Fin 2, r t j * x.ofLp j} xStar ∧
      qStar ∈ fDivProbBall (uniformDist (Fin 3)) φ (1 / 3) ∧
      IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * (-∑ j : Fin 2, r t j * xStar.ofLp j))
        (fDivProbBall (uniformDist (Fin 3)) φ (1 / 3)) qStar ∧
      singlePathFBeta φ (1 / 3) r xStar qStar 0 = 5 / 6 ∧
      singlePathFBeta φ (1 / 3) r xStar qStar 1 = 5 / 4 ∧
      (∀ i : Fin 2, (3 : ℝ)⁻¹ * (∑ t : Fin 3, r t i) =
        singlePathFBeta φ (1 / 3) r xStar qStar i *
          ((3 : ℝ)⁻¹ * ∑ t : Fin 3, ∑ j : Fin 2, r t j * xStar.ofLp j)) ∧
      ∑ i : Fin 2, xStar.ofLp i * singlePathFBeta φ (1 / 3) r xStar qStar i = 1 := by
  intro φ r xStar qStar
  have hφ_eq : φ = tvPhi := tvPhi_def.symm
  have hδ : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hq_mem : qStar ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3) :=
    tvPhi_fin3_mem (fun t ↦ by fin_cases t <;> norm_num [qStar]) (by simp [qStar]; norm_num)
      (by simp [qStar]; norm_num)
  have hmean0 : (3 : ℝ)⁻¹ * (∑ t : Fin 3, r t 0) = 2 / 3 := by
    simp only [Fin.sum_univ_three]; dsimp [r]; norm_num
  have hmean1 : (3 : ℝ)⁻¹ * (∑ t : Fin 3, r t 1) = 1 := by
    simp only [Fin.sum_univ_three]; dsimp [r]; norm_num
  have hret_x (x : EuclideanSpace ℝ (Fin 2)) :
      (3 : ℝ)⁻¹ * (∑ t : Fin 3, ∑ j : Fin 2, r t j * x.ofLp j) =
        (2 / 3) * x.ofLp 0 + x.ofLp 1 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [r]; ring
  have hret_star : (3 : ℝ)⁻¹ * (∑ t : Fin 3, ∑ j : Fin 2, r t j * xStar.ofLp j) = 4 / 5 := by
    rw [hret_x]; dsimp [xStar]; norm_num
  have hrisk_lb (x : EuclideanSpace ℝ (Fin 2)) :
      (2 / 3) * x.ofLp 0 + x.ofLp 1 ≤
        singlePathFDivRisk tvPhi (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * x.ofLp j) := by
    have hle := fin3_le_singlePathFDivRisk_tvPhi hδ
      (fun t ↦ -∑ j : Fin 2, r t j * x.ofLp j) hq_mem
    have hval : (∑ t : Fin 3, qStar t * (-∑ j : Fin 2, r t j * x.ofLp j)) =
        (2 / 3) * x.ofLp 0 + x.ofLp 1 := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [qStar, r]; ring
    linarith
  have hub_star : ∀ q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3),
      (∑ t : Fin 3, q t * (-∑ j : Fin 2, r t j * xStar.ofLp j)) ≤ 4 / 5 := fun q hq ↦ by
    have hq2 := tvPhi_fin3_q2_le hq
    have hsum := (mem_fDivProbBall_iff.mp hq).1.sum_eq_one
    rw [Fin.sum_univ_three] at hsum ⊢; simp only [Fin.sum_univ_two]; dsimp [xStar, r]; linarith
  have hval_qStar : (∑ t : Fin 3, qStar t * (-∑ j : Fin 2, r t j * xStar.ofLp j)) = 4 / 5 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [qStar, xStar, r]; norm_num
  have hrisk_star :
      singlePathFDivRisk φ (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * xStar.ofLp j) = 4 / 5 := by
    rw [hφ_eq]; exact fin3_tvPhi_risk_eq_of_attained hδ _ qStar hq_mem hval_qStar hub_star
  have hb0 : singlePathFBeta φ (1 / 3) r xStar qStar 0 = 5 / 6 := by
    rw [singlePathFBeta_def, hrisk_star, Fin.sum_univ_three]; dsimp [qStar, r]; norm_num
  have hb1 : singlePathFBeta φ (1 / 3) r xStar qStar 1 = 5 / 4 := by
    rw [singlePathFBeta_def, hrisk_star, Fin.sum_univ_three]; dsimp [qStar, r]; norm_num
  refine ⟨hmean0, hmean1, hret_star, hrisk_star, fun x hx ↦ ?_, hφ_eq ▸ hq_mem,
    fun q hq ↦ (hub_star q (hφ_eq ▸ hq)).trans_eq hval_qStar.symm, hb0, hb1, fun i ↦ ?_, ?_⟩
  · dsimp only; rw [hrisk_star, hφ_eq, Set.mem_ofPred_eq, hret_x] at *; linarith [hrisk_lb x]
  · fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue]; rw [hmean0, hb0, hret_star]; norm_num
    · dsimp only [Fin.mk_one, Fin.isValue]; rw [hmean1, hb1, hret_star]; norm_num
  · rw [Fin.sum_univ_two, hb0, hb1]; dsimp [xStar]; norm_num

/-- **Existential vs Universal $q^\star$ Sharpness Counterexample**: on a symmetric 2-asset,
3-period market with total-variation generator $\phi(z) = |z - 1|/2$ (`z ≥ 0`), radius
$\delta = 1/3$, returns $r_0 = (4, -1)$, $r_1 = (-1, 4)$, $r_2 = (-2, -2)$, target return
$\bar{r} = 2/3 > 0$, and optimal portfolio $x^\star = (1, 1)$, both $q_{\mathrm{sym}} =
(1/6, 1/6, 2/3)$ and $q_{\mathrm{asym}} = (0, 1/3, 2/3)$ belong to the perturbation ball and
maximize the perturbed market loss (attaining optimal risk $5/3 > 0$). However, while
$q_{\mathrm{sym}}$ satisfies the CAPM equation for both assets, $q_{\mathrm{asym}}$ yields
$\beta^1 = 0$ despite asset `1` having positive expected return $1/3$, proving that $\exists
q^\star \in \arg\max$ in the CAPM theorem cannot be strengthened to $\forall q^\star \in
\arg\max$. -/
theorem capm_nonunique_qStar_counterexample :
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let r : Fin 3 → Fin 2 → ℝ := fun t i ↦
      if t = 0 then (if i = 0 then 4 else -1)
      else if t = 1 then (if i = 0 then -1 else 4) else -2
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let qSym : Fin 3 → ℝ := fun t ↦ if t = 2 then 2 / 3 else 1 / 6
    let qAsym : Fin 3 → ℝ := fun t ↦ if t = 0 then 0 else if t = 1 then 1 / 3 else 2 / 3
    IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        singlePathFDivRisk φ (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * x.ofLp j))
      {x : EuclideanSpace ℝ (Fin 2) |
        2 / 3 ≤ (3 : ℝ)⁻¹ * ∑ t : Fin 3, ∑ j : Fin 2, r t j * x.ofLp j} xStar ∧
      singlePathFDivRisk φ (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * xStar.ofLp j) = 5 / 3 ∧
      qSym ∈ fDivProbBall (uniformDist (Fin 3)) φ (1 / 3) ∧
      qAsym ∈ fDivProbBall (uniformDist (Fin 3)) φ (1 / 3) ∧
      IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * (-∑ j : Fin 2, r t j * xStar.ofLp j))
        (fDivProbBall (uniformDist (Fin 3)) φ (1 / 3)) qSym ∧
      IsMaxOn (fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * (-∑ j : Fin 2, r t j * xStar.ofLp j))
        (fDivProbBall (uniformDist (Fin 3)) φ (1 / 3)) qAsym ∧
      (3 : ℝ)⁻¹ * (∑ t : Fin 3, r t 1) ≠
        singlePathFBeta φ (1 / 3) r xStar qAsym 1 *
          ((3 : ℝ)⁻¹ * ∑ t : Fin 3, ∑ j : Fin 2, r t j * xStar.ofLp j) := by
  intro φ r xStar qSym qAsym
  have hφ_eq : φ = tvPhi := tvPhi_def.symm
  have hδ : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hqSym_mem : qSym ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3) :=
    tvPhi_fin3_mem (fun t ↦ by fin_cases t <;> norm_num [qSym]) (by simp [qSym]; norm_num)
      (by simp [qSym]; norm_num)
  have hqAsym_mem : qAsym ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3) :=
    tvPhi_fin3_mem (fun t ↦ by fin_cases t <;> norm_num [qAsym]) (by simp [qAsym]; norm_num)
      (by simp [qAsym]; norm_num)
  have hub_star : ∀ q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi (1 / 3),
      (∑ t : Fin 3, q t * (-∑ j : Fin 2, r t j * xStar.ofLp j)) ≤ 5 / 3 := fun q hq ↦ by
    have hq2 := tvPhi_fin3_q2_le hq
    have hsum := (mem_fDivProbBall_iff.mp hq).1.sum_eq_one
    rw [Fin.sum_univ_three] at hsum ⊢; simp only [Fin.sum_univ_two]; dsimp [xStar, r]; linarith
  have hval_qSym : (∑ t : Fin 3, qSym t * (-∑ j : Fin 2, r t j * xStar.ofLp j)) = 5 / 3 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [qSym, xStar, r]; norm_num
  have hval_qAsym : (∑ t : Fin 3, qAsym t * (-∑ j : Fin 2, r t j * xStar.ofLp j)) = 5 / 3 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [qAsym, xStar, r]; norm_num
  have hrisk_lb (x : EuclideanSpace ℝ (Fin 2)) :
      (5 / 6) * (x.ofLp 0 + x.ofLp 1) ≤
        singlePathFDivRisk tvPhi (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * x.ofLp j) := by
    have hle := fin3_le_singlePathFDivRisk_tvPhi hδ
      (fun t ↦ -∑ j : Fin 2, r t j * x.ofLp j) hqSym_mem
    have hval : (∑ t : Fin 3, qSym t * (-∑ j : Fin 2, r t j * x.ofLp j)) =
        (5 / 6) * (x.ofLp 0 + x.ofLp 1) := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [qSym, r]; ring
    linarith
  have hrisk_star :
      singlePathFDivRisk φ (1 / 3) (fun t ↦ -∑ j : Fin 2, r t j * xStar.ofLp j) = 5 / 3 := by
    rw [hφ_eq]; exact fin3_tvPhi_risk_eq_of_attained hδ _ qSym hqSym_mem hval_qSym hub_star
  refine ⟨fun x hx ↦ ?_, hrisk_star, hφ_eq ▸ hqSym_mem, hφ_eq ▸ hqAsym_mem,
    fun q hq ↦ (hub_star q (hφ_eq ▸ hq)).trans_eq hval_qSym.symm,
    fun q hq ↦ (hub_star q (hφ_eq ▸ hq)).trans_eq hval_qAsym.symm, ?_⟩
  · dsimp only; rw [hrisk_star, hφ_eq]
    have hret_x : (3 : ℝ)⁻¹ * (∑ t : Fin 3, ∑ j : Fin 2, r t j * x.ofLp j) =
        (x.ofLp 0 + x.ofLp 1) / 3 := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [r]; ring
    rw [Set.mem_ofPred_eq, hret_x] at hx
    exact (by linarith : (5 / 3 : ℝ) ≤ _).trans (hrisk_lb x)
  · rw [singlePathFBeta_def, hrisk_star]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; dsimp [qAsym, xStar, r]; norm_num

end Papers.arxiv_2302_00452
