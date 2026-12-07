module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Weighted
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Distributional Divergence for Locally Integrable Vector Fields

This module defines the distributional divergence `distDivergence` in $\mathcal{D}'(\mathbb{R}^d)$
and the smooth test function `normSqTestFunction` $x \mapsto \|u(x)\|^2$ used by the
$L^2_{\mathrm{loc}}(\mathbb{R}^d)$ Lavine--O'Carroll identity (`lavine_ocarroll_eq6`) in Section 2.4
(`JPCS_QTS12_Rouleux.tex`, lines 292–297) of Michel Rouleux, *Tunneling for a semi-classical
magnetic Schrödinger operator with symmetries* (`arXiv:2310.08190v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma gradient_apply_eq_fderiv_single {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) (j : Fin d) :
    gradient φ x j = fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma continuousOn_fderiv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) : ContinuousOn (fderiv ℝ g) U := fun x hx ↦
  ((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by simp)).continuousAt
    |>.continuousWithinAt

private lemma continuousOn_fderivDivergence {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {W : Euc d → Euc d} (hW : ContDiffOn ℝ 1 W U) : ContinuousOn (fderivDivergence W) U := by
  rw [fderivDivergence_def]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_fderiv_of_contDiffOn hU
      ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).contDiff.comp_contDiffOn hW)).clm_apply
      continuousOn_const

/-- Distributional divergence $\nabla \cdot f \in \mathcal{D}'(\mathbb{R}^d)$ of a vector field
$f : \mathbb{R}^d \to \mathbb{R}^d$, defined as $\sum_{j=0}^{d-1} \partial_{e_j} T_{f_j}$ where
$T_{f_j}$ is the distribution induced by the $j$-th coordinate $x \mapsto f(x)_j$. When
$f \in L^1_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$, testing against any
$\varphi \in \mathcal{D}(\mathbb{R}^d)$ gives
$-\int_{\mathbb{R}^d} \langle f(x), \nabla \varphi(x) \rangle \, dx$. -/
def distDivergence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
  ∑ j : Fin d, Distribution.lineDerivCLM (EuclideanSpace.single j (1 : ℝ))
    (Distribution.ofFun ⊤ (fun x ↦ f x j) volume ⊤)

/-- Function-level unfolding of `distDivergence`. -/
theorem distDivergence_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    distDivergence f = ∑ j : Fin d, Distribution.lineDerivCLM (EuclideanSpace.single j (1 : ℝ))
      (Distribution.ofFun ⊤ (fun x ↦ f x j) volume ⊤) := by rfl

/-- Evaluation of `distDivergence` on a test function $\varphi \in \mathcal{D}(\mathbb{R}^d)$. -/
@[simp] theorem distDivergence_apply {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    distDivergence f φ = ∑ j : Fin d,
      -(Distribution.ofFun ⊤ (fun x ↦ f x j) volume ⊤)
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ) := by
  simp [distDivergence, Distribution.lineDerivCLM_apply]

/-- Smooth compactly supported test function $x \mapsto \|u(x)\|^2$ on $\mathbb{R}^d$ associated
with a wavefunction $u \in C^\infty_c(\mathbb{R}^d; \mathbb{C})$. -/
def normSqTestFunction {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (hu : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) where
  toFun x := ‖u x‖ ^ 2
  contDiff' := hu.norm_sq ℝ
  hasCompactSupport' := HasCompactSupport.comp_left (g := fun c : ℂ ↦ ‖c‖ ^ 2) hu_cs (by norm_num)
  tsupport_subset' := subset_univ _

/-- Pointwise evaluation of `normSqTestFunction`. -/
@[simp] theorem normSqTestFunction_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (hu : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) (x : EuclideanSpace ℝ (Fin d)) :
    normSqTestFunction u hu hu_cs x = ‖u x‖ ^ 2 := by rfl

/-- Any measurable vector field $f \in L^2_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$ is
locally integrable on $\mathbb{R}^d$. -/
theorem locallyIntegrable_of_sq_locallyIntegrable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc : LocallyIntegrable (fun x ↦ ‖f x‖ ^ 2) volume) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  refine ((integrableOn_const (hs := hK.measure_lt_top.ne) (C := (1 : ℝ))).fun_add
    (hf_loc.integrableOn_isCompact hK)).mono' hf_meas.restrict (Eventually.of_forall fun x ↦ ?_)
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]

/-- For $f \in L^1_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$ and any test function
$\varphi \in \mathcal{D}(\mathbb{R}^d)$, the distributional divergence `distDivergence f`
pairs with $\varphi$ as $-\int_{\mathbb{R}^d} \langle f(x), \nabla\varphi(x) \rangle \, dx$. -/
theorem distDivergence_apply_of_locallyIntegrable {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : LocallyIntegrable f volume)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    distDivergence f φ =
      -∫ x, ⟪f x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
  have hfj (j : Fin d) :
      LocallyIntegrableOn (fun x ↦ f x j) ((⊤ : Opens (Euc d)) : Set (Euc d)) volume :=
    (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).locallyIntegrableOn_comp (hf.locallyIntegrableOn _)
  have hψ (j : Fin d) (x : Euc d) :
      ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ : 𝓓(⊤, ℝ)) :
        Euc d → ℝ) x = gradient (φ : Euc d → ℝ) x j := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
      gradient_apply_eq_fderiv_single]
  have hint (j : Fin d) : Integrable (fun x ↦ f x j * gradient (φ : Euc d → ℝ) x j) volume :=
    ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ).integrable_smul
      (hfj j)).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hψ j x, smul_eq_mul, mul_comm])
  rw [distDivergence_apply, Finset.sum_neg_distrib]; congr 1
  have hterm : ∑ j : Fin d, (Distribution.ofFun ⊤ (fun x ↦ f x j) volume ⊤)
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j (1 : ℝ)) φ) =
      ∑ j : Fin d, ∫ x, f x j * gradient (φ : Euc d → ℝ) x j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Distribution.ofFun_apply (hfj j)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hψ j x, smul_eq_mul, mul_comm])
  rw [hterm, ← integral_finsetSum _ fun j _ ↦ hint j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- For $f \in C^1(\mathbb{R}^d; \mathbb{R}^d)$, the distributional divergence `distDivergence f`
agrees with the classical pointwise divergence `fderivDivergence f`. -/
theorem distDivergence_eq_ofFun_of_contDiff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) :
    distDivergence f = Distribution.ofFun ⊤ (fderivDivergence f) volume ⊤ := by
  ext φ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfd0 : fderivDivergence f = 0 := funext fun x ↦ by simp [fderivDivergence_apply]
    simp [hfd0]
  · have hdiv_cont : Continuous (fderivDivergence f) :=
      continuousOn_univ.mp (continuousOn_fderivDivergence isOpen_univ hf.contDiffOn)
    rw [distDivergence_apply_of_locallyIntegrable hf.continuous.locallyIntegrable φ,
      Distribution.ofFun_apply (hdiv_cont.locallyIntegrable.locallyIntegrableOn _)]
    obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (0 : Euc d)).mp
      φ.hasCompactSupport.isCompact.isBounded
    let R : ℝ := max r 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hzero_out : ∀ x ∉ ball (0 : Euc d) R,
        (φ : Euc d → ℝ) x = 0 ∧ gradient (φ : Euc d → ℝ) x = 0 := fun x hx ↦ by
      have hev : (φ : Euc d → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
        fun hm ↦ hx (hr.trans (ball_subset_ball (le_max_left _ _)) hm)
      exact ⟨hev.eq_of_nhds, by ext j; rw [gradient_apply_eq_fderiv_single, hev.fderiv_eq]; simp⟩
    obtain ⟨B, hB⟩ := ((φ.contDiff.of_le (mod_cast le_top)).continuous_fderiv one_ne_zero).norm
      |>.bddAbove_range_of_hasCompactSupport (φ.hasCompactSupport.fderiv ℝ).norm
    have hlip : LipschitzWith ⟨max B 0, le_max_right _ _⟩ (φ : Euc d → ℝ) :=
      lipschitzWith_of_nnNorm_fderiv_le
        ((φ.contDiff.of_le (mod_cast le_top)).differentiable one_ne_zero)
        fun z ↦ (hB ⟨z, rfl⟩).trans (le_max_left _ _)
    have hgg := integral_inner_gradient_add_mul_fderivDivergence_ball
      hd 0 hR hlip.lipschitzOnWith isOpen_univ (subset_univ _) hf.contDiffOn
    have hbdry : ∫ x in sphere (0 : Euc d) R, (φ : Euc d → ℝ) x *
        ⟪f x, R⁻¹ • (x - 0)⟫_ℝ ∂μHE[d - 1] = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm] at hx; simp [(hzero_out x (by simp [hx])).1]
    have hg_int : IntegrableOn (fun x ↦ ⟪gradient (φ : Euc d → ℝ) x, f x⟫_ℝ) (ball 0 R)
        volume :=
      ((((InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
        ((φ.contDiff.of_le (mod_cast le_top)).continuous_fderiv one_ne_zero)).inner
        hf.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hd_int : IntegrableOn (fun x ↦ (φ : Euc d → ℝ) x * fderivDivergence f x) (ball 0 R)
        volume :=
      ((φ.continuous.mul hdiv_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    rw [hbdry, integral_add hg_int hd_int] at hgg
    have h1 : ∫ x in ball (0 : Euc d) R, ⟪gradient (φ : Euc d → ℝ) x, f x⟫_ℝ =
        ∫ x, ⟪f x, gradient (φ : Euc d → ℝ) x⟫_ℝ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [(hzero_out x hx).2]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have h2 : ∫ x in ball (0 : Euc d) R, (φ : Euc d → ℝ) x * fderivDivergence f x =
        ∫ x, (φ : Euc d → ℝ) x * fderivDivergence f x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [(hzero_out x hx).1]
    simp only [smul_eq_mul]; linarith

end Papers.arxiv_2310_08190
