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

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2310_08190.Defs
public import Papers.arxiv_2310_08190.DistDivergence

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Weighted
import Papers.arxiv_2310_08190.AgmonIdentities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic

/-!
# Lavine--O'Carroll Formula, Logarithmic-Derivative Identity, and Repaired Eq. (11)

This module formalizes Section 2.4 (`JPCS_QTS12_Rouleux.tex`, lines 290–322) of Michel Rouleux,
*Tunneling for a semi-classical magnetic Schrödinger operator with symmetries*
(`arXiv:2310.08190v1`), verified under standard Lean axioms:

* `shiftedMagMomentum`: the Lavine--O'Carroll drift-shifted magnetic momentum
  $(h D_x - \mu A(x) + i h f(x)) u$.
* `lavine_ocarroll_domain`, `lavine_ocarroll_eq6`: the Lavine--O'Carroll formula on any
  bounded open Gauss--Green domain (with boundary flux) and on $L^2_{\mathrm{loc}}(\mathbb{R}^d)$
  for $A, f \in L^2_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$ and compactly supported smooth
  wavefunctions $u \in C^\infty_c(\mathbb{R}^d; \mathbb{C})$ (Eq. (10), lines 292–297), together
  with $C^1_c$, weak-divergence, and classical $C^1$ variants.
* `logDeriv_potential_identity`: logarithmic-derivative identity
  $h^2(\mathrm{div}(\nabla u_0 / u_0) + |\nabla u_0 / u_0|^2) = V - \lambda_0(h)$ for a
  nonvanishing real eigenfunction $u_0$ of $P_0$.
* `weighted_lavine_ocarroll_repaired`, `weighted_lavine_ocarroll_complex_invariance`: exact
  weighted Lavine--O'Carroll identity for Lipschitz weights $\Phi_R$ (repairing Eq. (11) in
  Proposition 3 by correcting $e^{2\Phi/h}$ to $e^{2\Phi_R/h}$ on $\partial\Omega$, restoring
  $\mu^2 |A|^2$ and $\mu A$, and showing that every $\Phi_I$ contribution cancels identically).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section ShiftedMomentum

variable {d : ℕ}

/-- Drift-shifted semi-classical magnetic momentum $(h D_x - \mu A(x) + i h f(x)) u(x)$. -/
def shiftedMagMomentum (h μ : ℝ) (A f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j ↦ magMomentum h μ A u x j + Complex.I * (h : ℂ) * (f x j : ℂ) * u x

/-- Function-level unfolding of `shiftedMagMomentum`. -/
theorem shiftedMagMomentum_def (h μ : ℝ)
    (A f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    shiftedMagMomentum h μ A f u = fun x ↦ WithLp.toLp 2 fun j ↦
      magMomentum h μ A u x j + Complex.I * (h : ℂ) * (f x j : ℂ) * u x := by rfl

/-- Pointwise evaluation of `shiftedMagMomentum`. -/
@[simp] theorem shiftedMagMomentum_apply (h μ : ℝ)
    (A f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedMagMomentum h μ A f u x = WithLp.toLp 2 fun j ↦
      magMomentum h μ A u x j + Complex.I * (h : ℂ) * (f x j : ℂ) * u x := by rfl

end ShiftedMomentum

section Helpers

private lemma continuousOn_fderiv_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) : ContinuousOn (fderiv ℝ g) U := fun x hx ↦
  ((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 0) (by simp)).continuousAt
    |>.continuousWithinAt

private lemma exists_bound_compact {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M :=
  let ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩

private lemma fderiv_norm_sq_complex {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {u : Euc d → ℂ} (hu : ContDiffOn ℝ 1 u U) {x : Euc d} (hx : x ∈ U) (j : Fin d) :
    fderiv ℝ (fun y ↦ ‖u y‖ ^ 2) x (EuclideanSpace.single j 1) =
      2 * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).re := by
  have hu1 := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hnsq : HasFDerivAt (fun y : Euc d ↦ ‖u y‖ ^ 2)
      ((2 * (u x).re) • (Complex.reCLM.comp (fderiv ℝ u x)) +
        (2 * (u x).im) • (Complex.imCLM.comp (fderiv ℝ u x))) x := by
    rw [show (fun y : Euc d ↦ ‖u y‖ ^ 2) = fun y ↦ (u y).re ^ 2 + (u y).im ^ 2 from funext
      fun y ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (((Complex.reCLM.hasFDerivAt.comp x hu1.hasFDerivAt).pow 2).fun_add
      ((Complex.imCLM.hasFDerivAt.comp x hu1.hasFDerivAt).pow 2)).congr_fderiv
      (by ext z; simp)
  rw [hnsq.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma fderivDivergence_norm_sq_smul {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {u : Euc d → ℂ} (hu : ContDiffOn ℝ 1 u U) {f : Euc d → Euc d} (hf : ContDiffOn ℝ 1 f U)
    {x : Euc d} (hx : x ∈ U) :
    fderivDivergence (fun y ↦ ‖u y‖ ^ 2 • f y) x =
      ‖u x‖ ^ 2 * fderivDivergence f x + ∑ j : Fin d,
        f x j * (2 * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).re) := by
  have hun : ContDiffAt ℝ 1 (fun y ↦ ‖u y‖ ^ 2) x :=
    (hu.contDiffAt (hU.mem_nhds hx)).norm_sq ℝ
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  rw [fderivDivergence_apply, fderivDivergence_apply]
  have hterm (j : Fin d) : fderiv ℝ (fun y ↦ (‖u y‖ ^ 2 • f y) j) x (EuclideanSpace.single j 1) =
      ‖u x‖ ^ 2 * fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) +
        f x j * (2 * (fderiv ℝ u x (EuclideanSpace.single j 1) * starRingEnd ℂ (u x)).re) := by
    have hfj : DifferentiableAt ℝ (fun y ↦ f y j) x :=
      (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).differentiableAt.comp x
        (hfx.differentiableAt one_ne_zero)
    change fderiv ℝ (fun y ↦ ‖u y‖ ^ 2 * f y j) x (EuclideanSpace.single j 1) = _
    rw [((hun.differentiableAt one_ne_zero).hasFDerivAt.fun_mul hfj.hasFDerivAt).fderiv,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_norm_sq_complex hU hu hx j]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma pointwise_lavine_ocarroll_coord (h μ a b : ℝ) (u du : ℂ) :
    ‖(-Complex.I * (h : ℂ)) * du - ((μ * a : ℝ) : ℂ) * u +
        Complex.I * (h : ℂ) * (b : ℂ) * u‖ ^ 2 +
      h ^ 2 * (b * (2 * (du * starRingEnd ℂ u).re)) =
    ‖(-Complex.I * (h : ℂ)) * du - ((μ * a : ℝ) : ℂ) * u‖ ^ 2 +
      h ^ 2 * b ^ 2 * ‖u‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma pointwise_lavine_ocarroll_identity {d : ℕ} (h μ : ℝ) {U : Set (Euc d)} (hU : IsOpen U)
    {A f : Euc d → Euc d} (hf : ContDiffOn ℝ 1 f U) {u : Euc d → ℂ} (hu : ContDiffOn ℝ 1 u U)
    {x : Euc d} (hx : x ∈ U) :
    ‖shiftedMagMomentum h μ A f u x‖ ^ 2 +
      h ^ 2 * fderivDivergence (fun y ↦ ‖u y‖ ^ 2 • f y) x =
    ‖magMomentum h μ A u x‖ ^ 2 +
      h ^ 2 * (fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2 := by
  rw [shiftedMagMomentum_apply, EuclideanSpace.norm_sq_eq, norm_sq_magMomentum,
    fderivDivergence_norm_sq_smul hU hu hf hx, EuclideanSpace.norm_sq_eq]
  simp only [WithLp.ofLp_toLp, magMomentum_apply, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ j : Fin d, (‖(-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * u x + Complex.I * (h : ℂ) * (f x j : ℂ) * u x‖ ^ 2 +
      h ^ 2 * (f x j * (2 * (fderiv ℝ u x (EuclideanSpace.single j 1) *
        starRingEnd ℂ (u x)).re))) =
      ∑ j : Fin d, (‖(-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
          ((μ * A x j : ℝ) : ℂ) * u x‖ ^ 2 + h ^ 2 * f x j ^ 2 * ‖u x‖ ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦
      pointwise_lavine_ocarroll_coord h μ (A x j) (f x j) (u x)
        (fderiv ℝ u x (EuclideanSpace.single j 1))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  linear_combination hsum

private lemma lipschitzOnWith_closure_of_continuousOn {d : ℕ} {Ω : Set (Euc d)} {K : ℝ≥0}
    {ψ : Euc d → ℝ} (hψ_lip : LipschitzOnWith K ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω)) :
    LipschitzOnWith K ψ (closure Ω) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨u, hum, hul⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hvm, hvl⟩ := mem_closure_iff_seq_limit.mp hy
  have ht (z) (hz : z ∈ closure Ω) (w : ℕ → Euc d) (hw : ∀ k, w k ∈ Ω)
      (hwl : Tendsto w atTop (𝓝 z)) := (hψ_cont z hz).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hwl
      (Eventually.of_forall fun k ↦ subset_closure (hw k)))
  exact le_of_tendsto_of_tendsto ((ht x hx u hum hul).dist (ht y hy v hvm hvl))
    (tendsto_const_nhds.mul (hul.dist hvl))
    (Eventually.of_forall fun k ↦ hψ_lip.dist_le_mul (u k) (hum k) (v k) (hvm k))

private lemma lipschitzOnWith_const_mul {d : ℕ} {s : Set (Euc d)} {K : ℝ≥0} {Φ : Euc d → ℝ}
    (c : ℝ) (hΦ : LipschitzOnWith K Φ s) : LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * Φ x) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa [Real.dist_eq, ← mul_sub, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hΦ.dist_le_mul x hx y hy) (abs_nonneg c)

private lemma continuousOn_exp_two_mul_div {d : ℕ} {s : Set (Euc d)} (h : ℝ) {Φ : Euc d → ℝ}
    (hΦ : ContinuousOn Φ s) : ContinuousOn (fun x ↦ Real.exp (2 * Φ x / h)) s :=
  Real.continuous_exp.comp_continuousOn (((continuousOn_const (c := (2 : ℝ))).mul hΦ).div_const h)

private lemma lipschitzOnWith_exp_two_mul_div {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) {h : ℝ} {K : ℝ≥0} {Φ : Euc d → ℝ}
    (hΦ : LipschitzOnWith K Φ (closure Ω)) :
    ∃ Kψ : ℝ≥0, LipschitzOnWith Kψ (fun x ↦ Real.exp (2 * Φ x / h)) (closure Ω) := by
  obtain ⟨B, _, hB⟩ := exists_bound_compact hΩ_bdd.isCompact_closure hΦ.continuousOn
  let M : ℝ := 2 * B / |h|; let L : ℝ≥0 := ⟨Real.exp M, (Real.exp_pos M).le⟩
  have hexp : LipschitzOnWith L Real.exp (Icc (-M) M) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
      (fun t ht ↦ by change ‖deriv Real.exp t‖₊ ≤ L; rw [Real.deriv_exp, ← NNReal.coe_le_coe,
        coe_nnNorm, Real.norm_of_nonneg (Real.exp_pos t).le]; exact Real.exp_le_exp.mpr ht.2)
      (convex_Icc (-M) M)
  have hlin : LipschitzOnWith (‖2 / h‖₊ * K) (fun x ↦ 2 * Φ x / h) (closure Ω) := by
    rw [show (fun x ↦ 2 * Φ x / h) = fun x ↦ (2 / h) * Φ x by ext x; ring]
    exact lipschitzOnWith_const_mul (2 / h) hΦ
  exact ⟨L * (‖2 / h‖₊ * K), hexp.comp hlin fun x hx ↦ by
    rw [mem_Icc, ← abs_le, abs_div, abs_mul, abs_two]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x hx) two_pos.le)
      (abs_nonneg h)⟩

private lemma lipschitzOnWith_norm_sq_of_contDiffOn {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U)
    {u : Euc d → ℂ} (hu : ContDiffOn ℝ 1 u U) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ ‖u x‖ ^ 2) (closure Ω) := by
  let g : Euc d → ℝ := fun x ↦ ‖u x‖ ^ 2
  have hg_cd : ContDiffOn ℝ 1 g U := hu.norm_sq ℝ
  obtain ⟨G, hG_cd, hG_cs, -, V, _, hKV, _, hGV⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact
      (k := 1) hΩ_bdd.isCompact_closure hU hΩU hg_cd
  obtain ⟨B, hB⟩ := (hG_cd.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hG_cs.fderiv ℝ).norm
  let K : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hlip : LipschitzWith K G :=
    lipschitzWith_of_nnNorm_fderiv_le (hG_cd.differentiable one_ne_zero) fun z ↦
      (hB ⟨z, rfl⟩).trans (le_max_left _ _)
  exact ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    simpa only [g, ← hGV (hKV hx), ← hGV (hKV hy)] using hlip.dist_le_mul x y⟩

private lemma lipschitzOnWith_mul_of_isCompact {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_bdd : Bornology.IsBounded Ω) {Kf Kg : ℝ≥0} {f g : Euc d → ℝ}
    (hf : LipschitzOnWith Kf f (closure Ω)) (hg : LipschitzOnWith Kg g (closure Ω)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ f x * g x) (closure Ω) := by
  obtain ⟨Bf, hBf0, hBf⟩ := exists_bound_compact hΩ_bdd.isCompact_closure hf.continuousOn
  obtain ⟨Bg, hBg0, hBg⟩ := exists_bound_compact hΩ_bdd.isCompact_closure hg.continuousOn
  let K : ℝ≥0 := ⟨Bf * Kg + Bg * Kf, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |f x * g x - f y * g y| ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
    rw [show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h2 := mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hg.dist_le_mul x hx y hy)
    (abs_nonneg (f x))
  have h3 := mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy)
    (abs_nonneg (g y))
  have h4 := mul_le_mul_of_nonneg_right (Real.norm_eq_abs (f x) ▸ hBf x hx)
    (mul_nonneg Kg.2 (dist_nonneg (x := x) (y := y)))
  have h5 := mul_le_mul_of_nonneg_right (Real.norm_eq_abs (g y) ▸ hBg y hy)
    (mul_nonneg Kf.2 (dist_nonneg (x := x) (y := y)))
  calc |f x * g x - f y * g y|
      ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := h1
    _ ≤ |f x| * (↑Kg * dist x y) + |g y| * (↑Kf * dist x y) := add_le_add h2 h3
    _ ≤ Bf * (↑Kg * dist x y) + Bg * (↑Kf * dist x y) := add_le_add h4 h5
    _ = (Bf * (Kg : ℝ) + Bg * (Kf : ℝ)) * dist x y := by ring

private lemma norm_sub_sq_le {a b : ℂ} : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_sub_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b), norm_nonneg a, norm_nonneg b]

private lemma integrableOn_magMomentum_norm_sq_of_L2 {d : ℕ} {Ω U : Set (Euc d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hΩU : closure Ω ⊆ U) (h μ : ℝ) {A : Euc d → Euc d}
    (hA_meas : AEStronglyMeasurable A (volume.restrict Ω))
    (hA_int : IntegrableOn (fun x ↦ ‖A x‖ ^ 2) Ω volume) {u : Euc d → ℂ}
    (hu : ContDiffOn ℝ 1 u U) :
    IntegrableOn (fun x ↦ ‖magMomentum h μ A u x‖ ^ 2) Ω volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hmeas_coord (j : Fin d) : AEStronglyMeasurable
      (fun x ↦ (-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * u x) (volume.restrict Ω) := by
    have hfd_c : ContinuousOn (fun x ↦ fderiv ℝ u x (EuclideanSpace.single j 1)) Ω :=
      ((continuousOn_fderiv_of_contDiffOn hU hu).clm_apply
        continuousOn_const).mono (subset_closure.trans hΩU)
    have hA_j : AEStronglyMeasurable (fun x ↦ A x j) (volume.restrict Ω) :=
      (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hA_meas
    have hu_c : ContinuousOn u Ω := hu.continuousOn.mono (subset_closure.trans hΩU)
    exact ((hfd_c.aestronglyMeasurable hΩ_open.measurableSet).const_mul _).sub
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable (hA_j.const_mul μ))).mul
        (hu_c.aestronglyMeasurable hΩ_open.measurableSet))
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖magMomentum h μ A u x‖ ^ 2) (volume.restrict Ω) := by
    have heq : magMomentum h μ A u = fun x ↦ ∑ j : Fin d,
        ((-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
          ((μ * A x j : ℝ) : ℂ) * u x) • EuclideanSpace.single j (1 : ℂ) := funext fun x ↦ by
      ext k; simp [magMomentum_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    rw [heq]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hmeas_coord j).smul aestronglyMeasurable_const).norm.pow 2
  obtain ⟨M0, _, hM0⟩ := exists_bound_compact hΩ_bdd.isCompact_closure (hu.continuousOn.mono hΩU)
  obtain ⟨M1, _, hM1⟩ := exists_bound_compact hΩ_bdd.isCompact_closure
    ((continuousOn_fderiv_of_contDiffOn hU hu).mono hΩU)
  refine ((integrable_const (2 * (d : ℝ) * h ^ 2 * M1 ^ 2)).fun_add
    (hA_int.const_mul (2 * μ ^ 2 * M0 ^ 2))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
  have hxcl := subset_closure hx
  have hu_le := hM0 x hxcl
  have hfd_le : ∀ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖ ≤ M1 := fun j ↦
    ((fderiv ℝ u x).le_opNorm _).trans (by
      have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
      exact (mul_le_of_le_one_right (norm_nonneg _) hej).trans (hM1 x hxcl))
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_magMomentum]
  have hsum : ∑ j : Fin d, ‖(-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * u x‖ ^ 2 ≤
      ∑ j : Fin d, (2 * h ^ 2 * M1 ^ 2 + 2 * μ ^ 2 * M0 ^ 2 * A x j ^ 2) := by
    refine Finset.sum_le_sum fun j _ ↦ norm_sub_sq_le.trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ M1)).mpr (hfd_le j)
      nlinarith [sq_nonneg h]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ M0)).mpr hu_le
      have hmuA : 0 ≤ μ ^ 2 * A x j ^ 2 := by positivity
      nlinarith [hmuA]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hAn : ∑ j : Fin d, A x j ^ 2 = ‖A x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [hAn] at hsum; exact hsum.trans_eq (by ring)

private lemma vec_eq_sum_single {d : ℕ} (v : Euc d) :
    v = ∑ j : Fin d, v j • EuclideanSpace.single j 1 := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma gradient_apply_eq_fderiv_single {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) (j : Fin d) :
    gradient φ x j = fderiv ℝ φ x (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma norm_gradient_le_of_lipschitzOn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {K : ℝ≥0} {φ : Euc d → ℝ} (hφ : LipschitzOnWith K φ (closure Ω)) {x : Euc d} (hx : x ∈ Ω) :
    ‖gradient φ x‖ ≤ K := by
  simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ
    (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure) hφ

private lemma measurable_gradient {d : ℕ} (φ : Euc d → ℝ) : Measurable (gradient φ) :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.measurable.comp (measurable_fderiv ℝ φ)

private lemma continuousOn_fderivDivergence {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U)
    {W : Euc d → Euc d} (hW : ContDiffOn ℝ 1 W U) : ContinuousOn (fderivDivergence W) U := by
  rw [fderivDivergence_def]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_fderiv_of_contDiffOn hU
      ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).contDiff.comp_contDiffOn hW)).clm_apply
      continuousOn_const

end Helpers

/-! ### 1. Lavine--O'Carroll Identity on Domains and Whole Space (Eq. `(10)`) -/

section LavineOCarroll

/-- **Domain Lavine--O'Carroll identity**: on a bounded open Gauss--Green domain $(\Omega, D)$
with $\overline{\Omega} \subseteq U$, $A \in L^2(\Omega)$, $f \in C^1(U)$, and $u \in C^1(U)$,
$\int_\Omega \|(h D_x - \mu A + i h f) u\|^2 = \int_\Omega \|(h D_x - \mu A) u\|^2 +
h^2 \int_\Omega (\mathrm{div}\,f + |f|^2) |u|^2 -
h^2 \int_{\partial\Omega} |u|^2 \langle f, \nu \rangle \, d\sigma$. -/
theorem lavine_ocarroll_domain {d : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hΩU : closure Ω ⊆ U) (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_meas : AEStronglyMeasurable A (volume.restrict Ω))
    (hA_int : IntegrableOn (fun x ↦ ‖A x‖ ^ 2) Ω volume)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ 1 f U)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 1 u U) :
    IntegrableOn (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2) Ω volume ∧
    IntegrableOn (fun x ↦ ‖magMomentum h μ A u x‖ ^ 2) Ω volume ∧
    IntegrableOn (fun x ↦ (fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2) Ω volume ∧
    ∫ x in Ω, ‖shiftedMagMomentum h μ A f u x‖ ^ 2 =
      (∫ x in Ω, ‖magMomentum h μ A u x‖ ^ 2) +
        h ^ 2 * (∫ x in Ω, (fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2) -
        h ^ 2 * ∫ x in frontier Ω, ‖u x‖ ^ 2 * ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  let W : Euc d → Euc d := fun y ↦ ‖u y‖ ^ 2 • f y
  have hW_cd : ContDiffOn ℝ 1 W U := (hu.norm_sq ℝ).smul hf
  have hm_int := integrableOn_magMomentum_norm_sq_of_L2 hΩ_open hΩ_bdd hU hΩU h μ hA_meas hA_int hu
  have hf_int : IntegrableOn (fun x ↦ (fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2)
      Ω volume :=
    ((((continuousOn_fderivDivergence hU hf).add (hf.continuousOn.norm.pow 2)).mul
      (hu.continuousOn.norm.pow 2)).mono hΩU |>.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hdivW_int : IntegrableOn (fderivDivergence W) Ω volume :=
    (((continuousOn_fderivDivergence hU hW_cd).mono hΩU).integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hpt : EqOn (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2)
      (fun x ↦ ‖magMomentum h μ A u x‖ ^ 2 +
        h ^ 2 * ((fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2) -
        h ^ 2 * fderivDivergence W x) Ω := fun x hx ↦ by
    dsimp only
    linear_combination pointwise_lavine_ocarroll_identity h μ hU hf hu (hΩU (subset_closure hx))
  have hs_int : IntegrableOn (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2) Ω volume :=
    ((hm_int.add (hf_int.const_mul (h ^ 2))).sub (hdivW_int.const_mul (h ^ 2))).congr_fun
      (fun x hx ↦ (hpt hx).symm) hΩ_open.measurableSet
  have hgg := hD.integral_fderiv_apply_add_mul_fderivDivergence hΩ_open hΩ_bdd
    ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith) hU hΩU hW_cd
  have hdiv_eq : ∫ x in Ω, fderivDivergence W x =
      ∫ x in frontier Ω, ‖u x‖ ^ 2 * ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    have hcongr1 : EqOn (fun x ↦ fderiv ℝ (fun _ : Euc d ↦ (1 : ℝ)) x (W x) +
        (1 : ℝ) * fderivDivergence W x) (fderivDivergence W) Ω := fun x _ ↦ by simp
    have hcongr2 : EqOn (fun x ↦ (1 : ℝ) * ⟪W x, D.outwardNormal x⟫_ℝ)
        (fun x ↦ ‖u x‖ ^ 2 * ⟪f x, D.outwardNormal x⟫_ℝ) (frontier Ω) := fun x _ ↦ by
      dsimp only [W]; rw [one_mul, real_inner_smul_left]
    rw [← setIntegral_congr_fun hΩ_open.measurableSet hcongr1, hgg,
      setIntegral_congr_fun isClosed_frontier.measurableSet hcongr2]
  refine ⟨hs_int, hm_int, hf_int, ?_⟩
  rw [setIntegral_congr_fun hΩ_open.measurableSet hpt,
    integral_sub (hm_int.fun_add (hf_int.const_mul (h ^ 2))) (hdivW_int.const_mul (h ^ 2)),
    integral_add hm_int (hf_int.const_mul (h ^ 2)), integral_const_mul, integral_const_mul,
    hdiv_eq]

private lemma pointwise_lavine_ocarroll_L2 {d : ℕ} (h μ : ℝ) (A f : Euc d → Euc d)
    {u : Euc d → ℂ} (hu : ContDiff ℝ 1 u) (x : Euc d) :
    ‖shiftedMagMomentum h μ A f u x‖ ^ 2 +
        h ^ 2 * ⟪f x, gradient (fun y ↦ ‖u y‖ ^ 2) x⟫_ℝ =
      ‖magMomentum h μ A u x‖ ^ 2 + h ^ 2 * (‖f x‖ ^ 2 * ‖u x‖ ^ 2) := by
  rw [shiftedMagMomentum_apply, EuclideanSpace.norm_sq_eq, norm_sq_magMomentum,
    EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  simp only [WithLp.ofLp_toLp, magMomentum_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial, gradient_apply_eq_fderiv_single,
    fderiv_norm_sq_complex isOpen_univ hu.contDiffOn (mem_univ x)]
  have hterm (j : Fin d) :
      ‖(-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
          ((μ * A x j : ℝ) : ℂ) * u x + Complex.I * (h : ℂ) * (f x j : ℂ) * u x‖ ^ 2 +
        h ^ 2 * ((2 * (fderiv ℝ u x (EuclideanSpace.single j 1) *
          starRingEnd ℂ (u x)).re) * f x j) =
      ‖(-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
          ((μ * A x j : ℝ) : ℂ) * u x‖ ^ 2 + h ^ 2 * f x j ^ 2 * ‖u x‖ ^ 2 := by
    rw [mul_comm _ (f x j)]
    exact pointwise_lavine_ocarroll_coord h μ (A x j) (f x j) (u x)
      (fderiv ℝ u x (EuclideanSpace.single j 1))
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hterm j
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc] at hsum ⊢
  exact hsum

/-- **$C^1_c$ Lavine--O'Carroll identity on $\mathbb{R}^d$**: for locally square-integrable
real vector fields $A, f \in L^2_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$ and compactly
supported wavefunctions $u \in C^1_c(\mathbb{R}^d; \mathbb{C})$,
$\int_{\mathbb{R}^d} \|(h D_x - \mu A + i h f) u\|^2 = \int_{\mathbb{R}^d} \|(h D_x - \mu A) u\|^2
+ h^2 \bigl(-\int_{\mathbb{R}^d} \langle f, \nabla(|u|^2)\rangle +
\int_{\mathbb{R}^d} |f|^2 |u|^2\bigr)$. -/
theorem lavine_ocarroll_eq6_c1 {d : ℕ} (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_meas : AEStronglyMeasurable A volume)
    (hA_loc : LocallyIntegrable (fun x ↦ ‖A x‖ ^ 2) volume)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc : LocallyIntegrable (fun x ↦ ‖f x‖ ^ 2) volume)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 1 u) (hu_cs : HasCompactSupport u) :
    Integrable (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2) volume ∧
    Integrable (fun x ↦ ‖magMomentum h μ A u x‖ ^ 2) volume ∧
    Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖u x‖ ^ 2) volume ∧
    Integrable (fun x ↦ ⟪f x, gradient (fun y ↦ ‖u y‖ ^ 2) x⟫_ℝ) volume ∧
    ∫ x, ‖shiftedMagMomentum h μ A f u x‖ ^ 2 =
      (∫ x, ‖magMomentum h μ A u x‖ ^ 2) +
        h ^ 2 * ((-∫ x, ⟪f x, gradient (fun y ↦ ‖u y‖ ^ 2) x⟫_ℝ) +
          ∫ x, ‖f x‖ ^ 2 * ‖u x‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz {g : Euc 0 → ℝ} (hg : ∀ x, g x = 0) : Integrable g volume :=
      (integrable_zero _ _ _).congr (Eventually.of_forall fun x ↦ (hg x).symm)
    have hsm : ∀ x : Euc 0, ‖shiftedMagMomentum h μ A f u x‖ ^ 2 = 0 := fun x ↦ by
      rw [Subsingleton.elim (shiftedMagMomentum h μ A f u x) 0, norm_zero, zero_pow two_ne_zero]
    have hmm : ∀ x : Euc 0, ‖magMomentum h μ A u x‖ ^ 2 = 0 := fun x ↦ by
      rw [Subsingleton.elim (magMomentum h μ A u x) 0, norm_zero, zero_pow two_ne_zero]
    have hff : ∀ x : Euc 0, ‖f x‖ ^ 2 * ‖u x‖ ^ 2 = 0 := fun x ↦ by simp [Subsingleton.elim (f x) 0]
    have hfg : ∀ x : Euc 0, ⟪f x, gradient (fun y ↦ ‖u y‖ ^ 2) x⟫_ℝ = 0 := fun x ↦ by
      simp [Subsingleton.elim (f x) 0]
    refine ⟨hz hsm, hz hmm, hz hff, hz hfg, ?_⟩; simp only [hsm, hmm, hff, hfg]; simp
  · obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball (0 : Euc d)).mp hu_cs.isCompact.isBounded
    let R : ℝ := max r 1
    have hzero_out : ∀ x ∉ ball (0 : Euc d) R,
        u x = 0 ∧ fderiv ℝ u x = 0 ∧ gradient (fun y ↦ ‖u y‖ ^ 2) x = 0 := fun x hx ↦ by
      have hev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
        fun hm ↦ hx (hr.trans (ball_subset_ball (le_max_left _ _)) hm)
      have hev2 : (fun y ↦ ‖u y‖ ^ 2) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
      refine ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]; simp, ?_⟩
      ext j; rw [gradient_apply_eq_fderiv_single, hev2.fderiv_eq]; simp
    have hA_int : IntegrableOn (fun x ↦ ‖A x‖ ^ 2) (ball 0 R) volume :=
      (hA_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    have hm_on := integrableOn_magMomentum_norm_sq_of_L2 isOpen_ball isBounded_ball isOpen_univ
      (subset_univ _) h μ hA_meas.restrict hA_int hu.contDiffOn
    have hf2_on : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (ball 0 R) volume :=
      (hf_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    obtain ⟨Bu, _, hBu⟩ := exists_bound_compact (isCompact_closedBall (0 : Euc d) R)
      hu.continuous.continuousOn
    have hff_on : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 * ‖u x‖ ^ 2) (ball 0 R) volume := by
      refine (hf2_on.bdd_mul (c := Bu ^ 2)
        ((hu.continuous.norm.pow 2).aestronglyMeasurable.restrict) ?_).congr
        (Eventually.of_forall fun x ↦ by dsimp only [Pi.pow_apply]; ring)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      dsimp only [Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBu x (ball_subset_closedBall hx)) 2
    have hg_cont : Continuous (gradient (fun y : Euc d ↦ ‖u y‖ ^ 2)) :=
      (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
        ((hu.norm_sq ℝ).continuous_fderiv one_ne_zero)
    obtain ⟨Bg, _, hBg⟩ := exists_bound_compact (isCompact_closedBall (0 : Euc d) R)
      hg_cont.continuousOn
    have hfg_on : IntegrableOn (fun x ↦ ⟪f x, gradient (fun y ↦ ‖u y‖ ^ 2) x⟫_ℝ) (ball 0 R)
        volume := by
      have hf_on :=
        ((locallyIntegrable_of_sq_locallyIntegrable hf_meas hf_loc).integrableOn_isCompact
          (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
      refine (hf_on.norm.const_mul Bg).mono'
        ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
          (hf_meas.restrict.prodMk hg_cont.aestronglyMeasurable.restrict)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hBg x (ball_subset_closedBall hx))
          (norm_nonneg _))
    have hsm_on : IntegrableOn (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2) (ball 0 R)
        volume := by
      have hcoord (j : Fin d) : AEStronglyMeasurable (fun x ↦
          shiftedMagMomentum h μ A f u x j) (volume.restrict (ball 0 R)) := by
        have hfd : AEStronglyMeasurable
            (fun x ↦ fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)))
            (volume.restrict (ball 0 R)) :=
          ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hu.continuous_fderiv one_ne_zero)).aestronglyMeasurable
        have hAf : AEStronglyMeasurable (fun x ↦ f x j) (volume.restrict (ball 0 R)) :=
          (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
            hf_meas.restrict
        have hAA : AEStronglyMeasurable (fun x ↦ A x j) (volume.restrict (ball 0 R)) :=
          (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
            hA_meas.restrict
        have hu_m : AEStronglyMeasurable u (volume.restrict (ball 0 R)) :=
          hu.continuous.aestronglyMeasurable
        exact (((hfd.const_mul (-Complex.I * (h : ℂ))).sub
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hAA.const_mul μ)).mul hu_m)).add
          (((Complex.continuous_ofReal.comp_aestronglyMeasurable hAf).const_mul
            (Complex.I * (h : ℂ))).mul hu_m)).congr
          (Eventually.of_forall fun x ↦ by simp [shiftedMagMomentum_apply, magMomentum_apply])
      have hsm_meas : AEStronglyMeasurable (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2)
          (volume.restrict (ball 0 R)) := by
        have heq : shiftedMagMomentum h μ A f u = fun x ↦ ∑ j : Fin d,
            shiftedMagMomentum h μ A f u x j • EuclideanSpace.single j (1 : ℂ) :=
          funext fun x ↦ by ext k; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
        rw [heq]
        exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (hcoord j).smul aestronglyMeasurable_const).norm.pow 2
      refine ((hm_on.fun_add (hff_on.const_mul (h ^ 2))).fun_sub
        (hfg_on.const_mul (h ^ 2))).congr_fun
        (fun x _ ↦ by linear_combination -(pointwise_lavine_ocarroll_L2 h μ A f hu x))
        measurableSet_ball
    have hext {g : Euc d → ℝ} (hg : IntegrableOn g (ball 0 R) volume)
        (hout : ∀ x ∉ ball (0 : Euc d) R, g x = 0) : Integrable g volume :=
      (integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff.mpr
        fun x hx ↦ by_contra fun hn ↦ hx (hout x hn))).mp hg
    have hs_int := hext hsm_on fun x hx ↦ by
      obtain ⟨hu0, hfd0, -⟩ := hzero_out x hx
      rw [shiftedMagMomentum_apply, EuclideanSpace.norm_sq_eq]; simp [magMomentum_apply, hu0, hfd0]
    have hm_int := hext hm_on fun x hx ↦ by
      obtain ⟨hu0, hfd0, -⟩ := hzero_out x hx; rw [norm_sq_magMomentum]; simp [hu0, hfd0]
    have hff_int := hext hff_on fun x hx ↦ by simp [(hzero_out x hx).1]
    have hfg_int := hext hfg_on fun x hx ↦ by simp [(hzero_out x hx).2.2]
    refine ⟨hs_int, hm_int, hff_int, hfg_int, ?_⟩
    have hid_int := integral_congr_ae (μ := volume) (Eventually.of_forall fun x ↦
      pointwise_lavine_ocarroll_L2 h μ A f hu x)
    rw [integral_add hs_int (hfg_int.const_mul _), integral_add hm_int (hff_int.const_mul _),
      integral_const_mul, integral_const_mul] at hid_int
    linarith

/-- **Lavine--O'Carroll identity on $\mathbb{R}^d$ (Eq. (10), lines 292–297)**: for locally
square-integrable real vector fields $A, f \in L^2_{\mathrm{loc}}(\mathbb{R}^d; \mathbb{R}^d)$
and compactly supported smooth wavefunctions $u \in C^\infty_c(\mathbb{R}^d; \mathbb{C})$,
$\int_{\mathbb{R}^d} \|(h D_x - \mu A + i h f) u\|^2 = \int_{\mathbb{R}^d} \|(h D_x - \mu A) u\|^2
+ h^2 \bigl(\langle \nabla \cdot f, |u|^2 \rangle + \int_{\mathbb{R}^d} |f|^2 |u|^2\bigr)$,
where $\nabla \cdot f = \mathrm{distDivergence}\,f \in \mathcal{D}'(\mathbb{R}^d)$ is the
distributional divergence of $f$. -/
theorem lavine_ocarroll_eq6 {d : ℕ} (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_meas : AEStronglyMeasurable A volume)
    (hA_loc : LocallyIntegrable (fun x ↦ ‖A x‖ ^ 2) volume)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc : LocallyIntegrable (fun x ↦ ‖f x‖ ^ 2) volume)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    Integrable (fun x ↦ ‖shiftedMagMomentum h μ A f u x‖ ^ 2) volume ∧
    Integrable (fun x ↦ ‖magMomentum h μ A u x‖ ^ 2) volume ∧
    Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖u x‖ ^ 2) volume ∧
    ∫ x, ‖shiftedMagMomentum h μ A f u x‖ ^ 2 =
      (∫ x, ‖magMomentum h μ A u x‖ ^ 2) +
        h ^ 2 * (distDivergence f (normSqTestFunction u hu hu_cs) +
          ∫ x, ‖f x‖ ^ 2 * ‖u x‖ ^ 2) := by
  obtain ⟨hs, hm, hff, _, hid⟩ := lavine_ocarroll_eq6_c1 h μ hA_meas hA_loc hf_meas hf_loc
    (hu.of_le (mod_cast le_top)) hu_cs
  refine ⟨hs, hm, hff, ?_⟩
  have hcoe : (normSqTestFunction u hu hu_cs : Euc d → ℝ) = fun y ↦ ‖u y‖ ^ 2 :=
    funext fun y ↦ normSqTestFunction_apply u hu hu_cs y
  rw [distDivergence_apply_of_locallyIntegrable
    (locallyIntegrable_of_sq_locallyIntegrable hf_meas hf_loc), hcoe]
  exact hid

/-- **Weak-divergence form of the Lavine--O'Carroll identity (Eq. (10))**: when
`distDivergence f = Distribution.ofFun ⊤ g volume ⊤` for some $g \in L^1_{\mathrm{loc}}$, the
distribution pairing reduces to $\int_{\mathbb{R}^d} (g + |f|^2) |u|^2 \, dx$. -/
theorem lavine_ocarroll_eq6_of_weakDiv {d : ℕ} (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_meas : AEStronglyMeasurable A volume)
    (hA_loc : LocallyIntegrable (fun x ↦ ‖A x‖ ^ 2) volume)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_loc : LocallyIntegrable (fun x ↦ ‖f x‖ ^ 2) volume)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_loc : LocallyIntegrable g volume)
    (hg_div : distDivergence f = Distribution.ofFun ⊤ g volume ⊤)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    Integrable (fun x ↦ (g x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2) volume ∧
    ∫ x, ‖shiftedMagMomentum h μ A f u x‖ ^ 2 =
      (∫ x, ‖magMomentum h μ A u x‖ ^ 2) +
        h ^ 2 * ∫ x, (g x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2 := by
  obtain ⟨_, _, hff, hid⟩ := lavine_ocarroll_eq6 h μ hA_meas hA_loc hf_meas hf_loc hu hu_cs
  have hgu : Integrable (fun x ↦ g x * ‖u x‖ ^ 2) volume :=
    ((normSqTestFunction u hu hu_cs).integrable_smul (hg_loc.locallyIntegrableOn _)).congr
      (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
  refine ⟨(hgu.add hff).congr (Eventually.of_forall fun x ↦ by dsimp; ring), ?_⟩
  have hpair : distDivergence f (normSqTestFunction u hu hu_cs) = ∫ x, g x * ‖u x‖ ^ 2 := by
    rw [hg_div, Distribution.ofFun_apply (hg_loc.locallyIntegrableOn _)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
  rw [hpair, ← integral_add hgu hff] at hid
  exact hid.trans (by
    congr 2; exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp; ring))

/-- Classical $C^1$-drift specialization of `lavine_ocarroll_eq6`: when $f \in C^1(\mathbb{R}^d)$,
`distDivergence f` agrees with `fderivDivergence f`. -/
theorem lavine_ocarroll_eq6_of_contDiff {d : ℕ} (h μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_meas : AEStronglyMeasurable A volume)
    (hA_loc : LocallyIntegrable (fun x ↦ ‖A x‖ ^ 2) volume)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) :
    Integrable (fun x ↦ (fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2) volume ∧
    ∫ x, ‖shiftedMagMomentum h μ A f u x‖ ^ 2 =
      (∫ x, ‖magMomentum h μ A u x‖ ^ 2) +
        h ^ 2 * ∫ x, (fderivDivergence f x + ‖f x‖ ^ 2) * ‖u x‖ ^ 2 :=
  lavine_ocarroll_eq6_of_weakDiv h μ hA_meas hA_loc hf.continuous.aestronglyMeasurable
    (hf.continuous.norm.pow 2).locallyIntegrable
    (continuousOn_univ.mp
      (continuousOn_fderivDivergence isOpen_univ hf.contDiffOn)).locallyIntegrable
    (distDivergence_eq_ofFun_of_contDiff hf) hu hu_cs

end LavineOCarroll

/-! ### 2. Logarithmic-Derivative Potential Identity -/

section LogDerivative

/-- On an open set $U$ where a $C^2$ real function $u_0$ is nonvanishing, the logarithmic
gradient $f = \nabla u_0 / u_0$ is $C^1$ on $U$. -/
theorem contDiffOn_logDeriv {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiffOn ℝ 2 u₀ U) (hu₀_ne : ∀ x ∈ U, u₀ x ≠ 0) :
    ContDiffOn ℝ 1 (fun x ↦ (u₀ x)⁻¹ • gradient u₀ x) U := by
  have hinv : ContDiffOn ℝ 1 (fun x ↦ (u₀ x)⁻¹) U := (hu₀.of_le (by norm_num)).inv hu₀_ne
  have hgrad : ContDiffOn ℝ 1 (gradient u₀) U := by
    rw [IsOpen.contDiffOn_iff hU]; intro x hx
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.contDiffAt.comp x
      ((hu₀.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))
  exact hinv.smul hgrad

/-- **Logarithmic-derivative identity** (lines 301–304): for a nonvanishing $C^2$ real
solution $u_0$ of $(-h^2\Delta + V) u_0 = \lambda_0 u_0$ at $x \in U$, the vector field
$f = \nabla u_0 / u_0$ satisfies $h^2 (\mathrm{div}\,f(x) + |f(x)|^2) = V(x) - \lambda_0$. -/
theorem logDeriv_potential_identity {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (h lam₀ : ℝ) {V u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiffOn ℝ 2 u₀ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hu₀_ne : u₀ x ≠ 0)
    (heig : magSchrodingerOp h 0 0 V (fun y ↦ (u₀ y : ℂ)) x = (lam₀ : ℂ) * (u₀ x : ℂ)) :
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ (u₀ y)⁻¹ • gradient u₀ y
    h ^ 2 * (fderivDivergence f x + ‖f x‖ ^ 2) = V x - lam₀ := by
  intro f
  have hux : ContDiffAt ℝ 2 u₀ x := hu₀.contDiffAt (hU.mem_nhds hx)
  have huc : ContDiffAt ℝ 2 (fun y : Euc d ↦ (u₀ y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hux
  rw [magSchrodingerOp_zero_A h 0 V huc] at heig
  have hfd_re : ∀ (j : Fin d), ∀ y ∈ U,
      fderiv ℝ (fun z ↦ (u₀ z : ℂ)) y (EuclideanSpace.single j 1) =
        ((fderiv ℝ u₀ y (EuclideanSpace.single j 1) : ℝ) : ℂ) := fun j y hy ↦ by
    have hdu : DifferentiableAt ℝ u₀ y :=
      (hu₀.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have hcd : HasFDerivAt (fun z ↦ (u₀ z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ u₀ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y hdu.hasFDerivAt
    rw [hcd.fderiv]; rfl
  have hlap : complexLaplacian (fun y : Euc d ↦ (u₀ y : ℂ)) x =
      ((∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) : ℝ) : ℂ) := by
    rw [complexLaplacian_eq_sum_fderiv huc, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun y ↦ fderiv ℝ (fun z ↦ (u₀ z : ℂ)) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ ((fderiv ℝ u₀ y (EuclideanSpace.single j 1) : ℝ) : ℂ) :=
      eventually_of_mem (hU.mem_nhds hx) (hfd_re j)
    have hdj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single j 1)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffAt x
        (hux.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hcd : HasFDerivAt (fun y ↦ ((fderiv ℝ u₀ y (EuclideanSpace.single j 1) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp
          (fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single j 1)) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hdj.hasFDerivAt
    rw [heq.fderiv_eq, hcd.fderiv]; rfl
  rw [hlap, ← Complex.ofReal_pow] at heig
  have heig_re := congrArg Complex.re heig
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at heig_re
  have hdiv : fderivDivergence f x =
      (u₀ x)⁻¹ * (∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1)) - ‖f x‖ ^ 2 := by
    have hinv_fd : HasFDerivAt (fun y ↦ (u₀ y)⁻¹)
        ((-(u₀ x)⁻¹ ^ 2) • fderiv ℝ u₀ x) x :=
      ((hasDerivAt_inv hu₀_ne).comp_hasFDerivAt x
        (hux.differentiableAt (by norm_num)).hasFDerivAt).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul]; field_simp [hu₀_ne])
    have hterm (j : Fin d) : fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) =
        (u₀ x)⁻¹ * fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1) -
        ((u₀ x)⁻¹ * fderiv ℝ u₀ x (EuclideanSpace.single j 1)) ^ 2 := by
      have hfd_j : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.single j 1)) x :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffAt
          x (hux.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
      have hfeq : (fun y ↦ f y j) = fun y ↦ (u₀ y)⁻¹ * fderiv ℝ u₀ y (EuclideanSpace.single j 1) :=
        funext fun y ↦ by
          simp only [f, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv_single]
      rw [hfeq, (hinv_fd.fun_mul hfd_j.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hfn : ‖f x‖ ^ 2 = ∑ j : Fin d,
        ((u₀ x)⁻¹ * fderiv ℝ u₀ x (EuclideanSpace.single j 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [f, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv_single,
          Real.norm_eq_abs, sq_abs]
    rw [fderivDivergence_apply, hfn]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdiv, sub_add_cancel]
  have hmul : h ^ 2 * ((u₀ x)⁻¹ * (∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u₀ y
      (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1))) =
      (u₀ x)⁻¹ * (h ^ 2 * ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u₀ y
        (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1)) := by ring
  rw [hmul, show h ^ 2 * ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u₀ y
      (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) = (V x - lam₀) * u₀ x by
    linarith]
  field_simp [hu₀_ne]

end LogDerivative

/-! ### 3. Complex-Phase Invariance and Repaired Weighted Lavine--O'Carroll Identity -/

section WeightedLavineOCarroll

private lemma pointwise_complex_phase_cancel_coord (h μ eR r i a : ℝ) (u du : ℂ) :
    ‖eR * ((-Complex.I * (h : ℂ)) * du - Complex.I * (r : ℂ) * u +
        ((i - μ * a : ℝ) : ℂ) * u)‖ ^ 2 +
      eR ^ 2 * (-(i ^ 2) + 2 * μ * (i * a)) * ‖u‖ ^ 2 -
      h * (eR ^ 2 * (i * (2 * (du * starRingEnd ℂ u).im))) =
    ‖eR * ((-Complex.I * (h : ℂ)) * du - Complex.I * (r : ℂ) * u -
        ((μ * a : ℝ) : ℂ) * u)‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma pointwise_complex_phase_cancel {d : ℕ} {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : Euc d → Euc d} {V Φ_R Φ_I : Euc d → ℝ} {u : Euc d → ℂ} {x : Euc d}
    (hΦR : DifferentiableAt ℝ Φ_R x) (hΦI : DifferentiableAt ℝ Φ_I x)
    (hu : DifferentiableAt ℝ u x) :
    ‖magMomentum h μ A
        (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2 +
      Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2 -
      h * (Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ) =
    ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u y) x‖ ^ 2 +
      Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) * ‖u x‖ ^ 2 := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  let ΦC : Euc d → ℂ := fun y ↦ ((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)
  have hΦC_fd : HasFDerivAt ΦC ((1 / (h : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ Φ_R x) +
      Complex.I • Complex.ofRealCLM.comp (fderiv ℝ Φ_I x))) x := by
    rw [show ΦC = fun y ↦ (1 / (h : ℂ)) * ((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) by
      ext y; simp [ΦC, div_eq_mul_inv, mul_comm]]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp x hΦR.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hΦI.hasFDerivAt).const_mul Complex.I)).const_mul _
  have hprodC : HasFDerivAt (fun y ↦ Complex.exp (ΦC y) * u y) _ x :=
    ((Complex.hasDerivAt_exp (ΦC x)).comp_hasFDerivAt x hΦC_fd).fun_mul hu.hasFDerivAt
  have hΦR_fd : HasFDerivAt (fun y ↦ Real.exp (Φ_R y / h))
      ((Real.exp (Φ_R x / h) / h) • fderiv ℝ Φ_R x) x := by
    have hl : HasFDerivAt (fun y ↦ Φ_R y / h) ((1 / h) • fderiv ℝ Φ_R x) x := by
      rw [show (fun y ↦ Φ_R y / h) = fun y ↦ (1 / h) * Φ_R y by ext y; ring]
      exact hΦR.hasFDerivAt.const_mul (1 / h)
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt x hl |>.congr_fderiv (by
      ext v; simp only [smul_apply, smul_eq_mul]; ring)
  have hprodR : HasFDerivAt (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u y) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hΦR_fd).fun_mul hu.hasFDerivAt
  have hre : (ΦC x).re = Φ_R x / h := by
    rw [show ΦC x = ((Φ_R x / h : ℝ) : ℂ) + Complex.I * ((Φ_I x / h : ℝ) : ℂ) by
      simp only [ΦC, Complex.ofReal_div]; ring]; simp
  have hexp_sq : ‖Complex.exp (ΦC x)‖ ^ 2 = Real.exp (2 * Φ_R x / h) := by
    rw [Complex.norm_exp, hre, ← Real.exp_nat_mul]; congr 1; ring
  have hexp_R2 : Real.exp (Φ_R x / h) ^ 2 = Real.exp (2 * Φ_R x / h) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hmm_C : ‖magMomentum h μ A (fun y ↦ Complex.exp (ΦC y) * u y) x‖ ^ 2 =
      ∑ j : Fin d, ‖Real.exp (Φ_R x / h) * ((-Complex.I * (h : ℂ)) *
        fderiv ℝ u x (EuclideanSpace.single j 1) - Complex.I * (gradient Φ_R x j : ℂ) * u x +
        ((gradient Φ_I x j - μ * A x j : ℝ) : ℂ) * u x)‖ ^ 2 := by
    rw [norm_sq_magMomentum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦ Complex.exp (ΦC y) * u y) x
        (EuclideanSpace.single j 1) - ((μ * A x j : ℝ) : ℂ) * (Complex.exp (ΦC x) * u x) =
        Complex.exp (ΦC x) * ((-Complex.I * (h : ℂ)) * fderiv ℝ u x (EuclideanSpace.single j 1) -
          Complex.I * (gradient Φ_R x j : ℂ) * u x +
          ((gradient Φ_I x j - μ * A x j : ℝ) : ℂ) * u x) := by
      rw [hprodC.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        gradient_apply_eq_fderiv_single Φ_R x j, gradient_apply_eq_fderiv_single Φ_I x j]
      push_cast; field_simp [hc]
      linear_combination -(u x * ↑(fderiv ℝ Φ_I x (EuclideanSpace.single j 1))) * Complex.I_sq
    rw [hterm, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp, hre]
  have hmm_R : ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u y) x‖ ^ 2 =
      ∑ j : Fin d, ‖Real.exp (Φ_R x / h) * ((-Complex.I * (h : ℂ)) *
        fderiv ℝ u x (EuclideanSpace.single j 1) - Complex.I * (gradient Φ_R x j : ℂ) * u x -
        ((μ * A x j : ℝ) : ℂ) * u x)‖ ^ 2 := by
    rw [norm_sq_magMomentum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (-Complex.I * (h : ℂ)) *
          fderiv ℝ (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u y) x (EuclideanSpace.single j 1) -
        ((μ * A x j : ℝ) : ℂ) * ((Real.exp (Φ_R x / h) : ℂ) * u x) =
        Real.exp (Φ_R x / h) * ((-Complex.I * (h : ℂ)) *
          fderiv ℝ u x (EuclideanSpace.single j 1) - Complex.I * (gradient Φ_R x j : ℂ) * u x -
          ((μ * A x j : ℝ) : ℂ) * u x) := by
      rw [hprodR.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        gradient_apply_eq_fderiv_single Φ_R x j]
      push_cast; field_simp [hh]; ring
    rw [hterm]
  rw [hmm_C, hmm_R, real_inner_comm (A x) (gradient Φ_I x), PiLp.inner_apply, PiLp.inner_apply,
    EuclideanSpace.norm_sq_eq (gradient Φ_I x)]
  simp only [quantumCurrent_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
    pointwise_complex_phase_cancel_coord h μ (Real.exp (Φ_R x / h)) (gradient Φ_R x j)
      (gradient Φ_I x j) (A x j) (u x) (fderiv ℝ u x (EuclideanSpace.single j 1))
  simp only [hexp_R2, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, mul_add, mul_sub, mul_neg, add_mul, sub_mul, neg_mul]
    at hsum ⊢
  linear_combination hsum

/-- **Complex-phase invariance of Proposition 1**: for any Lipschitz imaginary weight $\Phi_I$ on
$\overline{\Omega}$, the entire $\Phi_I$-contribution on the LHS of `agmon_identity_prop1`
cancels pointwise a.e. on $\Omega$ and identically after integration, reducing to the real-weight
formula `agmon_identity_cor2` without $\Phi_I$. -/
theorem weighted_lavine_ocarroll_complex_invariance {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U)
    {K_R K_I : ℝ≥0} {Φ_R Φ_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) (hΦI : LipschitzOnWith K_I Φ_I (closure Ω))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiffOn ℝ 2 u U) :
    (∀ᵐ x ∂(volume.restrict Ω),
      ‖magMomentum h μ A
        (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2 +
      Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
        2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2 -
      h * (Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ) =
      ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u y) x‖ ^ 2 +
      Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) * ‖u x‖ ^ 2) ∧
    (∫ x in Ω, ‖magMomentum h μ A
        (fun y ↦ Complex.exp (((Φ_R y : ℂ) + Complex.I * (Φ_I y : ℂ)) / (h : ℂ)) * u y) x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
        (V x - ‖gradient Φ_R x‖ ^ 2 - ‖gradient Φ_I x‖ ^ 2 +
          2 * μ * ⟪gradient Φ_I x, A x⟫_ℝ) * ‖u x‖ ^ 2) -
      h * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ⟪quantumCurrent u x, gradient Φ_I x⟫_ℝ =
      (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u y) x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) * ‖u x‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ΦR_ext, hΦR_ext, hΦR_eq⟩ := hΦR.extend_real
    obtain ⟨ΦI_ext, hΦI_ext, hΦI_eq⟩ := hΦI.extend_real
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet,
      ae_restrict_of_ae hΦR_ext.ae_differentiableAt,
      ae_restrict_of_ae hΦI_ext.ae_differentiableAt] with x hxΩ hxR hxI
    exact pointwise_complex_phase_cancel hh μ
      (hxR.congr_of_eventuallyEq (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun _ hy ↦
        hΦR_eq (subset_closure hy)))
      (hxI.congr_of_eventuallyEq (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun _ hy ↦
        hΦI_eq (subset_closure hy)))
      ((hu.contDiffAt (hU.mem_nhds (hΩU (subset_closure hxΩ)))).differentiableAt (by norm_num))
  · have h1 := agmon_identity_prop1 hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV hΦR hΦI hu
    have h2 := agmon_identity_cor2 hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV hΦR hu
    linarith

private lemma pointwise_weighted_lavine_ocarroll_coord {h : ℝ} (hh : h ≠ 0)
    (μ eR u0 r a fj : ℝ) (v dv : ℂ) :
    ‖(-Complex.I * (h : ℂ)) * (eR * ((r / h) * (u0 * v) + (u0 * fj * v + u0 * dv))) -
        ((μ * a : ℝ) : ℂ) * (eR * (u0 * v))‖ ^ 2 -
      h ^ 2 * (fj * (2 * r / h * eR ^ 2 * u0 ^ 2 * ‖v‖ ^ 2 +
        eR ^ 2 * (2 * ((u0 * fj * v + u0 * dv) * starRingEnd ℂ (u0 * v)).re))) +
      h ^ 2 * eR ^ 2 * u0 ^ 2 * fj ^ 2 * ‖v‖ ^ 2 =
    eR ^ 2 * u0 ^ 2 * (‖(h : ℂ) * dv + (r : ℂ) * v‖ ^ 2 + μ ^ 2 * a ^ 2 * ‖v‖ ^ 2 -
      h * μ * a * (2 * (dv * starRingEnd ℂ v).im)) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have h1 : (-Complex.I * (h : ℂ)) * (eR * ((r / h) * (u0 * v) + (u0 * fj * v + u0 * dv))) -
      ((μ * a : ℝ) : ℂ) * (eR * (u0 * v)) =
      (eR : ℂ) * (u0 : ℂ) * (-Complex.I * (r : ℂ) * v -
        Complex.I * (h : ℂ) * ((fj : ℂ) * v + dv) - ((μ * a : ℝ) : ℂ) * v) := by
    push_cast; field_simp [hc]; ring
  rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  field_simp [hh]; ring

private lemma pointwise_weighted_lavine_ocarroll_identity {d : ℕ} {h : ℝ} (hh : h ≠ 0) (μ : ℝ)
    {U : Set (Euc d)} (hU : IsOpen U) {A : Euc d → Euc d} {V : Euc d → ℝ} {lam₀ : ℝ}
    {u₀ : Euc d → ℝ} (hu₀ : ContDiffOn ℝ 2 u₀ U) (hu₀_ne : ∀ y ∈ U, u₀ y ≠ 0)
    {v u_A : Euc d → ℂ} (hv : ContDiffOn ℝ 2 v U) (huA_eq : ∀ y ∈ U, u_A y = (u₀ y : ℂ) * v y)
    {Φ_R : Euc d → ℝ} {x : Euc d} (hx : x ∈ U) (hΦR : DifferentiableAt ℝ Φ_R x)
    (hu₀_eig : magSchrodingerOp h 0 0 V (fun y ↦ (u₀ y : ℂ)) x = (lam₀ : ℂ) * (u₀ x : ℂ)) :
    let ψ : Euc d → ℝ := fun y ↦ Real.exp (2 * Φ_R y / h) * ‖u_A y‖ ^ 2
    let f : Euc d → Euc d := fun y ↦ (u₀ y)⁻¹ • gradient u₀ y
    ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) x‖ ^ 2 +
      Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) * ‖u_A x‖ ^ 2 -
      h ^ 2 * (⟪gradient ψ x, f x⟫_ℝ + ψ x * fderivDivergence f x) =
    Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
      (∑ j : Fin d, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
        (gradient Φ_R x j : ℂ) * v x‖ ^ 2) +
      Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (-‖gradient Φ_R x‖ ^ 2 + μ ^ 2 * ‖A x‖ ^ 2 + lam₀) * ‖v x‖ ^ 2 -
      h * μ * (Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ⟪quantumCurrent v x, A x⟫_ℝ) := by
  intro ψ f
  have hu₀x := hu₀.contDiffAt (hU.mem_nhds hx)
  have hvx := hv.contDiffAt (hU.mem_nhds hx)
  have hu₀d := hu₀x.differentiableAt (by norm_num)
  have hvd := hvx.differentiableAt (by norm_num)
  have huA_ev : u_A =ᶠ[𝓝 x] fun y ↦ (u₀ y : ℂ) * v y :=
    eventually_of_mem (hU.mem_nhds hx) huA_eq
  have huA_at : u_A x = (u₀ x : ℂ) * v x := huA_eq x hx
  have huAd : DifferentiableAt ℝ u_A x :=
    ((Complex.ofRealCLM.differentiableAt.comp x hu₀d).mul hvd).congr_of_eventuallyEq huA_ev
  have huA_fd : fderiv ℝ u_A x =
      fderiv ℝ (fun y ↦ (u₀ y : ℂ) * v y) x := huA_ev.fderiv_eq
  have heR_fd : HasFDerivAt (fun y ↦ Real.exp (Φ_R y / h))
      ((Real.exp (Φ_R x / h) / h) • fderiv ℝ Φ_R x) x := by
    have hl : HasFDerivAt (fun y ↦ Φ_R y / h) ((1 / h) • fderiv ℝ Φ_R x) x := by
      rw [show (fun y ↦ Φ_R y / h) = fun y ↦ (1 / h) * Φ_R y by ext y; ring]
      exact hΦR.hasFDerivAt.const_mul (1 / h)
    exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hl).congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul]; ring)
  have he2_fd : HasFDerivAt (fun y ↦ Real.exp (2 * Φ_R y / h))
      ((2 / h * Real.exp (2 * Φ_R x / h)) • fderiv ℝ Φ_R x) x := by
    have hl : HasFDerivAt (fun y ↦ 2 * Φ_R y / h) ((2 / h) • fderiv ℝ Φ_R x) x := by
      rw [show (fun y ↦ 2 * Φ_R y / h) = fun y ↦ (2 / h) * Φ_R y by ext y; ring]
      exact hΦR.hasFDerivAt.const_mul (2 / h)
    exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hl).congr_fderiv
      (by ext z; simp only [smul_apply, smul_eq_mul]; ring)
  have hprod_mm : HasFDerivAt (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x heR_fd).fun_mul huAd.hasFDerivAt
  have hnsq_fd : HasFDerivAt (fun y : Euc d ↦ ‖u_A y‖ ^ 2)
      ((2 * (u_A x).re) • (Complex.reCLM.comp (fderiv ℝ u_A x)) +
        (2 * (u_A x).im) • (Complex.imCLM.comp (fderiv ℝ u_A x))) x := by
    rw [show (fun y : Euc d ↦ ‖u_A y‖ ^ 2) = fun y ↦ (u_A y).re ^ 2 + (u_A y).im ^ 2 from
      funext fun y ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (((Complex.reCLM.hasFDerivAt.comp x huAd.hasFDerivAt).pow 2).fun_add
      ((Complex.imCLM.hasFDerivAt.comp x huAd.hasFDerivAt).pow 2)).congr_fderiv (by ext z; simp)
  have hψ_fd : HasFDerivAt ψ _ x := he2_fd.fun_mul hnsq_fd
  have hprod_uv : HasFDerivAt (fun y ↦ (u₀ y : ℂ) * v y) _ x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hu₀d.hasFDerivAt).fun_mul hvd.hasFDerivAt
  have huA_j (j : Fin d) : fderiv ℝ u_A x (EuclideanSpace.single j 1) =
      (u₀ x : ℂ) * (f x j : ℂ) * v x + (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) := by
    rw [huA_fd, hprod_uv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, f, PiLp.smul_apply, gradient_apply_eq_fderiv_single]
    have hu0 : (u₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hu₀_ne x hx)
    push_cast; field_simp [hu0]; ring
  have hlog := logDeriv_potential_identity hU h lam₀ hu₀ hx (hu₀_ne x hx) hu₀_eig
  dsimp only at hlog
  have hexp_R2 : Real.exp (Φ_R x / h) ^ 2 = Real.exp (2 * Φ_R x / h) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have huA_norm : ‖u_A x‖ ^ 2 = u₀ x ^ 2 * ‖v x‖ ^ 2 := by
    rw [huA_at, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hgradψ : ⟪gradient ψ x, f x⟫_ℝ = ∑ j : Fin d, f x j * (2 * gradient Φ_R x j / h *
      Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖v x‖ ^ 2 + Real.exp (2 * Φ_R x / h) *
        (2 * (((u₀ x : ℂ) * (f x j : ℂ) * v x +
          (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)) *
            starRingEnd ℂ ((u₀ x : ℂ) * v x)).re)) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, gradient_apply_eq_fderiv_single ψ x j, hψ_fd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, gradient_apply_eq_fderiv_single Φ_R x j, huA_j j, huA_at]
    congr 1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, map_mul,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hψdiv : ψ x * fderivDivergence f x = Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
      (fderivDivergence f x * ‖v x‖ ^ 2) := by
    dsimp only [ψ]; rw [huA_norm]; ring
  have hmm_eq : ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) x‖ ^ 2 =
      ∑ j : Fin d, ‖(-Complex.I * (h : ℂ)) * (Real.exp (Φ_R x / h) * ((gradient Φ_R x j / h) *
        ((u₀ x : ℂ) * v x) + ((u₀ x : ℂ) * (f x j : ℂ) * v x +
          (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)))) -
        ((μ * A x j : ℝ) : ℂ) * (Real.exp (Φ_R x / h) * ((u₀ x : ℂ) * v x))‖ ^ 2 := by
    rw [norm_sq_magMomentum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hprod_mm.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      gradient_apply_eq_fderiv_single Φ_R x j, huA_j j, huA_at]
    congr 2; push_cast; ring
  have hcur : ⟪quantumCurrent v x, A x⟫_ℝ = ∑ j : Fin d,
      A x j * (2 * (fderiv ℝ v x (EuclideanSpace.single j 1) * starRingEnd ℂ (v x)).im) := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [quantumCurrent_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  have hfn_sum : h ^ 2 * Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖f x‖ ^ 2 * ‖v x‖ ^ 2 =
      ∑ j : Fin d, h ^ 2 * Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * f x j ^ 2 * ‖v x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsum_id : (∑ j : Fin d, ‖(-Complex.I * (h : ℂ)) * (Real.exp (Φ_R x / h) *
        ((gradient Φ_R x j / h) * ((u₀ x : ℂ) * v x) + ((u₀ x : ℂ) * (f x j : ℂ) * v x +
          (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)))) -
        ((μ * A x j : ℝ) : ℂ) * (Real.exp (Φ_R x / h) * ((u₀ x : ℂ) * v x))‖ ^ 2) -
      h ^ 2 * (∑ j : Fin d, f x j * (2 * gradient Φ_R x j / h *
        Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖v x‖ ^ 2 + Real.exp (2 * Φ_R x / h) *
          (2 * (((u₀ x : ℂ) * (f x j : ℂ) * v x +
            (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)) *
              starRingEnd ℂ ((u₀ x : ℂ) * v x)).re))) +
      (∑ j : Fin d, h ^ 2 * Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * f x j ^ 2 * ‖v x‖ ^ 2) =
      Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * (∑ j : Fin d,
        ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
          (gradient Φ_R x j : ℂ) * v x‖ ^ 2) +
        Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * (μ ^ 2 * ‖A x‖ ^ 2) * ‖v x‖ ^ 2 -
        h * μ * (Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ∑ j : Fin d, A x j *
          (2 * (fderiv ℝ v x (EuclideanSpace.single j 1) * starRingEnd ℂ (v x)).im)) := by
    have hpt (j : Fin d) :
        ‖(-Complex.I * (h : ℂ)) * (Real.exp (Φ_R x / h) *
            ((gradient Φ_R x j / h) * ((u₀ x : ℂ) * v x) + ((u₀ x : ℂ) * (f x j : ℂ) * v x +
              (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)))) -
            ((μ * A x j : ℝ) : ℂ) * (Real.exp (Φ_R x / h) * ((u₀ x : ℂ) * v x))‖ ^ 2 -
          h ^ 2 * (f x j * (2 * gradient Φ_R x j / h * Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
              ‖v x‖ ^ 2 + Real.exp (2 * Φ_R x / h) *
              (2 * (((u₀ x : ℂ) * (f x j : ℂ) * v x +
                (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)) *
                  starRingEnd ℂ ((u₀ x : ℂ) * v x)).re))) +
          h ^ 2 * Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * f x j ^ 2 * ‖v x‖ ^ 2 =
        Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
          ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
            (gradient Φ_R x j : ℂ) * v x‖ ^ 2 +
          Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * (μ ^ 2 * A x j ^ 2 * ‖v x‖ ^ 2) -
          Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * (h * μ * A x j *
            (2 * (fderiv ℝ v x (EuclideanSpace.single j 1) * starRingEnd ℂ (v x)).im)) := by
      have hc := pointwise_weighted_lavine_ocarroll_coord hh μ
        (Real.exp (Φ_R x / h)) (u₀ x) (gradient Φ_R x j) (A x j) (f x j) (v x)
        (fderiv ℝ v x (EuclideanSpace.single j 1))
      rw [hexp_R2] at hc; conv_rhs at hc => rw [mul_sub, mul_add]
      exact hc
    have hA2_sum : ∑ j : Fin d, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (μ ^ 2 * A x j ^ 2 * ‖v x‖ ^ 2) =
        Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * (μ ^ 2 * ‖A x‖ ^ 2) * ‖v x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (A x)]
      simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcur_sum : ∑ j : Fin d, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (h * μ * A x j * (2 * (fderiv ℝ v x (EuclideanSpace.single j 1) *
          starRingEnd ℂ (v x)).im)) =
        h * μ * (Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ∑ j : Fin d, A x j *
          (2 * (fderiv ℝ v x (EuclideanSpace.single j 1) * starRingEnd ℂ (v x)).im)) := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hT2_sum : ∑ j : Fin d, h ^ 2 * (f x j * (2 * gradient Φ_R x j / h *
        Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖v x‖ ^ 2 + Real.exp (2 * Φ_R x / h) *
          (2 * (((u₀ x : ℂ) * (f x j : ℂ) * v x +
            (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)) *
              starRingEnd ℂ ((u₀ x : ℂ) * v x)).re))) =
        h ^ 2 * ∑ j : Fin d, f x j * (2 * gradient Φ_R x j / h *
          Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖v x‖ ^ 2 + Real.exp (2 * Φ_R x / h) *
            (2 * (((u₀ x : ℂ) * (f x j : ℂ) * v x +
              (u₀ x : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)) *
                starRingEnd ℂ ((u₀ x : ℂ) * v x)).re)) :=
      (Finset.mul_sum _ _ _).symm
    have hT4_sum : ∑ j : Fin d, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
          (gradient Φ_R x j : ℂ) * v x‖ ^ 2 =
        Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ∑ j : Fin d,
          ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
            (gradient Φ_R x j : ℂ) * v x‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have hpt_sum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hpt j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hpt_sum
    rw [hT2_sum, hT4_sum, hA2_sum, hcur_sum] at hpt_sum
    exact hpt_sum
  rw [hmm_eq, hgradψ, hψdiv, hcur, huA_norm]
  have hpot_id : h ^ 2 * fderivDivergence f x = V x - lam₀ - h ^ 2 * ‖f x‖ ^ 2 := by linarith
  linear_combination hsum_id + hfn_sum -
    Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖v x‖ ^ 2 * hpot_id

/-- **Repaired weighted Lavine--O'Carroll identity (repair of Proposition 3, Eq. `(11)`, lines
312–322)**: on a bounded open Gauss--Green domain $(\Omega, D)$ with $\overline{\Omega} \subseteq
U$, if $u_0 > 0$ (nonvanishing real $C^2$ function on $U$) solves $(-h^2 \Delta + V) u_0 =
\lambda_0 u_0$ on $\Omega$, $u_A = u_0 v$ with $v \in C^2(U; \mathbb{C})$ solves $P_A u_A =
\lambda_A u_A$ on $\Omega$, $f = \nabla u_0 / u_0$, and $\Phi_R$ is Lipschitz on
$\overline{\Omega}$, then
$$\int_\Omega e^{2\Phi_R/h} u_0^2 \|(h\nabla + \nabla\Phi_R) v\|^2 +
\int_\Omega e^{2\Phi_R/h} u_0^2 (-|\nabla\Phi_R|^2 + \mu^2 |A|^2 - \lambda_A + \lambda_0) |v|^2 -
h\mu \int_\Omega e^{2\Phi_R/h} u_0^2 \langle J_v, A \rangle =
h^2 \mathrm{Re}\int_{\partial\Omega} e^{2\Phi_R/h} \overline{u_A} \partial_\nu u_A -
h^2 \int_{\partial\Omega} e^{2\Phi_R/h} |u_A|^2 \langle f, \nu \rangle.$$
In particular, $\mu^2$ and $\mu$ are restored, the boundary weight is $e^{2\Phi_R/h}$, and by
`weighted_lavine_ocarroll_complex_invariance` every $\Phi_I$ term cancels identically. -/
theorem weighted_lavine_ocarroll_repaired {d : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {h : ℝ} (hh : h ≠ 0) (μ lam₀ lam_A : ℝ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hA : ContDiffOn ℝ 1 A U)
    {V u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContinuousOn V U) (hu₀ : ContDiffOn ℝ 2 u₀ U)
    (hu₀_ne : ∀ x ∈ U, u₀ x ≠ 0)
    (hu₀_eig : ∀ x ∈ Ω, magSchrodingerOp h 0 0 V (fun y ↦ (u₀ y : ℂ)) x = (lam₀ : ℂ) * (u₀ x : ℂ))
    {v u_A : EuclideanSpace ℝ (Fin d) → ℂ} (hv : ContDiffOn ℝ 2 v U)
    (huA_eq : ∀ x ∈ U, u_A x = (u₀ x : ℂ) * v x)
    (huA_eig : ∀ x ∈ Ω, magSchrodingerOp h μ A V u_A x = (lam_A : ℂ) * u_A x)
    {K_R : ℝ≥0} {Φ_R : EuclideanSpace ℝ (Fin d) → ℝ} (hΦR : LipschitzOnWith K_R Φ_R (closure Ω)) :
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (u₀ x)⁻¹ • gradient u₀ x
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
      (∑ j : Fin d, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
        (gradient Φ_R x j : ℂ) * v x‖ ^ 2)) +
    (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
      (-‖gradient Φ_R x‖ ^ 2 + μ ^ 2 * ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2) -
    h * μ * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ⟪quantumCurrent v x, A x⟫_ℝ =
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) *
      (starRingEnd ℂ (u_A x) * fderiv ℝ u_A x (D.outwardNormal x)).re ∂D.boundaryMeasure -
    h ^ 2 * ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2 *
      ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  intro f
  have huA_cd : ContDiffOn ℝ 2 u_A U :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hu₀).mul hv).congr fun x hx ↦ huA_eq x hx
  have hcor := agmon_identity_cor2 hD hΩ_open hΩ_bdd hU hΩU hh μ hA hV hΦR huA_cd
  let ψ : Euc d → ℝ := fun x ↦ Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2
  obtain ⟨K_e, hKe⟩ := lipschitzOnWith_exp_two_mul_div hΩ_bdd (h := h) hΦR
  obtain ⟨K_u, hKu⟩ := lipschitzOnWith_norm_sq_of_contDiffOn hΩ_bdd hU hΩU
    (huA_cd.of_le (by norm_num))
  obtain ⟨K_ψ, hKψ⟩ := lipschitzOnWith_mul_of_isCompact hΩ_bdd hKe hKu
  have hf_cd : ContDiffOn ℝ 1 f U := contDiffOn_logDeriv hU hu₀ hu₀_ne
  have hgg := hD.integral_inner_gradient_add_mul_fderivDivergence hΩ_open hΩ_bdd hKψ hU hΩU hf_cd
  have hgg_int := integrableOn_inner_gradient_add_mul_fderivDivergence_of_lipschitzOn
    hΩ_open hΩ_bdd hKψ hU hΩU hf_cd
  have hcor_rhs : (∫ x in Ω, Real.exp (2 * Φ_R x / h) *
      (magSchrodingerOp h μ A V u_A x * starRingEnd ℂ (u_A x)).re) =
      lam_A * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    rw [huA_eig x hx, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [hcor_rhs] at hcor
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hΩU' : Ω ⊆ U := subset_closure.trans hΩU
  have hm_gR : AEStronglyMeasurable (gradient Φ_R) (volume.restrict Ω) :=
    (measurable_gradient Φ_R).aestronglyMeasurable.restrict
  have hc_e2 : ContinuousOn (fun x ↦ Real.exp (2 * Φ_R x / h)) (closure Ω) :=
    continuousOn_exp_two_mul_div h hΦR.continuousOn
  have hm_e2 : AEStronglyMeasurable (fun x ↦ Real.exp (2 * Φ_R x / h)) (volume.restrict Ω) :=
    (hc_e2.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet
  have hm_A : AEStronglyMeasurable A (volume.restrict Ω) :=
    (hA.continuousOn.mono hΩU').aestronglyMeasurable hΩ_open.measurableSet
  have hm_V : AEStronglyMeasurable V (volume.restrict Ω) :=
    (hV.mono hΩU').aestronglyMeasurable hΩ_open.measurableSet
  obtain ⟨Be, hBe0, hBe⟩ := exists_bound_compact hΩ_bdd.isCompact_closure hc_e2
  obtain ⟨Bu, hBu0, hBu⟩ := exists_bound_compact hΩ_bdd.isCompact_closure
    (huA_cd.continuousOn.mono hΩU)
  obtain ⟨Bdu, hBdu0, hBdu⟩ := exists_bound_compact hΩ_bdd.isCompact_closure
    ((continuousOn_fderiv_of_contDiffOn hU (huA_cd.of_le (by norm_num))).mono hΩU)
  obtain ⟨BA, hBA0, hBA⟩ := exists_bound_compact hΩ_bdd.isCompact_closure
    (hA.continuousOn.mono hΩU)
  obtain ⟨BV, hBV0, hBV⟩ := exists_bound_compact hΩ_bdd.isCompact_closure (hV.mono hΩU)
  obtain ⟨Bv, hBv0, hBv⟩ := exists_bound_compact hΩ_bdd.isCompact_closure
    (hv.continuousOn.mono hΩU)
  obtain ⟨Bdv, hBdv0, hBdv⟩ := exists_bound_compact hΩ_bdd.isCompact_closure
    ((continuousOn_fderiv_of_contDiffOn hU (hv.of_le (by norm_num))).mono hΩU)
  have hmm_int : IntegrableOn
      (fun x ↦ ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) x‖ ^ 2)
      Ω volume := by
    have hmeas_c (j : Fin d) : AEStronglyMeasurable
        (fun x ↦ (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y)
          x (EuclideanSpace.single j 1) - ((μ * A x j : ℝ) : ℂ) *
            ((Real.exp (Φ_R x / h) : ℂ) * u_A x)) (volume.restrict Ω) := by
      have hm_fd : AEStronglyMeasurable (fun x ↦ fderiv ℝ (fun y ↦
          (Real.exp (Φ_R y / h) : ℂ) * u_A y) x (EuclideanSpace.single j 1)) (volume.restrict Ω) :=
        ((ContinuousLinearMap.apply ℝ ℂ
          (EuclideanSpace.single j (1 : ℝ))).continuous.measurable.comp
          (measurable_fderiv ℝ _)).aestronglyMeasurable.restrict
      have hm_Aj := (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        hm_A
      have hm_uA : AEStronglyMeasurable u_A (volume.restrict Ω) :=
        (huA_cd.continuousOn.mono hΩU').aestronglyMeasurable hΩ_open.measurableSet
      have hm_e1 : AEStronglyMeasurable (fun x ↦ Real.exp (Φ_R x / h)) (volume.restrict Ω) :=
        ((Real.continuous_exp.comp_continuousOn (hΦR.continuousOn.div_const h)).mono
          subset_closure).aestronglyMeasurable hΩ_open.measurableSet
      exact (hm_fd.const_mul _).sub
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hm_Aj.const_mul μ)).mul
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm_e1).mul hm_uA))
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖magMomentum h μ A
        (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) x‖ ^ 2) (volume.restrict Ω) := by
      have heq : magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) =
          fun x ↦ ∑ j : Fin d, ((-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦
            (Real.exp (Φ_R y / h) : ℂ) * u_A y) x (EuclideanSpace.single j 1) -
              ((μ * A x j : ℝ) : ℂ) * ((Real.exp (Φ_R x / h) : ℂ) * u_A x)) •
            EuclideanSpace.single j (1 : ℂ) := funext fun x ↦ by
        ext k
        simp [magMomentum_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
      rw [heq]
      exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hmeas_c j).smul aestronglyMeasurable_const).norm.pow 2
    obtain ⟨ΦR_ext, hΦR_ext, hΦR_eq⟩ := hΦR.extend_real
    let B : ℝ := (d : ℝ) * (4 * (h ^ 2 * Bdu ^ 2 + (K_R : ℝ) ^ 2 * Bu ^ 2 +
      μ ^ 2 * BA ^ 2 * Bu ^ 2)) * Be
    refine (integrable_const B).mono' hmeas ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet,
      ae_restrict_of_ae hΦR_ext.ae_differentiableAt] with x hxΩ hxR
    have hxcl := subset_closure hxΩ
    have hxR' : DifferentiableAt ℝ Φ_R x := hxR.congr_of_eventuallyEq
      (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun _ hy ↦ hΦR_eq (subset_closure hy))
    have huAd := (huA_cd.contDiffAt (hU.mem_nhds (hΩU hxcl))).differentiableAt (by norm_num)
    have hΦR_fd : HasFDerivAt (fun y ↦ Real.exp (Φ_R y / h))
        ((Real.exp (Φ_R x / h) / h) • fderiv ℝ Φ_R x) x := by
      have hl : HasFDerivAt (fun y ↦ Φ_R y / h) ((1 / h) • fderiv ℝ Φ_R x) x := by
        rw [show (fun y ↦ Φ_R y / h) = fun y ↦ (1 / h) * Φ_R y by ext y; ring]
        exact hxR'.hasFDerivAt.const_mul (1 / h)
      exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hl).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul]; ring)
    have hprod : HasFDerivAt (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) _ x :=
      (Complex.ofRealCLM.hasFDerivAt.comp x hΦR_fd).fun_mul huAd.hasFDerivAt
    have hBe_x : Real.exp (Φ_R x / h) ^ 2 ≤ Be := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Φ_R x / h) = 2 * Φ_R x / h by ring]
      exact (le_abs_self _).trans (hBe x hxcl)
    have hej_le : ∀ j : Fin d, ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := fun j ↦ by
      simp [PiLp.norm_single]
    have hfΦ_le : ∀ j : Fin d, ‖fderiv ℝ Φ_R x (EuclideanSpace.single j 1)‖ ≤ K_R := fun j ↦ by
      rw [← gradient_apply_eq_fderiv_single]
      exact (PiLp.norm_apply_le (gradient Φ_R x) j).trans
        (norm_gradient_le_of_lipschitzOn hΩ_open hΦR hxΩ)
    have hfdu_le : ∀ j : Fin d, ‖fderiv ℝ u_A x (EuclideanSpace.single j 1)‖ ≤ Bdu := fun j ↦
      ((fderiv ℝ u_A x).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hej_le j)).trans (hBdu x hxcl))
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_magMomentum]
    have hsum : ∑ j : Fin d, ‖(-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦
          (Real.exp (Φ_R y / h) : ℂ) * u_A y) x (EuclideanSpace.single j 1) -
          ((μ * A x j : ℝ) : ℂ) * ((Real.exp (Φ_R x / h) : ℂ) * u_A x)‖ ^ 2 ≤
        ∑ j : Fin d, (4 * (h ^ 2 * Bdu ^ 2 + (K_R : ℝ) ^ 2 * Bu ^ 2 +
          μ ^ 2 * BA ^ 2 * Bu ^ 2)) * Be := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hterm : (-Complex.I * (h : ℂ)) * fderiv ℝ (fun y ↦
            (Real.exp (Φ_R y / h) : ℂ) * u_A y) x (EuclideanSpace.single j 1) -
            ((μ * A x j : ℝ) : ℂ) * ((Real.exp (Φ_R x / h) : ℂ) * u_A x) =
          (Real.exp (Φ_R x / h) : ℂ) *
            ((-Complex.I * (h : ℂ)) * fderiv ℝ u_A x (EuclideanSpace.single j 1) -
              Complex.I * (fderiv ℝ Φ_R x (EuclideanSpace.single j 1) : ℂ) * u_A x -
              ((μ * A x j : ℝ) : ℂ) * u_A x) := by
        rw [hprod.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
        push_cast; field_simp [hh]; ring
      rw [hterm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      have ha_le : ‖(-Complex.I * (h : ℂ)) * fderiv ℝ u_A x (EuclideanSpace.single j 1)‖ ^ 2 ≤
          h ^ 2 * Bdu ^ 2 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hBdu0).mpr (hfdu_le j))
          (sq_nonneg h)
      have hb_le : ‖Complex.I * (fderiv ℝ Φ_R x (EuclideanSpace.single j 1) : ℂ) * u_A x‖ ^ 2 ≤
          (K_R : ℝ) ^ 2 * Bu ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow]
        exact mul_le_mul ((sq_le_sq₀ (norm_nonneg _) K_R.2).mpr (hfΦ_le j))
          ((sq_le_sq₀ (norm_nonneg _) hBu0).mpr (hBu x hxcl)) (sq_nonneg _) (sq_nonneg _)
      have hc_le : ‖((μ * A x j : ℝ) : ℂ) * u_A x‖ ^ 2 ≤ μ ^ 2 * BA ^ 2 * Bu ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, sq_abs]
        have hAj : |A x j| ≤ BA := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (A x) j).trans
          (hBA x hxcl)
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) hBA0).mpr hAj)
          (sq_nonneg μ)) ((sq_le_sq₀ (norm_nonneg _) hBu0).mpr (hBu x hxcl))
          (sq_nonneg _) (by positivity)
      have htri1 := norm_sub_sq_le (a := (-Complex.I * (h : ℂ)) * fderiv ℝ u_A x
        (EuclideanSpace.single j 1) - Complex.I * (fderiv ℝ Φ_R x
          (EuclideanSpace.single j 1) : ℂ) * u_A x) (b := ((μ * A x j : ℝ) : ℂ) * u_A x)
      have htri2 := norm_sub_sq_le (a := (-Complex.I * (h : ℂ)) * fderiv ℝ u_A x
        (EuclideanSpace.single j 1)) (b := Complex.I * (fderiv ℝ Φ_R x
          (EuclideanSpace.single j 1) : ℂ) * u_A x)
      have hnorm_b : ‖((-Complex.I * (h : ℂ)) * fderiv ℝ u_A x (EuclideanSpace.single j 1) -
            Complex.I * (fderiv ℝ Φ_R x (EuclideanSpace.single j 1) : ℂ) * u_A x) -
            ((μ * A x j : ℝ) : ℂ) * u_A x‖ ^ 2 ≤
          4 * (h ^ 2 * Bdu ^ 2 + (K_R : ℝ) ^ 2 * Bu ^ 2 + μ ^ 2 * BA ^ 2 * Bu ^ 2) := by
        linarith [sq_nonneg ‖((μ * A x j : ℝ) : ℂ) * u_A x‖]
      rw [mul_comm (Real.exp (Φ_R x / h) ^ 2)]
      exact mul_le_mul hnorm_b hBe_x (sq_nonneg _) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum.trans_eq (by dsimp only [B]; ring)
  have hI_norm : IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2) Ω volume :=
    ((hc_e2.mul ((huA_cd.continuousOn.mono hΩU).norm.pow 2)).integrableOn_compact
      (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hI_pot : IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) *
      ‖u_A x‖ ^ 2) Ω volume := by
    refine (hI_norm.bdd_mul (c := BV + (K_R : ℝ) ^ 2)
      (hm_V.fun_sub (hm_gR.norm.pow 2)) ?_).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.pow_apply]; ring)
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
    have hg_le : ‖gradient Φ_R x‖ ^ 2 ≤ (K_R : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) K_R.2).mpr (norm_gradient_le_of_lipschitzOn hΩ_open hΦR hxΩ)
    refine (norm_sub_le _ _).trans (add_le_add (hBV x (subset_closure hxΩ)) ?_)
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]; exact hg_le
  have hI_e2u0 : IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * u₀ x ^ 2) Ω volume :=
    ((hc_e2.mul ((hu₀.continuousOn.mono hΩU).pow 2)).integrableOn_compact
      (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hI_e2u0v : IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ‖v x‖ ^ 2)
      Ω volume :=
    ((hc_e2.mul ((hu₀.continuousOn.mono hΩU).pow 2)).mul
      ((hv.continuousOn.mono hΩU).norm.pow 2) |>.integrableOn_compact
        (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hT1 : IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
      (∑ j : Fin d, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
        (gradient Φ_R x j : ℂ) * v x‖ ^ 2)) Ω volume := by
    have hm_t (j : Fin d) : AEStronglyMeasurable (fun x ↦ ‖(h : ℂ) * fderiv ℝ v x
        (EuclideanSpace.single j 1) + (gradient Φ_R x j : ℂ) * v x‖ ^ 2) (volume.restrict Ω) := by
      have hm_dv : AEStronglyMeasurable (fun x ↦ fderiv ℝ v x (EuclideanSpace.single j 1))
          (volume.restrict Ω) :=
        (((continuousOn_fderiv_of_contDiffOn hU (hv.of_le (by norm_num))).clm_apply
          continuousOn_const).mono hΩU').aestronglyMeasurable hΩ_open.measurableSet
      have hm_v : AEStronglyMeasurable v (volume.restrict Ω) :=
        (hv.continuousOn.mono hΩU').aestronglyMeasurable hΩ_open.measurableSet
      have hm_gRj := (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        hm_gR
      exact ((hm_dv.const_mul _).add
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm_gRj).mul hm_v)).norm.pow 2
    refine hI_e2u0.mul_bdd (c := (d : ℝ) * (2 * h ^ 2 * Bdv ^ 2 + 2 * (K_R : ℝ) ^ 2 * Bv ^ 2))
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hm_t j) ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
    have hxcl := subset_closure hxΩ
    have hej_le (j : Fin d) : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
    have hfdv_le (j : Fin d) : ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖ ≤ Bdv :=
      ((fderiv ℝ v x).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hej_le j)).trans (hBdv x hxcl))
    have hg_le (j : Fin d) : |gradient Φ_R x j| ≤ K_R :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (gradient Φ_R x) j).trans
        (norm_gradient_le_of_lipschitzOn hΩ_open hΦR hxΩ)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum : ∑ j : Fin d, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
          (gradient Φ_R x j : ℂ) * v x‖ ^ 2 ≤
        ∑ j : Fin d, (2 * h ^ 2 * Bdv ^ 2 + 2 * (K_R : ℝ) ^ 2 * Bv ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have ha : ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1)‖ ^ 2 ≤ h ^ 2 * Bdv ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hBdv0).mpr (hfdv_le j))
          (sq_nonneg h)
      have hb : ‖(gradient Φ_R x j : ℂ) * v x‖ ^ 2 ≤ (K_R : ℝ) ^ 2 * Bv ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul ((sq_le_sq₀ (abs_nonneg _) K_R.2).mpr (hg_le j))
          ((sq_le_sq₀ (norm_nonneg _) hBv0).mpr (hBv x hxcl)) (sq_nonneg _) (sq_nonneg _)
      have htri := norm_sub_sq_le (a := (h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1))
        (b := -((gradient Φ_R x j : ℂ) * v x))
      rw [sub_neg_eq_add, norm_neg] at htri
      linarith
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hT2 : IntegrableOn (fun x ↦ Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
      (-‖gradient Φ_R x‖ ^ 2 + μ ^ 2 * ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2) Ω volume := by
    have hm_mid : AEStronglyMeasurable
        (fun x ↦ -‖gradient Φ_R x‖ ^ 2 + μ ^ 2 * ‖A x‖ ^ 2 - lam_A + lam₀) (volume.restrict Ω) :=
      ((((hm_gR.norm.pow 2).neg.fun_add ((hm_A.norm.pow 2).const_mul (μ ^ 2))).fun_sub
        (aestronglyMeasurable_const (b := lam_A))).fun_add
        (aestronglyMeasurable_const (b := lam₀))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, Pi.pow_apply])
    refine (hI_e2u0v.bdd_mul (c := (K_R : ℝ) ^ 2 + μ ^ 2 * BA ^ 2 + |lam_A| + |lam₀|) hm_mid
      ?_).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hxΩ
    have hg2 : ‖gradient Φ_R x‖ ^ 2 ≤ (K_R : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) K_R.2).mpr (norm_gradient_le_of_lipschitzOn hΩ_open hΦR hxΩ)
    have hA2 : μ ^ 2 * ‖A x‖ ^ 2 ≤ μ ^ 2 * BA ^ 2 := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hBA0).mpr (hBA x (subset_closure hxΩ))) (sq_nonneg μ)
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by rw [Real.norm_eq_abs])))
      (by rw [Real.norm_eq_abs]))
    · rwa [norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    · rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg μ) (sq_nonneg _))]
  have hT3 : IntegrableOn
      (fun x ↦ Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ⟪quantumCurrent v x, A x⟫_ℝ) Ω volume := by
    have hcur_cont : ContinuousOn (quantumCurrent v) U := by
      rw [quantumCurrent_def]
      refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
          (((continuousOn_fderiv_of_contDiffOn hU (hv.of_le (by norm_num))).clm_apply
            (continuousOn_const : ContinuousOn (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) U)).mul
            (Complex.conjCLE.continuous.comp_continuousOn hv.continuousOn))))
    exact ((((hc_e2.mul ((hu₀.continuousOn.mono hΩU).pow 2)).mul
      ((hcur_cont.mono hΩU).inner (hA.continuousOn.mono hΩU)))).integrableOn_compact
      (μ := volume) hΩ_bdd.isCompact_closure).mono_set subset_closure
  obtain ⟨ΦR_ext, hΦR_ext, hΦR_eq⟩ := hΦR.extend_real
  have hae_pt : ∀ᵐ x ∂(volume.restrict Ω),
      Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (∑ j : Fin d, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
          (gradient Φ_R x j : ℂ) * v x‖ ^ 2) +
      Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (-‖gradient Φ_R x‖ ^ 2 + μ ^ 2 * ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2 -
      h * μ * (Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ⟪quantumCurrent v x, A x⟫_ℝ) =
      (‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) x‖ ^ 2 +
        Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) * ‖u_A x‖ ^ 2) -
        lam_A * (Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2) -
        h ^ 2 * (⟪gradient ψ x, f x⟫_ℝ + ψ x * fderivDivergence f x) := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet,
      ae_restrict_of_ae hΦR_ext.ae_differentiableAt] with x hxΩ hxR
    have hxU : x ∈ U := hΩU (subset_closure hxΩ)
    have hpt := pointwise_weighted_lavine_ocarroll_identity hh μ hU (A := A) hu₀ hu₀_ne hv
      huA_eq hxU
      (hxR.congr_of_eventuallyEq (eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun _ hy ↦
        hΦR_eq (subset_closure hy))) (hu₀_eig x hxΩ)
    have huA_norm : ‖u_A x‖ ^ 2 = u₀ x ^ 2 * ‖v x‖ ^ 2 := by
      rw [huA_eq x hxU, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only at hpt
    linear_combination -hpt + lam_A * (Real.exp (2 * Φ_R x / h) * huA_norm)
  have h_lhs_eq :
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (∑ j : Fin d, ‖(h : ℂ) * fderiv ℝ v x (EuclideanSpace.single j 1) +
          (gradient Φ_R x j : ℂ) * v x‖ ^ 2)) +
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 *
        (-‖gradient Φ_R x‖ ^ 2 + μ ^ 2 * ‖A x‖ ^ 2 - lam_A + lam₀) * ‖v x‖ ^ 2) -
      h * μ * ∫ x in Ω, Real.exp (2 * Φ_R x / h) * u₀ x ^ 2 * ⟪quantumCurrent v x, A x⟫_ℝ =
      (∫ x in Ω, ‖magMomentum h μ A (fun y ↦ (Real.exp (Φ_R y / h) : ℂ) * u_A y) x‖ ^ 2) +
      (∫ x in Ω, Real.exp (2 * Φ_R x / h) * (V x - ‖gradient Φ_R x‖ ^ 2) * ‖u_A x‖ ^ 2) -
      lam_A * (∫ x in Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2) -
      h ^ 2 * ∫ x in Ω, (⟪gradient ψ x, f x⟫_ℝ + ψ x * fderivDivergence f x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hT1 hT2,
      ← integral_sub (hT1.fun_add hT2) (hT3.const_mul _), integral_congr_ae hae_pt,
      integral_sub ((hmm_int.fun_add hI_pot).fun_sub (hI_norm.const_mul lam_A))
        (hgg_int.const_mul _),
      integral_sub (hmm_int.fun_add hI_pot) (hI_norm.const_mul lam_A),
      integral_add hmm_int hI_pot, integral_const_mul, integral_const_mul]
  have hbdry_ψ : ∫ x in frontier Ω, ψ x * ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure =
      ∫ x in frontier Ω, Real.exp (2 * Φ_R x / h) * ‖u_A x‖ ^ 2 *
        ⟪f x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun _ _ ↦ rfl
  rw [h_lhs_eq, hcor, hgg, hbdry_ψ]; ring

end WeightedLavineOCarroll

end Papers.arxiv_2310_08190

end
