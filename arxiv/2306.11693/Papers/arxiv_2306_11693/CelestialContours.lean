module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic and Contour Foundations for Celestial Soft Currents and Deformed W-Algebras

This module establishes the complex-analytic, residue-theoretic, and Euler--Beta integral
foundations under standard Lean axioms for Celestial Conformal Field Theory soft currents and
the deformed $\widetilde{W}_{1+\infty}$ symmetry algebra of Pavel Drozdov and Taro Kimura,
*Structure of deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT*
(`arXiv:2306.11693v4`).

Every limit, derivative, contour integral, and factorial weight is modeled directly on Mathlib's
`Filter.Tendsto`, `iteratedDeriv`, `circleIntegral`, `Polynomial.descPochhammer`, `Real.Gamma`,
and `MeasureTheory.integral`.

## Main declarations

* `Papers.arxiv_2306_11693.conformalWeightH`, `Papers.arxiv_2306_11693.conformalWeightHBar`:
  holomorphic and antiholomorphic celestial conformal weights
  $(h, \bar h) = ((k + s)/2, (k - s)/2)$, together with sum, difference, light-transform shift,
  and three-point OPE weight identities.
* `Papers.arxiv_2306_11693.softCurrentAt`, `Papers.arxiv_2306_11693.HasSoftCurrentPole`: soft
  current residue extraction
  $\lim_{\varepsilon \to 0} \varepsilon \mathcal{O}_{k + \varepsilon}(z, \bar z)$, equivalence
  with $\lim_{\Delta \to k} (\Delta - k) \mathcal{O}_\Delta(z, \bar z)$
  (`hasSoftCurrentPole_iff_tendsto_sub`), uniqueness, linearity, simple-pole extraction
  (`hasSoftCurrentPole_of_simplePole`, `softCurrentAt_of_simplePole`), and unconditional
  non-vacuity witness (`hasSoftCurrentPole_nonempty`).
* `Papers.arxiv_2306_11693.contourResidue`: normalized complex contour integral
  $(2\pi\mathrm{i})^{-1} \oint_{|z - c| = R} f(z)\,\mathrm{d}z$, exact Laurent monomial evaluation
  (`contourResidue_sub_zpow`, `contourResidue_zpow_zero`, `contourResidue_inv_sub`,
  `contourResidue_sub_zpow_neg_succ`), finite Laurent mode inversion
  (`contourResidue_sum_zpow`, `mhvModeExpansion`, `contourResidue_mhvModeExpansion`), and
  Cauchy--Goursat holomorphic vanishing (`contourResidue_eq_zero_of_differentiableOn`).
* `Papers.arxiv_2306_11693.twoDCommutatorZero`,
  `Papers.arxiv_2306_11693.twoDCommutatorZeroOuterZBar`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial`: 2D contour commutator operators for concentric
  contours around $0$ (in both integration orders) and radial-ordering contours around $\bar w$.
* `Papers.arxiv_2306_11693.iteratedDeriv_zpow`,
  `Papers.arxiv_2306_11693.iteratedDeriv_inv_sub_left`,
  `Papers.arxiv_2306_11693.iteratedDeriv_inv_sub_right`,
  `Papers.arxiv_2306_11693.deriv_inv_sub_right`: iterated complex derivatives of integer powers
  and shifted Cauchy kernels.
* `Papers.arxiv_2306_11693.contourResidue_zero_neg_zpow_mul_sub_neg_pow`,
  `Papers.arxiv_2306_11693.contourResidue_zero_nonneg_zpow_mul_sub_neg_pow`,
  `Papers.arxiv_2306_11693.contourResidue_wBar_zpow_mul_sub_neg_pow`,
  `Papers.arxiv_2306_11693.contourResidue_zero_neg_zpow_mul_sub_pow`,
  `Papers.arxiv_2306_11693.twoDCommutatorZeroOuterZBar_inv_sub_mul_sub_pow_mul_zpow`,
  `Papers.arxiv_2306_11693.contourResidue_mixedIteratedDeriv_div_sub`: Cauchy derivative contour
  evaluations around $0$ and around $\bar w$ for singular and polynomial kernels.
* `Papers.arxiv_2306_11693.integrableOn_lightTransformBetaKernel`,
  `Papers.arxiv_2306_11693.lightTransformBetaIntegral_eq`,
  `Papers.arxiv_2306_11693.gamma_mul_lightTransformBetaIntegral`,
  `Papers.arxiv_2306_11693.lightTransformNegRay_zpow_eq`,
  `Papers.arxiv_2306_11693.gamma_mul_lightTransformNegRay_zpow_eq`: improper Euler--Beta
  integral, negative-real-axis light-ray change of variables on $(-\infty, 0)$, and
  Gamma-rescaled factorial identities
  $\Gamma(a + b + 2) \int_{-\infty}^0 (-\bar y)^a (\bar z - \bar y)^{-(a+b+2)}\,\mathrm{d}\bar y
  = a!\,b!\,\bar z^{-(b+1)}$ underlying the light-transformed $\widetilde{W}_{1+\infty}$ mode
  normalization.

## Source correspondence

* Section 2, `\eqref{soft-current}` and `\eqref{OO}` (`arXiv:2306.11693v4`): `conformalWeightH`,
  `conformalWeightHBar`, `softCurrentAt`, `HasSoftCurrentPole`,
  `hasSoftCurrentPole_iff_tendsto_sub`, `hasSoftCurrentPole_of_simplePole`,
  `softCurrentAt_of_simplePole`, `hasSoftCurrentPole_nonempty`,
  `conformalWeightH_opeOut`, `conformalWeightHBar_opeOut`.
* Section 2, `\eqref{mode-expansion}`,
  `\eqref{eq:2Dcommutator}` (`arXiv:2306.11693v4`): `mhvModeExpansion`,
  `contourResidue_mhvModeExpansion`, `twoDCommutatorZeroOuterZBar`,
  `contourResidue_zero_neg_zpow_mul_sub_pow`,
  `twoDCommutatorZeroOuterZBar_inv_sub_mul_sub_pow_mul_zpow`.
* Section 3.1, `\eqref{lighttransform}`, `\eqref{w-current-def}`, `\eqref{w-mode-expansion}`,
  `\eqref{w-fourier-mode-def}` (`arXiv:2306.11693v4`):
  `one_sub_conformalWeightHBar_lightTransform`, `lightTransformBetaIntegral_eq`,
  `gamma_mul_lightTransformBetaIntegral`, `lightTransformNegRay_zpow_eq`,
  `gamma_mul_lightTransformNegRay_zpow_eq`.
* Section 3.2, `\eqref{W-curr-commutator-2}`, `\eqref{theorem-integral-part}`,
  `\eqref{th-w-fourier-decomp}`, `\eqref{th-elementary-formula}`, `\eqref{th-w-derivative}`,
  `\eqref{th-integral-over-w-bar}`, `\eqref{th-integral-over-z}` (`arXiv:2306.11693v4`):
  `twoDCommutatorZero`, `twoDCommutatorRadial`, `iteratedDeriv_zpow`,
  `iteratedDeriv_inv_sub_left`, `contourResidue_zero_neg_zpow_mul_sub_neg_pow`,
  `contourResidue_zero_nonneg_zpow_mul_sub_neg_pow`, `contourResidue_wBar_zpow_mul_sub_neg_pow`,
  `contourResidue_zpow_zero`, `contourResidue_inv_sub`.
* Section 4.2, `\label{th-brst-operator}` `(4.15)` and `\label{th-new-generators}`
  `(4.18)`--`(4.19)` (`arXiv:2306.11693v4`): `contourResidue_sum_zpow`,
  `iteratedDeriv_inv_sub_right`, `contourResidue_sub_zpow_neg_succ`,
  `contourResidue_inv_sub_pow_sub_add_one`, `contourResidue_mixedIteratedDeriv_div_sub`.

## Formalization Notes

None in the analytic, residue, derivative, or Euler--Beta identities formalized here. Note that
when integrating $\bar z^{k_1 - 1} (\bar z - \bar w)^{-r - 1}$ around $0$ with $0 < \varepsilon_1 <
|\bar w|$, the residue vanishes for $k_1 \ge 1$ (`contourResidue_zero_nonneg_zpow_mul_sub_neg_pow`),
whereas radial-ordered integration around $\bar w$ (`contourResidue_wBar_zpow_mul_sub_neg_pow`)
yields the descending Pochhammer formula uniformly for all $k_1 \in \mathbb{Z}$.
-/

@[expose] public section

open Filter Topology MeasureTheory Metric Set Complex

namespace Papers.arxiv_2306_11693

/-! ### Celestial conformal weights and soft current residue extraction -/

section ConformalWeights

/-- Holomorphic celestial conformal weight $h = (k + s) / 2$ associated with scaling dimension $k$
and conformal spin $s$. -/
noncomputable def conformalWeightH (k s : ℝ) : ℝ :=
  (k + s) / 2

/-- Antiholomorphic celestial conformal weight $\bar h = (k - s) / 2$ associated with scaling
dimension $k$ and conformal spin $s$. -/
noncomputable def conformalWeightHBar (k s : ℝ) : ℝ :=
  (k - s) / 2

theorem conformalWeightH_def (k s : ℝ) : conformalWeightH k s = (k + s) / 2 :=
  rfl

theorem conformalWeightHBar_def (k s : ℝ) : conformalWeightHBar k s = (k - s) / 2 :=
  rfl

@[simp, grind =]
theorem conformalWeightH_add_conformalWeightHBar (k s : ℝ) :
    conformalWeightH k s + conformalWeightHBar k s = k := by
  unfold conformalWeightH conformalWeightHBar
  ring

@[simp, grind =]
theorem conformalWeightH_sub_conformalWeightHBar (k s : ℝ) :
    conformalWeightH k s - conformalWeightHBar k s = s := by
  unfold conformalWeightH conformalWeightHBar
  ring

/-- Antiholomorphic conformal weight at scaling dimension $k = s + 2(1 - q)$ equals $1 - q$. -/
theorem conformalWeightHBar_lightTransformShift (s q : ℝ) :
    conformalWeightHBar (s + 2 * (1 - q)) s = 1 - q := by
  unfold conformalWeightHBar
  ring

/-- Holomorphic conformal weight at scaling dimension $k = s + 2(1 - q)$ equals $s + 1 - q$. -/
theorem conformalWeightH_lightTransformShift (s q : ℝ) :
    conformalWeightH (s + 2 * (1 - q)) s = s + 1 - q := by
  unfold conformalWeightH
  ring

/-- Light-transformed antiholomorphic conformal weight $1 - \bar h$ at $k = s + 2(1 - q)$ equals
$q$. -/
@[simp, grind =]
theorem one_sub_conformalWeightHBar_lightTransform (s q : ℝ) :
    1 - conformalWeightHBar (s + 2 * (1 - q)) s = q := by
  unfold conformalWeightHBar
  ring

/-- Holomorphic conformal weight of an operator of scaling dimension $k_1 + k_2 + p - 1$ and spin
$s_1 + s_2 - p - 1$ equals $h_1 + h_2 - 1$. -/
theorem conformalWeightH_opeOut (k₁ s₁ k₂ s₂ p : ℝ) :
    conformalWeightH (k₁ + k₂ + p - 1) (s₁ + s₂ - p - 1) =
      conformalWeightH k₁ s₁ + conformalWeightH k₂ s₂ - 1 := by
  unfold conformalWeightH
  ring

/-- Antiholomorphic conformal weight of an operator of scaling dimension $k_1 + k_2 + p - 1$ and
spin $s_1 + s_2 - p - 1$ equals $\bar h_1 + \bar h_2 + p$. -/
theorem conformalWeightHBar_opeOut (k₁ s₁ k₂ s₂ p : ℝ) :
    conformalWeightHBar (k₁ + k₂ + p - 1) (s₁ + s₂ - p - 1) =
      conformalWeightHBar k₁ s₁ + conformalWeightHBar k₂ s₂ + p := by
  unfold conformalWeightHBar
  ring

end ConformalWeights

section SoftCurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma tendsto_sub_const_nhdsWithin_zero (k : ℂ) :
    Tendsto (fun Δ : ℂ ↦ Δ - k) (𝓝[≠] k) (𝓝 0) := by
  have h : Tendsto (fun Δ : ℂ ↦ Δ - k) (𝓝 k) (𝓝 (k - k)) :=
    tendsto_id.sub tendsto_const_nhds
  rw [sub_self] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Soft current extracted at scaling dimension $k \in \mathbb{C}$ from a family of celestial
operators $\Delta \mapsto \mathcal{O}_\Delta(z, \bar z)$ via the punctured limit
$\lim_{\varepsilon \to 0, \varepsilon \neq 0} \varepsilon \mathcal{O}_{k + \varepsilon}
(z, \bar z)$. -/
noncomputable def softCurrentAt (O : ℂ → ℂ → ℂ → E) (k : ℂ) (z zBar : ℂ) : E :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun ε ↦ ε • O (k + ε) z zBar)

theorem softCurrentAt_def (O : ℂ → ℂ → ℂ → E) (k : ℂ) (z zBar : ℂ) :
    softCurrentAt O k z zBar = limUnder (𝓝[≠] (0 : ℂ)) (fun ε ↦ ε • O (k + ε) z zBar) :=
  rfl

/-- Predicate asserting that the operator family $\Delta \mapsto \mathcal{O}_\Delta(z, \bar z)$ has
soft current residue $H(z, \bar z)$ at $\Delta = k$, i.e. $\varepsilon \mathcal{O}_{k + \varepsilon}
(z, \bar z) \to H(z, \bar z)$ as $\varepsilon \to 0$ with $\varepsilon \neq 0$ for all
$(z, \bar z) \in \mathbb{C}^2$. -/
def HasSoftCurrentPole (O : ℂ → ℂ → ℂ → E) (k : ℂ) (H : ℂ → ℂ → E) : Prop :=
  ∀ z zBar, Tendsto (fun ε : ℂ ↦ ε • O (k + ε) z zBar) (𝓝[≠] 0) (𝓝 (H z zBar))

theorem hasSoftCurrentPole_def (O : ℂ → ℂ → ℂ → E) (k : ℂ) (H : ℂ → ℂ → E) :
    HasSoftCurrentPole O k H ↔
      ∀ z zBar, Tendsto (fun ε : ℂ ↦ ε • O (k + ε) z zBar) (𝓝[≠] 0) (𝓝 (H z zBar)) :=
  Iff.rfl

/-- Equivalence between the $\varepsilon \to 0$ and $\Delta \to k$ formulations of the soft current
residue limit. -/
theorem hasSoftCurrentPole_iff_tendsto_sub (O : ℂ → ℂ → ℂ → E) (k : ℂ) (H : ℂ → ℂ → E) :
    HasSoftCurrentPole O k H ↔
      ∀ z zBar, Tendsto (fun Δ : ℂ ↦ (Δ - k) • O Δ z zBar) (𝓝[≠] k) (𝓝 (H z zBar)) := by
  have hsub : Tendsto (fun Δ : ℂ ↦ Δ - k) (𝓝[≠] k) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_sub_const_nhdsWithin_zero k,
      eventually_nhdsWithin_of_forall fun Δ hΔ ↦ sub_ne_zero.mpr hΔ⟩
  have hadd : Tendsto (fun ε : ℂ ↦ k + ε) (𝓝[≠] 0) (𝓝[≠] k) := by
    have h0 : Tendsto (fun ε : ℂ ↦ k + ε) (𝓝 0) (𝓝 (k + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h0
    exact tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ε hε ↦ by simpa using hε⟩
  refine ⟨fun h z zBar ↦ ?_, fun h z zBar ↦ ?_⟩
  · refine ((h z zBar).comp hsub).congr fun Δ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [add_sub_cancel]
  · refine ((h z zBar).comp hadd).congr fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    rw [add_sub_cancel_left]

/-- Uniqueness of the soft current residue $H$ extracted at $\Delta = k$. -/
theorem HasSoftCurrentPole.unique {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H₁ H₂ : ℂ → ℂ → E}
    (h₁ : HasSoftCurrentPole O k H₁) (h₂ : HasSoftCurrentPole O k H₂) :
    H₁ = H₂ := by
  funext z zBar
  exact tendsto_nhds_unique (h₁ z zBar) (h₂ z zBar)

/-- Pointwise evaluation of `softCurrentAt` from a `HasSoftCurrentPole` witness. -/
theorem HasSoftCurrentPole.softCurrentAt_apply {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H : ℂ → ℂ → E}
    (h : HasSoftCurrentPole O k H) (z zBar : ℂ) :
    softCurrentAt O k z zBar = H z zBar :=
  (h z zBar).limUnder_eq

/-- Equality `softCurrentAt O k = H` from a `HasSoftCurrentPole` witness. -/
theorem HasSoftCurrentPole.softCurrentAt_eq {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H : ℂ → ℂ → E}
    (h : HasSoftCurrentPole O k H) :
    softCurrentAt O k = H := by
  funext z zBar
  exact h.softCurrentAt_apply z zBar

/-- Additivity of soft current residues. -/
theorem HasSoftCurrentPole.add {O₁ O₂ : ℂ → ℂ → ℂ → E} {k : ℂ} {H₁ H₂ : ℂ → ℂ → E}
    (h₁ : HasSoftCurrentPole O₁ k H₁) (h₂ : HasSoftCurrentPole O₂ k H₂) :
    HasSoftCurrentPole (fun Δ z zBar ↦ O₁ Δ z zBar + O₂ Δ z zBar) k
      (fun z zBar ↦ H₁ z zBar + H₂ z zBar) := by
  intro z zBar
  simpa [smul_add] using (h₁ z zBar).add (h₂ z zBar)

/-- Negation of soft current residues. -/
theorem HasSoftCurrentPole.neg {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H : ℂ → ℂ → E}
    (h : HasSoftCurrentPole O k H) :
    HasSoftCurrentPole (fun Δ z zBar ↦ -O Δ z zBar) k (fun z zBar ↦ -H z zBar) := by
  intro z zBar
  simpa [smul_neg] using (h z zBar).neg

/-- Subtraction of soft current residues. -/
theorem HasSoftCurrentPole.sub {O₁ O₂ : ℂ → ℂ → ℂ → E} {k : ℂ} {H₁ H₂ : ℂ → ℂ → E}
    (h₁ : HasSoftCurrentPole O₁ k H₁) (h₂ : HasSoftCurrentPole O₂ k H₂) :
    HasSoftCurrentPole (fun Δ z zBar ↦ O₁ Δ z zBar - O₂ Δ z zBar) k
      (fun z zBar ↦ H₁ z zBar - H₂ z zBar) := by
  intro z zBar
  simpa [smul_sub] using (h₁ z zBar).sub (h₂ z zBar)

/-- Complex scalar linearity of soft current residues. -/
theorem HasSoftCurrentPole.const_smul {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H : ℂ → ℂ → E} (c : ℂ)
    (h : HasSoftCurrentPole O k H) :
    HasSoftCurrentPole (fun Δ z zBar ↦ c • O Δ z zBar) k (fun z zBar ↦ c • H z zBar) := by
  intro z zBar
  have hcomm : ∀ ε : ℂ, ε • (c • O (k + ε) z zBar) = c • (ε • O (k + ε) z zBar) := fun ε ↦
    smul_comm ε c _
  simpa [hcomm] using (h z zBar).const_smul c

/-- Any family $R$ having a finite punctured limit as $\Delta \to k$ has zero soft current residue
at $\Delta = k$. -/
theorem hasSoftCurrentPole_zero_of_tendsto {R : ℂ → ℂ → ℂ → E} {k : ℂ} {R₀ : ℂ → ℂ → E}
    (hR : ∀ z zBar, Tendsto (fun Δ ↦ R Δ z zBar) (𝓝[≠] k) (𝓝 (R₀ z zBar))) :
    HasSoftCurrentPole R k (fun _ _ ↦ 0) := by
  rw [hasSoftCurrentPole_iff_tendsto_sub]
  intro z zBar
  simpa using (tendsto_sub_const_nhdsWithin_zero k).smul (hR z zBar)

/-- Simple-pole extraction: if $\mathcal{O}_\Delta(z, \bar z) = (\Delta - k)^{-1} H(z, \bar z) +
R_\Delta(z, \bar z)$ for $\Delta \neq k$ where $R_\Delta(z, \bar z)$ converges as $\Delta \to k$,
then $\mathcal{O}$ has soft current pole $H$ at $\Delta = k$. -/
theorem hasSoftCurrentPole_of_simplePole {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H : ℂ → ℂ → E}
    {R : ℂ → ℂ → ℂ → E} {R₀ : ℂ → ℂ → E}
    (hO : ∀ Δ ≠ k, ∀ z zBar, O Δ z zBar = (Δ - k)⁻¹ • H z zBar + R Δ z zBar)
    (hR : ∀ z zBar, Tendsto (fun Δ ↦ R Δ z zBar) (𝓝[≠] k) (𝓝 (R₀ z zBar))) :
    HasSoftCurrentPole O k H := by
  rw [hasSoftCurrentPole_iff_tendsto_sub]
  intro z zBar
  have hlim : Tendsto (fun Δ : ℂ ↦ H z zBar + (Δ - k) • R Δ z zBar) (𝓝[≠] k) (𝓝 (H z zBar)) := by
    simpa using tendsto_const_nhds.add ((tendsto_sub_const_nhdsWithin_zero k).smul (hR z zBar))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hne : Δ - k ≠ 0 := sub_ne_zero.mpr hΔ
  rw [hO Δ hΔ z zBar, smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Simple-pole evaluation of `softCurrentAt`: if $\mathcal{O}_\Delta(z, \bar z) =
(\Delta - k)^{-1} H(z, \bar z) + R_\Delta(z, \bar z)$ for $\Delta \neq k$ with $R_\Delta(z, \bar z)$
convergent at $\Delta = k$, then `softCurrentAt O k = H`. -/
theorem softCurrentAt_of_simplePole {O : ℂ → ℂ → ℂ → E} {k : ℂ} {H : ℂ → ℂ → E}
    {R : ℂ → ℂ → ℂ → E} {R₀ : ℂ → ℂ → E}
    (hO : ∀ Δ ≠ k, ∀ z zBar, O Δ z zBar = (Δ - k)⁻¹ • H z zBar + R Δ z zBar)
    (hR : ∀ z zBar, Tendsto (fun Δ ↦ R Δ z zBar) (𝓝[≠] k) (𝓝 (R₀ z zBar))) :
    softCurrentAt O k = H :=
  (hasSoftCurrentPole_of_simplePole hO hR).softCurrentAt_eq

/-- Unconditional non-vacuity witness showing that `HasSoftCurrentPole` and `softCurrentAt` are
jointly satisfiable on a non-trivial meromorphic operator family
$\mathcal{O}_\Delta(z, \bar z) = (\Delta - 1)^{-1} (z + 2 \bar z) + z \bar z$ with nonzero
soft current residue $H(z, \bar z) = z + 2 \bar z$. -/
theorem hasSoftCurrentPole_nonempty :
    ∃ (O : ℂ → ℂ → ℂ → ℂ) (k : ℂ) (H : ℂ → ℂ → ℂ),
      HasSoftCurrentPole O k H ∧ softCurrentAt O k = H ∧ H 1 1 ≠ 0 := by
  let H : ℂ → ℂ → ℂ := fun z zBar ↦ z + 2 * zBar
  let R : ℂ → ℂ → ℂ → ℂ := fun _ z zBar ↦ z * zBar
  let O : ℂ → ℂ → ℂ → ℂ := fun Δ z zBar ↦ (Δ - 1)⁻¹ * H z zBar + R Δ z zBar
  have hO : ∀ Δ ≠ (1 : ℂ), ∀ z zBar, O Δ z zBar = (Δ - 1)⁻¹ • H z zBar + R Δ z zBar :=
    fun _ _ _ _ ↦ rfl
  have hR : ∀ z zBar, Tendsto (fun Δ ↦ R Δ z zBar) (𝓝[≠] (1 : ℂ)) (𝓝 (R 1 z zBar)) :=
    fun _ _ ↦ tendsto_const_nhds
  refine ⟨O, 1, H, hasSoftCurrentPole_of_simplePole hO hR, softCurrentAt_of_simplePole hO hR,
    by norm_num [H]⟩

end SoftCurrent

/-! ### Normalized complex contour integral and Cauchy/Laurent residue calculus -/

section ContourResidue

private lemma two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma sub_ne_zero_of_mem_sphere {z c : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ sphere c R) :
    z - c ≠ 0 := by
  rw [mem_sphere_iff_norm] at hz
  intro h0
  rw [h0, norm_zero] at hz
  linarith

private lemma ne_zero_of_mem_sphere_zero {z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ sphere 0 R) :
    z ≠ 0 := by
  simpa using sub_ne_zero_of_mem_sphere hR hz

/-- Normalized complex contour integral
$\frac{1}{2\pi\mathrm{i}} \oint_{|z - c| = R} f(z)\,\mathrm{d}z$. -/
noncomputable def contourResidue (c : ℂ) (R : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z)

theorem contourResidue_def (c : ℂ) (R : ℝ) (f : ℂ → ℂ) :
    contourResidue c R f = (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z) :=
  rfl

/-- Congruence of `contourResidue` for functions agreeing on the circle $|z - c| = R$. -/
theorem contourResidue_congr {c : ℂ} {R : ℝ} {f g : ℂ → ℂ} (hR : 0 ≤ R)
    (h : EqOn f g (sphere c R)) :
    contourResidue c R f = contourResidue c R g := by
  simp only [contourResidue, circleIntegral.integral_congr hR h]

@[simp, grind =]
theorem contourResidue_zero (c : ℂ) (R : ℝ) :
    contourResidue c R (fun _ ↦ 0) = 0 := by
  simp [contourResidue, circleIntegral]

/-- Additivity of `contourResidue` for circle-integrable functions. -/
theorem contourResidue_add {c : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    contourResidue c R (fun z ↦ f z + g z) = contourResidue c R f + contourResidue c R g := by
  rw [contourResidue, circleIntegral.integral_add hf hg, mul_add]
  rfl

/-- Subtraction law for `contourResidue` on circle-integrable functions. -/
theorem contourResidue_sub {c : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    contourResidue c R (fun z ↦ f z - g z) = contourResidue c R f - contourResidue c R g := by
  rw [contourResidue, circleIntegral.integral_sub hf hg, mul_sub]
  rfl

@[simp]
theorem contourResidue_const_mul (c : ℂ) (R : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    contourResidue c R (fun z ↦ a * f z) = a * contourResidue c R f := by
  rw [contourResidue, circleIntegral.integral_const_mul, contourResidue, mul_left_comm]

@[simp]
theorem contourResidue_mul_const (c : ℂ) (R : ℝ) (f : ℂ → ℂ) (a : ℂ) :
    contourResidue c R (fun z ↦ f z * a) = contourResidue c R f * a := by
  simp [mul_comm]

/-- Finite-sum linearity of `contourResidue` under circle integrability of each summand. -/
theorem contourResidue_finset_sum {ι : Type*} (s : Finset ι) (c : ℂ) (R : ℝ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    contourResidue c R (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, contourResidue c R (f i) := by
  rw [contourResidue, circleIntegral.integral_fun_sum hf, Finset.mul_sum]
  rfl

/-- Exact Laurent monomial evaluation: for $R > 0$ and $n \in \mathbb{Z}$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|z - c| = R} (z - c)^n\,\mathrm{d}z = \delta_{n, -1}$. -/
theorem contourResidue_sub_zpow (c : ℂ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    contourResidue c R (fun z ↦ (z - c) ^ n) = if n = -1 then 1 else 0 := by
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte, contourResidue, zpow_neg_one]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR),
      inv_mul_cancel₀ two_pi_I_ne_zero]
  · simp only [hn, ↓reduceIte, contourResidue, circleIntegral.integral_sub_zpow_of_ne hn, mul_zero]

/-- Laurent monomial evaluation around the origin: for $R > 0$ and $n \in \mathbb{Z}$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|z| = R} z^n\,\mathrm{d}z = \delta_{n, -1}$. -/
theorem contourResidue_zpow_zero {R : ℝ} (hR : 0 < R) (n : ℤ) :
    contourResidue 0 R (fun z ↦ z ^ n) = if n = -1 then 1 else 0 := by
  simpa using contourResidue_sub_zpow 0 hR n

/-- Simple-pole Cauchy residue around $w$: for $R > 0$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|z - w| = R} (z - w)^{-1}\,\mathrm{d}z = 1$. -/
theorem contourResidue_inv_sub (w : ℂ) {R : ℝ} (hR : 0 < R) :
    contourResidue w R (fun z ↦ (z - w)⁻¹) = 1 := by
  simpa [zpow_neg_one] using contourResidue_sub_zpow w hR (-1)

/-- Laurent pole evaluation for shifted exponents $-p + x - 1$: for $R > 0$ and
$p, x \in \mathbb{N}$, $\frac{1}{2\pi\mathrm{i}} \oint_{|\bar z - \bar w| = R}
(\bar z - \bar w)^{-p + x - 1}\,\mathrm{d}\bar z = \delta_{p, x}$. -/
theorem contourResidue_sub_zpow_neg_succ (wBar : ℂ) {R : ℝ} (hR : 0 < R) (p x : ℕ) :
    contourResidue wBar R (fun zBar ↦ (zBar - wBar) ^ (-(p : ℤ) + x - 1)) =
      if p = x then 1 else 0 := by
  rw [contourResidue_sub_zpow wBar hR]
  have hiff : (-(p : ℤ) + (x : ℤ) - 1 = -1) ↔ p = x := by omega
  simp [hiff]

/-- Natural-power reciprocal pole evaluation: for $R > 0$ and $x \le p$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|\bar z - \bar w| = R} ((\bar z - \bar w)^{p - x + 1})^{-1}
\,\mathrm{d}\bar z = \delta_{p, x}$. -/
theorem contourResidue_inv_sub_pow_sub_add_one (wBar : ℂ) {R : ℝ} (hR : 0 < R) {x p : ℕ}
    (hxp : x ≤ p) :
    contourResidue wBar R (fun zBar ↦ ((zBar - wBar) ^ (p - x + 1))⁻¹) =
      if p = x then 1 else 0 := by
  have heq : (fun zBar : ℂ ↦ ((zBar - wBar) ^ (p - x + 1))⁻¹) =
      (fun zBar : ℂ ↦ (zBar - wBar) ^ (-(p : ℤ) + x - 1)) := by
    funext zBar
    have hexp : -(p : ℤ) + (x : ℤ) - 1 = -(((p - x + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [heq, contourResidue_sub_zpow_neg_succ wBar hR p x]

private lemma circleIntegrable_const_mul_sub_zpow {c : ℂ} {R : ℝ} (hR : 0 < R) (a : ℂ) (n : ℤ) :
    CircleIntegrable (fun z ↦ a * (z - c) ^ n) c R := by
  refine ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul ?_)
  intro z hz
  exact ((continuousAt_id.sub continuousAt_const).zpow₀ n
    (Or.inl (sub_ne_zero_of_mem_sphere hR hz))).continuousWithinAt

private lemma circleIntegrable_const_mul_zpow_zero {R : ℝ} (hR : 0 < R) (a : ℂ) (n : ℤ) :
    CircleIntegrable (fun z ↦ a * z ^ n) 0 R := by
  simpa using circleIntegrable_const_mul_sub_zpow (c := 0) hR a n

/-- Residue extraction of the $(-1)$-power term from any finite Laurent polynomial around $0$. -/
theorem contourResidue_sum_zpow {ι : Type*} (s : Finset ι) (coeff : ι → ℂ) (exp : ι → ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    contourResidue 0 ε (fun zBar ↦ ∑ i ∈ s, coeff i * zBar ^ exp i) =
      ∑ i ∈ s, if exp i = -1 then coeff i else 0 := by
  rw [contourResidue_finset_sum s 0 ε (fun i zBar ↦ coeff i * zBar ^ exp i)
    (fun i _ ↦ circleIntegrable_const_mul_zpow_zero hε (coeff i) (exp i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contourResidue_const_mul, contourResidue_zpow_zero hε]
  split_ifs <;> simp

/-- Finite antiholomorphic MHV mode expansion
$\sum_{r = 0}^{-2\bar h} H_r(z)\, \bar z^{-2\bar h - r}$, where `twoNegHBar` represents the
nonnegative integer $-2\bar h$. -/
noncomputable def mhvModeExpansion (twoNegHBar : ℕ) (H_mode : ℕ → ℂ → ℂ) (z zBar : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (twoNegHBar + 1), H_mode r z * zBar ^ (twoNegHBar - r)

theorem mhvModeExpansion_def (twoNegHBar : ℕ) (H_mode : ℕ → ℂ → ℂ) (z zBar : ℂ) :
    mhvModeExpansion twoNegHBar H_mode z zBar =
      ∑ r ∈ Finset.range (twoNegHBar + 1), H_mode r z * zBar ^ (twoNegHBar - r) :=
  rfl

/-- Contour mode inversion for `mhvModeExpansion`: integrating against
$\bar z^{r_0 - (-2\bar h) - 1}$ around $0$ extracts `H_mode r₀ z` for $r_0 \le -2\bar h$ and $0$
otherwise. -/
theorem contourResidue_mhvModeExpansion (twoNegHBar r₀ : ℕ) (H_mode : ℕ → ℂ → ℂ) (z : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    contourResidue 0 ε
        (fun zBar ↦ zBar ^ ((r₀ : ℤ) - twoNegHBar - 1) *
          mhvModeExpansion twoNegHBar H_mode z zBar) =
      if r₀ ≤ twoNegHBar then H_mode r₀ z else 0 := by
  have hcongr : EqOn
      (fun zBar : ℂ ↦ zBar ^ ((r₀ : ℤ) - twoNegHBar - 1) *
        mhvModeExpansion twoNegHBar H_mode z zBar)
      (fun zBar : ℂ ↦ ∑ r ∈ Finset.range (twoNegHBar + 1),
        H_mode r z * zBar ^ ((r₀ : ℤ) - r - 1))
      (sphere 0 ε) := by
    intro zBar hzBar
    dsimp only
    have hz := ne_zero_of_mem_sphere_zero hε hzBar
    rw [mhvModeExpansion_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ twoNegHBar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← zpow_natCast zBar (twoNegHBar - r), mul_left_comm, ← zpow_add₀ hz]
    have hexp : (r₀ : ℤ) - (twoNegHBar : ℤ) - 1 + ((twoNegHBar - r : ℕ) : ℤ) =
        (r₀ : ℤ) - (r : ℤ) - 1 := by omega
    rw [hexp]
  rw [contourResidue_congr hε.le hcongr, contourResidue_sum_zpow _ _ _ hε]
  have hterm : ∀ r : ℕ, (if (r₀ : ℤ) - (r : ℤ) - 1 = -1 then H_mode r z else 0) =
      if r = r₀ then H_mode r z else 0 := by
    intro r
    have hiff : ((r₀ : ℤ) - (r : ℤ) - 1 = -1) ↔ r = r₀ := by omega
    simp [hiff]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- General finite integer-mode Laurent inversion around $0$: integrating
$\bar w^{m - 1} \sum_{j \in s} W_j \bar w^{-j - \mathrm{shift}}$ extracts $W_{m - \mathrm{shift}}$
when $m - \mathrm{shift} \in s$. -/
theorem contourResidue_laurentModeSum (s : Finset ℤ) (W_mode : ℤ → ℂ) (shift m : ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    contourResidue 0 ε (fun wBar ↦ wBar ^ (m - 1) * ∑ j ∈ s, W_mode j * wBar ^ (-j - shift)) =
      if m - shift ∈ s then W_mode (m - shift) else 0 := by
  have hcongr : EqOn
      (fun wBar : ℂ ↦ wBar ^ (m - 1) * ∑ j ∈ s, W_mode j * wBar ^ (-j - shift))
      (fun wBar : ℂ ↦ ∑ j ∈ s, W_mode j * wBar ^ (m - 1 - j - shift))
      (sphere 0 ε) := by
    intro wBar hwBar
    dsimp only
    have hw := ne_zero_of_mem_sphere_zero hε hwBar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← zpow_add₀ hw]
    ring_nf
  rw [contourResidue_congr hε.le hcongr, contourResidue_sum_zpow _ _ _ hε]
  have hterm : ∀ j : ℤ, (if m - 1 - j - shift = -1 then W_mode j else 0) =
      if j = m - shift then W_mode j else 0 := by
    intro j
    have hiff : (m - 1 - j - shift = -1) ↔ j = m - shift := by omega
    simp [hiff]
  simp only [hterm, Finset.sum_ite_eq']

/-- Cauchy--Goursat vanishing for `contourResidue`: if $f$ is complex-differentiable on the closed
disk $\overline{B}(c, R)$ with $R > 0$, then its normalized contour integral vanishes. -/
theorem contourResidue_eq_zero_of_differentiableOn {c : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) :
    contourResidue c R f = 0 := by
  have hdc : DiffContOnCl ℂ f (ball c R) := (hf.mono closure_ball_subset_closedBall).diffContOnCl
  rw [contourResidue, hdc.circleIntegral_eq_zero hR.le, mul_zero]

end ContourResidue

/-! ### 2D contour commutators -/

section TwoDCommutator

/-- 2D contour commutator with inner $\bar z$ contour of radius $\varepsilon_1$ around $0$, middle
$\bar w$ contour of radius $\varepsilon_2$ around $0$, and outer $z$ contour of radius $R_z$
around $w$. -/
noncomputable def twoDCommutatorZero (R_z ε₁ ε₂ : ℝ) (k₁ k₂ : ℤ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  contourResidue w R_z (fun z ↦
    contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar)))

/-- 2D contour commutator with inner $\bar w$ contour of radius $\varepsilon_2$ around $0$, middle
$\bar z$ contour of radius $\varepsilon_1$ around $0$, and outer $z$ contour of radius $R_z$
around $w$. -/
noncomputable def twoDCommutatorZeroOuterZBar (R_z ε₁ ε₂ : ℝ) (k₁ k₂ : ℤ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  contourResidue w R_z (fun z ↦
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
      contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar)))

/-- Radial-ordered 2D contour commutator with inner $\bar z$ contour of radius $R_{\bar z}$ around
$\bar w$, middle $\bar w$ contour of radius $\varepsilon_2$ around $0$, and outer $z$ contour of
radius $R_z$ around $w$. -/
noncomputable def twoDCommutatorRadial (R_z R_zBar ε₂ : ℝ) (k₁ k₂ : ℤ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  contourResidue w R_z (fun z ↦
    contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue wBar R_zBar (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar)))

theorem twoDCommutatorZero_def (R_z ε₁ ε₂ : ℝ) (k₁ k₂ : ℤ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ F w =
      contourResidue w R_z (fun z ↦
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar))) :=
  rfl

theorem twoDCommutatorZeroOuterZBar_def (R_z ε₁ ε₂ : ℝ) (k₁ k₂ : ℤ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) :
    twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂ F w =
      contourResidue w R_z (fun z ↦
        contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
          contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) * F z zBar w wBar))) :=
  rfl

theorem twoDCommutatorRadial_def (R_z R_zBar ε₂ : ℝ) (k₁ k₂ : ℤ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂ F w =
      contourResidue w R_z (fun z ↦
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue wBar R_zBar (fun zBar ↦ zBar ^ (k₁ - 1) * F z zBar w wBar))) :=
  rfl

@[simp]
theorem twoDCommutatorZero_const_mul (R_z ε₁ ε₂ : ℝ) (k₁ k₂ : ℤ) (c : ℂ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ (fun z zBar w' wBar ↦ c * F z zBar w' wBar) w =
      c * twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂ F w := by
  simp only [twoDCommutatorZero, mul_left_comm _ c, contourResidue_const_mul]

@[simp]
theorem twoDCommutatorZeroOuterZBar_const_mul (R_z ε₁ ε₂ : ℝ) (k₁ k₂ : ℤ) (c : ℂ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) :
    twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂ (fun z zBar w' wBar ↦ c * F z zBar w' wBar) w =
      c * twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂ F w := by
  simp only [twoDCommutatorZeroOuterZBar, mul_left_comm _ c, contourResidue_const_mul]

@[simp]
theorem twoDCommutatorRadial_const_mul (R_z R_zBar ε₂ : ℝ) (k₁ k₂ : ℤ) (c : ℂ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (w : ℂ) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂ (fun z zBar w' wBar ↦ c * F z zBar w' wBar) w =
      c * twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂ F w := by
  simp only [twoDCommutatorRadial, mul_left_comm _ c, contourResidue_const_mul]

end TwoDCommutator

/-! ### Iterated complex derivatives and Cauchy pole evaluations -/

section IteratedDerivativesAndPoles

private lemma descPochhammer_eval_neg_one (k : ℕ) :
    (descPochhammer ℂ k).eval (-1 : ℂ) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer ℂ (-1 : ℂ) k
  rw [neg_neg, ascPochhammer_eval_one] at h1
  calc
    (descPochhammer ℂ k).eval (-1 : ℂ)
      = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval (-1 : ℂ)) := by
          rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by rw [← h1]

private lemma sub_ne_zero_of_mem_closedBall_zero {z w : ℂ} {R : ℝ}
    (hz : z ∈ closedBall 0 R) (hw : R < ‖w‖) : z - w ≠ 0 := by
  rw [mem_closedBall_zero_iff] at hz
  intro hsub
  rw [sub_eq_zero.mp hsub] at hz
  linarith

/-- Iterated complex derivative of an arbitrary integer power $u \mapsto u^n$ away from $0$:
$\frac{\mathrm{d}^x}{\mathrm{d}u^x}(u^n)\big|_{u = t} = [n]_x\, t^{n - x}$. -/
theorem iteratedDeriv_zpow (n : ℤ) (x : ℕ) {t : ℂ} (ht : t ≠ 0) :
    iteratedDeriv x (fun u : ℂ ↦ u ^ n) t =
      (descPochhammer ℂ x).eval (n : ℂ) * t ^ (n - (x : ℤ)) := by
  induction x generalizing t with
  | zero => simp
  | succ x ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv x (fun u : ℂ ↦ u ^ n) =ᶠ[𝓝 t]
        fun u : ℂ ↦ (descPochhammer ℂ x).eval (n : ℂ) * u ^ (n - (x : ℤ)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds ht] with u hu
      exact ih hu
    rw [hev.deriv_eq,
      ((hasDerivAt_zpow (n - (x : ℤ)) t (Or.inl ht)).const_mul
        ((descPochhammer ℂ x).eval (n : ℂ))).deriv]
    rw [descPochhammer_succ_eval]
    have hexp : n - (x : ℤ) - 1 = n - ((x + 1 : ℕ) : ℤ) := by omega
    rw [hexp]
    push_cast
    ring

/-- Iterated complex derivative of $(u - \bar w)^n$ with respect to $u$ at $\bar z \neq \bar w$. -/
theorem iteratedDeriv_sub_zpow (n : ℤ) (k : ℕ) {zBar wBar : ℂ} (hne : zBar ≠ wBar) :
    iteratedDeriv k (fun u : ℂ ↦ (u - wBar) ^ n) zBar =
      (descPochhammer ℂ k).eval (n : ℂ) * (zBar - wBar) ^ (n - (k : ℤ)) := by
  have hshift := congrFun (iteratedDeriv_comp_sub_const k (fun u : ℂ ↦ u ^ n) wBar) zBar
  rw [hshift, iteratedDeriv_zpow n k (sub_ne_zero.mpr hne)]

/-- Iterated complex derivative of $(u - \bar w)^{-1}$ with respect to $u$ at
$\bar z \neq \bar w$:
$\frac{\partial^k}{\partial \bar z^k} (\bar z - \bar w)^{-1} =
(-1)^k k!\, (\bar z - \bar w)^{-k - 1}$. -/
theorem iteratedDeriv_inv_sub_left (k : ℕ) {zBar wBar : ℂ} (hne : zBar ≠ wBar) :
    iteratedDeriv k (fun u : ℂ ↦ (u - wBar)⁻¹) zBar =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * (zBar - wBar) ^ (-(k : ℤ) - 1) := by
  have hfun : (fun u : ℂ ↦ (u - wBar)⁻¹) = (fun u : ℂ ↦ (u - wBar) ^ (-1 : ℤ)) :=
    funext fun u ↦ (zpow_neg_one _).symm
  rw [hfun, iteratedDeriv_sub_zpow (-1) k hne]
  have hexp : (-1 : ℤ) - (k : ℤ) = -(k : ℤ) - 1 := by omega
  rw [hexp, Int.cast_neg, Int.cast_one, descPochhammer_eval_neg_one]

/-- Iterated complex derivative of $(\bar z - v)^{-1}$ with respect to $v$ at
$\bar w \neq \bar z$:
$\frac{\partial^k}{\partial \bar w^k} (\bar z - \bar w)^{-1} = k!\, (\bar z - \bar w)^{-k - 1}$. -/
theorem iteratedDeriv_inv_sub_right (k : ℕ) {zBar wBar : ℂ} (hne : zBar ≠ wBar) :
    iteratedDeriv k (fun v : ℂ ↦ (zBar - v)⁻¹) wBar =
      (k.factorial : ℂ) * (zBar - wBar) ^ (-(k : ℤ) - 1) := by
  have hfun : (fun v : ℂ ↦ (zBar - v)⁻¹) = (fun v : ℂ ↦ (zBar - v) ^ (-1 : ℤ)) :=
    funext fun v ↦ (zpow_neg_one _).symm
  have hshift := congrFun (iteratedDeriv_comp_const_sub k (fun u : ℂ ↦ u ^ (-1 : ℤ)) zBar) wBar
  rw [smul_eq_mul] at hshift
  rw [hfun, hshift, iteratedDeriv_zpow (-1) k (sub_ne_zero.mpr hne), Int.cast_neg, Int.cast_one,
    descPochhammer_eval_neg_one]
  have hexp : (-1 : ℤ) - (k : ℤ) = -(k : ℤ) - 1 := by omega
  rw [hexp, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- First complex derivative of $(\bar z - v)^{-1}$ with respect to $v$ at $\bar w \neq \bar z$:
$\frac{\partial}{\partial \bar w} (\bar z - \bar w)^{-1} = (\bar z - \bar w)^{-2}$. -/
theorem deriv_inv_sub_right {zBar wBar : ℂ} (hne : zBar ≠ wBar) :
    deriv (fun v : ℂ ↦ (zBar - v)⁻¹) wBar = (zBar - wBar) ^ (-2 : ℤ) := by
  simpa using iteratedDeriv_inv_sub_right 1 hne

/-- Cauchy derivative contour evaluation around $0$ for negative powers of $\bar z$: when
$0 < \varepsilon_1 < \|\bar w\|$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|\bar z| = \varepsilon_1} \bar z^{-a - 1}
(\bar z - \bar w)^{-r - 1}\,\mathrm{d}\bar z =
(-1)^{-r - 1 - a} \frac{[-r - 1]_a}{a!}\, \bar w^{-r - 1 - a}$. -/
theorem contourResidue_zero_neg_zpow_mul_sub_neg_pow {ε₁ : ℝ} {wBar : ℂ}
    (hε₁ : 0 < ε₁) (hwBar : ε₁ < ‖wBar‖) (a r : ℕ) :
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (-(a : ℤ) - 1) * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
      (-1 : ℂ) ^ (-(r : ℤ) - 1 - a) *
        ((descPochhammer ℂ a).eval (-(r : ℤ) - 1 : ℂ) / (a.factorial : ℂ)) *
        wBar ^ (-(r : ℤ) - 1 - (a : ℤ)) := by
  have hw_ne : wBar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwBar; linarith
  let f : ℂ → ℂ := fun zBar ↦ (zBar - wBar) ^ (-(r : ℤ) - 1)
  have hf_diff : DifferentiableOn ℂ f (closedBall 0 ε₁) := fun zBar hzBar ↦
    ((differentiableAt_id.sub_const wBar).zpow
      (Or.inl (sub_ne_zero_of_mem_closedBall_zero hzBar hwBar))).differentiableWithinAt
  have hfun : (fun zBar : ℂ ↦ zBar ^ (-(a : ℤ) - 1) * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
      (fun zBar : ℂ ↦ (1 / (zBar - 0) ^ (a + 1)) • f zBar) := by
    funext zBar
    have hexp : -(a : ℤ) - 1 = -(((a + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    simp [f, one_div]
  have hcauchy := hf_diff.circleIntegral_one_div_sub_center_pow_smul hε₁ a
  have hderiv : iteratedDeriv a f 0 =
      (descPochhammer ℂ a).eval (-(r : ℤ) - 1 : ℂ) * (-wBar) ^ (-(r : ℤ) - 1 - (a : ℤ)) := by
    simpa [f] using iteratedDeriv_sub_zpow (-(r : ℤ) - 1) a hw_ne.symm
  have hneg : (-wBar) ^ (-(r : ℤ) - 1 - (a : ℤ)) =
      (-1 : ℂ) ^ (-(r : ℤ) - 1 - (a : ℤ)) * wBar ^ (-(r : ℤ) - 1 - (a : ℤ)) := by
    rw [show (-wBar : ℂ) = (-1 : ℂ) * wBar by ring, mul_zpow]
  rw [contourResidue, hfun, hcauchy, smul_eq_mul, hderiv, hneg]
  have hfac : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have h2pi := two_pi_I_ne_zero
  field_simp [h2pi, hfac]

/-- Holomorphic vanishing around $0$ for nonnegative powers of $\bar z$ against
$(\bar z - \bar w)^{-r - 1}$ when $0 < \varepsilon_1 < \|\bar w\|$. -/
theorem contourResidue_zero_nonneg_zpow_mul_sub_neg_pow {ε₁ : ℝ} {wBar : ℂ}
    (hε₁ : 0 < ε₁) (hwBar : ε₁ < ‖wBar‖) (b r : ℕ) :
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (b : ℤ) * (zBar - wBar) ^ (-(r : ℤ) - 1)) = 0 := by
  refine contourResidue_eq_zero_of_differentiableOn hε₁ fun zBar hzBar ↦ ?_
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (b : ℤ)) zBar := by
    have heq : (fun u : ℂ ↦ u ^ (b : ℤ)) = (fun u : ℂ ↦ u ^ b) := funext fun u ↦ zpow_natCast u b
    rw [heq]
    fun_prop
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ (u - wBar) ^ (-(r : ℤ) - 1)) zBar :=
    (differentiableAt_id.sub_const wBar).zpow
      (Or.inl (sub_ne_zero_of_mem_closedBall_zero hzBar hwBar))
  exact (h1.mul h2).differentiableWithinAt

/-- Cauchy derivative contour evaluation around $\bar w$ for arbitrary integer powers $\bar z^m$:
when $0 < R_{\bar z} < \|\bar w\|$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|\bar z - \bar w| = R_{\bar z}} \bar z^m
(\bar z - \bar w)^{-r - 1}\,\mathrm{d}\bar z = \frac{[m]_r}{r!}\, \bar w^{m - r}$. -/
theorem contourResidue_wBar_zpow_mul_sub_neg_pow {R_zBar : ℝ} {wBar : ℂ}
    (hR : 0 < R_zBar) (hwBar : R_zBar < ‖wBar‖) (m : ℤ) (r : ℕ) :
    contourResidue wBar R_zBar (fun zBar ↦ zBar ^ m * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
      ((descPochhammer ℂ r).eval (m : ℂ) / (r.factorial : ℂ)) * wBar ^ (m - (r : ℤ)) := by
  have hw_ne : wBar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwBar; linarith
  let f : ℂ → ℂ := fun zBar ↦ zBar ^ m
  have hf_diff : DifferentiableOn ℂ f (closedBall wBar R_zBar) := by
    intro zBar hzBar
    have hzne : zBar ≠ 0 := by
      rw [mem_closedBall, dist_eq_norm] at hzBar
      intro h0
      rw [h0, zero_sub, norm_neg] at hzBar
      linarith
    exact (differentiableAt_id.zpow (Or.inl hzne)).differentiableWithinAt
  have hfun : (fun zBar : ℂ ↦ zBar ^ m * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
      (fun zBar : ℂ ↦ (1 / (zBar - wBar) ^ (r + 1)) • f zBar) := by
    funext zBar
    have hexp : -(r : ℤ) - 1 = -(((r + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
    simp [f, one_div, mul_comm]
  have hcauchy := hf_diff.circleIntegral_one_div_sub_center_pow_smul hR r
  rw [contourResidue, hfun, hcauchy, smul_eq_mul, iteratedDeriv_zpow m r hw_ne]
  have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2pi := two_pi_I_ne_zero
  field_simp [h2pi, hfac]

/-- Binomial polynomial contour evaluation around $0$: for $\varepsilon_1 > 0$, $\bar w \in
\mathbb{C}$, and $N, a \in \mathbb{N}$,
$\frac{1}{2\pi\mathrm{i}} \oint_{|\bar z| = \varepsilon_1} \bar z^{-a - 1} (\bar z - \bar w)^N
\,\mathrm{d}\bar z = (-1)^{N - a} \binom{N}{a} \bar w^{N - a}$ if $a \le N$ and $0$ otherwise. -/
theorem contourResidue_zero_neg_zpow_mul_sub_pow {ε₁ : ℝ} (hε₁ : 0 < ε₁) (wBar : ℂ) (N a : ℕ) :
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (-(a : ℤ) - 1) * (zBar - wBar) ^ N) =
      if a ≤ N then (-1 : ℂ) ^ (N - a) * (N.choose a : ℂ) * wBar ^ (N - a) else 0 := by
  have hcongr : EqOn
      (fun zBar : ℂ ↦ zBar ^ (-(a : ℤ) - 1) * (zBar - wBar) ^ N)
      (fun zBar : ℂ ↦ ∑ k ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) * wBar ^ (N - k)) * zBar ^ ((k : ℤ) - a - 1))
      (sphere 0 ε₁) := by
    intro zBar hzBar
    dsimp only
    have hz := ne_zero_of_mem_sphere_zero hε₁ hzBar
    rw [show zBar - wBar = zBar + (-wBar) by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-wBar : ℂ) = (-1 : ℂ) * wBar by ring, mul_pow, ← zpow_natCast zBar k]
    have hpow : zBar ^ (-(a : ℤ) - 1) * zBar ^ (k : ℤ) = zBar ^ ((k : ℤ) - (a : ℤ) - 1) := by
      rw [← zpow_add₀ hz]
      ring_nf
    calc
      zBar ^ (-(a : ℤ) - 1) * (zBar ^ (k : ℤ) * ((-1 : ℂ) ^ (N - k) * wBar ^ (N - k)) *
          (N.choose k : ℂ))
        = ((-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) * wBar ^ (N - k)) *
            (zBar ^ (-(a : ℤ) - 1) * zBar ^ (k : ℤ)) := by ring
      _ = ((-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) * wBar ^ (N - k)) *
            zBar ^ ((k : ℤ) - (a : ℤ) - 1) := by rw [hpow]
  rw [contourResidue_congr hε₁.le hcongr, contourResidue_sum_zpow _ _ _ hε₁]
  have hterm : ∀ k : ℕ,
      (if (k : ℤ) - (a : ℤ) - 1 = -1 then
        (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) * wBar ^ (N - k) else 0) =
      if k = a then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) * wBar ^ (N - k) else 0 := by
    intro k
    have hiff : ((k : ℤ) - (a : ℤ) - 1 = -1) ↔ k = a := by omega
    simp [hiff]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- Holomorphic vanishing around $0$ for nonnegative powers of $\bar z$ against
$(\bar z - \bar w)^N$. -/
theorem contourResidue_zero_nonneg_zpow_mul_sub_pow {ε₁ : ℝ} (hε₁ : 0 < ε₁) (wBar : ℂ)
    (N b : ℕ) :
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (b : ℤ) * (zBar - wBar) ^ N) = 0 := by
  refine contourResidue_eq_zero_of_differentiableOn hε₁ fun zBar _ ↦ ?_
  have heq : (fun u : ℂ ↦ u ^ (b : ℤ) * (u - wBar) ^ N) = (fun u : ℂ ↦ u ^ b * (u - wBar) ^ N) :=
    funext fun u ↦ by rw [zpow_natCast]
  rw [heq]
  exact DifferentiableAt.differentiableWithinAt (by fun_prop)

/-- General integer-exponent contour evaluation around $0$ against $(\bar z - \bar w)^N$. -/
theorem contourResidue_zero_zpow_mul_sub_pow {ε₁ : ℝ} (hε₁ : 0 < ε₁) (wBar : ℂ)
    (N : ℕ) (k₁ : ℤ) :
    contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ N) =
      if -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 then
        (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) * wBar ^ (N - (-k₁).toNat)
      else 0 := by
  by_cases hk : k₁ ≤ 0
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, k₁ = -(a : ℤ) := ⟨(-k₁).toNat, by omega⟩
    rw [contourResidue_zero_neg_zpow_mul_sub_pow hε₁ wBar N a]
    by_cases ha : a ≤ N
    · have hcond : -(N : ℤ) ≤ -(a : ℤ) ∧ -(a : ℤ) ≤ 0 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp
    · have hcond : ¬ (-(N : ℤ) ≤ -(a : ℤ) ∧ -(a : ℤ) ≤ 0) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false hcond)]
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, k₁ = (b : ℤ) + 1 := ⟨(k₁ - 1).toNat, by omega⟩
    have hcond : ¬ (-(N : ℤ) ≤ (b : ℤ) + 1 ∧ (b : ℤ) + 1 ≤ 0) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
      show (b : ℤ) + 1 - 1 = (b : ℤ) by ring,
      contourResidue_zero_nonneg_zpow_mul_sub_pow hε₁ wBar N b]

/-- Evaluation of the swapped 2D contour commutator `twoDCommutatorZeroOuterZBar` on the binomial
kernel $(z - w)^{-1} (\bar z - \bar w)^N \bar w^M$ for arbitrary $k_1, k_2, M \in \mathbb{Z}$ and
$N \in \mathbb{N}$. -/
theorem twoDCommutatorZeroOuterZBar_inv_sub_mul_sub_pow_mul_zpow {R_z ε₁ ε₂ : ℝ}
    (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k₁ k₂ M : ℤ) (N : ℕ) (w : ℂ) :
    twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ (z - w')⁻¹ * (zBar - wBar) ^ N * wBar ^ M) w =
      if -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 ∧ k₁ + k₂ + M + (N : ℤ) = 0 then
        (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ)
      else 0 := by
  have hinner : ∀ z zBar : ℂ,
      contourResidue 0 ε₂
        (fun wBar ↦ wBar ^ (k₂ - 1) * ((z - w)⁻¹ * (zBar - wBar) ^ N * wBar ^ M)) =
      (z - w)⁻¹ * ∑ j ∈ Finset.range (N + 1),
        (if k₂ + M + (j : ℤ) = 0 then
          (-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j) else 0) := by
    intro z zBar
    have hpull : (fun wBar : ℂ ↦ wBar ^ (k₂ - 1) * ((z - w)⁻¹ * (zBar - wBar) ^ N * wBar ^ M)) =
        (fun wBar : ℂ ↦ (z - w)⁻¹ * (wBar ^ (k₂ - 1) * ((zBar - wBar) ^ N * wBar ^ M))) := by
      funext wBar; ring
    rw [hpull, contourResidue_const_mul]
    congr 1
    have hcongr : EqOn
        (fun wBar : ℂ ↦ wBar ^ (k₂ - 1) * ((zBar - wBar) ^ N * wBar ^ M))
        (fun wBar : ℂ ↦ ∑ j ∈ Finset.range (N + 1),
          ((-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j)) * wBar ^ (k₂ + M + (j : ℤ) - 1))
        (sphere 0 ε₂) := by
      intro wBar hwBar
      dsimp only
      have hw := ne_zero_of_mem_sphere_zero hε₂ hwBar
      rw [show zBar - wBar = (-wBar) + zBar by ring, add_pow, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (-wBar : ℂ) = (-1 : ℂ) * wBar by ring, mul_pow, ← zpow_natCast wBar j]
      have hpow : wBar ^ (k₂ - 1) * (wBar ^ (j : ℤ) * wBar ^ M) =
          wBar ^ (k₂ + M + (j : ℤ) - 1) := by
        rw [← zpow_add₀ hw, ← zpow_add₀ hw]
        ring_nf
      calc
        wBar ^ (k₂ - 1) * (((-1 : ℂ) ^ j * wBar ^ (j : ℤ)) * zBar ^ (N - j) *
            (N.choose j : ℂ) * wBar ^ M)
          = ((-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j)) *
              (wBar ^ (k₂ - 1) * (wBar ^ (j : ℤ) * wBar ^ M)) := by ring
        _ = ((-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j)) *
              wBar ^ (k₂ + M + (j : ℤ) - 1) := by rw [hpow]
    rw [contourResidue_congr hε₂.le hcongr, contourResidue_sum_zpow _ _ _ hε₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (k₂ + M + (j : ℤ) - 1 = -1) ↔ k₂ + M + (j : ℤ) = 0 := by omega
    simp [hiff]
  have hmid : ∀ z : ℂ,
      contourResidue 0 ε₁ (fun zBar ↦ zBar ^ (k₁ - 1) *
        ((z - w)⁻¹ * ∑ j ∈ Finset.range (N + 1),
          (if k₂ + M + (j : ℤ) = 0 then
            (-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j) else 0))) =
      (z - w)⁻¹ * (if -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 ∧ k₁ + k₂ + M + (N : ℤ) = 0 then
        (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) else 0) := by
    intro z
    have hpull : (fun zBar : ℂ ↦ zBar ^ (k₁ - 1) *
          ((z - w)⁻¹ * ∑ j ∈ Finset.range (N + 1),
            (if k₂ + M + (j : ℤ) = 0 then
              (-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j) else 0))) =
        (fun zBar : ℂ ↦ (z - w)⁻¹ * (zBar ^ (k₁ - 1) * ∑ j ∈ Finset.range (N + 1),
          (if k₂ + M + (j : ℤ) = 0 then
            (-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j) else 0))) := by
      funext zBar; ring
    rw [hpull, contourResidue_const_mul]
    congr 1
    have hcongr : EqOn
        (fun zBar : ℂ ↦ zBar ^ (k₁ - 1) * ∑ j ∈ Finset.range (N + 1),
          (if k₂ + M + (j : ℤ) = 0 then
            (-1 : ℂ) ^ j * (N.choose j : ℂ) * zBar ^ (N - j) else 0))
        (fun zBar : ℂ ↦ ∑ j ∈ Finset.range (N + 1),
          (if k₂ + M + (j : ℤ) = 0 then (-1 : ℂ) ^ j * (N.choose j : ℂ) else 0) *
            zBar ^ (k₁ + ((N - j : ℕ) : ℤ) - 1))
        (sphere 0 ε₁) := by
      intro zBar hzBar
      dsimp only
      have hz := ne_zero_of_mem_sphere_zero hε₁ hzBar
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [← zpow_natCast zBar (N - j), mul_left_comm, ← zpow_add₀ hz]
        ring_nf
      · simp
    rw [contourResidue_congr hε₁.le hcongr, contourResidue_sum_zpow _ _ _ hε₁]
    by_cases hcond : -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 ∧ k₁ + k₂ + M + (N : ℤ) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      rcases hcond with ⟨hkN, hk0, hsum⟩
      let j₀ : ℕ := N - (-k₁).toNat
      have hj₀_mem : j₀ ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single j₀]
      · have hj₀_k₁ : k₁ + ((N - j₀ : ℕ) : ℤ) - 1 = -1 := by omega
        have hj₀_k₂ : k₂ + M + (j₀ : ℤ) = 0 := by omega
        have hchoose : N.choose j₀ = N.choose (-k₁).toNat := Nat.choose_symm (by omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj₀_k₁),
          ite_eq_left_of_eq_true _ _ (eq_true hj₀_k₂), hchoose]
      · intro j hj hne
        have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hnot : ¬ (k₁ + ((N - j : ℕ) : ℤ) - 1 = -1) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · intro hnotmem
        exact False.elim (hnotmem hj₀_mem)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases h1 : k₁ + ((N - j : ℕ) : ℤ) - 1 = -1
      · have h2 : ¬ (k₂ + M + (j : ℤ) = 0) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  simp only [twoDCommutatorZeroOuterZBar, hinner, hmid, contourResidue_mul_const,
    contourResidue_inv_sub w hRz, one_mul]

/-- Agreement of the unswapped `twoDCommutatorZero` and swapped `twoDCommutatorZeroOuterZBar` on
the binomial kernel $(z - w)^{-1} (\bar z - \bar w)^N \bar w^M$. -/
theorem twoDCommutatorZero_inv_sub_mul_sub_pow_mul_zpow {R_z ε₁ ε₂ : ℝ}
    (hRz : 0 < R_z) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k₁ k₂ M : ℤ) (N : ℕ) (w : ℂ) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ (z - w')⁻¹ * (zBar - wBar) ^ N * wBar ^ M) w =
      twoDCommutatorZeroOuterZBar R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦ (z - w')⁻¹ * (zBar - wBar) ^ N * wBar ^ M) w := by
  rw [twoDCommutatorZeroOuterZBar_inv_sub_mul_sub_pow_mul_zpow hRz hε₁ hε₂ k₁ k₂ M N w]
  have hinner : ∀ z wBar : ℂ,
      contourResidue 0 ε₁
        (fun zBar ↦ zBar ^ (k₁ - 1) * ((z - w)⁻¹ * (zBar - wBar) ^ N * wBar ^ M)) =
      (z - w)⁻¹ * wBar ^ M *
        (if -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 then
          (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) * wBar ^ (N - (-k₁).toNat)
        else 0) := by
    intro z wBar
    have hpull : (fun zBar : ℂ ↦ zBar ^ (k₁ - 1) * ((z - w)⁻¹ * (zBar - wBar) ^ N * wBar ^ M)) =
        (fun zBar : ℂ ↦ ((z - w)⁻¹ * wBar ^ M) * (zBar ^ (k₁ - 1) * (zBar - wBar) ^ N)) := by
      funext zBar; ring
    rw [hpull, contourResidue_const_mul, contourResidue_zero_zpow_mul_sub_pow hε₁ wBar N k₁]
  simp only [twoDCommutatorZero, hinner]
  by_cases hk : -(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0
  · simp only [hk, and_self, ↓reduceIte, true_and]
    have hmid : ∀ z : ℂ,
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          ((z - w)⁻¹ * wBar ^ M *
            ((-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) *
              wBar ^ (N - (-k₁).toNat)))) =
        (z - w)⁻¹ *
          (if k₁ + k₂ + M + (N : ℤ) = 0 then
            (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ) else 0) := by
      intro z
      let C : ℂ := (-1 : ℂ) ^ (N - (-k₁).toNat) * (N.choose (-k₁).toNat : ℂ)
      have hcongr : EqOn
          (fun wBar : ℂ ↦ wBar ^ (k₂ - 1) *
            ((z - w)⁻¹ * wBar ^ M * (C * wBar ^ (N - (-k₁).toNat))))
          (fun wBar : ℂ ↦ ((z - w)⁻¹ * C) * wBar ^ (k₁ + k₂ + M + (N : ℤ) - 1))
          (sphere 0 ε₂) := by
        intro wBar hwBar
        dsimp only
        have hw := ne_zero_of_mem_sphere_zero hε₂ hwBar
        rw [← zpow_natCast wBar (N - (-k₁).toNat)]
        have hexp : (k₂ - 1) + (M + ((N - (-k₁).toNat : ℕ) : ℤ)) =
            k₁ + k₂ + M + (N : ℤ) - 1 := by omega
        calc
          wBar ^ (k₂ - 1) * ((z - w)⁻¹ * wBar ^ M * (C * wBar ^ ((N - (-k₁).toNat : ℕ) : ℤ)))
            = ((z - w)⁻¹ * C) *
                (wBar ^ (k₂ - 1) * (wBar ^ M * wBar ^ ((N - (-k₁).toNat : ℕ) : ℤ))) := by ring
          _ = ((z - w)⁻¹ * C) * wBar ^ (k₁ + k₂ + M + (N : ℤ) - 1) := by
                rw [← zpow_add₀ hw, ← zpow_add₀ hw, hexp]
      rw [contourResidue_congr hε₂.le hcongr, contourResidue_const_mul,
        contourResidue_zpow_zero hε₂]
      have hiff : (k₁ + k₂ + M + (N : ℤ) - 1 = -1) ↔ k₁ + k₂ + M + (N : ℤ) = 0 := by omega
      simp only [hiff, C]
      split_ifs <;> ring
    simp only [hmid, contourResidue_mul_const, contourResidue_inv_sub w hRz, one_mul]
  · have hnot : ¬ (-(N : ℤ) ≤ k₁ ∧ k₁ ≤ 0 ∧ k₁ + k₂ + M + (N : ℤ) = 0) := fun h ↦
      hk ⟨h.1, h.2.1⟩
    simp [hk, hnot]

/-- Exact contour evaluation around $\bar w$ of the mixed iterated derivative
$\partial_{\bar z}^{p - x} \partial_{\bar w}^x \left(\frac{f(\bar w)}{\bar z - \bar w}\right)$ for
$x \le p$ and smooth/holomorphic $f$ at $\bar w$: all higher Leibniz poles vanish under contour
integration, leaving $\delta_{p, x}\, f^{(p)}(\bar w)$. -/
theorem contourResidue_mixedIteratedDeriv_div_sub {wBar : ℂ} {R : ℝ} (hR : 0 < R)
    {x p : ℕ} (hxp : x ≤ p) {f : ℂ → ℂ} (hf : ContDiffAt ℂ x f wBar) :
    contourResidue wBar R
        (fun zBar ↦ iteratedDeriv (p - x)
          (fun u ↦ iteratedDeriv x (fun v ↦ (u - v)⁻¹ * f v) wBar) zBar) =
      if p = x then iteratedDeriv p f wBar else 0 := by
  have hcongr : EqOn
      (fun zBar : ℂ ↦ iteratedDeriv (p - x)
        (fun u ↦ iteratedDeriv x (fun v ↦ (u - v)⁻¹ * f v) wBar) zBar)
      (fun zBar : ℂ ↦ ∑ j ∈ Finset.range (x + 1),
        ((x.choose j : ℂ) * (j.factorial : ℂ) * iteratedDeriv (x - j) f wBar *
          (descPochhammer ℂ (p - x)).eval (-(j : ℤ) - 1 : ℂ)) *
          (zBar - wBar) ^ (-(j : ℤ) - 1 - ((p - x : ℕ) : ℤ)))
      (sphere wBar R) := by
    intro zBar hzBar
    dsimp only
    have hne : zBar ≠ wBar := sub_ne_zero.mp (sub_ne_zero_of_mem_sphere hR hzBar)
    have hev : (fun u : ℂ ↦ iteratedDeriv x (fun v ↦ (u - v)⁻¹ * f v) wBar) =ᶠ[𝓝 zBar]
        (fun u : ℂ ↦ ∑ j ∈ Finset.range (x + 1),
          ((x.choose j : ℂ) * (j.factorial : ℂ) * iteratedDeriv (x - j) f wBar) *
            (u - wBar) ^ (-(j : ℤ) - 1)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hne] with u hu
      have hcd : ContDiffAt ℂ x (fun v : ℂ ↦ (u - v)⁻¹) wBar :=
        (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hu)
      rw [show (fun v : ℂ ↦ (u - v)⁻¹ * f v) = ((fun v : ℂ ↦ (u - v)⁻¹) * f) from rfl,
        iteratedDeriv_mul hcd hf]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_inv_sub_right j hu]
      ring
    rw [hev.iteratedDeriv_eq (p - x)]
    have hcd_sum : ∀ j ∈ Finset.range (x + 1),
        ContDiffAt ℂ (p - x)
          (fun u : ℂ ↦ ((x.choose j : ℂ) * (j.factorial : ℂ) * iteratedDeriv (x - j) f wBar) *
            (u - wBar) ^ (-(j : ℤ) - 1)) zBar := by
      intro j _
      have hsub_ne : zBar - wBar ≠ 0 := sub_ne_zero.mpr hne
      have hpow_eq : (fun u : ℂ ↦ (u - wBar) ^ (-(j : ℤ) - 1)) =
          (fun u : ℂ ↦ ((u - wBar) ^ (j + 1))⁻¹) := by
        funext u
        have hexp : -(j : ℤ) - 1 = -(((j + 1 : ℕ) : ℤ)) := by omega
        rw [hexp, zpow_neg, zpow_natCast]
      refine contDiffAt_const.mul ?_
      rw [hpow_eq]
      exact ((contDiffAt_id.sub contDiffAt_const).pow (j + 1)).inv (pow_ne_zero _ hsub_ne)
    rw [iteratedDeriv_fun_sum hcd_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_zpow (-(j : ℤ) - 1) (p - x) hne]
    push_cast
    ring
  rw [contourResidue_congr hR.le hcongr,
    contourResidue_finset_sum _ wBar R _
      (fun j _ ↦ circleIntegrable_const_mul_sub_zpow hR _ _)]
  by_cases hpx : p = x
  · subst hpx
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Finset.sum_eq_single 0]
    · rw [contourResidue_const_mul, contourResidue_sub_zpow wBar hR]
      simp
    · intro j _ hj0
      rw [contourResidue_const_mul, contourResidue_sub_zpow wBar hR]
      have hnot : ¬ (-(j : ℤ) - 1 - ((p - p : ℕ) : ℤ) = -1) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    · simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpx)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [contourResidue_const_mul, contourResidue_sub_zpow wBar hR]
    have hnot : ¬ (-(j : ℤ) - 1 - ((p - x : ℕ) : ℤ) = -1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]

end IteratedDerivativesAndPoles

/-! ### Light-transform Euler--Beta integral and factorial normalization -/

section LightTransformBeta

private lemma hasDerivAt_one_add (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t :=
  ((hasDerivAt_id t).const_add (1 : ℝ)).congr_deriv (by ring)

private lemma hasDerivAt_neg_inv_one_add_pow (b : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ ↦ -(((b + 1 : ℝ) * (1 + x) ^ (b + 1))⁻¹))
      (1 / (1 + t) ^ (b + 2)) t := by
  have hpos : 0 < 1 + t := by linarith
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (b + 1))
      (((b + 1 : ℕ) : ℝ) * (1 + t) ^ b) t :=
    ((hasDerivAt_one_add t).pow (b + 1)).congr_deriv (by simp)
  have hmul : HasDerivAt (fun x : ℝ ↦ (b + 1 : ℝ) * (1 + x) ^ (b + 1))
      ((b + 1 : ℝ) * (((b + 1 : ℕ) : ℝ) * (1 + t) ^ b)) t :=
    hpow.const_mul (b + 1 : ℝ)
  have hne : (b + 1 : ℝ) * (1 + t) ^ (b + 1) ≠ 0 := by positivity
  refine (hmul.inv hne).neg.congr_deriv ?_
  have hb1 : (b + 1 : ℝ) ≠ 0 := by positivity
  have ht1 : (1 + t : ℝ) ≠ 0 := hpos.ne'
  push_cast
  field_simp [hb1, ht1]
  ring

private lemma tendsto_inv_one_add_pow_atTop (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun t : ℝ ↦ ((1 + t) ^ n)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hn).comp h1)

private lemma tendsto_neg_inv_mul_one_add_pow_atTop (b : ℕ) :
    Tendsto (fun t : ℝ ↦ -(((b + 1 : ℝ) * (1 + t) ^ (b + 1))⁻¹)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ -((b + 1 : ℝ)⁻¹) * ((1 + t) ^ (b + 1))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_one_add_pow_atTop (b + 1) (Nat.succ_ne_zero b)).const_mul
      (-((b + 1 : ℝ)⁻¹))
  exact h0.congr fun t ↦ by rw [mul_inv, ← neg_mul]

private lemma one_div_one_add_pow_nonneg (n : ℕ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    0 ≤ 1 / (1 + t) ^ n := by
  have hpos : 0 < 1 + t := by
    have ht0 : 0 < t := ht
    linarith
  positivity

private lemma integrableOn_inv_one_add_pow_add_two (b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ 1 / (1 + t) ^ (b + 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht ↦ hasDerivAt_neg_inv_one_add_pow b (mem_Ici.mp ht))
    (fun _ ht ↦ one_div_one_add_pow_nonneg (b + 2) ht)
    (tendsto_neg_inv_mul_one_add_pow_atTop b)

/-- Lebesgue integrability of the Euler--Beta light-transform kernel
$t \mapsto t^a / (1 + t)^{a + b + 2}$ on $(0, \infty)$ for all $a, b \in \mathbb{N}$. -/
theorem integrableOn_lightTransformBetaKernel (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ a / (1 + t) ^ (a + b + 2)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_inv_one_add_pow_add_two b).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    have hne : (1 + t) ^ (a + b + 2) ≠ 0 := by
      have : 0 < 1 + t := by linarith
      positivity
    exact ((continuousAt_id.pow a).div ((continuousAt_const.add continuousAt_id).pow _)
      hne).continuousWithinAt
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have h1t : 0 < 1 + t := by linarith
    have hnonneg : 0 ≤ t ^ a / (1 + t) ^ (a + b + 2) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hpow : t ^ a ≤ (1 + t) ^ a :=
      pow_le_pow_left₀ ht0.le (by linarith) a
    have hsplit : (1 + t) ^ (a + b + 2) = (1 + t) ^ a * (1 + t) ^ (b + 2) := by
      rw [Nat.add_assoc, pow_add]
    calc
      t ^ a / (1 + t) ^ (a + b + 2)
        ≤ (1 + t) ^ a / ((1 + t) ^ a * (1 + t) ^ (b + 2)) := by
            rw [hsplit]
            exact div_le_div_of_nonneg_right hpow (by positivity)
      _ = 1 / (1 + t) ^ (b + 2) := by
            have hane : (1 + t) ^ a ≠ 0 := by positivity
            field_simp [hane]

/-- Exact evaluation of the improper Euler--Beta integral on $(0, \infty)$:
$\int_0^\infty \frac{t^a}{(1 + t)^{a + b + 2}}\,\mathrm{d}t = \frac{a!\,b!}{(a + b + 1)!}$. -/
theorem lightTransformBetaIntegral_eq (a b : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2) =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction a with
  | zero =>
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun _ ht ↦ hasDerivAt_neg_inv_one_add_pow b (mem_Ici.mp ht))
      (fun _ ht ↦ one_div_one_add_pow_nonneg (b + 2) ht)
      (tendsto_neg_inv_mul_one_add_pow_atTop b)
    simp only [pow_zero, Nat.zero_add] at *
    rw [hint]
    simp only [add_zero, one_pow, mul_one, zero_sub, neg_neg, Nat.factorial_zero, Nat.cast_one,
      one_mul, Nat.factorial_succ]
    have hb_ne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1_ne : (b + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hb_ne, hb1_ne]
  | succ a ih =>
    let F : ℝ → ℝ := fun t ↦ -(t ^ (a + 1) / ((a + b + 2 : ℝ) * (1 + t) ^ (a + b + 2)))
    let F' : ℝ → ℝ := fun t ↦
      -((a + 1 : ℝ) / (a + b + 2 : ℝ)) * (t ^ a / (1 + t) ^ (a + b + 2)) +
        t ^ (a + 1) / (1 + t) ^ (a + 1 + b + 2)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := by
      intro t ht
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      have h1t : 0 < 1 + t := by linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t :=
        ((hasDerivAt_id t).pow (a + 1)).congr_deriv (by simp)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (a + b + 2 : ℝ) * (1 + x) ^ (a + b + 2))
          ((a + b + 2 : ℝ) * (((a + b + 2 : ℕ) : ℝ) * (1 + t) ^ (a + b + 1))) t :=
        (((hasDerivAt_one_add t).pow (a + b + 2)).const_mul (a + b + 2 : ℝ)).congr_deriv
          (by simp)
      have hden_ne : (a + b + 2 : ℝ) * (1 + t) ^ (a + b + 2) ≠ 0 := by positivity
      refine (hd1.div hd2 hden_ne).neg.congr_deriv ?_
      have hab2_ne : (a + b + 2 : ℝ) ≠ 0 := by positivity
      have h1t_ne : (1 + t : ℝ) ≠ 0 := h1t.ne'
      have hexp : a + 1 + b + 2 = a + b + 3 := by omega
      dsimp only [F']
      rw [hexp]
      push_cast
      field_simp [hab2_ne, h1t_ne]
      ring
    have hF_lim : Tendsto F atTop (𝓝 0) := by
      have hlow : Tendsto (fun t : ℝ ↦ -(((1 + t) ^ (b + 1))⁻¹)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_one_add_pow_atTop (b + 1) (Nat.succ_ne_zero b)).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have ht0 : 0 ≤ t := mem_Ici.mp ht
        have h1t : 0 < 1 + t := by linarith
        dsimp only [F]
        refine neg_le_neg ?_
        have hpow : t ^ (a + 1) ≤ (1 + t) ^ (a + 1) :=
          pow_le_pow_left₀ ht0 (by linarith) (a + 1)
        have hsplit : (1 + t) ^ (a + b + 2) = (1 + t) ^ (a + 1) * (1 + t) ^ (b + 1) := by
          rw [show a + b + 2 = (a + 1) + (b + 1) by omega, pow_add]
        have hab2 : (1 : ℝ) ≤ (a + b + 2 : ℝ) := by
          exact_mod_cast (show 1 ≤ a + b + 2 by omega)
        calc
          t ^ (a + 1) / ((a + b + 2 : ℝ) * (1 + t) ^ (a + b + 2))
            ≤ (1 + t) ^ (a + 1) / (1 * ((1 + t) ^ (a + 1) * (1 + t) ^ (b + 1))) := by
                rw [hsplit]
                exact div_le_div₀ (by positivity) hpow (by positivity)
                  (mul_le_mul_of_nonneg_right hab2 (by positivity))
          _ = ((1 + t) ^ (b + 1))⁻¹ := by
                have hane : (1 + t) ^ (a + 1) ≠ 0 := by positivity
                field_simp [hane]
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have ht0 : 0 ≤ t := mem_Ici.mp ht
        have h1t : 0 < 1 + t := by linarith
        dsimp only [F]
        exact neg_nonpos.mpr (by positivity)
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ -((a + 1 : ℝ) / (a + b + 2 : ℝ)) * (t ^ a / (1 + t) ^ (a + b + 2)))
        (Ioi 0) :=
      (integrableOn_lightTransformBetaKernel a b).const_mul _
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ t ^ (a + 1) / (1 + t) ^ (a + 1 + b + 2)) (Ioi 0) :=
      integrableOn_lightTransformBetaKernel (a + 1) b
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) hF_lim
    have hF0 : F 0 = 0 := by
      simp [F, zero_pow (Nat.succ_ne_zero a)]
    rw [hF0, sub_zero] at hftc
    have hsplit_int : ∫ t in Ioi (0 : ℝ), F' t =
        -((a + 1 : ℝ) / (a + b + 2 : ℝ)) * (∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2)) +
          ∫ t in Ioi (0 : ℝ), t ^ (a + 1) / (1 + t) ^ (a + 1 + b + 2) := by
      dsimp only [F']
      rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul]
    rw [hsplit_int] at hftc
    have hrec : ∫ t in Ioi (0 : ℝ), t ^ (a + 1) / (1 + t) ^ (a + 1 + b + 2) =
        ((a + 1 : ℝ) / (a + b + 2 : ℝ)) *
          ∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2) := by
      linarith
    rw [hrec, ih]
    have hexp_fac : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [hexp_fac, Nat.factorial_succ (a + b + 1), Nat.factorial_succ a]
    have hab2_ne : (a + b + 2 : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((a + b + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hab2_ne, hfac_ne]
    ring

/-- Gamma-rescaled Euler--Beta factorial identity underlying light-transformed celestial modes:
for all $a, b \in \mathbb{N}$,
$\Gamma(a + b + 2) \int_0^\infty \frac{t^a}{(1 + t)^{a + b + 2}}\,\mathrm{d}t = a!\,b!$. -/
theorem gamma_mul_lightTransformBetaIntegral (a b : ℕ) :
    Real.Gamma (a + b + 2 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2) =
      (a.factorial * b.factorial : ℝ) := by
  rw [lightTransformBetaIntegral_eq]
  have hgamma : Real.Gamma (a + b + 2 : ℝ) = ((a + b + 1).factorial : ℝ) := by
    have harg : (a + b + 2 : ℝ) = ((a + b + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [harg, Real.Gamma_nat_eq_factorial]
  rw [hgamma]
  have hfac_ne : ((a + b + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_div_cancel₀ _ hfac_ne

/-- Negative-real-axis light-ray change of variables `\eqref{lighttransform}` on $(-\infty, 0)$
for $\bar z > 0$: substituting $\bar y = -\bar z t$ maps $(0, \infty)$ bijectively onto
$(-\infty, 0)$ and scales the Euler--Beta integral by $\bar z^{-(b + 1)}$. -/
theorem lightTransformNegRay_zpow_eq (a b : ℕ) {zBar : ℝ} (hz : 0 < zBar) :
    (∫ yBar in Iio (0 : ℝ), (-yBar) ^ a / (zBar - yBar) ^ (a + b + 2)) =
      zBar ^ (-(b + 1 : ℤ)) * ∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2) := by
  let φ : ℝ → ℝ := fun t ↦ -zBar * t
  have himg : φ '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext y
    simp only [φ, mem_image, mem_Ioi, mem_Iio]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      nlinarith
    · intro hy
      refine ⟨-y / zBar, div_pos (neg_pos.mpr hy) hz, ?_⟩
      field_simp [hz.ne']
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-zBar) (Ioi (0 : ℝ)) t := by
    intro t _
    exact ((hasDerivAt_id t).const_mul (-zBar)).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro t₁ _ t₂ _ hEq
    dsimp only [φ] at hEq
    have hne : -zBar ≠ 0 := neg_ne_zero.mpr hz.ne'
    exact mul_left_cancel₀ hne hEq
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun yBar : ℝ ↦ (-yBar) ^ a / (zBar - yBar) ^ (a + b + 2))
  rw [himg] at hsub
  rw [hsub, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul, abs_neg, abs_of_pos hz]
  dsimp only [φ]
  have hz_ne : zBar ≠ 0 := hz.ne'
  have hneg : -(-zBar * t) = zBar * t := by ring
  have hsub_eq : zBar - -zBar * t = zBar * (1 + t) := by ring
  rw [hneg, hsub_eq, mul_pow, mul_pow]
  have hzpow : zBar ^ (-(b + 1 : ℤ)) = (zBar ^ (b + 1))⁻¹ := by
    rw [show (b + 1 : ℤ) = ((b + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hsplit : zBar ^ (a + b + 2) = zBar ^ a * zBar ^ (b + 1) * zBar := by
    rw [show a + b + 2 = a + (b + 1) + 1 by omega, pow_add, pow_add, pow_one]
  rw [hzpow, hsplit]
  have hnum : zBar * (zBar ^ a * t ^ a / (zBar ^ a * zBar ^ (b + 1) * zBar * (1 + t) ^ (a + b +
    2))) =
      ((zBar * zBar ^ a) * t ^ a) /
        ((zBar * zBar ^ a) * (zBar ^ (b + 1) * (1 + t) ^ (a + b + 2))) := by
    ring
  rw [hnum, mul_div_mul_left _ _ (mul_ne_zero hz_ne (pow_ne_zero a hz_ne)),
    ← div_div, inv_mul_eq_div, div_right_comm]

/-- Gamma-rescaled negative-real-axis light-ray identity reproducing both the factorial mode
normalization $(-m + q - 1)!\,(m + q - 1)!$ (`\eqref{w-fourier-mode-def}`) and the antiholomorphic
mode power $\bar z^{-m - q}$ (`\eqref{w-mode-expansion}`) for $a = -m + q - 1$ and
$b = m + q - 1$:
$\Gamma(a + b + 2) \int_{-\infty}^0 \frac{(-\bar y)^a}{(\bar z - \bar y)^{a + b + 2}}\,
\mathrm{d}\bar y = a!\,b!\,\bar z^{-(b + 1)}$ for all $\bar z > 0$. -/
theorem gamma_mul_lightTransformNegRay_zpow_eq (a b : ℕ) {zBar : ℝ} (hz : 0 < zBar) :
    Real.Gamma (a + b + 2 : ℝ) *
        (∫ yBar in Iio (0 : ℝ), (-yBar) ^ a / (zBar - yBar) ^ (a + b + 2)) =
      (a.factorial * b.factorial : ℝ) * zBar ^ (-(b + 1 : ℤ)) := by
  rw [lightTransformNegRay_zpow_eq a b hz]
  calc
    Real.Gamma (a + b + 2 : ℝ) *
        (zBar ^ (-(b + 1 : ℤ)) * ∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2))
      = (Real.Gamma (a + b + 2 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ a / (1 + t) ^ (a + b + 2)) *
          zBar ^ (-(b + 1 : ℤ)) := by ring
    _ = (a.factorial * b.factorial : ℝ) * zBar ^ (-(b + 1 : ℤ)) := by
          rw [gamma_mul_lightTransformBetaIntegral]

end LightTransformBeta

end Papers.arxiv_2306_11693
