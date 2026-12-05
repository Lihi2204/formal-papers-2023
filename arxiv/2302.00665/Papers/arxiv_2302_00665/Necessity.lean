module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalin Rao, Vivekananda Roy, "Necessary and
   sufficient conditions for posterior propriety for generalized linear mixed models",
   arXiv:2302.00665 (v1), https://arxiv.org/abs/2302.00665v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00665.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2302_00665.Sufficiency

/-!
# Necessary Conditions for Posterior Propriety for GLMMs

This module formalizes Section 3 and its Appendix proofs from Yalin Rao and
Vivekananda Roy, *"Necessary and sufficient conditions for posterior propriety for generalized
linear mixed models"* (`arXiv:2302.00665v1`), establishing necessary conditions for posterior
propriety under an improper uniform prior $\pi(\beta) \propto 1$ on fixed effects:

1. **Binomial GLMMs (Section 3.1, Theorems 3 and 4)**:
   - `nece1_binomial` & `nece1_binomial_of_cdf_mem_Ioo` (Theorem 3, ):
     posterior propriety $0 < c(y) < \infty$ with $b_j \ge 0$ implies that $X$ has full column
     rank (`Function.Injective X.mulVec`, equivalently `X.rank = p`) and $a_j + q_j / 2 > 0$ for
     all $j = 1, \dots, r$.
   - `nece2_binomial` & `nece2_binomial_of_cdf_mem_Ioo` (Theorem 4, ):
     posterior propriety implies full column rank of $X$, the existence of a positive vector
     $e > 0$ with $e^\top X^*_\triangle = 0$, and $a_j + q_j / 2 > 0$ for all $j$ (generalizing
     the source statement by not requiring full column rank of $Z$).
   - `cor_nece1_binary` & `cor_nece2_binary` (Corollaries 3 and 4): specializations to binary
     responses ($m_i = 1$) using the unaugmented signed matrix $X^*$.
2. **Exponential-family GLMMs (Section 3.2, Theorem 5)**:
   - `nece_expFamily` & `nece_expFamily_of_lt_top` (Theorem 5, ):
     for general exponential-family GLMMs with proper random-effects covariance prior $\pi(\Psi)$,
     posterior propriety requires $\mathrm{rank}(X) = p$ (`Function.Injective X.mulVec`). Because
     shifting $\beta$ along a nonzero vector $h \in \ker(X)$ leaves $X\beta$ invariant, this holds
     for arbitrary measurable canonical/cumulant functions without even requiring monotonicity.

## Main declarations

- `Papers.arxiv_2302_00665.nece_fullRank_binomial`
- `Papers.arxiv_2302_00665.nece_hyperparam_binomial`
- `Papers.arxiv_2302_00665.nece_exists_pos_vecMul_matStarDelta`
- `Papers.arxiv_2302_00665.nece1_binomial`
- `Papers.arxiv_2302_00665.nece1_binomial_of_cdf_mem_Ioo`
- `Papers.arxiv_2302_00665.nece2_binomial`
- `Papers.arxiv_2302_00665.nece2_binomial_of_cdf_mem_Ioo`
- `Papers.arxiv_2302_00665.cor_nece1_binary`
- `Papers.arxiv_2302_00665.cor_nece2_binary`
- `Papers.arxiv_2302_00665.marginalConstExpFamily_pos`
- `Papers.arxiv_2302_00665.nece_expFamily`
- `Papers.arxiv_2302_00665.nece_expFamily_of_lt_top`

## Source correspondence

Anchored to `glmmpropriety_final.tex` (`arXiv:2302.00665v1`):
- Section 3.1 (, lines 493–549) and Appendix (lines 1184–1290):
  `nece1_binomial`, `nece2_binomial`, `cor_nece1_binary`, `cor_nece2_binary`.
- Section 3.2 (, lines 550–603) and Appendix (lines 1291–1319):
  `marginalConstExpFamily_pos`, `nece_expFamily`, `nece_expFamily_of_lt_top`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2302_00665

/-! ### 1. Ray-Monotonicity and Divergence Helpers -/

section NecessityHelpers

private lemma lintegral_ennreal_eq_zero_or_top_of_monotone_ray {p : ℕ} {G : (Fin p → ℝ) → ℝ≥0∞}
    (hG_meas : Measurable G)
    (hray : ∃ h : Fin p → ℝ, h ≠ 0 ∧
      ∀ (x : Fin p → ℝ) (s₁ s₂ : ℝ), s₁ ≤ s₂ → G (x + s₁ • h) ≤ G (x + s₂ • h)) :
    (∫⁻ x : Fin p → ℝ, G x) = 0 ∨ (∫⁻ x : Fin p → ℝ, G x) = ⊤ := by
  let f : (Fin p → ℝ) → ℝ := fun x ↦ (min (G x) 1).toReal
  have hf_meas : Measurable f := (hG_meas.min measurable_const).ennreal_toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_ofReal : ∀ x, ENNReal.ofReal (f x) = min (G x) 1 := fun x ↦
    ENNReal.ofReal_toReal (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  obtain ⟨h, hh_ne, hmono⟩ := hray
  have hf_ray : ∃ h : Fin p → ℝ, h ≠ 0 ∧
      ∀ (x : Fin p → ℝ) (s₁ s₂ : ℝ), s₁ ≤ s₂ → f (x + s₁ • h) ≤ f (x + s₂ • h) := by
    refine ⟨h, hh_ne, fun x s₁ s₂ hs ↦ ?_⟩
    exact (ENNReal.toReal_le_toReal
      (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
      (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne).mpr
      (min_le_min_right 1 (hmono x s₁ s₂ hs))
  rcases lintegral_eq_zero_or_top_of_monotone_ray hf_meas hf_nn hf_ray with h0 | htop
  · left
    have hae : (fun x : Fin p → ℝ ↦ ENNReal.ofReal (f x)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff hf_meas.ennreal_ofReal).mp h0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with x hx
    rw [hf_ofReal x, Pi.zero_apply, min_eq_iff] at hx
    rcases hx with ⟨hGx, _⟩ | ⟨h1, _⟩
    · exact hGx
    · exact absurd h1 one_ne_zero
  · right
    have hle : (∫⁻ x : Fin p → ℝ, ENNReal.ofReal (f x)) ≤ ∫⁻ x : Fin p → ℝ, G x :=
      lintegral_mono fun x ↦ (hf_ofReal x).le.trans (min_le_left _ _)
    rw [htop] at hle
    exact top_le_iff.mp hle

private lemma lintegral_mul_top_eq_zero_or_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x * ⊤ ∂μ) = 0 ∨ (∫⁻ x, f x * ⊤ ∂μ) = ⊤ := by
  let S : Set α := {x | f x ≠ 0}
  by_cases hS : μ S = 0
  · left
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hae : f =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      simpa [S] using hS
    filter_upwards [hae] with x hx
    simp [hx]
  · right
    have hS_meas : MeasurableSet S := (hf (measurableSet_singleton 0)).compl
    have htop_le : ⊤ ≤ ∫⁻ x, f x * ⊤ ∂μ := by
      calc
        (⊤ : ℝ≥0∞) = ⊤ * μ S := (ENNReal.top_mul hS).symm
        _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const S ⊤).symm
        _ = ∫⁻ x in S, f x * ⊤ ∂μ := by
          refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
          exact (ENNReal.mul_top hx).symm
        _ ≤ ∫⁻ x, f x * ⊤ ∂μ := setLIntegral_le_lintegral S _
    exact top_le_iff.mp htop_le

private lemma finset_prod_eq_top_of_mem_eq_top {ι : Type*} (s : Finset ι)
    {f : ι → ℝ≥0∞} {j₀ : ι} (hj₀ : j₀ ∈ s) (hf_top : f j₀ = ⊤)
    (hf_nz : ∀ j ∈ s, f j ≠ 0) :
    (∏ j ∈ s, f j) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hj₀ (Finset.notMem_empty j₀)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases Finset.mem_insert.mp hj₀ with rfl | hj₀s
    · rw [hf_top, ENNReal.top_mul
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf_nz j (Finset.mem_insert_of_mem hj))]
    · rw [ih hj₀s (fun j hj ↦ hf_nz j (Finset.mem_insert_of_mem hj)),
        ENNReal.mul_top (hf_nz a (Finset.mem_insert_self a s))]

private lemma exists_ne_zero_mulVec_eq_zero_of_not_injective {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (hX : ¬ Function.Injective X.mulVec) :
    ∃ h : Fin p → ℝ, h ≠ 0 ∧ X *ᵥ h = 0 := by
  have hlin : ¬ Function.Injective X.mulVecLin := hX
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hlin
  push Not at hlin
  obtain ⟨h, hh_ker, hh_ne⟩ := hlin
  exact ⟨h, hh_ne, LinearMap.mem_ker.mp hh_ker⟩

private lemma lintegral_posOrthant_pull_tau_inner {p r : ℕ} {q : Fin r → ℕ}
    (lik : (Fin p → ℝ) → (RandomIdx q → ℝ) → ℝ≥0∞) (hlik : Measurable (Function.uncurry lik))
    (pg : (Fin r → ℝ) → (RandomIdx q → ℝ) → ℝ≥0∞) (hpg : Measurable (Function.uncurry pg)) :
    (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, lik β u * pg τ u) =
      ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, lik β u * (∫⁻ τ in posOrthant r, pg τ u) := by
  have hg : Measurable (fun x : ((Fin r → ℝ) × (Fin p → ℝ)) × (RandomIdx q → ℝ) ↦
      lik x.1.2 x.2 * pg x.1.1 x.2) :=
    (hlik.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (hpg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hmid : Measurable (Function.uncurry fun (τ : Fin r → ℝ) (β : Fin p → ℝ) ↦
      ∫⁻ u : RandomIdx q → ℝ, lik β u * pg τ u) :=
    hg.lintegral_prod_right' (ν := volume)
  rw [lintegral_lintegral_swap (μ := volume.restrict (posOrthant r)) (ν := volume)
    hmid.aemeasurable]
  refine lintegral_congr fun β ↦ ?_
  have hβ_m : Measurable (Function.uncurry fun (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) ↦
      lik β u * pg τ u) :=
    hg.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (μ := volume.restrict (posOrthant r)) (ν := volume)
    hβ_m.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  exact lintegral_const_mul (lik β u)
    (hpg.comp (measurable_id.prodMk (measurable_const (a := u))))

private def gaussClosedAux {r : ℕ} (q : Fin r → ℕ) (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2) *
    ∏ j : Fin r, (τ j) ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2)

private lemma measurable_gaussClosedAux {r : ℕ} (q : Fin r → ℕ) :
    Measurable (Function.uncurry (gaussClosedAux q)) := by
  unfold Function.uncurry gaussClosedAux
  have hnorm := measurable_randomBlockNormSq (q := q)
  fun_prop

private lemma marginalConstBinomial_eq_lintegral_beta_outer {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (a b : Fin r → ℝ) :
    marginalConstBinomial F X Z m y a b =
      ∫⁻ β : Fin p → ℝ,
        ∫⁻ τ in posOrthant r, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (binomialCondLik F X Z m y β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
            gammaPowerPrior a b τ) := by
  have hgauss_meas := measurable_gaussClosedAux q
  have hlik_meas := measurable_binomialCondLik hF_meas X Z m y
  let g (τ : Fin r → ℝ) (β : Fin p → ℝ) (u : RandomIdx q → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (binomialCondLik F X Z m y β u * gaussClosedAux q τ u * gammaPowerPrior a b τ)
  have hg_meas : Measurable (fun x : ((Fin r → ℝ) × (Fin p → ℝ)) × (RandomIdx q → ℝ) ↦
      g x.1.1 x.1.2 x.2) :=
    Measurable.ennreal_ofReal
      (((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        ((measurable_gammaPowerPrior a b).comp (measurable_fst.comp measurable_fst)))
  have hmid_meas : Measurable (Function.uncurry fun (τ : Fin r → ℝ) (β : Fin p → ℝ) ↦
      ∫⁻ u : RandomIdx q → ℝ, g τ β u) :=
    hg_meas.lintegral_prod_right' (ν := volume)
  have heq1 :
      marginalConstBinomial F X Z m y a b =
        ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ, g τ β u := by
    rw [marginalConstBinomial_apply, marginalConstBinomialWithPrior_apply]
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    refine lintegral_congr fun β ↦ lintegral_congr fun u ↦ ?_
    dsimp only [g, gaussClosedAux]
    rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
  have heq2 :
      (∫⁻ β : Fin p → ℝ,
        ∫⁻ τ in posOrthant r, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (binomialCondLik F X Z m y β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
            gammaPowerPrior a b τ)) =
        ∫⁻ β : Fin p → ℝ, ∫⁻ τ in posOrthant r, ∫⁻ u : RandomIdx q → ℝ, g τ β u := by
    refine lintegral_congr fun β ↦ ?_
    refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    refine lintegral_congr fun u ↦ ?_
    dsimp only [g, gaussClosedAux]
    rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
  rw [heq1, heq2, lintegral_lintegral_swap (μ := volume.restrict (posOrthant r)) (ν := volume)
    hmid_meas.aemeasurable]

private lemma not_isProperPosterior_binomial_of_ray_mono {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (a b : Fin r → ℝ)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b))
    (h : Fin p → ℝ) (hh_ne : h ≠ 0)
    (hmono : ∀ (β : Fin p → ℝ) (u : RandomIdx q → ℝ) (s₁ s₂ : ℝ), s₁ ≤ s₂ →
      binomialCondLik F X Z m y (β + s₁ • h) u ≤ binomialCondLik F X Z m y (β + s₂ • h) u) :
    False := by
  have hgauss_meas := measurable_gaussClosedAux q
  have hlik_meas := measurable_binomialCondLik hF_meas X Z m y
  let G : (Fin p → ℝ) → ℝ≥0∞ := fun β ↦
    ∫⁻ τ in posOrthant r, ∫⁻ u : RandomIdx q → ℝ,
      ENNReal.ofReal (binomialCondLik F X Z m y β u *
        multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
        gammaPowerPrior a b τ)
  have hG_eq : G = fun β : Fin p → ℝ ↦
      ∫⁻ τ : Fin r → ℝ,
        ((posOrthant r).indicator (fun _ ↦ (1 : ℝ≥0∞)) τ *
          ∫⁻ u : RandomIdx q → ℝ,
            ENNReal.ofReal (binomialCondLik F X Z m y β u * gaussClosedAux q τ u *
              gammaPowerPrior a b τ)) := by
    ext β
    dsimp only [G]
    rw [← lintegral_indicator (measurableSet_posOrthant r)]
    refine lintegral_congr fun τ ↦ ?_
    by_cases hτ : τ ∈ posOrthant r
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, one_mul]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [gaussClosedAux]
      rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u]
    · simp [hτ]
  have hG_meas : Measurable G := by
    rw [hG_eq]
    let g_all (x : (Fin p → ℝ) × (Fin r → ℝ)) (u : RandomIdx q → ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (binomialCondLik F X Z m y x.1 u * gaussClosedAux q x.2 u *
        gammaPowerPrior a b x.2)
    have hg_all : Measurable (fun z : ((Fin p → ℝ) × (Fin r → ℝ)) × (RandomIdx q → ℝ) ↦
        g_all z.1 z.2) :=
      Measurable.ennreal_ofReal
        (((hlik_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hgauss_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          ((measurable_gammaPowerPrior a b).comp (measurable_snd.comp measurable_fst)))
    have hinner := hg_all.lintegral_prod_right' (ν := volume)
    have hprod : Measurable (fun x : (Fin p → ℝ) × (Fin r → ℝ) ↦
        (posOrthant r).indicator (fun _ ↦ (1 : ℝ≥0∞)) x.2 *
          ∫⁻ u : RandomIdx q → ℝ, g_all x u) :=
      ((measurable_const.indicator (measurableSet_posOrthant r)).comp measurable_snd).mul hinner
    exact hprod.lintegral_prod_right' (ν := volume)
  have hray : ∃ h : Fin p → ℝ, h ≠ 0 ∧
      ∀ (β : Fin p → ℝ) (s₁ s₂ : ℝ), s₁ ≤ s₂ → G (β + s₁ • h) ≤ G (β + s₂ • h) := by
    refine ⟨h, hh_ne, fun β s₁ s₂ hs ↦ ?_⟩
    dsimp only [G]
    refine setLIntegral_mono' (measurableSet_posOrthant r) fun τ hτ ↦ ?_
    refine lintegral_mono fun u ↦ ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hτj := (mem_posOrthant τ).mp hτ
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hmono β u s₁ s₂ hs) (multivariateGaussianPDFReal_nonneg _ _ _))
      (gammaPowerPrior_nonneg a b fun j ↦ (hτj j).le)
  rcases lintegral_ennreal_eq_zero_or_top_of_monotone_ray hG_meas hray with h0 | htop
  · rw [← marginalConstBinomial_eq_lintegral_beta_outer hF_meas X Z m y a b] at h0
    exact hproper.1.ne' h0
  · rw [← marginalConstBinomial_eq_lintegral_beta_outer hF_meas X Z m y a b] at htop
    exact hproper.2.ne htop

end NecessityHelpers

/-! ### 2. Necessary Conditions for Binomial and Binary GLMMs (Section 3.1) -/

section BinomialNecessity

/-- Full column rank of $X$ (`Function.Injective X.mulVec`) is necessary for posterior propriety in
binomial GLMMs. -/
theorem nece_fullRank_binomial {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) (a b : Fin r → ℝ)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    Function.Injective X.mulVec := by
  by_contra hnot
  obtain ⟨h, hh_ne, hXh⟩ := exists_ne_zero_mulVec_eq_zero_of_not_injective X hnot
  refine not_isProperPosterior_binomial_of_ray_mono hF_meas X Z m y a b hproper h hh_ne
    fun β u s₁ s₂ _ ↦ le_of_eq ?_
  have hshift : ∀ s : ℝ, X *ᵥ (β + s • h) = X *ᵥ β := fun s ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hXh, smul_zero, add_zero]
  simp only [binomialCondLik_apply, hshift s₁, hshift s₂]

/-- The hyperparameter condition $a_j + q_j / 2 > 0$ ($j = 1, \dots, r$) is necessary for posterior
propriety in binomial GLMMs when $b_j \ge 0$. -/
theorem nece_hyperparam_binomial {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hgauss_meas := measurable_gaussClosedAux q
  have hlik_meas := measurable_binomialCondLik hF_meas X Z m y
  let pg (τ : Fin r → ℝ) (u : RandomIdx q → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (gaussClosedAux q τ u * gammaPowerPrior a b τ)
  have hpg_meas : Measurable (Function.uncurry pg) :=
    (hgauss_meas.mul ((measurable_gammaPowerPrior a b).comp measurable_fst)).ennreal_ofReal
  have hinner_τ : ∀ u : RandomIdx q → ℝ, (∫⁻ τ in posOrthant r, pg τ u) = ⊤ := by
    intro u
    let f_τ (j : Fin r) (t : ℝ) : ℝ≥0∞ :=
      ENNReal.ofReal (t ^ (a j + (q j : ℝ) / 2 - 1) *
        Real.exp (-(b j + randomBlockNormSq u j / 2) * t))
    have hf_τ_meas : ∀ j : Fin r, Measurable (f_τ j) := fun j ↦ by
      unfold f_τ; fun_prop
    have hτ_eq : ∀ τ ∈ posOrthant r,
        pg τ u =
          ENNReal.ofReal ((2 * Real.pi) ^ (-(totalRandomDim q : ℝ) / 2)) *
            ∏ j : Fin r, f_τ j (τ j) := by
      intro τ hτ
      have hτj := (mem_posOrthant τ).mp hτ
      dsimp only [pg, gaussClosedAux]
      rw [gammaPowerPrior_apply, mul_assoc, ← Finset.prod_mul_distrib,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (hτj j).le _) (Real.exp_nonneg _))
          (mul_nonneg (Real.rpow_nonneg (hτj j).le _) (Real.exp_nonneg _)))]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      calc
        τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * randomBlockNormSq u j / 2) *
            (τ j ^ (a j - 1) * Real.exp (-τ j * b j))
            = (τ j ^ (a j - 1) * τ j ^ ((q j : ℝ) / 2)) *
                (Real.exp (-τ j * b j) * Real.exp (-τ j * randomBlockNormSq u j / 2)) := by ring
        _ = τ j ^ (a j + (q j : ℝ) / 2 - 1) *
              Real.exp (-(b j + randomBlockNormSq u j / 2) * τ j) := by
          rw [← Real.rpow_add (hτj j), ← Real.exp_add]
          congr 2 <;> ring
    have hprod_pos := setLIntegral_posOrthant_prod f_τ hf_τ_meas
    change (∫⁻ τ in posOrthant r, ∏ j, f_τ j (τ j)) = _ at hprod_pos
    have hprod_meas : Measurable (fun τ : Fin r → ℝ ↦ ∏ j : Fin r, f_τ j (τ j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf_τ_meas j).comp (measurable_pi_apply j)
    rw [setLIntegral_congr_fun (measurableSet_posOrthant r) hτ_eq,
      lintegral_const_mul _ hprod_meas, hprod_pos]
    have htop_j₀ : (∫⁻ t in Set.Ioi (0 : ℝ), f_τ j₀ t) = ⊤ :=
      lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top hj₀
        (add_nonneg (hb j₀) (div_nonneg (randomBlockNormSq_nonneg u j₀) (by norm_num)))
    have hnz : ∀ j : Fin r, (∫⁻ t in Set.Ioi (0 : ℝ), f_τ j t) ≠ 0 := by
      intro j
      have hpos : 0 < ∫⁻ t in Set.Ioi (0 : ℝ), f_τ j t := by
        rw [lintegral_pos_iff_support (hf_τ_meas j),
          Measure.restrict_apply (measurableSet_support (hf_τ_meas j))]
        have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (f_τ j) ∩ Set.Ioi 0 := by
          intro t (ht : 0 < t)
          refine ⟨Function.mem_support.mpr ?_, ht⟩
          exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos ht _)
            (Real.exp_pos _))).ne'
        exact lt_of_lt_of_le (by simp) (measure_mono hsub)
      exact hpos.ne'
    rw [finset_prod_eq_top_of_mem_eq_top Finset.univ (Finset.mem_univ j₀) htop_j₀
        (fun j _ ↦ hnz j),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne']
  have hc_eq :
      marginalConstBinomial F X Z m y a b =
        ∫⁻ z : (Fin p → ℝ) × (RandomIdx q → ℝ),
          ENNReal.ofReal (binomialCondLik F X Z m y z.1 z.2) * ⊤ := by
    rw [marginalConstBinomial_apply, marginalConstBinomialWithPrior_apply]
    have heq_in :
        (∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
          ENNReal.ofReal (binomialCondLik F X Z m y β u *
            multivariateGaussianPDFReal 0 (blockDiagCov q τ) (WithLp.toLp 2 u) *
            gammaPowerPrior a b τ)) =
          ∫⁻ τ in posOrthant r, ∫⁻ β : Fin p → ℝ, ∫⁻ u : RandomIdx q → ℝ,
            ENNReal.ofReal (binomialCondLik F X Z m y β u) * pg τ u := by
      refine setLIntegral_congr_fun (measurableSet_posOrthant r) fun τ hτ ↦ ?_
      refine lintegral_congr fun β ↦ lintegral_congr fun u ↦ ?_
      dsimp only [pg, gaussClosedAux]
      rw [multivariateGaussianPDFReal_blockDiagCov q ((mem_posOrthant τ).mp hτ) u,
        mul_assoc, ENNReal.ofReal_mul (binomialCondLik_nonneg hF_Icc X Z m y β u)]
    rw [heq_in,
      lintegral_posOrthant_pull_tau_inner
        (fun β u ↦ ENNReal.ofReal (binomialCondLik F X Z m y β u))
        hlik_meas.ennreal_ofReal pg hpg_meas]
    simp_rw [hinner_τ]
    exact (lintegral_prod _ (hlik_meas.ennreal_ofReal.mul measurable_const).aemeasurable).symm
  rcases lintegral_mul_top_eq_zero_or_top volume hlik_meas.ennreal_ofReal with h0 | htop
  · dsimp only [Function.uncurry] at h0
    rw [← hc_eq] at h0
    exact hproper.1.ne' h0
  · dsimp only [Function.uncurry] at htop
    rw [← hc_eq] at htop
    exact hproper.2.ne htop

/-- The cone condition $\exists e > 0, e^\top X^*_\triangle = 0$ is necessary for posterior
propriety in binomial GLMMs (even without assuming full column rank of $Z$). -/
theorem nece_exists_pos_vecMul_matStarDelta {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_mono : Monotone F)
    (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    (a b : Fin r → ℝ)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    ∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta m y X = 0 := by
  by_contra hnot
  obtain ⟨h, hh_ne, hh_nonpos⟩ :=
    exists_ne_zero_mulVec_nonpos_of_not_exists_pos (matStarDelta m y X) hnot
  have hXh_signs : ∀ i : Fin n,
      (y i = 0 → (X *ᵥ h) i ≤ 0) ∧
      (y i = m i → 0 ≤ (X *ᵥ h) i) ∧
      (y i ≠ 0 → y i ≠ m i → (X *ᵥ h) i = 0) := by
    intro i
    have hcast := hh_nonpos (Fin.castAdd (cardI3 m y) i)
    rw [matStarDelta_mulVec_apply, augSourceIdx_castAdd, augSign_castAdd] at hcast
    refine ⟨fun hy0 ↦ ?_, fun hym ↦ ?_, fun hy0 hym ↦ ?_⟩
    · rw [ite_eq_right (by have := hm i; omega), one_mul] at hcast
      exact hcast
    · rw [ite_eq_left hym, neg_one_mul, neg_nonpos] at hcast
      exact hcast
    · have hi3 : i ∈ idxSetI3 m y := by
        rw [mem_idxSetI3]; have := hm i; have := hy i; omega
      let j : Fin (cardI3 m y) := (augRowEquiv m y).symm ⟨i, hi3⟩
      have hj_eq : (augRowEquiv m y j).1 = i :=
        Subtype.ext_iff.mp ((augRowEquiv m y).apply_symm_apply ⟨i, hi3⟩)
      have hnat := hh_nonpos (Fin.natAdd n j)
      rw [matStarDelta_mulVec_apply, augSourceIdx_natAdd, augSign_natAdd, hj_eq,
        neg_one_mul, neg_nonpos] at hnat
      rw [ite_eq_right hym, one_mul] at hcast
      exact le_antisymm hcast hnat
  refine not_isProperPosterior_binomial_of_ray_mono hF_meas X Z m y a b hproper h hh_ne ?_
  intro β u s₁ s₂ hs
  simp only [binomialCondLik_apply]
  refine Finset.prod_le_prod₀ (fun i _ ↦ binomialPMF_nonneg (m i) (y i)
    (hF_Icc _).1 (hF_Icc _).2) fun i _ ↦ ?_
  have heta : ∀ s : ℝ,
      (X *ᵥ (β + s • h)) i + (Z *ᵥ u) i =
        ((X *ᵥ β) i + (Z *ᵥ u) i) + s * (X *ᵥ h) i := fun s ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  by_cases hy0 : y i = 0
  · simp only [binomialPMF_apply, hy0, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, Nat.sub_zero]
    have hXh_np := (hXh_signs i).1 hy0
    have hF_le : F ((X *ᵥ (β + s₂ • h)) i + (Z *ᵥ u) i) ≤
        F ((X *ᵥ (β + s₁ • h)) i + (Z *ᵥ u) i) := by
      apply hF_mono
      rw [heta s₂, heta s₁]
      nlinarith
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hF_Icc _).2) (sub_le_sub_left hF_le 1) (m i)
  · by_cases hym : y i = m i
    · simp only [binomialPMF_apply, hym, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_self, pow_zero, mul_one]
      have hXh_nn := (hXh_signs i).2.1 hym
      have hF_le : F ((X *ᵥ (β + s₁ • h)) i + (Z *ᵥ u) i) ≤
          F ((X *ᵥ (β + s₂ • h)) i + (Z *ᵥ u) i) := by
        apply hF_mono
        rw [heta s₁, heta s₂]
        nlinarith
      exact pow_le_pow_left₀ (hF_Icc _).1 hF_le (m i)
    · have hXh0 := (hXh_signs i).2.2 hy0 hym
      rw [heta s₁, heta s₂, hXh0, mul_zero, mul_zero]

/-- Necessary conditions for binomial GLMM posterior propriety with $b_j \ge 0$ and monotone cdf
$F : \mathbb{R} \to [0, 1]$ (`theo_nece1`): posterior propriety ($0 < c(y) < \infty$) implies that
$X$ has full column rank (`X.rank = p`, equivalently `Function.Injective X.mulVec`) and
$a_j + q_j / 2 > 0$ for all $j = 1, \dots, r$. -/
theorem nece1_binomial {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    X.rank = p ∧ ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 :=
  ⟨(injective_mulVec_iff_rank_eq X).mp (nece_fullRank_binomial hF_meas X Z m y a b hproper),
    nece_hyperparam_binomial hF_meas hF_Icc X Z m y hb hproper⟩

/-- Variant of `nece1_binomial` when $F(\mathbb{R}) \subseteq (0, 1)$ and $y_i \le m_i$,
where strict positivity $0 < c(y)$ holds automatically so $c(y) < \infty$ alone suffices. -/
theorem nece1_binomial_of_cdf_mem_Ioo {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_Ioo : ∀ x, F x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hy : ∀ i, y i ≤ m i) {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hlt : marginalConstBinomial F X Z m y a b < ⊤) :
    X.rank = p ∧ ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 :=
  nece1_binomial hF_meas (fun x ↦ Set.Ioo_subset_Icc_self (hF_Ioo x)) X Z m y hb
    ⟨marginalConstBinomial_pos_of_cdf_mem_Ioo hF_meas hF_Ioo X Z hy a b, hlt⟩

/-- Necessary conditions for binomial GLMM posterior propriety with $b_j \ge 0$, $0 < m_i$, and
$y_i \le m_i$: posterior propriety ($0 < c(y) < \infty$) implies that $X$ has full column rank,
there exists $e > 0$ such that $e^\top X^*_\triangle = 0$, and $a_j + q_j / 2 > 0$ for all $j$
(generalizing the full-column-rank-$Z$ hypothesis in the source paper). -/
theorem nece2_binomial {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_mono : Monotone F)
    (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    X.rank = p ∧
      (∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta m y X = 0) ∧
      ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 :=
  ⟨(injective_mulVec_iff_rank_eq X).mp (nece_fullRank_binomial hF_meas X Z m y a b hproper),
    nece_exists_pos_vecMul_matStarDelta hF_meas hF_mono hF_Icc X Z hm hy a b hproper,
    nece_hyperparam_binomial hF_meas hF_Icc X Z m y hb hproper⟩

/-- Variant of `nece2_binomial` when $F(\mathbb{R}) \subseteq (0, 1)$, where $c(y) < \infty$
alone implies all three necessary conditions. -/
theorem nece2_binomial_of_cdf_mem_Ioo {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_mono : Monotone F)
    (hF_Ioo : ∀ x, F x ∈ Set.Ioo (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, 0 < m i) (hy : ∀ i, y i ≤ m i)
    {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hlt : marginalConstBinomial F X Z m y a b < ⊤) :
    X.rank = p ∧
      (∃ e : Fin (n + cardI3 m y) → ℝ, (∀ ℓ, 0 < e ℓ) ∧ e ᵥ* matStarDelta m y X = 0) ∧
      ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 :=
  nece2_binomial hF_meas hF_mono (fun x ↦ Set.Ioo_subset_Icc_self (hF_Ioo x)) X Z hm hy hb
    ⟨marginalConstBinomial_pos_of_cdf_mem_Ioo hF_meas hF_Ioo X Z hy a b, hlt⟩

/-- Necessary conditions for posterior propriety for binomial (including binary) GLMMs with
$b_j \ge 0$: full column rank of $X$ and $a_j + q_j / 2 > 0$ for all $j = 1, \dots, r$. -/
theorem cor_nece1_binary {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    (m y : Fin n → ℕ) {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    X.rank = p ∧ ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 :=
  nece1_binomial hF_meas hF_Icc X Z m y hb hproper

/-- Necessary conditions for posterior propriety for binary GLMMs ($m_i = 1$) with $b_j \ge 0$,
expressed in terms of the binary signed matrix $X^*$. -/
theorem cor_nece2_binary {n p r : ℕ} {q : Fin r → ℕ}
    {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_mono : Monotone F)
    (hF_Icc : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) (RandomIdx q) ℝ)
    {m y : Fin n → ℕ} (hm : ∀ i, m i = 1) (hy : ∀ i, y i ≤ m i)
    {a b : Fin r → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hproper : IsProperPosterior (marginalConstBinomial F X Z m y a b)) :
    X.rank = p ∧
      (∃ e : Fin n → ℝ, (∀ i, 0 < e i) ∧ e ᵥ* matStarBinary y X = 0) ∧
      ∀ j : Fin r, 0 < a j + (q j : ℝ) / 2 := by
  obtain ⟨hrk, he, ha⟩ :=
    nece2_binomial hF_meas hF_mono hF_Icc X Z (fun i ↦ by rw [hm i]; exact zero_lt_one)
      hy hb hproper
  exact ⟨hrk, (exists_pos_vecMul_matStarDelta_iff_binary hm hy X).mp he, ha⟩

end BinomialNecessity

/-! ### 3. Necessary Condition for Exponential-Family GLMMs (Section 3.2) -/

section ExpFamilyNecessity

private lemma measurable_matrix_inv {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Measurable (Inv.inv : Matrix κ κ ℝ → Matrix κ κ ℝ) := by
  rw [Matrix.measurable_iff]
  intro i j
  have hdet : Measurable (fun Ψ : Matrix κ κ ℝ ↦ Ψ.det) :=
    (continuous_id.matrix_det).measurable
  have hadj : Measurable (fun Ψ : Matrix κ κ ℝ ↦ Ψ.adjugate i j) :=
    ((continuous_id.matrix_adjugate).matrix_elem i j).measurable
  have heq :
      (fun Ψ : Matrix κ κ ℝ ↦ Ψ⁻¹ i j) = fun Ψ : Matrix κ κ ℝ ↦ Ψ.det⁻¹ * Ψ.adjugate i j := by
    ext Ψ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet.inv.mul hadj

private lemma measurable_multivariateGaussianPDFReal_joint {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Measurable (fun p_pair : Matrix κ κ ℝ × (κ → ℝ) ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 p_pair.1 (WithLp.toLp 2 p_pair.2)) := by
  have hdet : Measurable (fun Ψ : Matrix κ κ ℝ ↦ Ψ.det) :=
    (continuous_id.matrix_det).measurable
  have hinv : ∀ i j : κ, Measurable (fun Ψ : Matrix κ κ ℝ ↦ Ψ⁻¹ i j) := fun i j ↦
    measurable_matrix_inv.eval_matrix
  have heq :
      (fun p_pair : Matrix κ κ ℝ × (κ → ℝ) ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 p_pair.1 (WithLp.toLp 2 p_pair.2)) =
      fun p_pair : Matrix κ κ ℝ × (κ → ℝ) ↦
        (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * p_pair.1.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-(∑ i : κ, p_pair.2 i * ∑ j : κ, p_pair.1⁻¹ i j * p_pair.2 j) / 2) := by
    ext ⟨Ψ, u⟩
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, PiLp.inner_apply]
    congr 2
    have hsum :
        (∑ x : κ, inner ℝ (WithLp.toLp 2 u x) ((Ψ⁻¹.toEuclideanLin (WithLp.toLp 2 u)) x)) =
          ∑ i : κ, u i * ∑ j : κ, Ψ⁻¹ i j * u j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hsum]
  rw [heq]
  have hquad : Measurable (fun p_pair : Matrix κ κ ℝ × (κ → ℝ) ↦
      ∑ i : κ, p_pair.2 i * ∑ j : κ, p_pair.1⁻¹ i j * p_pair.2 j) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).mul
        (Finset.measurable_sum _ fun j _ ↦
          ((hinv i j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd))
  exact (measurable_const.mul ((hdet.comp measurable_fst).pow_const _)).mul
    (Real.measurable_exp.comp (hquad.neg.div_const 2))

private lemma measurable_expFamilyCondLik {n p : ℕ} {κ : Type*} [Fintype κ]
    {b d θ : ℝ → ℝ} (hb : Measurable b) (hθ : Measurable θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ) :
    Measurable (Function.uncurry fun (β : Fin p → ℝ) (u : κ → ℝ) ↦
      expFamilyCondLik b d θ X Z y β u) := by
  simp only [expFamilyCondLik_apply]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hlin : Measurable fun x : (Fin p → ℝ) × (κ → ℝ) ↦ (X *ᵥ x.1) i + (Z *ᵥ x.2) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun c _ ↦
        measurable_const.mul ((measurable_pi_apply c).comp measurable_fst)).add
      (Finset.measurable_sum _ fun idx _ ↦
        measurable_const.mul ((measurable_pi_apply idx).comp measurable_snd))
  exact Real.measurable_exp.comp
    (((measurable_const.mul (hθ.comp hlin)).sub (hb.comp (hθ.comp hlin))).add measurable_const)

private lemma lintegral_double_pos_of_pos {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (μβ : Measure β) (μγ : Measure γ) [SFinite μγ]
    (hμβ : 0 < μβ Set.univ) (hμγ : 0 < μγ Set.univ)
    (f : β → γ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) (hpos : ∀ b c, 0 < f b c) :
    0 < ∫⁻ b, ∫⁻ c, f b c ∂μγ ∂μβ := by
  have hf_int : Measurable (fun b ↦ ∫⁻ c, f b c ∂μγ) := hf.lintegral_prod_right' (ν := μγ)
  rw [lintegral_pos_iff_support hf_int]
  have hsupp_b : Function.support (fun b ↦ ∫⁻ c, f b c ∂μγ) = Set.univ := by
    ext b
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    have hfb : Measurable (f b) := hf.comp ((measurable_const (a := b)).prodMk measurable_id)
    refine ((lintegral_pos_iff_support hfb).mpr ?_).ne'
    have hsupp_c : Function.support (f b) = Set.univ := by
      ext c; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hpos b c).ne'
    rw [hsupp_c]; exact hμγ
  rw [hsupp_b]; exact hμβ

private lemma lintegral_triple_pos_of_ae_pos {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ)
    [IsProbabilityMeasure μα] [SFinite μβ] [SFinite μγ]
    (hμβ : 0 < μβ Set.univ) (hμγ : 0 < μγ Set.univ)
    (F : (α × β) × γ → ℝ≥0∞) (hF : Measurable F)
    (hae : ∀ᵐ a ∂μα, ∀ b c, 0 < F ((a, b), c)) :
    0 < ∫⁻ a, ∫⁻ b, ∫⁻ c, F ((a, b), c) ∂μγ ∂μβ ∂μα := by
  have hmid : Measurable (fun p : α × β ↦ ∫⁻ c, F (p, c) ∂μγ) :=
    hF.lintegral_prod_right' (ν := μγ)
  have hout : Measurable (fun a : α ↦ ∫⁻ b, ∫⁻ c, F ((a, b), c) ∂μγ ∂μβ) :=
    hmid.lintegral_prod_right' (ν := μβ)
  have hae_pos : ∀ᵐ a ∂μα, 0 < ∫⁻ b, ∫⁻ c, F ((a, b), c) ∂μγ ∂μβ := by
    filter_upwards [hae] with a ha
    have ha_m : Measurable (Function.uncurry fun b c ↦ F ((a, b), c)) :=
      hF.comp (((measurable_const (a := a)).prodMk measurable_fst).prodMk measurable_snd)
    exact lintegral_double_pos_of_pos μβ μγ hμβ hμγ (fun b c ↦ F ((a, b), c)) ha_m ha
  rw [pos_iff_ne_zero]
  intro hzero
  have hae_zero : (fun a : α ↦ ∫⁻ b, ∫⁻ c, F ((a, b), c) ∂μγ ∂μβ) =ᵐ[μα] 0 :=
    (lintegral_eq_zero_iff hout).mp hzero
  have hcontr : ∀ᵐ a ∂μα, False := by
    filter_upwards [hae_pos, hae_zero] with a hpos hz
    exact hpos.ne' hz
  exact hcontr.exists.elim fun _ hfalse ↦ hfalse

/-- Strict positivity $0 < c(y)$ of the marginal normalizing constant for exponential-family GLMMs
under a proper prior $\pi(\Psi)$ supported on positive definite matrices. -/
theorem marginalConstExpFamily_pos {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b d θ : ℝ → ℝ} (hb : Measurable b) (hθ : Measurable θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ)
    (μΨ : Measure (Matrix κ κ ℝ)) [IsProbabilityMeasure μΨ]
    (hΨ_posDef : ∀ᵐ Ψ ∂μΨ, Ψ.PosDef) :
    0 < marginalConstExpFamily b d θ X Z y μΨ := by
  have hlik_meas := measurable_expFamilyCondLik hb (d := d) hθ X Z y
  have hgauss_meas := measurable_multivariateGaussianPDFReal_joint (κ := κ)
  have hF_meas : Measurable (fun x : (Matrix κ κ ℝ × (Fin p → ℝ)) × (κ → ℝ) ↦
      ENNReal.ofReal (expFamilyCondLik b d θ X Z y x.1.2 x.2 *
        TauCeti.Probability.multivariateGaussianPDFReal 0 x.1.1 (WithLp.toLp 2 x.2))) :=
    Measurable.ennreal_ofReal
      ((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hvol_β : (0 : ℝ≥0∞) < volume (Set.univ : Set (Fin p → ℝ)) := by
    rw [volume_pi, Measure.pi_univ]; exact CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ by simp
  have hvol_u : (0 : ℝ≥0∞) < volume (Set.univ : Set (κ → ℝ)) := by
    rw [volume_pi, Measure.pi_univ]; exact CanonicallyOrderedAdd.prod_pos.mpr fun _ _ ↦ by simp
  rw [marginalConstExpFamily_apply]
  refine lintegral_triple_pos_of_ae_pos μΨ volume volume hvol_β hvol_u _ hF_meas ?_
  filter_upwards [hΨ_posDef] with Ψ hΨ β u
  exact ENNReal.ofReal_pos.mpr (mul_pos (expFamilyCondLik_pos b d θ X Z y β u)
    (multivariateGaussianPDFReal_pos hΨ.det_pos _ _))

/-- Full column rank $\mathrm{rank}(X) = p$ is necessary for posterior propriety
($0 < c(y) < \infty$) in exponential-family GLMMs under arbitrary $\sigma$-finite covariance priors
and measurable link and cumulant functions. -/
theorem nece_expFamily {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b d θ : ℝ → ℝ} (hb : Measurable b) (hθ : Measurable θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ)
    (μΨ : Measure (Matrix κ κ ℝ)) [SigmaFinite μΨ]
    (hproper : IsProperPosterior (marginalConstExpFamily b d θ X Z y μΨ)) :
    X.rank = p := by
  rw [← injective_mulVec_iff_rank_eq]
  by_contra hnot
  obtain ⟨h, hh_ne, hXh⟩ := exists_ne_zero_mulVec_eq_zero_of_not_injective X hnot
  have hlik_meas := measurable_expFamilyCondLik hb (d := d) hθ X Z y
  have hgauss_meas := measurable_multivariateGaussianPDFReal_joint (κ := κ)
  let g (Ψ : Matrix κ κ ℝ) (β : Fin p → ℝ) (u : κ → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (expFamilyCondLik b d θ X Z y β u *
      TauCeti.Probability.multivariateGaussianPDFReal 0 Ψ (WithLp.toLp 2 u))
  have hg_meas : Measurable (fun x : (Matrix κ κ ℝ × (Fin p → ℝ)) × (κ → ℝ) ↦
      g x.1.1 x.1.2 x.2) :=
    Measurable.ennreal_ofReal
      ((hlik_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hgauss_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hmid_meas :
      Measurable (fun p_pair : Matrix κ κ ℝ × (Fin p → ℝ) ↦ ∫⁻ u : κ → ℝ, g p_pair.1 p_pair.2 u) :=
    hg_meas.lintegral_prod_right' (ν := volume)
  let G : (Fin p → ℝ) → ℝ≥0∞ := fun β ↦ ∫⁻ Ψ, (∫⁻ u : κ → ℝ, g Ψ β u) ∂μΨ
  have hG_meas : Measurable G := hmid_meas.lintegral_prod_left' (μ := μΨ)
  have hc_eq : marginalConstExpFamily b d θ X Z y μΨ = ∫⁻ β : Fin p → ℝ, G β := by
    rw [marginalConstExpFamily_apply]
    have hmid_uncurry :
        Measurable (Function.uncurry fun (Ψ : Matrix κ κ ℝ) (β : Fin p → ℝ) ↦
          ∫⁻ u : κ → ℝ, g Ψ β u) := hmid_meas
    exact lintegral_lintegral_swap hmid_uncurry.aemeasurable
  have hray : ∃ h : Fin p → ℝ, h ≠ 0 ∧
      ∀ (β : Fin p → ℝ) (s₁ s₂ : ℝ), s₁ ≤ s₂ → G (β + s₁ • h) ≤ G (β + s₂ • h) := by
    refine ⟨h, hh_ne, fun β s₁ s₂ _ ↦ ?_⟩
    have hshift : ∀ s : ℝ, X *ᵥ (β + s • h) = X *ᵥ β := fun s ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hXh, smul_zero, add_zero]
    have hlik_shift : ∀ (s : ℝ) (u : κ → ℝ),
        expFamilyCondLik b d θ X Z y (β + s • h) u =
          expFamilyCondLik b d θ X Z y β u := fun s u ↦ by
      simp only [expFamilyCondLik_apply, hshift s]
    dsimp only [G, g]
    refine lintegral_mono fun Ψ ↦ lintegral_mono fun u ↦ ?_
    rw [hlik_shift s₁ u, hlik_shift s₂ u]
  rcases lintegral_ennreal_eq_zero_or_top_of_monotone_ray hG_meas hray with h0 | htop
  · rw [← hc_eq] at h0
    exact hproper.1.ne' h0
  · rw [← hc_eq] at htop
    exact hproper.2.ne htop

/-- Variant of `nece_expFamily` under a proper prior $\pi(\Psi)$ supported on positive definite
matrices, where $0 < c(y)$ holds automatically so $c(y) < \infty$ alone implies
$\mathrm{rank}(X) = p$. -/
theorem nece_expFamily_of_lt_top {n p : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {b d θ : ℝ → ℝ} (hb : Measurable b) (hθ : Measurable θ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Z : Matrix (Fin n) κ ℝ) (y : Fin n → ℝ)
    (μΨ : Measure (Matrix κ κ ℝ)) [IsProbabilityMeasure μΨ]
    (hΨ_posDef : ∀ᵐ Ψ ∂μΨ, Ψ.PosDef)
    (hlt : marginalConstExpFamily b d θ X Z y μΨ < ⊤) :
    X.rank = p :=
  nece_expFamily hb hθ X Z y μΨ ⟨marginalConstExpFamily_pos hb hθ X Z y μΨ hΨ_posDef, hlt⟩

end ExpFamilyNecessity

end Papers.arxiv_2302_00665
