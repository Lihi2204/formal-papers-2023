module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_05874.ModelAndRisk
public import Papers.arxiv_2311_05874.ChernoffExponents

import Mathlib.Probability.Independence.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Centered Sum Test and Theorem 4 (arXiv:2311.05874)

Centered kernel (`\eqref{eqn:calkDef}`), sum test (`\eqref{eqn:testSummain}`), null/alternative
moments (`\eqref{eqn:VariacnceTerm0}`--`\eqref{eqn:VarFinal}`), Chebyshev bounds
(`\eqref{eqn:TypeIChebyshev2}`, `\eqref{eqn:TypeIChebyshev4}`), repaired Theorem 4 bounds and
asymptotic corollaries (`\eqref{eqn:sumtestcond}`, lines 404--407),
and a Bernoulli witness (`main.tex` Sections 3, 5.2, lines 379--407, 1002--1203;
`arXiv:2311.05874v1`).

## Main declarations

- **Centered kernel**: `centeredLLR`, `centeredLLR_def`, `measurable_centeredLLR`,
  `memLp_centeredLLR_Q`, `memLp_centeredLLR_P`, `integrable_centeredLLR_Q`,
  `integrable_centeredLLR_P`, `ae_integral_centeredLLR_fst_eq_zero`,
  `ae_integral_centeredLLR_snd_eq_zero`, `integral_centeredLLR_Q_eq_zero`,
  `integral_centeredLLR_P_eq_symmKLDiv`.
- **Sum test**: `sumStat`, `sumStat_def`, `measurable_sumStat`, `sumStat_rowPermuteDb`,
  `sumThreshold`, `sumThreshold_def`, `sumThreshold_div_eq`, `sumTest`, `sumTest_def`,
  `sumTest_eq_one_iff`, `sumTest_eq_zero_iff`, `sumTest_eq_one_iff_normalized`,
  `measurable_sumTest`, `sumTest_rowPermuteDb`.
- **Moments, Theorem 4 & witness**: `memLp_sumStat_nullDbMeasure`,
  `integral_sumStat_nullDbMeasure`, `variance_sumStat_nullDbMeasure`,
  `nullDbMeasure_real_sumTest_eq_one_le`, `memLp_sumStat_alignedDbMeasure`,
  `integral_sumStat_alignedDbMeasure`, `cross_integral_centeredLLR_le_variance_Q`,
  `variance_sumStat_alignedDbMeasure_eq`, `variance_sumStat_alignedDbMeasure_le`,
  `altDbMeasure_real_sumTest_eq_zero_le`, `sup'_altDbMeasure_real_sumTest_eq_zero_le`,
  `worstCaseRisk_sumTest_le`, `worstCaseRisk_sumTest_le_of_variance_le`,
  `tendsto_worstCaseRisk_sumTest_zero`, `isStrongDetectionAdmissible_sumTest`,
  `isStrongDetectionAdmissible_sumTest_of_variance_le`, `isWeakDetectionAdmissible_sumTest`,
  `isWeakDetectionAdmissible_sumTest_of_eventually_le`,
  `isWeakDetectionAdmissible_sumTest_of_variance_le`, `exists_bernoulli_sum_witness`.

## Source correspondence

`main.tex` (`arXiv:2311.05874v1`):
Secs. 3, 5.2 (lines 379--407, 1002--1203).

## Formalization Notes

1. `\eqref{eqn:testSummain}` (line 381) prints `(d n^2)^{-1} \sum \mathcal{K} \ge \tau` with
   `\tau = dn \cdot d_{\mathrm{SKL}}` (392); proof (1005--1084) thresholds
   `\sum \mathcal{K} \ge \tau`.
2. `\eqref{eqn:calkDef}` (385) prints `Y_{i\ell}` for `Y_{j\ell}` and `B \sim P_X` for `P_Y`.
3. Theorem 4 (`\label{thm:3}`, 396, 400, 406) omits
   `\mathrm{Var}_P(\mathcal{K})/(dn d_{\mathrm{SKL}}^2)` and prints `4` for `3` on
   `\mathrm{Var}_Q/(d d_{\mathrm{SKL}}^2)`; sharp bound is
   `4 * Var_P / (d * n * symmKL^2) + 12 * Var_Q / (d * symmKL^2)`.
-/

public section
namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Centered log-likelihood kernel (`\eqref{eqn:calkDef}`) -/

section CenteredLLR
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Centered log-likelihood kernel `\mathcal{K}(x, y)` (`\eqref{eqn:calkDef}`). -/
noncomputable def centeredLLR (P : Measure (α × β)) (x : α) (y : β) : ℝ :=
  let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  llr P Q (x, y) - (∫ a, llr P Q (a, y) ∂(P.map Prod.fst)) -
    (∫ b, llr P Q (x, b) ∂(P.map Prod.snd)) - (InformationTheory.klDiv Q P).toReal
/-- Definitional unfolding of `centeredLLR`. -/
theorem centeredLLR_def (P : Measure (α × β)) (x : α) (y : β) :
    centeredLLR P x y = let Q := (P.map Prod.fst).prod (P.map Prod.snd)
      llr P Q (x, y) - (∫ a, llr P Q (a, y) ∂(P.map Prod.fst)) -
        (∫ b, llr P Q (x, b) ∂(P.map Prod.snd)) - (InformationTheory.klDiv Q P).toReal := by rfl
private lemma centeredLLR_eq_fun (P : Measure (α × β)) :
    (fun p : α × β ↦ centeredLLR P p.1 p.2) = fun p ↦
      let Q := (P.map Prod.fst).prod (P.map Prod.snd)
      llr P Q (p.1, p.2) - (∫ a, llr P Q (a, p.2) ∂(P.map Prod.fst)) -
        (∫ b, llr P Q (p.1, b) ∂(P.map Prod.snd)) - (klDiv Q P).toReal := rfl
private lemma isProb_marginals (P : Measure (α × β)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map Prod.fst) ∧ IsProbabilityMeasure (P.map Prod.snd) :=
  ⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance,
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance⟩
private lemma mp_fst (μ : Measure (α × β)) : MeasurePreserving Prod.fst μ (μ.map Prod.fst) :=
  ⟨measurable_fst, rfl⟩
private lemma mp_snd (μ : Measure (α × β)) : MeasurePreserving Prod.snd μ (μ.map Prod.snd) :=
  ⟨measurable_snd, rfl⟩
private lemma mp_integral_comp {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure γ} {ν : Measure δ} {f : γ → δ} (hf : MeasurePreserving f μ ν) {g : δ → ℝ}
    (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢; exact (integral_map hf.measurable.aemeasurable hg).symm
private lemma integral_sub_sub_sub {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}
    {f₁ f₂ f₃ f₄ : γ → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) : ∫ x, f₁ x - f₂ x - f₃ x - f₄ x ∂μ =
      (∫ x, f₁ x ∂μ) - (∫ x, f₂ x ∂μ) - (∫ x, f₃ x ∂μ) - (∫ x, f₄ x ∂μ) := by
  have e₁ := integral_sub ((h₁.sub h₂).sub h₃) h₄; have e₂ := integral_sub (h₁.sub h₂) h₃
  dsimp [Pi.sub_apply] at e₁ e₂; rw [e₁, e₂, integral_sub h₁ h₂]
/-- Joint measurability of `centeredLLR P` on `α × β` when `P` is a finite measure. -/
theorem measurable_centeredLLR (P : Measure (α × β)) [IsFiniteMeasure P] :
    Measurable (fun p : α × β ↦ centeredLLR P p.1 p.2) := by
  have hllr := stronglyMeasurable_llr P ((P.map Prod.fst).prod (P.map Prod.snd))
  rw [centeredLLR_eq_fun]
  exact ((hllr.measurable.sub (hllr.integral_prod_left'.measurable.comp measurable_snd)).sub
    (hllr.integral_prod_right'.measurable.comp measurable_fst)).sub measurable_const
private lemma memLp_integral_prod_left {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    {μX : Measure γ} {μY : Measure δ} [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    {f : γ × δ → ℝ} (hf_m : Measurable f) (hf : MemLp f 2 (μX.prod μY)) :
    MemLp (fun y ↦ ∫ a, f (a, y) ∂μX) 2 μY := by
  have hg := (hf_m.stronglyMeasurable.integral_prod_left' (μ := μX)).measurable
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  refine hf.integrable_sq.integral_prod_right.mono' (hg.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hf.integrable_sq.prod_left_ae] with y hy
  have hvar := variance_nonneg (fun a ↦ f (a, y)) μX
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (f := fun a ↦ f (a, y))
    (hf_m.comp measurable_prodMk_right).aestronglyMeasurable).mpr hy), sub_nonneg] at hvar
  simpa [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hvar
section CenteredLLRProb
variable (P : Measure (α × β)) [instP : IsProbabilityMeasure P]
include P instP
private lemma memLp_centeredLLR_of_marginals {μ : Measure (α × β)} [IsFiniteMeasure μ]
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd)))
    (hmemμ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 μ)
    (hfst : MeasurePreserving Prod.fst μ (P.map Prod.fst))
    (hsnd : MeasurePreserving Prod.snd μ (P.map Prod.snd)) :
    MemLp (fun p : α × β ↦ centeredLLR P p.1 p.2) 2 μ := by
  have ⟨_, _⟩ := isProb_marginals P; let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  rw [centeredLLR_eq_fun]
  exact ((hmemμ.sub ((memLp_integral_prod_left (measurable_llr P Q) hmemQ).comp_measurePreserving
    hsnd)).sub ((memLp_integral_prod_left ((measurable_llr P Q).comp measurable_swap)
    (hmemQ.comp_measurePreserving Measure.measurePreserving_swap)).comp_measurePreserving
      hfst)).sub (memLp_const _)
/-- Square-integrability of `centeredLLR P` under `Q = (P.map Prod.fst).prod (P.map Prod.snd)`. -/
theorem memLp_centeredLLR_Q (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    MemLp (fun p : α × β ↦ centeredLLR P p.1 p.2) 2 ((P.map Prod.fst).prod (P.map Prod.snd)) :=
  let ⟨_, _⟩ := isProb_marginals P
  memLp_centeredLLR_of_marginals P hmemQ hmemQ measurePreserving_fst measurePreserving_snd
/-- Square-integrability of `centeredLLR P` under `P`. -/
theorem memLp_centeredLLR_P (hmemP : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    MemLp (fun p : α × β ↦ centeredLLR P p.1 p.2) 2 P :=
  memLp_centeredLLR_of_marginals P hmemQ hmemP (mp_fst P) (mp_snd P)
section CenteredLLRInt
variable (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
  (hintQ : Integrable (llr ((P.map Prod.fst).prod (P.map Prod.snd)) P)
    ((P.map Prod.fst).prod (P.map Prod.snd)))
include hQP hintQ
private lemma integral_llr_marginals : let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    (Integrable (fun y ↦ ∫ a, llr P Q (a, y) ∂(P.map Prod.fst)) (P.map Prod.snd) ∧
      ∫ y, ∫ a, llr P Q (a, y) ∂(P.map Prod.fst) ∂(P.map Prod.snd) = -(klDiv Q P).toReal) ∧
    (Integrable (fun x ↦ ∫ b, llr P Q (x, b) ∂(P.map Prod.snd)) (P.map Prod.fst) ∧
      ∫ x, ∫ b, llr P Q (x, b) ∂(P.map Prod.snd) ∂(P.map Prod.fst) = -(klDiv Q P).toReal) := by
  have ⟨_, _⟩ := isProb_marginals P; let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  have hint := (integrable_llr_Q_iff hQP).mpr hintQ
  exact ⟨⟨hint.integral_prod_right, (integral_prod_symm _ hint).symm.trans
    (integral_llr_Q_eq P Q hQP)⟩, ⟨hint.integral_prod_left, (integral_prod _ hint).symm.trans
      (integral_llr_Q_eq P Q hQP)⟩⟩
private lemma integrable_centeredLLR_of_marginals {μ : Measure (α × β)} [IsFiniteMeasure μ]
    (hintμ : Integrable (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) μ)
    (hfst : MeasurePreserving Prod.fst μ (P.map Prod.fst))
    (hsnd : MeasurePreserving Prod.snd μ (P.map Prod.snd)) :
    Integrable (fun p : α × β ↦ centeredLLR P p.1 p.2) μ := by
  have hm := integral_llr_marginals P hQP hintQ; rw [centeredLLR_eq_fun]
  exact ((hintμ.sub (hsnd.integrable_comp_of_integrable hm.1.1)).sub
    (hfst.integrable_comp_of_integrable hm.2.1)).sub (integrable_const _)
/-- Integrability of `centeredLLR P` under `Q = (P.map Prod.fst).prod (P.map Prod.snd)`. -/
theorem integrable_centeredLLR_Q : Integrable (fun p : α × β ↦ centeredLLR P p.1 p.2)
    ((P.map Prod.fst).prod (P.map Prod.snd)) :=
  let ⟨_, _⟩ := isProb_marginals P
  integrable_centeredLLR_of_marginals P hQP hintQ ((integrable_llr_Q_iff hQP).mpr hintQ)
    measurePreserving_fst measurePreserving_snd
/-- Conditional expectation of `centeredLLR P` over `a ~ P_X` vanishes `P_Y`-a.e. -/
theorem ae_integral_centeredLLR_fst_eq_zero :
    ∀ᵐ y ∂(P.map Prod.snd), ∫ a, centeredLLR P a y ∂(P.map Prod.fst) = 0 := by
  have ⟨_, _⟩ := isProb_marginals P; let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  obtain ⟨_, hgX_int, hgX_eq⟩ := integral_llr_marginals P hQP hintQ
  filter_upwards [((integrable_llr_Q_iff hQP).mpr hintQ).prod_left_ae] with y hy
  change ∫ a, (llr P Q (a, y) - (∫ a', llr P Q (a', y) ∂(P.map Prod.fst)) -
    (∫ b, llr P Q (a, b) ∂(P.map Prod.snd)) - (klDiv Q P).toReal) ∂(P.map Prod.fst) = 0
  rw [integral_sub_sub_sub hy (integrable_const _) hgX_int (integrable_const _), integral_const,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hgX_eq]; ring
/-- Conditional expectation of `centeredLLR P` over `b ~ P_Y` vanishes `P_X`-a.e. -/
theorem ae_integral_centeredLLR_snd_eq_zero :
    ∀ᵐ x ∂(P.map Prod.fst), ∫ b, centeredLLR P x b ∂(P.map Prod.snd) = 0 := by
  have ⟨_, _⟩ := isProb_marginals P; let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  obtain ⟨⟨hgY_int, hgY_eq⟩, _⟩ := integral_llr_marginals P hQP hintQ
  filter_upwards [((integrable_llr_Q_iff hQP).mpr hintQ).prod_right_ae] with x hx
  change ∫ b, (llr P Q (x, b) - (∫ a, llr P Q (a, b) ∂(P.map Prod.fst)) -
    (∫ b', llr P Q (x, b') ∂(P.map Prod.snd)) - (klDiv Q P).toReal) ∂(P.map Prod.snd) = 0
  rw [integral_sub_sub_sub hx hgY_int (integrable_const _) (integrable_const _), integral_const,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hgY_eq]; ring
/-- Unconditional expectation of `centeredLLR P` under `Q = P_X \otimes P_Y` is `0`. -/
theorem integral_centeredLLR_Q_eq_zero :
    ∫ p : α × β, centeredLLR P p.1 p.2 ∂((P.map Prod.fst).prod (P.map Prod.snd)) = 0 := by
  have ⟨_, _⟩ := isProb_marginals P
  rw [integral_prod_symm _ (integrable_centeredLLR_Q P hQP hintQ)]
  exact integral_eq_zero_of_ae (ae_integral_centeredLLR_fst_eq_zero P hQP hintQ)
end CenteredLLRInt
/-- Integrability of `centeredLLR P` under `P`. -/
theorem integrable_centeredLLR_P (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hintP : Integrable (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) P)
    (hintQ : Integrable (llr ((P.map Prod.fst).prod (P.map Prod.snd)) P)
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    Integrable (fun p : α × β ↦ centeredLLR P p.1 p.2) P :=
  integrable_centeredLLR_of_marginals P hQP hintQ hintP (mp_fst P) (mp_snd P)
/-- Unconditional expectation of `centeredLLR P` under `P` equals `symmKLDiv P Q`. -/
theorem integral_centeredLLR_P_eq_symmKLDiv
    (hPQ : P ≪ (P.map Prod.fst).prod (P.map Prod.snd))
    (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hintP : Integrable (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) P)
    (hintQ : Integrable (llr ((P.map Prod.fst).prod (P.map Prod.snd)) P)
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    ∫ p : α × β, centeredLLR P p.1 p.2 ∂P =
      symmKLDiv P ((P.map Prod.fst).prod (P.map Prod.snd)) := by
  have ⟨_, _⟩ := isProb_marginals P; let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  obtain ⟨⟨hgY_int, hgY_eq⟩, ⟨hgX_int, hgX_eq⟩⟩ := integral_llr_marginals P hQP hintQ
  rw [centeredLLR_eq_fun, integral_sub_sub_sub hintP
    (by simpa [Function.comp_def] using (mp_snd P).integrable_comp_of_integrable hgY_int)
    (by simpa [Function.comp_def] using (mp_fst P).integrable_comp_of_integrable hgX_int)
    (integrable_const _), integral_llr_P_eq P Q hPQ,
    mp_integral_comp (mp_snd P) hgY_int.aestronglyMeasurable,
    mp_integral_comp (mp_fst P) hgX_int.aestronglyMeasurable, hgY_eq, hgX_eq, integral_const,
    probReal_univ, smul_eq_mul, one_mul,
    symmKLDiv_eq_toReal_klDiv_add (jeffreysDiv_ne_top_of_ac hPQ hQP hintP hintQ)]; ring
end CenteredLLRProb
end CenteredLLR

/-! ### Sum statistic and threshold test (`\eqref{eqn:testSummain}`) -/

section SumTestDefs
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
/-- Unnormalized centered sum statistic `\sum_{i,j,\ell} \mathcal{K}(X_{i\ell}, Y_{j\ell})`. -/
noncomputable def sumStat (n d : ℕ) (P : Measure (α × β)) (z : DbPair α β n d) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin d, centeredLLR P (z.1 i l) (z.2 j l)
/-- Definitional unfolding of `sumStat`. -/
theorem sumStat_def (n d : ℕ) (P : Measure (α × β)) (z : DbPair α β n d) : sumStat n d P z =
    ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin d, centeredLLR P (z.1 i l) (z.2 j l) := by rfl
/-- Measurability of `sumStat`. -/
theorem measurable_sumStat (n d : ℕ) (P : Measure (α × β)) [IsFiniteMeasure P] :
    Measurable (sumStat n d P) := by
  have heq : sumStat n d P = fun z : DbPair α β n d ↦
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin d, centeredLLR P (z.1 i l) (z.2 j l) := rfl
  have hpair (i j : Fin n) (l : Fin d) :
      Measurable (fun z : DbPair α β n d ↦ (z.1 i l, z.2 j l)) :=
    ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd))
  rw [heq]; exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun l _ ↦ (measurable_centeredLLR P).comp (hpair i j l)
/-- Row-permutation invariance of `sumStat`. -/
theorem sumStat_rowPermuteDb {n d : ℕ} (P : Measure (α × β)) (σ : Equiv.Perm (Fin n))
    (z : DbPair α β n d) : sumStat n d P (rowPermuteDb σ z) = sumStat n d P z := by
  simp only [sumStat_def, rowPermuteDb_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    Equiv.sum_comp σ (fun j : Fin n ↦ ∑ l : Fin d, centeredLLR P (z.1 i l) (z.2 j l))
/-- Sum-test threshold `\tau_{\mathrm{sum}} = \frac{1}{2} d n \cdot \mathrm{symmKLDiv}(P, Q)`. -/
noncomputable def sumThreshold (d n : ℕ) (P Q : Measure (α × β)) : ℝ :=
  (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q
/-- Definitional unfolding of `sumThreshold`. -/
theorem sumThreshold_def (d n : ℕ) (P Q : Measure (α × β)) :
    sumThreshold d n P Q = (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q := by rfl
/-- Normalized threshold `sumThreshold d n P Q / (d * n^2)` equals `(1/2) * symmKLDiv P Q / n`. -/
theorem sumThreshold_div_eq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (P Q : Measure (α × β)) :
    sumThreshold d n P Q / ((d : ℝ) * (n : ℝ) ^ 2) = (1 / 2 : ℝ) * symmKLDiv P Q / (n : ℝ) := by
  rw [sumThreshold_def]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
/-- Sum test `\phi_{\mathrm{sum}}` thresholding `sumStat` at `τ` (`\eqref{eqn:testSummain}`). -/
noncomputable def sumTest (n d : ℕ) (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) : Fin 2 :=
  let _ := Classical.propDecidable; if τ ≤ sumStat n d P z then 1 else 0
/-- Definitional unfolding of `sumTest`. -/
theorem sumTest_def (n d : ℕ) (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) :
    sumTest n d P τ z = @ite _ (τ ≤ sumStat n d P z) (Classical.propDecidable _) 1 0 := by rfl
/-- Acceptance characterization of `sumTest`. -/
@[simp, grind =] theorem sumTest_eq_one_iff (n d : ℕ) (P : Measure (α × β)) (τ : ℝ)
    (z : DbPair α β n d) : sumTest n d P τ z = 1 ↔ τ ≤ sumStat n d P z := by
  classical
  rw [sumTest_def]; split_ifs with h <;> simp [h]
/-- Rejection characterization of `sumTest`. -/
@[simp, grind =] theorem sumTest_eq_zero_iff (n d : ℕ) (P : Measure (α × β)) (τ : ℝ)
    (z : DbPair α β n d) : sumTest n d P τ z = 0 ↔ sumStat n d P z < τ := by
  classical
  rw [sumTest_def]; split_ifs with h
  · simp [h]
  · simp [not_le.mp h]
/-- Equivalence between thresholding `sumStat` at `τ` and thresholding `(d * n^2)⁻¹ * sumStat`. -/
theorem sumTest_eq_one_iff_normalized {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (P : Measure (α × β)) (τ : ℝ) (z : DbPair α β n d) : sumTest n d P τ z = 1 ↔
      τ / ((d : ℝ) * (n : ℝ) ^ 2) ≤ ((d : ℝ) * (n : ℝ) ^ 2)⁻¹ * sumStat n d P z := by
  rw [sumTest_eq_one_iff, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hd) (pow_pos (Nat.cast_pos.mpr hn) 2)))]
/-- Measurability of `sumTest`. -/
theorem measurable_sumTest (n d : ℕ) (P : Measure (α × β)) [IsFiniteMeasure P] (τ : ℝ) :
    Measurable (sumTest n d P τ) := by
  classical
  have heq : sumTest n d P τ =
      fun z : DbPair α β n d ↦ if τ ≤ sumStat n d P z then (1 : Fin 2) else 0 := rfl
  rw [heq]; exact Measurable.ite (measurableSet_le measurable_const (measurable_sumStat n d P))
    measurable_const measurable_const
/-- Row-permutation invariance of `sumTest`. -/
theorem sumTest_rowPermuteDb {n d : ℕ} (P : Measure (α × β)) (τ : ℝ)
    (σ : Equiv.Perm (Fin n)) (z : DbPair α β n d) :
    sumTest n d P τ (rowPermuteDb σ z) = sumTest n d P τ z := by
  rw [sumTest_def, sumTest_def, sumStat_rowPermuteDb]
end SumTestDefs

/-! ### Generic kernel moment and variance engine (isolated from `DbPair`) -/

section GenericKernelMoments

private def piSwapEquiv (γ : Type*) [MeasurableSpace γ] (d n : ℕ) :
    (Fin d → Fin n → γ) ≃ᵐ (Fin n → Fin d → γ) where
  toFun g i l := g l i; invFun f l i := f i l; left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun l ↦
    (measurable_pi_apply i).comp (measurable_pi_apply l)
  measurable_invFun := measurable_pi_iff.mpr fun l ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply l).comp (measurable_pi_apply i)
private noncomputable def dbColsEquiv (α β : Type*) [MeasurableSpace α] [MeasurableSpace β]
    (d n : ℕ) : (Fin d → Fin n → α × β) ≃ᵐ DbPair α β n d :=
  (piSwapEquiv (α × β) d n).trans (rowPairToDbPair α β n d)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
private lemma measurePreserving_dbColsEquiv (μ : Measure (α × β)) [IsProbabilityMeasure μ]
    (d n : ℕ) : MeasurePreserving (dbColsEquiv α β d n)
      (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ ↦ μ) (alignedDbMeasure n d μ) := by
  classical
  have hswap : MeasurePreserving (piSwapEquiv (α × β) d n) (Measure.pi fun _ : Fin d ↦
      Measure.pi fun _ ↦ μ) (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ ↦ μ) := by
    refine ⟨(piSwapEquiv (α × β) d n).measurable, (Measure.pi_eq_generateFrom (C := fun _ ↦
      Set.pi univ '' Set.pi univ fun _ : Fin d ↦ {s | MeasurableSet s})
      (fun _ ↦ generateFrom_pi) (fun _ ↦ isPiSystem_pi) (fun _ ↦ ⟨fun _ ↦
        Set.pi univ fun _ ↦ univ, fun _ ↦ Set.mem_image_of_mem _ fun _ _ ↦ .univ,
        fun _ ↦ by simp, by simp [Set.iUnion_const]⟩) fun s hs ↦ ?_).symm⟩
    choose t _ ht using hs
    rw [MeasurableEquiv.map_apply, show (piSwapEquiv (α × β) d n) ⁻¹' (Set.pi univ s) =
      Set.pi univ fun l : Fin d ↦ Set.pi univ fun i : Fin n ↦ t i l from by
        ext g; simp only [mem_preimage, mem_univ_pi]; simp_rw [← ht, mem_univ_pi]
        exact ⟨fun h l i ↦ h i l, fun h i l ↦ h l i⟩, Measure.pi_pi]
    simp_rw [Measure.pi_pi]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← ht i, Measure.pi_pi]
  exact (⟨(rowPairToDbPair α β n d).measurable, rfl⟩ :
    MeasurePreserving (rowPairToDbPair α β n d) _ _).comp hswap
private noncomputable def sumKernelStat (n d : ℕ) (K : α → β → ℝ) (z : DbPair α β n d) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin d, K (z.1 i l) (z.2 j l)
private noncomputable def sumKernelCol (n : ℕ) (K : α → β → ℝ) (f : Fin n → α × β) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, K (f i).1 (f j).2
private lemma sumKernelStat_comp_dbColsEquiv (n d : ℕ) (K : α → β → ℝ)
    (g : Fin d → Fin n → α × β) :
    sumKernelStat n d K (dbColsEquiv α β d n g) = ∑ l : Fin d, sumKernelCol n K (g l) := by
  change (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin d, K (g l i).1 (g l j).2) = _
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]; rfl
private lemma mp_crossProd (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun w : (α × β) × (α × β) ↦ (w.1.1, w.2.2)) (μ.prod μ)
      ((μ.map Prod.fst).prod (μ.map Prod.snd)) :=
  ⟨(measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd), by
    change Measure.map (Prod.map Prod.fst Prod.snd) (μ.prod μ) = _
    rw [← Measure.map_prod_map μ μ measurable_fst measurable_snd]⟩
private lemma measurable_sumKernelStat {K : α → β → ℝ}
    (hKm : Measurable (fun p : α × β ↦ K p.1 p.2)) (n d : ℕ) :
    Measurable (sumKernelStat n d K) := by
  have heq : sumKernelStat n d K = fun z : DbPair α β n d ↦
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin d, K (z.1 i l) (z.2 j l) := rfl
  have hpair (i j : Fin n) (l : Fin d) :
      Measurable (fun z : DbPair α β n d ↦ (z.1 i l, z.2 j l)) :=
    ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd))
  rw [heq]; exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun l _ ↦ hKm.comp (hpair i j l)
section WithKernel
variable {μ : Measure (α × β)} [IsProbabilityMeasure μ] {K : α → β → ℝ}
private lemma measurePreserving_eval_fst_snd {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun f : Fin n → α × β ↦ ((f i).1, (f j).2))
      (Measure.pi fun _ : Fin n ↦ μ) ((μ.map Prod.fst).prod (μ.map Prod.snd)) := by
  let ν := Measure.pi fun _ : Fin n ↦ μ
  have h1 : ν.map (fun f : Fin n → α × β ↦ (f i).1) = μ.map Prod.fst :=
    ((mp_fst μ).comp (measurePreserving_eval (fun _ : Fin n ↦ μ) i)).map_eq
  have h2 : ν.map (fun f : Fin n → α × β ↦ (f j).2) = μ.map Prod.snd :=
    ((mp_snd μ).comp (measurePreserving_eval (fun _ : Fin n ↦ μ) j)).map_eq
  dsimp only [ν] at h1 h2
  refine ⟨(measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_snd.comp (measurable_pi_apply j)), ?_⟩
  simpa [Function.comp_def, h1, h2] using (((iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦
    aemeasurable_id).indepFun hij).comp measurable_fst measurable_snd).map_prod_eq_prod_map_map
    (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
    (measurable_snd.comp (measurable_pi_apply j)).aemeasurable
private lemma integral_pair_pi_of_ne (hKm : Measurable (fun p : α × β ↦ K p.1 p.2))
    (hKiQ : ∫ p : α × β, K p.1 p.2 ∂((μ.map Prod.fst).prod (μ.map Prod.snd)) = 0)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫ f : Fin n → α × β, K (f i).1 (f j).2 ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
  change ∫ f : Fin n → α × β, (fun p : α × β ↦ K p.1 p.2) ((f i).1, (f j).2) ∂_ = 0
  rw [mp_integral_comp (measurePreserving_eval_fst_snd (μ := μ) hij) hKm.aestronglyMeasurable,
    hKiQ]
section WithKernelLp
variable (hKQ : MemLp (fun p : α × β ↦ K p.1 p.2) 2 ((μ.map Prod.fst).prod (μ.map Prod.snd)))
variable (hKμ : MemLp (fun p : α × β ↦ K p.1 p.2) 2 μ)
include hKQ hKμ
private lemma memLp_pair_pi {n : ℕ} (i j : Fin n) :
    MemLp (fun f : Fin n → α × β ↦ K (f i).1 (f j).2) 2 (Measure.pi fun _ : Fin n ↦ μ) := by
  by_cases hij : i = j
  · subst hij; exact hKμ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
  · exact hKQ.comp_measurePreserving (measurePreserving_eval_fst_snd hij)
private lemma memLp_sumKernelCol (n : ℕ) :
    MemLp (sumKernelCol n K) 2 (Measure.pi fun _ : Fin n ↦ μ) := by
  rw [show sumKernelCol n K = ∑ i : Fin n, ∑ j : Fin n, fun f : Fin n → α × β ↦ K (f i).1 (f j).2
    from by ext f; simp [sumKernelCol]]
  exact memLp_finsetSum' Finset.univ fun i _ ↦
    memLp_finsetSum' Finset.univ fun j _ ↦ memLp_pair_pi hKQ hKμ i j
variable (hKm : Measurable (fun p : α × β ↦ K p.1 p.2))
include hKm
private lemma memLp_sumKernelStat_alignedDbMeasure (n d : ℕ) :
    MemLp (sumKernelStat n d K) 2 (alignedDbMeasure n d μ) := by
  have hmp := measurePreserving_dbColsEquiv μ d n
  rw [← hmp.map_eq, memLp_map_measure_iff (measurable_sumKernelStat hKm n d).aestronglyMeasurable
    hmp.measurable.aemeasurable, show sumKernelStat n d K ∘ ⇑(dbColsEquiv α β d n) =
      ∑ l : Fin d, fun g : Fin d → Fin n → α × β ↦ sumKernelCol n K (g l) from by
        ext g; simp [sumKernelStat_comp_dbColsEquiv]]
  exact memLp_finsetSum' Finset.univ fun l _ ↦ (memLp_sumKernelCol hKQ hKμ
    n).comp_measurePreserving (measurePreserving_eval (fun _ : Fin d ↦ Measure.pi fun _ ↦ μ) l)
variable (hKiQ : ∫ p : α × β, K p.1 p.2 ∂((μ.map Prod.fst).prod (μ.map Prod.snd)) = 0)
include hKiQ
private lemma cov_pair_pi_isolated {δ : Type*} [MeasurableSpace δ] {ν0 : Measure δ}
    {n : ℕ} {i j k m p q : Fin n} (hpi : p ≠ i) (hpj : p ≠ j) (hpq : p ≠ q) (hkm : k ≠ m)
    (h : α × β → δ → ℝ) (proj : α × β → δ) (hproj : MeasurePreserving proj μ ν0)
    (hmatch : ∀ f : Fin n → α × β, K (f k).1 (f m).2 = h (f p) (proj (f q)))
    (hzero : ∀ᵐ y ∂ν0, ∫ w : α × β, h w y ∂μ = 0) :
    cov[fun f : Fin n → α × β ↦ K (f i).1 (f j).2,
        fun f : Fin n → α × β ↦ K (f k).1 (f m).2; Measure.pi fun _ : Fin n ↦ μ] = 0 := by
  have hm1 := memLp_pair_pi hKQ hKμ i j; have hm2 := memLp_pair_pi hKQ hKμ k m
  rw [covariance_eq_sub hm1 hm2]; change (∫ f : Fin n → α × β, _ ∂_) - _ * (∫ f, _ ∂_) = 0
  rw [integral_pair_pi_of_ne hKm hKiQ hkm, mul_zero, sub_zero]
  rcases n with _ | m0; · exact p.elim0
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hpi.symm
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hpj.symm
  obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hpq.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m0 + 1) ↦ α × β) p
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m0 + 1) ↦ μ) p
  have hint0 : Integrable ((fun z : (α × β) × (Fin m0 → α × β) ↦ K (z.2 i').1 (z.2 j').2 *
      h z.1 (proj (z.2 q'))) ∘ ⇑e) (Measure.pi fun _ : Fin (m0 + 1) ↦ μ) := by
    have hi := hm1.integrable_mul hm2; simp only [Pi.mul_def, hmatch] at hi; exact hi
  simp_rw [hmatch]; dsimp only [Pi.mul_apply]
  rw [show (fun f : Fin (m0 + 1) → α × β ↦ K (f (p.succAbove i')).1 (f (p.succAbove j')).2 *
      h (f p) (proj (f (p.succAbove q')))) = fun f ↦ (fun z : (α × β) × (Fin m0 → α × β) ↦
        K (z.2 i').1 (z.2 j').2 * h z.1 (proj (z.2 q'))) (e f) from rfl,
    hmp.integral_comp' (fun z : (α × β) × (Fin m0 → α × β) ↦
      K (z.2 i').1 (z.2 j').2 * h z.1 (proj (z.2 q'))),
    integral_prod_symm _ ((hmp.integrable_comp_emb e.measurableEmbedding).mp hint0)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(hproj.comp (measurePreserving_eval (fun _ : Fin m0 ↦ μ)
    q')).quasiMeasurePreserving.ae hzero] with g hg
  dsimp only [Function.comp_def] at hg; simp [integral_const_mul, hg]
private lemma integral_sumKernelStat_alignedDbMeasure (n d : ℕ) :
    ∫ z, sumKernelStat n d K z ∂(alignedDbMeasure n d μ) =
      (d : ℝ) * (n : ℝ) * ∫ p : α × β, K p.1 p.2 ∂μ := by
  rw [← (measurePreserving_dbColsEquiv μ d n).integral_comp']
  simp_rw [sumKernelStat_comp_dbColsEquiv]
  let ν := Measure.pi fun _ : Fin n ↦ μ; have hcm := memLp_sumKernelCol hKQ hKμ n
  have hrow (i : Fin n) : ∫ f : Fin n → α × β, (∑ j : Fin n, K (f i).1 (f j).2) ∂ν =
      ∫ p : α × β, K p.1 p.2 ∂μ := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (memLp_pair_pi hKQ hKμ i j).integrable
        one_le_two, Finset.sum_eq_single i (fun j _ hji ↦ integral_pair_pi_of_ne hKm hKiQ
          hji.symm) (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact mp_integral_comp (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
      hKm.aestronglyMeasurable
  have hcol : ∫ f : Fin n → α × β, sumKernelCol n K f ∂ν =
      (n : ℝ) * ∫ p : α × β, K p.1 p.2 ∂μ := by
    simp_rw [sumKernelCol]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_pair_pi hKQ hKμ i j).integrable one_le_two, Finset.sum_congr rfl fun i _ ↦ hrow i]
    simp
  rw [integral_finsetSum (f := fun l (g : Fin d → Fin n → α × β) ↦ sumKernelCol n K (g l))
      Finset.univ fun l _ ↦ (hcm.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d ↦ ν) l)).integrable one_le_two,
    Finset.sum_congr rfl fun l _ ↦ by rw [mp_integral_comp
      (measurePreserving_eval (fun _ : Fin d ↦ ν) l) hcm.aestronglyMeasurable, hcol]]
  simp; ring
section WithKernelZero
variable (hKf : ∀ᵐ y ∂(μ.map Prod.snd), ∫ a, K a y ∂(μ.map Prod.fst) = 0)
variable (hKs : ∀ᵐ x ∂(μ.map Prod.fst), ∫ b, K x b ∂(μ.map Prod.snd) = 0)
include hKf hKs
private lemma covariance_pair_pi_eq_zero_of_ne {n : ℕ} {i j k m : Fin n}
    (hne : (k, m) ≠ (i, j)) (hncross : ¬ (i ≠ j ∧ (k, m) = (j, i))) :
    cov[fun f : Fin n → α × β ↦ K (f i).1 (f j).2,
        fun f : Fin n → α × β ↦ K (f k).1 (f m).2; Measure.pi fun _ : Fin n ↦ μ] = 0 := by
  have hKf' : ∀ᵐ y ∂(μ.map Prod.snd), ∫ w : α × β, K w.1 y ∂μ = 0 := by
    filter_upwards [hKf] with y hy; rwa [mp_integral_comp (mp_fst μ) (g := fun a ↦ K a y)
      (hKm.comp measurable_prodMk_right).aestronglyMeasurable]
  have hKs' : ∀ᵐ x ∂(μ.map Prod.fst), ∫ w : α × β, K x w.2 ∂μ = 0 := by
    filter_upwards [hKs] with x hx; rwa [mp_integral_comp (mp_snd μ) (g := fun b ↦ K x b)
      (hKm.comp measurable_prodMk_left).aestronglyMeasurable]
  have isoF {i j k m : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (hkm : k ≠ m) :=
    cov_pair_pi_isolated hKQ hKμ hKm hKiQ hki hkj hkm hkm (fun w y ↦ K w.1 y) Prod.snd
      (mp_snd μ) (fun _ ↦ rfl) hKf'
  have isoS {i j k m : Fin n} (hmi : m ≠ i) (hmj : m ≠ j) (hmk : m ≠ k) :=
    cov_pair_pi_isolated hKQ hKμ hKm hKiQ hmi hmj hmk hmk.symm (fun w x ↦ K x w.2) Prod.fst
      (mp_fst μ) (fun _ ↦ rfl) hKs'
  by_cases hki : k = i
  · subst hki; have hmj : m ≠ j := fun h ↦ hne (Prod.ext rfl h)
    by_cases hmk : m = k
    · subst hmk; rw [covariance_comm]; exact isoS (Ne.symm hmj) (Ne.symm hmj) (Ne.symm hmj)
    · exact isoS hmk hmj hmk
  · by_cases hmj : m = j
    · subst hmj; by_cases hkm : k = m
      · subst hkm; rw [covariance_comm]; exact isoF (Ne.symm hki) (Ne.symm hki) (Ne.symm hki)
      · exact isoF hki hkm hkm
    · by_cases hkm : k = m
      · subst hkm; have hphi : Measurable (fun p : (α × β) × (α × β) ↦ K p.1.1 p.2.2) :=
          hKm.comp ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.comp measurable_snd))
        exact (((iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦
          aemeasurable_id).indepFun_prodMk_prodMk (fun r ↦ measurable_pi_apply r) i j k k
          (Ne.symm hki) (Ne.symm hki) (Ne.symm hmj) (Ne.symm hmj)).comp hphi
            hphi).covariance_eq_zero (memLp_pair_pi hKQ hKμ i j) (memLp_pair_pi hKQ hKμ k k)
      · by_cases hkj : k = j
        · subst hkj; exact isoS (fun h ↦ hncross ⟨Ne.symm hki, Prod.ext rfl h⟩) hmj
            (Ne.symm hkm)
        · exact isoF hki hkj hkm
private lemma variance_sumKernelStat_alignedDbMeasure (n d : ℕ) :
    Var[sumKernelStat n d K; alignedDbMeasure n d μ] = (d : ℝ) *
      ((n : ℝ) * Var[fun p : α × β ↦ K p.1 p.2; μ] + (n : ℝ) * ((n : ℝ) - 1) *
          Var[fun p : α × β ↦ K p.1 p.2; (μ.map Prod.fst).prod (μ.map Prod.snd)] +
        (n : ℝ) * ((n : ℝ) - 1) *
          ∫ w : (α × β) × (α × β), K w.1.1 w.2.2 * K w.2.1 w.1.2 ∂(μ.prod μ)) := by
  classical
  set vμ := Var[fun p : α × β ↦ K p.1 p.2; μ]
  set voff := Var[fun p : α × β ↦ K p.1 p.2; (μ.map Prod.fst).prod (μ.map Prod.snd)] +
    ∫ w : (α × β) × (α × β), K w.1.1 w.2.2 * K w.2.1 w.1.2 ∂(μ.prod μ)
  have hrow (i j : Fin n) : ∑ q : Fin n × Fin n, cov[fun f : Fin n → α × β ↦ K (f i).1 (f j).2,
      fun f : Fin n → α × β ↦ K (f q.1).1 (f q.2).2; Measure.pi fun _ : Fin n ↦ μ] =
      if i = j then vμ else voff := by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      rw [Finset.sum_eq_single (i, i) (fun q _ hq ↦ covariance_pair_pi_eq_zero_of_ne hKQ hKμ hKm
          hKiQ hKf hKs hq (·.1 rfl)) (fun h ↦ absurd (Finset.mem_univ _) h),
        covariance_self (memLp_pair_pi hKQ hKμ i i).aemeasurable]
      exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).variance_fun_comp hKm.aemeasurable
    · simp only [hij, ite_false]
      have hcross : cov[fun f : Fin n → α × β ↦ K (f i).1 (f j).2, fun f : Fin n → α × β ↦
          K (f j).1 (f i).2; Measure.pi fun _ : Fin n ↦ μ] =
          ∫ w : (α × β) × (α × β), K w.1.1 w.2.2 * K w.2.1 w.1.2 ∂(μ.prod μ) := by
        rw [covariance_eq_sub (memLp_pair_pi hKQ hKμ i j) (memLp_pair_pi hKQ hKμ j i)]
        change (∫ f : Fin n → α × β, _ ∂_) - (∫ f, _ ∂_) * (∫ f, _ ∂_) = _
        rw [integral_pair_pi_of_ne hKm hKiQ hij, integral_pair_pi_of_ne hKm hKiQ (Ne.symm hij),
          mul_zero, sub_zero]
        exact mp_integral_comp ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), by
            rw [((iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦ aemeasurable_id).indepFun
              hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
              (measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ i).map_eq,
              (measurePreserving_eval _ j).map_eq]⟩
          ((hKm.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp
            measurable_snd))).mul (hKm.comp ((measurable_fst.comp measurable_snd).prodMk
              (measurable_snd.comp measurable_fst)))).aestronglyMeasurable
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨fun h ↦ hij (congr_arg Prod.fst h).symm, Finset.mem_univ (j, i)⟩),
        Finset.sum_eq_zero fun q hq ↦ covariance_pair_pi_eq_zero_of_ne hKQ hKμ hKm hKiQ hKf hKs
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 (fun h ↦
            (Finset.mem_erase.mp hq).1 h.2), add_zero,
        covariance_self (memLp_pair_pi hKQ hKμ i j).aemeasurable,
        (measurePreserving_eval_fst_snd (μ := μ) hij).variance_fun_comp hKm.aemeasurable, hcross]
  have hcol : Var[sumKernelCol n K; Measure.pi fun _ : Fin n ↦ μ] =
      (n : ℝ) * vμ + (n : ℝ) * ((n : ℝ) - 1) * voff := by
    rw [show sumKernelCol n K = ∑ p : Fin n × Fin n, fun f : Fin n → α × β ↦ K (f p.1).1 (f p.2).2
      from by ext f; simp [sumKernelCol, Fintype.sum_prod_type], variance_sum (X := fun
        (p : Fin n × Fin n) (f : Fin n → α × β) ↦ K (f p.1).1 (f p.2).2)
      fun p ↦ memLp_pair_pi hKQ hKμ p.1 p.2, Fintype.sum_prod_type]; simp_rw [hrow]
    have hinner (i : Fin n) : (∑ j : Fin n, if i = j then vμ else voff) =
        vμ + ((n : ℝ) - 1) * voff := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h.symm (Finset.ne_of_mem_erase hj), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub i.pos, Nat.cast_one]
    simp [hinner]; ring
  rw [← (measurePreserving_dbColsEquiv μ d n).variance_fun_comp
      (measurable_sumKernelStat hKm n d).aemeasurable,
    show (fun g : Fin d → Fin n → α × β ↦ sumKernelStat n d K (dbColsEquiv α β d n g)) =
      ∑ l : Fin d, fun g : Fin d → Fin n → α × β ↦ sumKernelCol n K (g l) from by
        ext g; simp [sumKernelStat_comp_dbColsEquiv],
    variance_sum_pi (fun _ : Fin d ↦ memLp_sumKernelCol hKQ hKμ n)]; simp [hcol]; ring
end WithKernelZero
end WithKernelLp
end WithKernel
end GenericKernelMoments

/-! ### Null and alternative moments, variance bounds, and Chebyshev error bounds -/

section MomentsAndChebyshev
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma Q_map_fst_snd (μX : Measure α) (μY : Measure β) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] : (μX.prod μY).map Prod.fst = μX ∧ (μX.prod μY).map Prod.snd = μY :=
  ⟨measurePreserving_fst.map_eq, measurePreserving_snd.map_eq⟩
private lemma centeredLLR_prep (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    IsProbabilityMeasure (P.map Prod.fst) ∧ IsProbabilityMeasure (P.map Prod.snd) ∧
      Integrable (llr ((P.map Prod.fst).prod (P.map Prod.snd)) P)
        ((P.map Prod.fst).prod (P.map Prod.snd)) :=
  ⟨(isProb_marginals P).1, (isProb_marginals P).2,
    (integrable_llr_Q_iff hQP).mp (hmemQ.integrable one_le_two)⟩
/-- Cross-pair Cauchy--Schwarz bound: `E_P[K(A₁, B₂) K(A₂, B₁)] ≤ Var_Q(K)`. -/
theorem cross_integral_centeredLLR_le_variance_Q (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    ∫ w : (α × β) × (α × β), centeredLLR P w.1.1 w.2.2 * centeredLLR P w.2.1 w.1.2 ∂(P.prod P) ≤
      variance (fun p : α × β ↦ centeredLLR P p.1 p.2)
        ((P.map Prod.fst).prod (P.map Prod.snd)) := by
  obtain ⟨_, _, hintQ⟩ := centeredLLR_prep P hQP hmemQ
  let Q := (P.map Prod.fst).prod (P.map Prod.snd)
  have hKQ := memLp_centeredLLR_Q P hmemQ; have hmp1 := mp_crossProd P
  have hmp2 : MeasurePreserving (fun w : (α × β) × (α × β) ↦ (w.2.1, w.1.2)) (P.prod P) Q :=
    hmp1.comp Measure.measurePreserving_swap
  have hm1 := hKQ.comp_measurePreserving hmp1; have hm2 := hKQ.comp_measurePreserving hmp2
  have hi1 : Integrable (fun w : (α × β) × (α × β) ↦ centeredLLR P w.1.1 w.2.2 ^ 2)
      (P.prod P) := by simpa only [Function.comp_def, Pi.pow_apply] using hm1.integrable_sq
  have hi2 : Integrable (fun w : (α × β) × (α × β) ↦ centeredLLR P w.2.1 w.1.2 ^ 2)
      (P.prod P) := by simpa only [Function.comp_def, Pi.pow_apply] using hm2.integrable_sq
  have hmono := integral_mono (by simpa [Pi.mul_def] using hm1.integrable_mul hm2)
    (by simpa [Pi.add_apply] using (hi1.add hi2).div_const 2) fun w ↦
      by dsimp; nlinarith [sq_nonneg (centeredLLR P w.1.1 w.2.2 - centeredLLR P w.2.1 w.1.2)]
  have hsq {g : (α × β) × (α × β) → α × β} (hg : MeasurePreserving g (P.prod P) Q) :
      ∫ w, centeredLLR P (g w).1 (g w).2 ^ 2 ∂(P.prod P) =
        Var[fun p : α × β ↦ centeredLLR P p.1 p.2; Q] := by
    rw [mp_integral_comp hg (g := fun p : α × β ↦ centeredLLR P p.1 p.2 ^ 2)
      (hKQ.aestronglyMeasurable.pow 2), ← variance_of_integral_eq_zero
      hKQ.aestronglyMeasurable.aemeasurable (integral_centeredLLR_Q_eq_zero P hQP hintQ)]
  rw [integral_div, integral_add hi1 hi2, hsq hmp1, hsq hmp2] at hmono; linarith
section StatMoments
variable (n d : ℕ) (P : Measure (α × β)) [instP : IsProbabilityMeasure P]
include n d P instP
/-- Square-integrability of `sumStat n d P` under `nullDbMeasure n d Q`. -/
theorem memLp_sumStat_nullDbMeasure
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    MemLp (sumStat n d P) 2 (nullDbMeasure n d ((P.map Prod.fst).prod (P.map Prod.snd))) := by
  have ⟨_, _⟩ := isProb_marginals P; have hK := memLp_centeredLLR_Q P hmemQ
  obtain ⟨hQf, hQs⟩ := Q_map_fst_snd (P.map Prod.fst) (P.map Prod.snd); rw [nullDbMeasure_def]
  exact memLp_sumKernelStat_alignedDbMeasure (K := centeredLLR P)
    (by simpa [hQf, hQs] using hK) hK (measurable_centeredLLR P) n d
/-- Null expectation of `sumStat n d P` is `0`. -/
theorem integral_sumStat_nullDbMeasure (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    ∫ z, sumStat n d P z ∂(nullDbMeasure n d ((P.map Prod.fst).prod (P.map Prod.snd))) = 0 := by
  obtain ⟨_, _, hintQ⟩ := centeredLLR_prep P hQP hmemQ; have hK := memLp_centeredLLR_Q P hmemQ
  have hKiQ := integral_centeredLLR_Q_eq_zero P hQP hintQ
  obtain ⟨hQf, hQs⟩ := Q_map_fst_snd (P.map Prod.fst) (P.map Prod.snd); rw [nullDbMeasure_def]
  change ∫ z, sumKernelStat n d (centeredLLR P) z ∂_ = _
  rw [integral_sumKernelStat_alignedDbMeasure (K := centeredLLR P) (by simpa [hQf, hQs] using hK)
    hK (measurable_centeredLLR P) (by simpa [hQf, hQs] using hKiQ) n d, hKiQ, mul_zero]
/-- Exact null variance of `sumStat n d P`
(`\eqref{eqn:VariacnceTerm0}`--`\eqref{eqn:Cov2zero}`). -/
theorem variance_sumStat_nullDbMeasure (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    variance (sumStat n d P) (nullDbMeasure n d ((P.map Prod.fst).prod (P.map Prod.snd))) =
      (d : ℝ) * (n : ℝ) ^ 2 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2)
        ((P.map Prod.fst).prod (P.map Prod.snd)) := by
  obtain ⟨_, _, hintQ⟩ := centeredLLR_prep P hQP hmemQ
  let Q := (P.map Prod.fst).prod (P.map Prod.snd); have hKQ := memLp_centeredLLR_Q P hmemQ
  have hKf := ae_integral_centeredLLR_fst_eq_zero P hQP hintQ
  have hKiQ := integral_centeredLLR_Q_eq_zero P hQP hintQ
  obtain ⟨hQf, hQs⟩ := Q_map_fst_snd (P.map Prod.fst) (P.map Prod.snd); rw [nullDbMeasure_def]
  have hmp1 : MeasurePreserving (fun w : (α × β) × (α × β) ↦ (w.1.1, w.2.2)) (Q.prod Q) Q := by
    have hmp := mp_crossProd Q
    rwa [show (Q.map Prod.fst).prod (Q.map Prod.snd) = Q from by rw [hQf, hQs]] at hmp
  have hint : Integrable (fun w : (α × β) × (α × β) ↦
      centeredLLR P w.1.1 w.2.2 * centeredLLR P w.2.1 w.1.2) (Q.prod Q) := by
    simpa [Pi.mul_def] using (hKQ.comp_measurePreserving hmp1).integrable_mul
      (hKQ.comp_measurePreserving (hmp1.comp Measure.measurePreserving_swap))
  have hcross0 : ∫ w : (α × β) × (α × β),
      centeredLLR P w.1.1 w.2.2 * centeredLLR P w.2.1 w.1.2 ∂(Q.prod Q) = 0 := by
    rw [integral_prod _ hint]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hint.prod_right_ae,
      measurePreserving_snd.quasiMeasurePreserving.ae hKf] with _ hw₁ hw₁_zero
    rw [integral_prod_symm _ hw₁]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hw₁.prod_left_ae] with _ _; simp [integral_const_mul, hw₁_zero]
  change Var[sumKernelStat n d (centeredLLR P); _] = _
  rw [variance_sumKernelStat_alignedDbMeasure (K := centeredLLR P) (by simpa [hQf, hQs] using hKQ)
    hKQ (measurable_centeredLLR P) (by simpa [hQf, hQs] using hKiQ)
    (by simpa [hQf, hQs] using hKf)
    (by simpa [hQf, hQs] using ae_integral_centeredLLR_snd_eq_zero P hQP hintQ) n d,
    hQf, hQs, hcross0]; ring
/-- Square-integrability of `sumStat n d P` under `alignedDbMeasure n d P`. -/
theorem memLp_sumStat_alignedDbMeasure
    (hmemP : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    MemLp (sumStat n d P) 2 (alignedDbMeasure n d P) :=
  memLp_sumKernelStat_alignedDbMeasure (K := centeredLLR P) (memLp_centeredLLR_Q P hmemQ)
    (memLp_centeredLLR_P P hmemP hmemQ) (measurable_centeredLLR P) n d
/-- Alternative expectation of `sumStat n d P` under `alignedDbMeasure n d P`. -/
theorem integral_sumStat_alignedDbMeasure (hPQ : P ≪ (P.map Prod.fst).prod (P.map Prod.snd))
    (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemP : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    ∫ z, sumStat n d P z ∂(alignedDbMeasure n d P) =
      (d : ℝ) * (n : ℝ) * symmKLDiv P ((P.map Prod.fst).prod (P.map Prod.snd)) := by
  obtain ⟨_, _, hintQ⟩ := centeredLLR_prep P hQP hmemQ
  change ∫ z, sumKernelStat n d (centeredLLR P) z ∂(alignedDbMeasure n d P) = _
  rw [integral_sumKernelStat_alignedDbMeasure (K := centeredLLR P) (memLp_centeredLLR_Q P hmemQ)
    (memLp_centeredLLR_P P hmemP hmemQ) (measurable_centeredLLR P)
    (integral_centeredLLR_Q_eq_zero P hQP hintQ) n d,
    integral_centeredLLR_P_eq_symmKLDiv P hPQ hQP (hmemP.integrable one_le_two) hintQ]
/-- Exact alternative variance identity (`\eqref{eqn:VarFinal}`) under `alignedDbMeasure`. -/
theorem variance_sumStat_alignedDbMeasure_eq (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemP : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    variance (sumStat n d P) (alignedDbMeasure n d P) =
      (d : ℝ) * (n : ℝ) * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P +
        (d : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q +
        (d : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ∫ w : (α × β) × (α × β),
          centeredLLR P w.1.1 w.2.2 * centeredLLR P w.2.1 w.1.2 ∂(P.prod P) := by
  obtain ⟨_, _, hintQ⟩ := centeredLLR_prep P hQP hmemQ
  change Var[sumKernelStat n d (centeredLLR P); alignedDbMeasure n d P] = _
  rw [variance_sumKernelStat_alignedDbMeasure (K := centeredLLR P) (memLp_centeredLLR_Q P hmemQ)
    (memLp_centeredLLR_P P hmemP hmemQ) (measurable_centeredLLR P)
    (integral_centeredLLR_Q_eq_zero P hQP hintQ) (ae_integral_centeredLLR_fst_eq_zero P hQP hintQ)
    (ae_integral_centeredLLR_snd_eq_zero P hQP hintQ) n d]; ring
/-- Alternative variance upper bound (`\eqref{eqn:VarFinal}` + cross-pair Cauchy--Schwarz). -/
theorem variance_sumStat_alignedDbMeasure_le (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemP : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd))) :
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    variance (sumStat n d P) (alignedDbMeasure n d P) ≤
      (d : ℝ) * (n : ℝ) * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P +
        2 * (d : ℝ) * (n : ℝ) * ((n : ℝ) - 1) *
          variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q := by
  intro Q; rw [variance_sumStat_alignedDbMeasure_eq n d P hQP hmemP hmemQ]
  have hcross := cross_integral_centeredLLR_le_variance_Q P hQP hmemQ
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  nlinarith [show 0 ≤ (d : ℝ) * (n : ℝ) * ((n : ℝ) - 1) by positivity]
end StatMoments
private lemma cheb_real_sumTest_le {n d : ℕ} (P : Measure (α × β))
    {μ : Measure (DbPair α β n d)} [IsProbabilityMeasure μ] (hm : MemLp (sumStat n d P) 2 μ)
    {τ : ℝ} (hτ : 0 < τ) {s : Set (DbPair α β n d)}
    (hs : s ⊆ {z | τ ≤ |sumStat n d P z - ∫ w, sumStat n d P w ∂μ|}) :
    μ.real s ≤ Var[sumStat n d P; μ] / τ ^ 2 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq (c := τ) hm hτ)
  rw [← measureReal_def, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    at h; exact (measureReal_mono hs).trans h
section ChebyshevAndTheoremFour
variable {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
  (P : Measure (α × β)) [instP : IsProbabilityMeasure P]
include hn hd P instP
/-- Chebyshev Type-I error bound for `sumTest` (`\eqref{eqn:TypeIChebyshev2}`). -/
theorem nullDbMeasure_real_sumTest_eq_one_le (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
    (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
      ((P.map Prod.fst).prod (P.map Prod.snd)))
    (hkl : 0 < symmKLDiv P ((P.map Prod.fst).prod (P.map Prod.snd))) :
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    let τ := (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q
    (nullDbMeasure n d Q).real {z | sumTest n d P τ z = 1} ≤
      4 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q / ((d : ℝ) * symmKLDiv P Q ^ 2) := by
  intro Q τ; have ⟨_, _⟩ := isProb_marginals P; have hτ : 0 < τ := by dsimp [τ]; positivity
  refine (cheb_real_sumTest_le P (memLp_sumStat_nullDbMeasure n d P hmemQ) hτ fun z hz ↦
    ?_).trans_eq (by rw [variance_sumStat_nullDbMeasure n d P hQP hmemQ]; dsimp [τ]; field_simp
      [(Nat.cast_pos.mpr hd).ne', (Nat.cast_pos.mpr hn).ne', hkl.ne']; ring)
  rw [mem_ofPred_eq, sumTest_eq_one_iff] at hz
  rw [mem_ofPred_eq, integral_sumStat_nullDbMeasure n d P hQP hmemQ, sub_zero]
  exact hz.trans (le_abs_self _)
section FullHypotheses
variable (hPQ : P ≪ (P.map Prod.fst).prod (P.map Prod.snd))
  (hQP : (P.map Prod.fst).prod (P.map Prod.snd) ≪ P)
  (hmemP : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2 P)
  (hmemQ : MemLp (llr P ((P.map Prod.fst).prod (P.map Prod.snd))) 2
    ((P.map Prod.fst).prod (P.map Prod.snd)))
  (hkl : 0 < symmKLDiv P ((P.map Prod.fst).prod (P.map Prod.snd)))
include hPQ hQP hmemP hmemQ hkl
/-- Chebyshev Type-II error bound under permutation `σ` (`\eqref{eqn:TypeIChebyshev4}`). -/
theorem altDbMeasure_real_sumTest_eq_zero_le (σ : Equiv.Perm (Fin n)) :
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    let τ := (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q
    (altDbMeasure n d P σ).real {z | sumTest n d P τ z = 0} ≤
      4 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P /
          ((d : ℝ) * (n : ℝ) * symmKLDiv P Q ^ 2) +
        8 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q /
          ((d : ℝ) * symmKLDiv P Q ^ 2) := by
  intro Q τ; have ⟨_, _⟩ := isProb_marginals P; have hτ : 0 < τ := by dsimp [τ]; positivity
  have hinv : (altDbMeasure n d P σ).real {z | sumTest n d P τ z = 0} =
      (alignedDbMeasure n d P).real {z | sumTest n d P τ z = 0} := by
    have hm0 : MeasurableSet {z | sumTest n d P τ z = 0} :=
      measurable_sumTest n d P τ (measurableSet_singleton 0)
    conv_lhs => rw [show {z | sumTest n d P τ z = 0} = rowPermuteDb σ ⁻¹'
      {z | sumTest n d P τ z = 0} from by
        ext z; simp only [Set.mem_preimage, mem_ofPred_eq, sumTest_rowPermuteDb]]
    rw [(⟨(rowPermuteDb σ).measurable, map_rowPermuteDb_altDbMeasure n d P σ⟩ :
      MeasurePreserving (rowPermuteDb σ) _ _).measureReal_preimage hm0.nullMeasurableSet]
  have hvar := variance_sumStat_alignedDbMeasure_le n d P hQP hmemP hmemQ; dsimp only at hvar
  have hvar2 : variance (sumStat n d P) (alignedDbMeasure n d P) ≤ (d : ℝ) * (n : ℝ) *
      variance (fun p ↦ centeredLLR P p.1 p.2) P + 2 * (d : ℝ) * (n : ℝ) ^ 2 *
        variance (fun p ↦ centeredLLR P p.1 p.2) Q := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (d : ℝ) * (n : ℝ))
      (variance_nonneg (fun p ↦ centeredLLR P p.1 p.2) Q)]
  rw [hinv]; refine (cheb_real_sumTest_le P (memLp_sumStat_alignedDbMeasure n d P hmemP hmemQ) hτ
    fun z hz ↦ ?_).trans ((div_le_div_of_nonneg_right hvar2 (sq_nonneg τ)).trans_eq ?_)
  · rw [mem_ofPred_eq, sumTest_eq_zero_iff] at hz
    rw [mem_ofPred_eq, integral_sumStat_alignedDbMeasure n d P hPQ hQP hmemP hmemQ]
    exact (by dsimp [τ] at hz ⊢; linarith :
      τ ≤ -(sumStat n d P z - (d : ℝ) * (n : ℝ) * symmKLDiv P Q)).trans (neg_le_abs _)
  · dsimp [τ]; field_simp [(Nat.cast_pos.mpr hd).ne', (Nat.cast_pos.mpr hn).ne', hkl.ne']; ring
/-- Worst-case Type-II error bound for `sumTest`. -/
theorem sup'_altDbMeasure_real_sumTest_eq_zero_le :
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    let τ := (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sup' Finset.univ_nonempty
        (fun σ ↦ (altDbMeasure n d P σ).real {z | sumTest n d P τ z = 0}) ≤
      4 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P /
          ((d : ℝ) * (n : ℝ) * symmKLDiv P Q ^ 2) +
        8 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q / ((d : ℝ) * symmKLDiv P Q ^ 2) :=
  Finset.sup'_le _ _ fun σ _ ↦
    altDbMeasure_real_sumTest_eq_zero_le hn hd P hPQ hQP hmemP hmemQ hkl σ

/-! ### Theorem 4 and asymptotic strong/weak detection corollaries -/

/-- **Theorem 4 (`\label{thm:3}`, repaired sharp bound)**: non-asymptotic worst-case risk bound
for `sumTest` at threshold `\tau_{\mathrm{sum}} = (1 / 2) * d * n * symmKLDiv P Q`. -/
theorem worstCaseRisk_sumTest_le : let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    let τ := (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q
    worstCaseRisk n d Q P (sumTest n d P τ) ≤
      4 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P /
          ((d : ℝ) * (n : ℝ) * symmKLDiv P Q ^ 2) +
        12 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q /
          ((d : ℝ) * symmKLDiv P Q ^ 2) := by
  intro Q τ; have h1 := nullDbMeasure_real_sumTest_eq_one_le hn hd P hQP hmemQ hkl
  have h2 := sup'_altDbMeasure_real_sumTest_eq_zero_le hn hd P hPQ hQP hmemP hmemQ hkl
  rw [worstCaseRisk_def]; dsimp only [Q, τ] at h1 h2 ⊢; simp only [mul_div_assoc] at h1 h2 ⊢
  linarith
/-- Conditional corollary of Theorem 4: when `Var_P(K) ≤ n * Var_Q(K)`, the
worst-case risk is at most `16 * Var_Q(K) / (d * symmKLDiv^2)`. -/
theorem worstCaseRisk_sumTest_le_of_variance_le
    (hvar : variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P ≤ (n : ℝ) * variance
      (fun p : α × β ↦ centeredLLR P p.1 p.2) ((P.map Prod.fst).prod (P.map Prod.snd))) :
    let Q := (P.map Prod.fst).prod (P.map Prod.snd)
    let τ := (1 / 2 : ℝ) * (d : ℝ) * (n : ℝ) * symmKLDiv P Q
    worstCaseRisk n d Q P (sumTest n d P τ) ≤
      16 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q /
        ((d : ℝ) * symmKLDiv P Q ^ 2) := by
  intro Q τ; have hwc := worstCaseRisk_sumTest_le hn hd P hPQ hQP hmemP hmemQ hkl
  have h1 : 4 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) P / ((d : ℝ) * (n : ℝ) *
      symmKLDiv P Q ^ 2) ≤ 4 * variance (fun p : α × β ↦ centeredLLR P p.1 p.2) Q /
      ((d : ℝ) * symmKLDiv P Q ^ 2) := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvar (by norm_num)) (by positivity)).trans_eq
    (by dsimp only [Q]; field_simp [(Nat.cast_pos.mpr hn).ne'])
  dsimp only [Q, τ] at hwc h1 ⊢; simp only [mul_div_assoc] at hwc h1 ⊢; linarith
end FullHypotheses
end ChebyshevAndTheoremFour
end MomentsAndChebyshev

section Asymptotics
variable {α β : ℕ → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
variable {n d : ℕ → ℕ} {Q P : ∀ k, Measure (α k × β k)} [∀ k, IsProbabilityMeasure (P k)]
variable (hQ : ∀ k, Q k = ((P k).map Prod.fst).prod ((P k).map Prod.snd))
include hQ
private lemma isWeakDetectionAdmissible_sumTest_of_bound {B : ℕ → ℝ}
    (hev : ∀ᶠ k in atTop, worstCaseRisk (n k) (d k) (Q k) (P k) (sumTest (n k) (d k) (P k)
      ((1 / 2 : ℝ) * (d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k))) ≤ B k)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop B) (hlim : limsup B atTop < 1) :
    IsWeakDetectionAdmissible n d Q P :=
  let _ : ∀ k, IsProbabilityMeasure (Q k) :=
    fun k ↦ by rw [hQ k]; have ⟨_, _⟩ := isProb_marginals (P k); infer_instance
  isWeakDetectionAdmissible_of_limsup_worstCaseRisk_lt_one (fun _ ↦ measurable_sumTest _ _ _ _)
    ((limsup_le_limsup hev (isCoboundedUnder_le_of_le atTop fun _ ↦
      worstCaseRisk_nonneg _ _ _ _ _) hbdd).trans_lt hlim)
section AsymptoticsMain
variable (hn : ∀ᶠ k in atTop, 1 ≤ n k) (hd : ∀ᶠ k in atTop, 1 ≤ d k)
variable (hPQ : ∀ᶠ k in atTop, P k ≪ Q k) (hQP : ∀ᶠ k in atTop, Q k ≪ P k)
variable (hmemP : ∀ᶠ k in atTop, MemLp (llr (P k) (Q k)) 2 (P k))
variable (hmemQ : ∀ᶠ k in atTop, MemLp (llr (P k) (Q k)) 2 (Q k))
variable (hkl : ∀ᶠ k in atTop, 0 < symmKLDiv (P k) (Q k))
include hn hd hPQ hQP hmemP hmemQ hkl
private lemma eventually_worstCaseRisk_sumTest_le :
    ∀ᶠ k in atTop, worstCaseRisk (n k) (d k) (Q k) (P k) (sumTest (n k) (d k) (P k)
      ((1 / 2 : ℝ) * (d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k))) ≤
      4 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
          ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) +
        12 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
          ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) := by
  filter_upwards [hn, hd, hPQ, hQP, hmemP, hmemQ, hkl] with k hnk hdk hPQk hQPk hmemPk hmemQk hklk
  rw [hQ k] at hPQk hQPk hmemPk hmemQk hklk ⊢
  exact worstCaseRisk_sumTest_le hnk hdk (P k) hPQk hQPk hmemPk hmemQk hklk
/-- Asymptotic risk convergence to `0` for `sumTest` (`\eqref{eqn:sumtestcond}`). -/
theorem tendsto_worstCaseRisk_sumTest_zero
    (htend : Tendsto (fun k ↦ variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
        ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) +
      variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
        ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ worstCaseRisk (n k) (d k) (Q k) (P k) (sumTest (n k) (d k) (P k)
      ((1 / 2 : ℝ) * (d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend.const_mul (12 : ℝ))
    (Eventually.of_forall fun _ ↦ worstCaseRisk_nonneg _ _ _ _ _) ?_
  filter_upwards [eventually_worstCaseRisk_sumTest_le hQ hn hd hPQ hQP hmemP hmemQ hkl] with k hk
  simp only [mul_div_assoc] at hk ⊢; linarith [div_nonneg (variance_nonneg (fun p ↦
    centeredLLR (P k) p.1 p.2) (P k)) (by positivity : 0 ≤ (d k : ℝ) * (n k : ℝ) *
      symmKLDiv (P k) (Q k) ^ 2)]
/-- Strong detection admissibility for `sumTest` (`\eqref{eqn:sumtestcond}`, Theorem 4). -/
theorem isStrongDetectionAdmissible_sumTest
    (htend : Tendsto (fun k ↦ variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
        ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) +
      variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
        ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2)) atTop (𝓝 0)) :
    IsStrongDetectionAdmissible n d Q P :=
  isStrongDetectionAdmissible_of_tendsto_worstCaseRisk (fun _ ↦ measurable_sumTest _ _ _ _)
    (tendsto_worstCaseRisk_sumTest_zero hQ hn hd hPQ hQP hmemP hmemQ hkl htend)
/-- Conditional strong detection corollary when `Var_P(K) ≤ n * Var_Q(K)` eventually. -/
theorem isStrongDetectionAdmissible_sumTest_of_variance_le
    (hvar : ∀ᶠ k in atTop, variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) ≤
      (n k : ℝ) * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k))
    (htend : Tendsto (fun k ↦ variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
      ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2)) atTop (𝓝 0)) :
    IsStrongDetectionAdmissible n d Q P := by
  refine isStrongDetectionAdmissible_sumTest hQ hn hd hPQ hQP hmemP hmemQ hkl
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using htend.const_mul (2 : ℝ)) (Eventually.of_forall fun _ ↦ add_nonneg
        (div_nonneg (variance_nonneg _ _) (by positivity))
        (div_nonneg (variance_nonneg _ _) (by positivity))) ?_)
  filter_upwards [hn, hvar] with k hnk hvark
  have hn0 : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnk : (0 : ℝ) < n k).ne'
  have hle : variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
      ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) ≤
      variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
      ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) := (div_le_div_of_nonneg_right hvark
    (by positivity)).trans_eq (by field_simp [hn0])
  linarith
/-- Weak detection admissibility for `sumTest` (`main.tex` lines 404--407). -/
theorem isWeakDetectionAdmissible_sumTest
    (hbdd : IsBoundedUnder (· ≤ ·) atTop fun k ↦
      4 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
          ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) +
        12 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
          ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2))
    (hlim : limsup (fun k ↦ 4 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
        ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) +
      12 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
        ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2)) atTop < 1) :
    IsWeakDetectionAdmissible n d Q P :=
  isWeakDetectionAdmissible_sumTest_of_bound hQ
    (eventually_worstCaseRisk_sumTest_le hQ hn hd hPQ hQP hmemP hmemQ hkl) hbdd hlim
/-- Weak detection admissibility for `sumTest` when the repaired bound is eventually `≤ c < 1`. -/
theorem isWeakDetectionAdmissible_sumTest_of_eventually_le {c : ℝ} (hc : c < 1)
    (hev : ∀ᶠ k in atTop, 4 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) /
        ((d k : ℝ) * (n k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) +
      12 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
        ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2) ≤ c) :
    IsWeakDetectionAdmissible n d Q P :=
  isWeakDetectionAdmissible_sumTest hQ hn hd hPQ hQP hmemP hmemQ hkl ⟨c, eventually_map.mpr hev⟩
    ((limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (variance_nonneg _ _)) (by positivity))
      (div_nonneg (mul_nonneg (by norm_num) (variance_nonneg _ _)) (by positivity)))
      hev).trans_lt hc)
/-- Conditional weak detection corollary when `Var_P(K) ≤ n * Var_Q(K)` eventually. -/
theorem isWeakDetectionAdmissible_sumTest_of_variance_le
    (hvar : ∀ᶠ k in atTop, variance (fun p ↦ centeredLLR (P k) p.1 p.2) (P k) ≤
      (n k : ℝ) * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop fun k ↦
      16 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
        ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2))
    (hlim : limsup (fun k ↦ 16 * variance (fun p ↦ centeredLLR (P k) p.1 p.2) (Q k) /
      ((d k : ℝ) * symmKLDiv (P k) (Q k) ^ 2)) atTop < 1) :
    IsWeakDetectionAdmissible n d Q P := by
  refine isWeakDetectionAdmissible_sumTest_of_bound hQ ?_ hbdd hlim
  filter_upwards [hn, hd, hPQ, hQP, hmemP, hmemQ, hkl, hvar] with k hnk hdk hPQk hQPk hmemPk
    hmemQk hklk hvark; rw [hQ k] at hPQk hQPk hmemPk hmemQk hklk hvark ⊢
  exact worstCaseRisk_sumTest_le_of_variance_le hnk hdk (P k) hPQk hQPk hmemPk hmemQk hklk hvark
end AsymptoticsMain
end Asymptotics

/-! ### Concrete correlated Bernoulli witness on `Bool` -/

section Witnesses
private noncomputable def fairBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true
private noncomputable def corrBernoulliJoint : Measure (Bool × Bool) :=
  ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (false, false) + ((1 / 8 : ℝ≥0) : ℝ≥0∞) •
    Measure.dirac (false, true) + ((1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, false) +
    ((3 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (true, true)
private lemma corrBernoulliJoint_singleton (a b : Bool) : corrBernoulliJoint {(a, b)} =
    if a = b then ((3 / 8 : ℝ≥0) : ℝ≥0∞) else ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> cases b <;> simp [corrBernoulliJoint, Measure.dirac_apply' _ (.singleton _)]
private lemma fairBoolMeasure_singleton (a : Bool) :
    fairBoolMeasure {a} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> simp [fairBoolMeasure, Measure.dirac_apply' _ (.singleton _)]
private lemma corrBernoulliJoint_map_fst : corrBernoulliJoint.map Prod.fst = fairBoolMeasure := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Measure.map_apply measurable_fst (.singleton a), fairBoolMeasure_singleton, show Prod.fst
    ⁻¹' {a} = {(a, false)} ∪ {(a, true)} from by ext ⟨_, y⟩; cases y <;> simp [eq_comm],
    measure_union (by simp) (.singleton _)]
  cases a <;> simp only [corrBernoulliJoint_singleton, Bool.false_eq_true, Bool.true_eq_false,
    ite_true, ite_false, ← ENNReal.coe_add] <;> (congr 1; norm_num)
private lemma corrBernoulliJoint_map_snd : corrBernoulliJoint.map Prod.snd = fairBoolMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_snd (.singleton b), fairBoolMeasure_singleton, show Prod.snd
    ⁻¹' {b} = {(false, b)} ∪ {(true, b)} from by ext ⟨x, _⟩; cases x <;> simp [eq_comm],
    measure_union (by simp) (.singleton _)]
  cases b <;> simp only [corrBernoulliJoint_singleton, Bool.false_eq_true, Bool.true_eq_false,
    ite_true, ite_false, ← ENNReal.coe_add] <;> (congr 1; norm_num)

/-- Concrete witness on `Bool` (`P = corrBernoulliJoint`, `Q = P_X × P_Y`, `n = 2`, `d = 100`)
verifying joint satisfiability and `worstCaseRisk < 1` for `sumTest`. -/
theorem exists_bernoulli_sum_witness :
    ∃ (μB : Measure Bool) (Q P : Measure (Bool × Bool)),
      IsProbabilityMeasure μB ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure P ∧
      Q = (P.map Prod.fst).prod (P.map Prod.snd) ∧ Q = μB.prod μB ∧
      P ≪ Q ∧ Q ≪ P ∧ MemLp (llr P Q) 2 P ∧ MemLp (llr P Q) 2 Q ∧ 0 < symmKLDiv P Q ∧
      worstCaseRisk 2 100 Q P (sumTest 2 100 P (sumThreshold 100 2 P Q)) < 1 := by
  have hprobB : IsProbabilityMeasure fairBoolMeasure := ⟨by
    simp only [fairBoolMeasure, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add]; congr 1; norm_num⟩
  have hprobP : IsProbabilityMeasure corrBernoulliJoint := ⟨by
    simp only [corrBernoulliJoint, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.coe_add]; congr 1; norm_num⟩
  let Q := fairBoolMeasure.prod fairBoolMeasure; let P := corrBernoulliJoint
  have hQsing (a b : Bool) : Q {(a, b)} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← singleton_prod_singleton, Measure.prod_prod, fairBoolMeasure_singleton,
      fairBoolMeasure_singleton, ← ENNReal.coe_mul]; congr 1; norm_num
  have bool_ac {μ ν : Measure (Bool × Bool)} (h : ∀ a b : Bool, ν {(a, b)} ≠ 0) : μ ≪ ν := by
    intro s hs0; have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hx ↦
      h a b (measure_mono_null (singleton_subset_iff.mpr hx) hs0); simp [hs]
  have hQeq : Q = (P.map Prod.fst).prod (P.map Prod.snd) := by
    dsimp [Q, P]; rw [corrBernoulliJoint_map_fst, corrBernoulliJoint_map_snd]
  have hacPQ : P ≪ Q := bool_ac fun _ _ ↦ by rw [hQsing]; simp
  have hacQP : Q ≪ P := bool_ac fun _ _ ↦ by
    dsimp [P]; rw [corrBernoulliJoint_singleton]; split_ifs <;> simp
  have hmem (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] : MemLp (llr P Q) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_llr P Q).aestronglyMeasurable).mpr .of_finite
  have hllr (a b : Bool) :
      llr P Q (a, b) = if a = b then Real.log (3 / 2) else Real.log (1 / 2) := by
    rw [Measure.llr_eq_log_real_div_real_singleton P Q (a, b) (by rw [hQsing]; simp)
      (measure_ne_top Q _)]; simp only [P, measureReal_def, corrBernoulliJoint_singleton, hQsing]
    split_ifs <;> (congr 1; norm_num)
  have hklQ : (klDiv Q P).toReal =
      -((1 / 2 : ℝ) * Real.log (3 / 2) + (1 / 2 : ℝ) * Real.log (1 / 2)) := by
    rw [← neg_neg (klDiv Q P).toReal, ← integral_llr_Q_eq P Q hacQP, integral_fintype .of_finite,
      Fintype.sum_prod_type]; simp [measureReal_def, hllr, hQsing]; ring
  have hlog1 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hsymm : symmKLDiv P Q = (1 / 4 : ℝ) * Real.log 3 := by
    have hklP : (klDiv P Q).toReal =
        (3 / 4 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log (1 / 2) := by
      rw [← integral_llr_P_eq P Q hacPQ, integral_fintype .of_finite, Fintype.sum_prod_type]
      simp [measureReal_def, hllr, P, corrBernoulliJoint_singleton]; norm_num; ring
    rw [symmKLDiv_eq_toReal_klDiv_add (jeffreysDiv_ne_top_of_ac hacPQ hacQP .of_finite
      .of_finite), hklP, hklQ, hlog1, hlog2]; ring
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsymm_pos : 0 < symmKLDiv P Q := by rw [hsymm]; positivity
  have hcent (a b : Bool) : centeredLLR P a b =
      if a = b then (1 / 2 : ℝ) * Real.log 3 else -((1 / 2 : ℝ) * Real.log 3) := by
    rw [centeredLLR_def]; dsimp only; rw [← hQeq, corrBernoulliJoint_map_fst,
      corrBernoulliJoint_map_snd, integral_fintype .of_finite, integral_fintype .of_finite, hklQ]
    simp only [Fintype.sum_bool, smul_eq_mul, measureReal_def, fairBoolMeasure_singleton, hllr,
      hlog1, hlog2]; cases a <;> cases b <;> simp <;> ring
  have hsq_int (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ] :
      ∫ p, centeredLLR P p.1 p.2 ^ 2 ∂μ = ((1 / 2 : ℝ) * Real.log 3) ^ 2 := by
    simp_rw [show ∀ p : Bool × Bool, centeredLLR P p.1 p.2 ^ 2 = ((1 / 2 : ℝ) * Real.log 3) ^ 2
      from fun p ↦ by rw [hcent]; split_ifs <;> ring, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hvarQ : variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q =
      ((1 / 2 : ℝ) * Real.log 3) ^ 2 := by
    rw [variance_of_integral_eq_zero (μ := Q) (measurable_centeredLLR P).aemeasurable
      (by rw [hQeq]; exact integral_centeredLLR_Q_eq_zero P (hQeq ▸ hacQP) .of_finite), hsq_int Q]
  have hvarP : variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) P ≤
      ((1 / 2 : ℝ) * Real.log 3) ^ 2 := (variance_le_expectation_sq (μ := P)
    (measurable_centeredLLR P).aestronglyMeasurable).trans_eq (hsq_int P)
  refine ⟨fairBoolMeasure, Q, P, hprobB, inferInstance, hprobP, hQeq, rfl, hacPQ, hacQP,
    hmem P, hmem Q, hsymm_pos, ?_⟩
  have hwc := worstCaseRisk_sumTest_le (n := 2) (d := 100) (by norm_num) (by norm_num) P
    (hQeq ▸ hacPQ) (hQeq ▸ hacQP) (hQeq ▸ hmem P) (hQeq ▸ hmem Q) (hQeq ▸ hsymm_pos)
  dsimp only at hwc; rw [← hQeq] at hwc; rw [sumThreshold_def]
  have h1 : 4 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) P / ((100 : ℝ) * (2 : ℝ) *
      symmKLDiv P Q ^ 2) ≤ 2 / 25 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvarP
    (by norm_num)) (by positivity)).trans_eq (by rw [hsymm]; field_simp [hlog3.ne']; norm_num)
  have h2 : 12 * variance (fun p : Bool × Bool ↦ centeredLLR P p.1 p.2) Q / ((100 : ℝ) *
      symmKLDiv P Q ^ 2) = 12 / 25 := by rw [hvarQ, hsymm]; field_simp [hlog3.ne']; norm_num
  norm_num at hwc ⊢; linarith
end Witnesses
end Papers.arxiv_2311_05874
