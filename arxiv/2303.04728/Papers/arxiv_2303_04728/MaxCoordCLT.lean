module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_04728.Defs
public import TauCeti.Probability.Distributions.Gumbel.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2303_04728.LorentzBall
import Papers.arxiv_2303_04728.VolumeAsymptotics
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Central Limit Theorems for the Largest Coordinate of Lorentz Balls

This module formalizes the three-regime fluctuation theory for the supremum norm
$\|\widetilde{X}^{(n)}\|_\infty$ of a random vector uniformly distributed on the normalized
Lorentz ball $\widetilde{\mathbb{D}}_{q,1}^n$ (`normalizedLorentzUniformMeasure q 1 n`) for
$1 \le q < \infty$:

1. **Canonical infinite exponential product space and limit series $R_q$**: `infExpProdMeasure`,
   `maxCoordLimitRV`, `maxCoordLimitMeasure`, and almost-sure convergence of the partial sums
   $\sum_{j=0}^{N-1} (E_j - 1) / \kappa_q(j + 1)$ to `maxCoordLimitRV q` when $1 \le q < 2$.
2. **Gumbel identification at $q = 1$**: `isGumbel_maxCoordLimitRV_add_eulerMascheroni`, showing
   via the Rényi cumulative-sum representation of exponential order statistics that
   $R_1 + \gamma \sim \mathrm{Gumbel}(0, 1)$ with distribution function $x \mapsto e^{-e^{-x}}$.
3. **Three-regime limit theorems (`thm:clt-inf`)**:
   - Case $1 \le q < 2$: `tendstoInDistribution_lInfNorm_sub_mean_lt_two`.
   - Case $q = 2$: `tendstoInDistribution_lInfNorm_sub_mean_two`.
   - Case $2 < q < \infty$: `tendstoInDistribution_lInfNorm_sub_mean_gt_two`.

## Main declarations

- `Papers.arxiv_2303_04728.infExpProdMeasure`
- `Papers.arxiv_2303_04728.maxCoordLimitRV`
- `Papers.arxiv_2303_04728.maxCoordLimitMeasure`
- `Papers.arxiv_2303_04728.isGumbel_maxCoordLimitRV_add_eulerMascheroni`
- `Papers.arxiv_2303_04728.tendstoInDistribution_lInfNorm_sub_mean_lt_two`
- `Papers.arxiv_2303_04728.tendstoInDistribution_lInfNorm_sub_mean_two`
- `Papers.arxiv_2303_04728.tendstoInDistribution_lInfNorm_sub_mean_gt_two`

## Source correspondence

Corresponds to Theorem `thm:clt-inf` (Section 2 and Section 3.4) of Zakhar Kabluchko,
Joscha Prochno, and Mathias Sonnleitner, "A probabilistic approach to Lorentz balls
$\ell_{q,1}^n$" (`arXiv:2303.04728`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_04728

/-! ### 1. Canonical Infinite Exponential Product Space and Limit Series $R_q$ -/

/-- Canonical infinite product probability measure $\mathrm{Exp}(1)^{\otimes \mathbb{N}}$ on
$\mathbb{N} \to \mathbb{R}$. -/
@[expose]
def infExpProdMeasure : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

theorem infExpProdMeasure_def :
    infExpProdMeasure = Measure.infinitePi fun _ : ℕ ↦ expMeasure 1 := rfl

scoped instance isProbabilityMeasure_infExpProdMeasure :
    IsProbabilityMeasure infExpProdMeasure := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [infExpProdMeasure_def]; infer_instance

/-- Limiting random variable $R_q = \lim_{N \to \infty} \sum_{j=0}^{N-1} \frac{E_j - 1}
{\kappa_q(j + 1)}$ on $\mathbb{N} \to \mathbb{R}$ for $1 \le q < 2$. -/
@[expose]
def maxCoordLimitRV (q : ℝ≥0∞) (ω : ℕ → ℝ) : ℝ :=
  Filter.limUnder atTop fun N : ℕ ↦ ∑ j ∈ Finset.range N, (ω j - 1) / kappa q (j + 1)

theorem maxCoordLimitRV_def (q : ℝ≥0∞) (ω : ℕ → ℝ) :
    maxCoordLimitRV q ω =
      Filter.limUnder atTop fun N : ℕ ↦ ∑ j ∈ Finset.range N, (ω j - 1) / kappa q (j + 1) := rfl

@[fun_prop]
theorem measurable_maxCoordLimitRV (q : ℝ≥0∞) : Measurable (maxCoordLimitRV q) :=
  (StronglyMeasurable.limUnder fun N ↦ (Finset.measurable_sum (Finset.range N) fun j _ ↦
    ((measurable_pi_apply j).sub measurable_const).div_const _).stronglyMeasurable).measurable

/-- Law of $R_q$ on $\mathbb{R}$ for $1 \le q < 2$. -/
@[expose]
def maxCoordLimitMeasure (q : ℝ≥0∞) : Measure ℝ := infExpProdMeasure.map (maxCoordLimitRV q)

theorem maxCoordLimitMeasure_def (q : ℝ≥0∞) :
    maxCoordLimitMeasure q = infExpProdMeasure.map (maxCoordLimitRV q) := rfl

scoped instance isProbabilityMeasure_maxCoordLimitMeasure (q : ℝ≥0∞) :
    IsProbabilityMeasure (maxCoordLimitMeasure q) := by
  rw [maxCoordLimitMeasure_def]; infer_instance

theorem hasLaw_maxCoordLimitRV (q : ℝ≥0∞) :
    HasLaw (maxCoordLimitRV q) (maxCoordLimitMeasure q) infExpProdMeasure :=
  ⟨(measurable_maxCoordLimitRV q).aemeasurable, rfl⟩

private lemma hasLaw_eval_infExpProdMeasure (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) (expMeasure 1) infExpProdMeasure := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) k).hasLaw

private lemma iIndepFun_eval_infExpProdMeasure :
    iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) infExpProdMeasure := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

private lemma memLp_eval_infExpProdMeasure (k : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω k) 2 infExpProdMeasure :=
  (hasLaw_eval_infExpProdMeasure k).memLp (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)

private lemma memLp_centered_eval_infExpProdMeasure (k : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω k - 1) 2 infExpProdMeasure :=
  (memLp_eval_infExpProdMeasure k).sub (memLp_const 1)

private lemma integral_centered_eval_infExpProdMeasure (k : ℕ) :
    ∫ ω, (ω k - 1) ∂infExpProdMeasure = 0 := by
  rw [integral_sub ((memLp_eval_infExpProdMeasure k).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul, (hasLaw_eval_infExpProdMeasure k).integral_eq]
  simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one]

private lemma integral_sq_centered_eval_infExpProdMeasure (k : ℕ) :
    ∫ ω, (ω k - 1) ^ 2 ∂infExpProdMeasure = 1 := by
  have hvar : Var[id; expMeasure (1 : ℝ)] = ∫ x, (x - ∫ y, y ∂expMeasure 1) ^ 2 ∂expMeasure 1 :=
    variance_eq_integral aemeasurable_id
  rw [TauCeti.Probability.variance_id_expMeasure zero_lt_one,
    TauCeti.Probability.integral_id_expMeasure zero_lt_one] at hvar
  norm_num at hvar
  simpa [Function.comp_def] using
    ((hasLaw_eval_infExpProdMeasure k).integral_comp (f := fun x : ℝ ↦ (x - 1) ^ 2)
      (by fun_prop)).trans hvar.symm

private lemma identDistrib_centered_eval_infExpProdMeasure (k : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω k - 1) (fun ω : ℕ → ℝ ↦ ω 0 - 1)
      infExpProdMeasure infExpProdMeasure :=
  ((hasLaw_eval_infExpProdMeasure k).identDistrib (hasLaw_eval_infExpProdMeasure 0)).comp
    (measurable_id.sub measurable_const)

private lemma iIndepFun_centered_eval_infExpProdMeasure :
    iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k - 1) infExpProdMeasure :=
  iIndepFun_eval_infExpProdMeasure.comp (fun _ x ↦ x - 1)
    (fun _ ↦ measurable_id.sub measurable_const)

private lemma integral_sq_finset_sum_centered_eval (s : Finset ℕ) (f : ℕ → ℝ) :
    ∫ ω, (∑ k ∈ s, f k * (ω k - 1)) ^ 2 ∂infExpProdMeasure = ∑ k ∈ s, f k ^ 2 := by
  have hmem (k : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ f k * (ω k - 1)) 2 infExpProdMeasure :=
    (memLp_centered_eval_infExpProdMeasure k).const_mul (f k)
  have hint_prod (j k : ℕ) :
      Integrable (fun ω : ℕ → ℝ ↦ (f j * (ω j - 1)) * (f k * (ω k - 1))) infExpProdMeasure :=
    (hmem j).integrable_mul (hmem k)
  have hexp : ∀ ω : ℕ → ℝ, (∑ k ∈ s, f k * (ω k - 1)) ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, (f j * (ω j - 1)) * (f k * (ω k - 1)) := fun ω ↦ by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum s fun j _ ↦ integrable_finsetSum s fun k _ ↦ hint_prod j k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum s fun k _ ↦ hint_prod j k, Finset.sum_eq_single j]
  · simp_rw [show ∀ ω : ℕ → ℝ, (f j * (ω j - 1)) * (f j * (ω j - 1)) = f j ^ 2 * (ω j - 1) ^ 2
      from fun ω ↦ by ring]
    rw [integral_const_mul, integral_sq_centered_eval_infExpProdMeasure, mul_one]
  · intro k _ hkj
    have hind_jk : IndepFun (fun ω : ℕ → ℝ ↦ f j * (ω j - 1))
        (fun ω : ℕ → ℝ ↦ f k * (ω k - 1)) infExpProdMeasure :=
      (iIndepFun_centered_eval_infExpProdMeasure.indepFun hkj.symm).comp
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind_jk
      ((hmem j).integrable one_le_two).aestronglyMeasurable
      ((hmem k).integrable one_le_two).aestronglyMeasurable]
    simp [integral_const_mul, integral_centered_eval_infExpProdMeasure]
  · intro hj'; exact False.elim (hj' hj)

private lemma measureReal_abs_ge_le_div_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hint : Integrable (fun ω ↦ f ω ^ 2) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |f ω|} ≤ ε⁻¹ ^ 2 * ∫ ω, f ω ^ 2 ∂P := by
  have hsub : {ω | ε ≤ |f ω|} ⊆ {ω | ε ^ 2 ≤ f ω ^ 2} := fun ω (hω : ε ≤ |f ω|) ↦ by
    change ε ^ 2 ≤ f ω ^ 2; rw [← sq_abs (f ω)]; exact pow_le_pow_left₀ hε.le hω 2
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (f ω))
    hint (ε ^ 2)
  calc P.real {ω | ε ≤ |f ω|}
      ≤ P.real {ω | ε ^ 2 ≤ f ω ^ 2} := measureReal_mono hsub
    _ ≤ ε⁻¹ ^ 2 * ∫ ω, f ω ^ 2 ∂P := by
        rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀' (sq_pos_of_pos hε)]; exact hmark

/-- Almost-sure convergence of the series $\sum_{j=0}^{N-1} \frac{E_j - 1}{\kappa_q(j + 1)}$
to `maxCoordLimitRV q` for $1 \le q < 2$. -/
theorem ae_tendsto_sum_div_kappa_maxCoordLimitRV {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    ∀ᵐ ω ∂infExpProdMeasure,
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (ω j - 1) / kappa q (j + 1))
        atTop (𝓝 (maxCoordLimitRV q ω)) := by
  have hqt : q ≠ ⊤ := ne_top_of_lt (hq2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hinv_gt : (1 / 2 : ℝ) < invExp q := by
    simpa [invExp_def] using invExp_strictAnti_of_pos hq0 hq2
  obtain ⟨c₁, _, hc₁_pos, _, hκ⟩ := kappa_pos_bound hq1 hqt
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hv₀ : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have he_norm (x : ℝ) : ‖e x‖ = |x| := by simp [e, norm_smul, hv₀, Real.norm_eq_abs]
  let Y : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun j ω ↦ e ((ω j - 1) / kappa q (j + 1))
  have hind : iIndepFun Y infExpProdMeasure :=
    iIndepFun_centered_eval_infExpProdMeasure.comp
      (fun j x ↦ e (x / kappa q (j + 1)))
      (fun j ↦ e.continuous.measurable.comp (measurable_id.div_const _))
  have hLp (j : ℕ) : MemLp (Y j) 2 infExpProdMeasure := by
    simp_rw [Y, div_eq_inv_mul]
    exact e.comp_memLp' ((memLp_centered_eval_infExpProdMeasure j).const_mul _)
  have hmean (j : ℕ) : ∫ ω, Y j ω ∂infExpProdMeasure = 0 := by
    have hintj : Integrable (fun ω : ℕ → ℝ ↦ (ω j - 1) / kappa q (j + 1)) infExpProdMeasure := by
      simp_rw [div_eq_inv_mul]
      exact ((memLp_centered_eval_infExpProdMeasure j).const_mul _).integrable one_le_two
    rw [e.integral_comp_comm hintj]
    simp_rw [div_eq_inv_mul]
    rw [integral_const_mul, integral_centered_eval_infExpProdMeasure, mul_zero, map_zero]
  have hsum_κ : Summable fun j : ℕ ↦ (kappa q (j + 1))⁻¹ ^ 2 := by
    have hpow : Summable fun j : ℕ ↦ c₁⁻¹ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (-(2 * invExp q)) := by
      have hnat : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 * invExp q))⁻¹ := by
        simpa [one_div] using Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2 * invExp q)
      exact ((hnat.comp_injective Nat.succ_injective).congr fun j ↦ by
        rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]).mul_left _
    refine hpow.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
    have hle : (kappa q (j + 1))⁻¹ ≤ c₁⁻¹ * ((j + 1 : ℕ) : ℝ) ^ (-invExp q) := by
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ invExp q := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← mul_inv]
      exact (inv_le_inv₀ (kappa_pos q (Nat.succ_pos j)) (mul_pos hc₁_pos hj_pos)).mpr
        (hκ (j + 1) (Nat.succ_pos j)).1
    calc (kappa q (j + 1))⁻¹ ^ 2
        ≤ (c₁⁻¹ * ((j + 1 : ℕ) : ℝ) ^ (-invExp q)) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (kappa_pos q (Nat.succ_pos j)).le) hle 2
      _ = c₁⁻¹ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (-(2 * invExp q)) := by
          rw [mul_pow, ← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) ^ (-invExp q)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; ring
  have hsum_Y : Summable fun j : ℕ ↦ ∫ ω, ‖Y j ω‖ ^ 2 ∂infExpProdMeasure := by
    convert hsum_κ using 1; ext j
    simp_rw [Y, he_norm, sq_abs, div_eq_inv_mul, mul_pow, integral_const_mul,
      integral_sq_centered_eval_infExpProdMeasure, mul_one]
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hind hLp hmean hsum_Y] with
    ω ⟨S, hS⟩
  have hS0 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (ω j - 1) / kappa q (j + 1))
      atTop (𝓝 (S 0)) := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto S |>.comp hS).congr
      fun N ↦ ?_
    simp only [Function.comp_apply, EuclideanSpace.proj]
    change (∑ j ∈ Finset.range N, e ((ω j - 1) / kappa q (j + 1))) 0 = _
    simp [e, v₀]
  rw [maxCoordLimitRV_def, hS0.limUnder_eq]; exact hS0

/-- Distributional convergence of the partial sums of $R_q$ to `maxCoordLimitRV q` for
$1 \le q < 2$. -/
theorem tendstoInDistribution_sum_div_kappa_maxCoordLimitRV {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq2 : q < 2) :
    TendstoInDistribution (fun N ω ↦ ∑ j ∈ Finset.range N, (ω j - 1) / kappa q (j + 1))
      atTop (maxCoordLimitRV q) (fun _ ↦ infExpProdMeasure) infExpProdMeasure := by
  refine tendstoInDistribution_of_ae_tendsto (fun N ↦ ?_)
    (measurable_maxCoordLimitRV q).aemeasurable (ae_tendsto_sum_div_kappa_maxCoordLimitRV hq1 hq2)
  exact (Finset.measurable_sum (Finset.range N) fun j _ ↦
    ((measurable_pi_apply j).sub measurable_const).div_const _).aemeasurable

/-! ### 2. Gumbel Identification for $R_1 + \gamma$ -/

private lemma sum_Icc_one_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_range_succ, ih]

private lemma tendstoInDistribution_max_exp_sub_log_gumbel {P' : Measure ℝ}
    [IsProbabilityMeasure P'] (hP' : P' = TauCeti.Probability.gumbelMeasure 0 1) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) - Real.log (n + 1))
      atTop (id : ℝ → ℝ) (fun _ ↦ infExpProdMeasure) P' := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hsup_meas (n : ℕ) : Measurable fun ω : ℕ → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j := by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact Measurable.iSup fun j ↦ measurable_pi_apply (j : ℕ)
  refine TendstoInDistribution.of_tendsto_cdf
    (fun n ↦ ((hsup_meas n).sub measurable_const).aemeasurable) aemeasurable_id fun x ↦ ?_
  rw [Measure.map_id, hP', TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 x]
  simp only [sub_zero, div_one]
  have hcdf_eq (n : ℕ) :
      cdf (infExpProdMeasure.map fun ω : ℕ → ℝ ↦
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) - Real.log (n + 1))
        x = (cdf (expMeasure 1) (x + Real.log (n + 1))) ^ (n + 1) := by
    have hind : iIndepFun (fun (j : Fin (n + 1)) (ω : ℕ → ℝ) ↦ ω j) infExpProdMeasure :=
      iIndepFun_eval_infExpProdMeasure.precomp Fin.val_injective
    have hm1 : Measurable fun ω : ℕ → ℝ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) - Real.log (n + 1) :=
      (hsup_meas n).sub measurable_const
    rw [cdf_eq_real, measureReal_def, Measure.map_apply hm1 measurableSet_Iic,
      show (fun ω : ℕ → ℝ ↦
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) - Real.log (n + 1)) ⁻¹'
          Iic x = (fun ω : ℕ → ℝ ↦
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) ⁻¹'
          Iic (x + Real.log (n + 1)) by ext ω; simp,
      ← Measure.map_apply (hsup_meas n) measurableSet_Iic, ← measureReal_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_max_iid hind (fun j ↦ hasLaw_eval_infExpProdMeasure j),
      Fintype.card_fin]
  simp_rw [hcdf_eq]
  have hlim_shift :
      Tendsto (fun n : ℕ ↦ (1 + (-Real.exp (-x)) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop
        (𝓝 (Real.exp (-Real.exp (-x)))) :=
    (Real.tendsto_one_add_div_pow_exp (-Real.exp (-x))).comp (tendsto_add_atTop_nat 1)
  refine hlim_shift.congr' ?_
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 0 ≤ x + Real.log ((n : ℝ) + 1) := by
    have h0 := (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (-x))
    exact h0.mono fun n hn ↦ by simp only [Function.comp_apply] at hn; linarith
  filter_upwards [hlog_ev] with n hn
  rw [Nat.cast_add, Nat.cast_one, cdf_expMeasure_eq zero_lt_one, ite_eq_left hn, one_mul,
    neg_add, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 1), Real.exp_neg]
  congr 1; ring

/-- Gumbel limit law at $q = 1$: $R_1 + \gamma$ has the standard Gumbel distribution
`gumbelMeasure 0 1` with CDF $x \mapsto e^{-e^{-x}}$. -/
theorem isGumbel_maxCoordLimitRV_add_eulerMascheroni :
    HasLaw (fun ω ↦ maxCoordLimitRV 1 ω + Real.eulerMascheroniConstant)
      (TauCeti.Probability.gumbelMeasure 0 1) infExpProdMeasure := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  let γ := Real.eulerMascheroniConstant
  let A : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    (∑ j ∈ Finset.range (n + 1), (ω j - 1) / kappa 1 (j + 1)) + γ
  let B : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    ((Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) - Real.log (n + 1)) +
      (γ - ((harmonic (n + 1) : ℝ) - Real.log (n + 1)))
  have hA_dist : TendstoInDistribution A atTop
      (fun ω ↦ maxCoordLimitRV 1 ω + γ) (fun _ ↦ infExpProdMeasure) infExpProdMeasure := by
    have h2 := (tendstoInDistribution_sum_div_kappa_maxCoordLimitRV (q := 1) le_rfl
      (by norm_num)).continuous_comp (g := fun t : ℝ ↦ t + γ) (continuous_id.add continuous_const)
    exact ⟨fun n ↦ h2.forall_aemeasurable (n + 1), h2.aemeasurable_limit,
      h2.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  have hsup_meas (n : ℕ) : Measurable fun ω : ℕ → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j := by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact Measurable.iSup fun j ↦ measurable_pi_apply (j : ℕ)
  have hB_dist : TendstoInDistribution B atTop (id : ℝ → ℝ) (fun _ ↦ infExpProdMeasure)
      (TauCeti.Probability.gumbelMeasure 0 1) := by
    have hpert : Tendsto (fun n : ℕ ↦ γ - ((harmonic (n + 1) : ℝ) - Real.log (n + 1))) atTop
        (𝓝 0) := by
      simpa [γ] using (tendsto_const_nhds (x := γ)).sub
        (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1))
    refine tendstoInDistribution_of_tendsto_measure_dist_ge
      (tendstoInDistribution_max_exp_sub_log_gumbel rfl)
      (fun n ↦ (((hsup_meas n).sub measurable_const).add measurable_const).aemeasurable)
      fun ε hε ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [hpert.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
    have hempty : {ω : ℕ → ℝ | ε ≤ dist (B n ω)
        ((Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) -
          Real.log (n + 1))} = ∅ := by
      ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Real.dist_eq, add_sub_cancel_left]
      simpa [Real.dist_eq] using hn
    rw [hempty, measureReal_empty]
  have hAB_ident (n : ℕ) : IdentDistrib (A n) (B n) infExpProdMeasure infExpProdMeasure := by
    have hind : iIndepFun (fun (j : Fin (n + 1)) (ω : ℕ → ℝ) ↦ ω j) infExpProdMeasure :=
      iIndepFun_eval_infExpProdMeasure.precomp Fin.val_injective
    have hid_shift := (identDistrib_max_expMeasure_eq_sum_div (Nat.succ_pos n) hind
      fun j ↦ hasLaw_eval_infExpProdMeasure j).comp
      (u := fun t : ℝ ↦ t - (harmonic (n + 1) : ℝ) + γ) (by fun_prop)
    have hA_ae : A n =ᵐ[infExpProdMeasure]
        (fun t : ℝ ↦ t - (harmonic (n + 1) : ℝ) + γ) ∘
          (fun ω ↦ ∑ j : Fin (n + 1), ω j / ((j : ℕ) + 1 : ℝ)) := by
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only [A, Function.comp_apply]; rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [kappa_one_eq_natCast, sub_div, Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_one,
        one_div]
      have hhar_eq : (∑ x : Fin (n + 1), (((x : ℕ) : ℝ) + 1)⁻¹) = (harmonic (n + 1) : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)⁻¹), harmonic_eq_sum_Icc,
          sum_Icc_one_eq_sum_range_succ]; push_cast; rfl
      rw [hhar_eq]
    have hB_ae : B n =ᵐ[infExpProdMeasure]
        (fun t : ℝ ↦ t - (harmonic (n + 1) : ℝ) + γ) ∘
          (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦ ω j) := by
      refine ae_of_all _ fun ω ↦ ?_; dsimp only [B, Function.comp_apply]; ring
    have hA_meas : Measurable (A n) :=
      (Finset.measurable_sum (Finset.range (n + 1)) fun j _ ↦
        ((measurable_pi_apply j).sub measurable_const).div_const _).add measurable_const
    exact ⟨hA_meas.aemeasurable, (((hsup_meas n).sub measurable_const).add
        measurable_const).aemeasurable,
      by rw [Measure.map_congr hA_ae, Measure.map_congr hB_ae, hid_shift.map_eq]⟩
  have hB_dist' : TendstoInDistribution A atTop (id : ℝ → ℝ) (fun _ ↦ infExpProdMeasure)
      (TauCeti.Probability.gumbelMeasure 0 1) :=
    ⟨hA_dist.forall_aemeasurable, aemeasurable_id,
      hB_dist.tendsto.congr fun n ↦ Subtype.ext (hAB_ident n).map_eq.symm⟩
  have hmap := tendstoInDistribution_unique A hA_dist hB_dist'
  rw [Measure.map_id] at hmap
  exact ⟨((measurable_maxCoordLimitRV 1).add measurable_const).aemeasurable, hmap⟩

theorem map_add_eulerMascheroni_maxCoordLimitMeasure_one :
    (maxCoordLimitMeasure 1).map (fun x ↦ x + Real.eulerMascheroniConstant) =
      TauCeti.Probability.gumbelMeasure 0 1 := by
  rw [maxCoordLimitMeasure_def, Measure.map_map (by fun_prop) (measurable_maxCoordLimitRV 1)]
  exact isGumbel_maxCoordLimitRV_add_eulerMascheroni.map_eq

theorem cdf_maxCoordLimitMeasure_one_add_eulerMascheroni (x : ℝ) :
    cdf ((maxCoordLimitMeasure 1).map (fun t ↦ t + Real.eulerMascheroniConstant)) x =
      Real.exp (-Real.exp (-x)) := by
  rw [map_add_eulerMascheroni_maxCoordLimitMeasure_one,
    TauCeti.Probability.cdf_gumbelMeasure_eq zero_lt_one 0 x]; simp

/-! ### 3. Stochastic Representation Bridge, Denominator Concentration, and Slutsky Wrapper -/

/-- Numerator $Y_n = \frac{1}{n} \sum_{j=0}^{n-1} \frac{\mathrm{normScale}\, q\, n}
{\kappa_q(j + 1)} E_j$ of the $\ell_\infty$ stochastic representation. -/
def maxCoordNum (q : ℝ≥0∞) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (normScale q n / kappa q (j + 1)) * ω j

/-- Denominator $Z_n = \frac{1}{n} \sum_{k=0}^n E_k$ of the $\ell_\infty$ stochastic
representation. -/
def expAvgDen (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k

@[fun_prop]
private lemma measurable_maxCoordNum (q : ℝ≥0∞) (n : ℕ) : Measurable (maxCoordNum q n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))

@[fun_prop]
private lemma measurable_expAvgDen (n : ℕ) : Measurable (expAvgDen n) :=
  measurable_const.mul (Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
    measurable_pi_apply k)

private lemma maxCoordNum_sub_meanOrderCoeff {q : ℝ≥0∞} (hqt : q ≠ ⊤) (n : ℕ) (ω : ℕ → ℝ) :
    maxCoordNum q n ω - meanOrderCoeff q n =
      ∑ j ∈ Finset.range n, ((n : ℝ)⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1))) * (ω j - 1) := by
  dsimp only [maxCoordNum]
  rw [normScale_of_ne_top hqt, meanOrderCoeff_def, sum_Icc_one_eq_sum_range_succ, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasLaw_maxCoordNum_div_expAvgDen (q : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ maxCoordNum q n ω / expAvgDen n ω)
      ((normalizedLorentzUniformMeasure q 1 n).map lInfNorm) infExpProdMeasure := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hπ_ind : iIndepFun (fun (k : Fin (n + 1)) (ω : ℕ → ℝ) ↦ ω k) infExpProdMeasure :=
    iIndepFun_eval_infExpProdMeasure.precomp Fin.val_injective
  have hcomp := (hasLaw_lInfNorm_normalizedLorentzBall q hn).fun_comp
    (hπ_ind.hasLaw_pi fun k ↦ hasLaw_eval_infExpProdMeasure k)
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [maxCoordNum, expAvgDen]; congr 2
  · simp only [Fin.val_castSucc]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (normScale q n / kappa q (j + 1)) * ω j)]
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω k)]

private lemma ae_pos_expAvgDen {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂infExpProdMeasure, 0 < expAvgDen n ω := by
  have hpos : ∀ᵐ ω ∂infExpProdMeasure, ∀ k : ℕ, 0 < ω k :=
    ae_all_iff.mpr fun k ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_eval_infExpProdMeasure k)
  filter_upwards [hpos] with ω hω
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun k _ ↦ hω k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩)

private lemma integral_sq_expAvgDen_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (expAvgDen n ω - 1) ^ 2 ∂infExpProdMeasure ≤ 6 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ k ∈ Finset.range (n + 1), (n : ℝ)⁻¹ * (ω k - 1)
  have hrew : (fun ω : ℕ → ℝ ↦ expAvgDen n ω - 1) = fun ω ↦ S ω + (n : ℝ)⁻¹ := by
    ext ω; dsimp only [expAvgDen, S]; rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']; ring
  have hS_mem : MemLp S 2 infExpProdMeasure := memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦
    (memLp_centered_eval_infExpProdMeasure k).const_mul (n : ℝ)⁻¹
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) infExpProdMeasure := hS_mem.integrable_sq
  have hS_sq_eq : ∫ ω, S ω ^ 2 ∂infExpProdMeasure = ((n : ℝ) + 1) / (n : ℝ) ^ 2 := by
    rw [integral_sq_finset_sum_centered_eval (Finset.range (n + 1)) (fun _ ↦ (n : ℝ)⁻¹),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have hint_den : Integrable (fun ω ↦ (expAvgDen n ω - 1) ^ 2) infExpProdMeasure :=
    ((hS_mem.add (memLp_const (n : ℝ)⁻¹)).ae_eq
      (Eventually.of_forall fun ω ↦ (congrFun hrew ω).symm)).integrable_sq
  have hmono := integral_mono hint_den
    ((hS_sq_int.const_mul 2).add (integrable_const (2 * (n : ℝ)⁻¹ ^ 2)))
    (fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [congrFun hrew ω]; nlinarith [sq_nonneg (S ω - (n : ℝ)⁻¹)])
  change ∫ ω, (expAvgDen n ω - 1) ^ 2 ∂infExpProdMeasure ≤
      ∫ ω, ((fun x ↦ 2 * S x ^ 2) ω + (fun _ ↦ 2 * (n : ℝ)⁻¹ ^ 2) ω) ∂infExpProdMeasure at hmono
  rw [integral_add (hS_sq_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, hS_sq_eq] at hmono
  refine hmono.trans ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show 2 * (((n : ℝ) + 1) / (n : ℝ) ^ 2) + 2 * (n : ℝ)⁻¹ ^ 2 = (2 * (n : ℝ) + 4) / (n : ℝ) ^ 2
    by field_simp [hn_pos.ne']; ring, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
  nlinarith

private lemma tendsto_measureReal_abs_mul_expAvgDen_sub_one_ge {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ ↦ |c n| / √(n : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ infExpProdMeasure.real {ω | ε ≤ |c n * (expAvgDen n ω - 1)|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using ((hc.pow 2).const_mul 6).const_mul (ε ^ 2)⁻¹)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_den : Integrable (fun ω ↦ (expAvgDen n ω - 1) ^ 2) infExpProdMeasure :=
    (((memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (memLp_eval_infExpProdMeasure k)).const_mul (n : ℝ)⁻¹).sub
      (memLp_const 1)).integrable_sq
  refine (measureReal_abs_ge_le_div_sq_integral
    (by simpa only [mul_pow] using hint_den.const_mul (c n ^ 2)) hε).trans ?_
  simp_rw [mul_pow, integral_const_mul, inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  calc c n ^ 2 * ∫ ω, (expAvgDen n ω - 1) ^ 2 ∂infExpProdMeasure
      ≤ c n ^ 2 * (6 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_sq_expAvgDen_sub_one_le hn) (sq_nonneg _)
    _ = 6 * (|c n| / √(n : ℝ)) ^ 2 := by rw [div_pow, sq_abs, Real.sq_sqrt hn_pos.le]; ring

private lemma tendsto_measureReal_abs_expAvgDen_sub_one_ge {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ infExpProdMeasure.real {ω | ε ≤ |expAvgDen n ω - 1|}) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℕ ↦ |(1 : ℝ)| / √(n : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_one, Function.comp_def] using
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [one_mul] using tendsto_measureReal_abs_mul_expAvgDen_sub_one_ge hc hε

scoped instance isProbabilityMeasure_normalizedLorentzUniformMeasure_succ (q : ℝ≥0∞) (n : ℕ) :
    IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 (n + 1)) :=
  isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero (Nat.succ_pos n)

private lemma tendstoInDistribution_lInfNorm_self_of
    {q : ℝ≥0∞} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {f : (n : ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ (P : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin n))) [∀ n, IsProbabilityMeasure (P n)],
      (∀ n ≥ 1, HasLaw (fun x ↦ x) (normalizedLorentzUniformMeasure q 1 n) (P n)) →
      TendstoInDistribution f atTop Z P P') :
    TendstoInDistribution (fun n ↦ f (n + 1)) atTop Z
      (fun n ↦ normalizedLorentzUniformMeasure q 1 (n + 1)) P' := by
  let P₀ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin n)) := fun n ↦
    if 1 ≤ n then normalizedLorentzUniformMeasure q 1 n else Measure.dirac 0
  have inst₀ (n : ℕ) : IsProbabilityMeasure (P₀ n) := by
    dsimp only [P₀]; split_ifs with hn
    · exact isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
    · exact Measure.dirac.isProbabilityMeasure
  have h1 := @h P₀ inst₀ (fun n hn ↦ by dsimp only [P₀]; rw [ite_eq_left hn]; exact HasLaw.id)
  refine ⟨fun n ↦ ?_, h1.aemeasurable_limit, (h1.tendsto.comp (tendsto_add_atTop_nat 1)).congr
    fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  · have hm := h1.forall_aemeasurable (n + 1)
    dsimp only [P₀] at hm; simpa using hm
  · change (P₀ (n + 1)).map (f (n + 1)) = _
    dsimp only [P₀]; simp

private lemma tendstoInDistribution_lInfNorm_sub_of_slutsky
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {q : ℝ≥0∞}
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    {Z : Ω' → ℝ} (a μ : ℕ → ℝ) (S : ℕ → (ℕ → ℝ) → ℝ)
    (hS : TendstoInDistribution S atTop Z (fun _ ↦ infExpProdMeasure) P')
    (herr : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ infExpProdMeasure.real
      {ω | ε ≤ dist (a n * (maxCoordNum q n ω - μ n) -
        a n * μ n * (expAvgDen n ω - 1)) (S n ω)}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ a n * (lInfNorm (X n ω) - μ n)) atTop Z P P' := by
  let N : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    a n * (maxCoordNum q n ω - μ n) - a n * μ n * (expAvgDen n ω - 1)
  have hdiv_dist := (tendstoInDistribution_of_tendsto_measure_dist_ge hS
    (fun n ↦ ((((measurable_maxCoordNum q n).sub measurable_const).const_mul (a n)).sub
      (((measurable_expAvgDen n).sub measurable_const).const_mul _)).aemeasurable)
    herr).div_of_tendsto_measure_abs_sub_ge one_ne_zero
    (fun n ↦ (measurable_expAvgDen n).aemeasurable)
    (fun _ hε ↦ tendsto_measureReal_abs_expAvgDen_sub_one_ge hε)
  have hrep_dist : TendstoInDistribution
      (fun n ω ↦ a n * (maxCoordNum q n ω / expAvgDen n ω - μ n))
      atTop Z (fun _ ↦ infExpProdMeasure) P' := by
    have hdiv' : TendstoInDistribution
        (fun n ω ↦ a n * (maxCoordNum q n ω / expAvgDen n ω - μ n))
        atTop (fun ω' ↦ Z ω' / 1) (fun _ ↦ infExpProdMeasure) P' := by
      refine ⟨fun n ↦ (((measurable_maxCoordNum q n).div (measurable_expAvgDen n)).sub
          measurable_const |>.const_mul (a n)).aemeasurable,
        hdiv_dist.aemeasurable_limit, hdiv_dist.tendsto.congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine ProbabilityMeasure.toMeasure_injective (Measure.map_congr ?_)
      filter_upwards [ae_pos_expAvgDen hn] with ω hω
      change N n ω / expAvgDen n ω = a n * (maxCoordNum q n ω / expAvgDen n ω - μ n)
      dsimp only [N]; field_simp [hω.ne']; ring
    simpa only [div_one] using hdiv'
  have hmeas_X (n : ℕ) : AEMeasurable (fun ω ↦ a n * (lInfNorm (X n ω) - μ n)) (P n) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have hconst : (fun ω : Ω 0 ↦ a 0 * (lInfNorm (X 0 ω) - μ 0)) =
          fun _ ↦ a 0 * (0 - μ 0) := by
        ext ω; rw [Subsingleton.elim (X 0 ω) 0, lInfNorm_zero]
      rw [hconst]; exact aemeasurable_const
    · exact ((measurable_const.mul
        (measurable_lInfNorm.sub measurable_const)).comp_aemeasurable (hX n hn).aemeasurable)
  refine ⟨hmeas_X, hrep_dist.aemeasurable_limit, hrep_dist.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let φ : ℝ → ℝ := fun t ↦ a n * (t - μ n)
  have hφ : Measurable φ := measurable_const.mul (measurable_id.sub measurable_const)
  have hl_X : HasLaw (fun ω ↦ lInfNorm (X n ω))
      ((normalizedLorentzUniformMeasure q 1 n).map lInfNorm) (P n) := by
    simpa only [Function.comp_def] using
      (hasLaw_map measurable_lInfNorm.aemeasurable).comp (hX n hn)
  have hmap_lhs := ((hasLaw_map hφ.aemeasurable).comp hl_X).map_eq
  have hmap_rhs :=
    ((hasLaw_map hφ.aemeasurable).comp (hasLaw_maxCoordNum_div_expAvgDen q hn)).map_eq
  exact ProbabilityMeasure.toMeasure_injective (by
    change infExpProdMeasure.map (fun ω ↦ a n * (maxCoordNum q n ω / expAvgDen n ω - μ n)) =
      (P n).map (fun ω ↦ a n * (lInfNorm (X n ω) - μ n))
    simpa only [Function.comp_def, φ] using hmap_rhs.trans hmap_lhs.symm)

/-! ### 4. Deterministic Asymptotic Helpers for $\kappa_q$ and $\mu_{q,n}$ -/

private lemma div_rpow_neg {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a / b) ^ (-β) = a ^ (-β) * b ^ β := by
  rw [Real.div_rpow ha hb, Real.rpow_neg hb, div_inv_eq_mul]

private lemma inv_kappa_le_rpow {q : ℝ≥0∞} {c₁ β : ℝ} (hc₁ : 0 < c₁) (hβ : β ≤ invExp q)
    (hκ : ∀ j : ℕ, 1 ≤ j → c₁ * (j : ℝ) ^ invExp q ≤ kappa q j) {j : ℕ} (hj : 1 ≤ j) :
    (kappa q j)⁻¹ ≤ c₁⁻¹ * (j : ℝ) ^ (-β) := by
  have hj_ge1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hκj : c₁ * (j : ℝ) ^ β ≤ kappa q j :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hj_ge1 hβ) hc₁.le).trans (hκ j hj)
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← mul_inv]
  exact (inv_le_inv₀ (kappa_pos q hj) (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _))).mpr
    hκj

private lemma tendsto_rpow_neg_half_mul_sum_inv_kappa {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.Icc 1 n, (kappa q j)⁻¹)
      atTop (𝓝 0) := by
  have hqt : q ≠ ⊤ := ne_top_of_lt (hq2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  have hinv_gt : (1 / 2 : ℝ) < invExp q := by
    simpa [invExp_def] using invExp_strictAnti_of_pos (zero_lt_one.trans_le hq1).ne' hq2
  have hinv_le : invExp q ≤ 1 := invExp_le_one hq1
  let β : ℝ := (1 / 2 + invExp q) / 2
  obtain ⟨c₁, _, hc₁_pos, _, hκ⟩ := kappa_pos_bound hq1 hqt
  let C₁ : ℝ := c₁⁻¹ * (1 - β)⁻¹
  let C₂ : ℝ := c₁⁻¹ * max 1 (1 - β)⁻¹
  have hdom : Tendsto (fun n : ℕ ↦ C₁ * (n : ℝ) ^ (1 / 2 - β) + C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by dsimp only [β]; linarith :
      0 < β - 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul C₁
    have h2 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C₂
    simpa only [Function.comp_def, neg_sub, mul_zero, add_zero] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Finset.sum_nonneg fun j hj ↦ (inv_pos.mpr (kappa_pos q (Finset.mem_Icc.mp hj).1)).le))
    ?_ hdom
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_le : ∑ j ∈ Finset.Icc 1 n, (kappa q j)⁻¹ ≤
      c₁⁻¹ * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-β) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ inv_kappa_le_rpow hc₁_pos
      (by dsimp only [β]; linarith) (fun k hk ↦ (hκ k hk).1) (Finset.mem_Icc.mp hj).1
  have hpow_le := abs_sum_rpow_sub_le (α := -β) (by dsimp only [β]; linarith) hn
  rw [max_eq_left (by dsimp only [β]; linarith : (-β) ≤ 0), Real.rpow_zero, mul_one] at hpow_le
  have hsum_bound : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-β) ≤
      (1 - β)⁻¹ * (n : ℝ) ^ (1 - β) + max 1 (1 - β)⁻¹ := by
    have h1 := (abs_le.mp hpow_le).2; rw [show -β + 1 = 1 - β by ring] at h1; linarith
  have hmul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.Icc 1 n, (kappa q j)⁻¹ ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (c₁⁻¹ * ((1 - β)⁻¹ * (n : ℝ) ^ (1 - β) + max 1 (1 - β)⁻¹)) :=
    mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hsum_bound
      (inv_nonneg.mpr hc₁_pos.le))) (Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ)))
  refine hmul.trans_eq ?_
  have hrpow_id : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 - β) = (n : ℝ) ^ (1 / 2 - β) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  dsimp only [C₁, C₂]
  calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (c₁⁻¹ * ((1 - β)⁻¹ * (n : ℝ) ^ (1 - β) + max 1 (1 - β)⁻¹))
      = c₁⁻¹ * (1 - β)⁻¹ * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 - β)) +
          c₁⁻¹ * max 1 (1 - β)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ = c₁⁻¹ * (1 - β)⁻¹ * (n : ℝ) ^ (1 / 2 - β) +
          c₁⁻¹ * max 1 (1 - β)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hrpow_id]

private lemma tendsto_weighted_sum_Icc {w : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {M L : ℝ}
    (hw_nn : ∀ n j, 1 ≤ j → j ≤ n → 0 ≤ w n j)
    (hsum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, w n j) atTop (𝓝 M))
    (hcol : ∀ j, 1 ≤ j → Tendsto (fun n ↦ w n j) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, w n j * u j) atTop (𝓝 (M * L)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (3 * (|M| + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds L hδ))
  let J₀ := max J 1
  have hM_ev := (Metric.tendsto_nhds.mp (hsum.mul_const L)) (ε / 3) (by positivity)
  have hS_ev := hsum.eventually (Iio_mem_nhds (by linarith [le_abs_self M] : M < |M| + 1))
  have hhead_lim :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 J₀, w n j * |u j - L|) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.Icc 1 J₀)]
    exact tendsto_finsetSum (Finset.Icc 1 J₀) fun j hj ↦ by
      simpa only [zero_mul] using (hcol j (Finset.mem_Icc.mp hj).1).mul_const |u j - L|
  have hhead_ev := hhead_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))
  filter_upwards [eventually_ge_atTop J₀, hM_ev, hS_ev, hhead_ev] with n hn hM hS hhead
  have heq : (∑ j ∈ Finset.Icc 1 n, w n j * u j) - M * L =
      ((∑ j ∈ Finset.Icc 1 n, w n j) * L - M * L) +
        ∑ j ∈ Finset.Icc 1 n, w n j * (u j - L) := by
    have hsplit : ∑ j ∈ Finset.Icc 1 n, w n j * u j =
        (∑ j ∈ Finset.Icc 1 n, w n j) * L + ∑ j ∈ Finset.Icc 1 n, w n j * (u j - L) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]; ring
  have hdisj : Disjoint (Finset.Icc 1 J₀) (Finset.Ioc J₀ n) := Finset.disjoint_left.mpr
    fun j h1 h2 ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have herr_bound : |∑ j ∈ Finset.Icc 1 n, w n j * (u j - L)| ≤
      (∑ j ∈ Finset.Icc 1 J₀, w n j * |u j - L|) + δ * ∑ j ∈ Finset.Icc 1 n, w n j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    conv_lhs => rw [show Finset.Icc 1 n = Finset.Icc 1 J₀ ∪ Finset.Ioc J₀ n by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union hdisj]
    refine add_le_add (Finset.sum_le_sum fun j hj ↦ by
      have hm := Finset.mem_Icc.mp hj
      rw [abs_mul, abs_of_nonneg (hw_nn n j hm.1 (hm.2.trans hn))]) ?_
    calc ∑ j ∈ Finset.Ioc J₀ n, |w n j * (u j - L)|
        ≤ ∑ j ∈ Finset.Ioc J₀ n, w n j * δ := Finset.sum_le_sum fun j hj ↦ by
          have hm := Finset.mem_Ioc.mp hj
          rw [abs_mul, abs_of_nonneg (hw_nn n j (by omega) hm.2)]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hJ j (by omega)).le)
            (hw_nn n j (by omega) hm.2)
      _ = δ * ∑ j ∈ Finset.Ioc J₀ n, w n j := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ δ * ∑ j ∈ Finset.Icc 1 n, w n j := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Ioc.mp hj).1; omega, (Finset.mem_Ioc.mp hj).2⟩)
            (fun j hj _ ↦ hw_nn n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)) hδ.le
  rw [Real.dist_eq, heq]; rw [Real.dist_eq] at hM; rw [Real.dist_eq, sub_zero] at hhead
  have hhead_le := (le_abs_self _).trans hhead.le
  have htail_lt : δ * ∑ j ∈ Finset.Icc 1 n, w n j ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hS.le hδ.le).trans_eq (by
      dsimp only [δ]; field_simp [(by positivity : |M| + 1 ≠ 0)])
  calc |((∑ j ∈ Finset.Icc 1 n, w n j) * L - M * L) + ∑ j ∈ Finset.Icc 1 n, w n j * (u j - L)|
      ≤ |(∑ j ∈ Finset.Icc 1 n, w n j) * L - M * L| +
          |∑ j ∈ Finset.Icc 1 n, w n j * (u j - L)| := abs_add_le _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private lemma tendsto_inv_log_mul_sum_inv_Icc :
    Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹) atTop (𝓝 1) := by
  have herr : Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹ *
      (∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ - Real.log n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hlog, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_harmonic_sub_log_le (by omega)) hlog.le
  have h1 := herr.add_const 1
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  rw [mul_sub, inv_mul_cancel₀ hlog, sub_add_cancel]

private lemma tendsto_rpow_div_kappa {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqt : q ≠ ⊤) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ invExp q / kappa q j) atTop (𝓝 (q.toReal)⁻¹) := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hqt
  have h1 := ((kappa_div_rpow_tendsto_one hq1 hqt).inv₀ one_ne_zero).const_mul (q.toReal)⁻¹
  rw [inv_one, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : (0 : ℝ) < (j : ℝ) ^ invExp q := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _
  field_simp [hq_pos.ne', hj_pos.ne', (kappa_pos q hj).ne']

private lemma tendsto_inv_log_mul_sum_inv_kappa_two_sq :
    Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ^ 2)
      atTop (𝓝 (1 / 4 : ℝ)) := by
  have hu : Tendsto (fun j : ℕ ↦ ((j : ℝ) ^ invExp 2 / kappa 2 j) ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
    convert (tendsto_rpow_div_kappa (q := 2) (by norm_num) (by norm_num)).pow 2; norm_num
  have hres := tendsto_weighted_sum_Icc (w := fun n j ↦ (Real.log n)⁻¹ * (j : ℝ)⁻¹)
    (fun n j _ _ ↦ by
      rcases le_or_gt n 1 with hn1 | hn2
      · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
      · exact mul_nonneg (inv_nonneg.mpr (Real.log_pos (by exact_mod_cast hn2)).le)
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (tendsto_inv_log_mul_sum_inv_Icc.congr fun n ↦ Finset.mul_sum _ _ _)
    (fun j _ ↦ by
      simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (j : ℝ)⁻¹)
    hu
  rw [one_mul] at hres
  refine hres.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  have hsq : ((j : ℝ) ^ invExp 2) ^ 2 = (j : ℝ) := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ invExp 2) 2, ← Real.rpow_mul hj_pos.le,
      show invExp 2 = 1 / 2 by simp [invExp_def]]; norm_num
  rw [div_pow, hsq]; field_simp [hj_pos.ne']

private lemma tendsto_inv_log_rpow_three_halves_mul_sum_inv_kappa_two_cube :
    Tendsto (fun n : ℕ ↦ (Real.log n ^ (3 / 2 : ℝ))⁻¹ * ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ^ 3)
      atTop (𝓝 0) := by
  obtain ⟨c₁, _, hc₁_pos, _, hκ⟩ := kappa_pos_bound (q := 2) (by norm_num) (by norm_num)
  obtain ⟨C, _, hsum_rpow⟩ := exists_sum_rpow_Icc_le_of_lt_neg_one (α := -(3 / 2 : ℝ)) (by norm_num)
  have hdom : Tendsto (fun n : ℕ ↦ (c₁⁻¹ ^ 3 * C) * (Real.log n ^ (3 / 2 : ℝ))⁻¹) atTop (𝓝 0) := by
    have hlog_pow : Tendsto (fun n : ℕ ↦ Real.log n ^ (3 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlog_pow).const_mul (c₁⁻¹ ^ 3 * C)
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn)) _))
      (Finset.sum_nonneg fun j hj ↦ pow_nonneg (inv_nonneg.mpr
        (kappa_pos 2 (Finset.mem_Icc.mp hj).1).le) 3)) ?_ hdom
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn)).le
  have hsum_le : ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ^ 3 ≤ c₁⁻¹ ^ 3 * C := by
    calc ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ^ 3
        ≤ ∑ j ∈ Finset.Icc 1 n, c₁⁻¹ ^ 3 * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hκj := inv_kappa_le_rpow hc₁_pos le_rfl (fun k hk ↦ (hκ k hk).1) hj1
          calc (kappa 2 j)⁻¹ ^ 3
              ≤ (c₁⁻¹ * (j : ℝ) ^ (-invExp 2)) ^ 3 :=
                pow_le_pow_left₀ (inv_nonneg.mpr (kappa_pos 2 hj1).le) hκj 3
            _ = c₁⁻¹ ^ 3 * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
                rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ (-invExp 2)) 3,
                  ← Real.rpow_mul (Nat.cast_nonneg _), show invExp 2 = 1 / 2 by simp [invExp_def]]
                norm_num
      _ = c₁⁻¹ ^ 3 * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ c₁⁻¹ ^ 3 * C := mul_le_mul_of_nonneg_left (hsum_rpow n) (by positivity)
  calc (Real.log n ^ (3 / 2 : ℝ))⁻¹ * ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ^ 3
      ≤ (Real.log n ^ (3 / 2 : ℝ))⁻¹ * (c₁⁻¹ ^ 3 * C) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.rpow_nonneg hlog_nn _))
    _ = c₁⁻¹ ^ 3 * C * (Real.log n ^ (3 / 2 : ℝ))⁻¹ := by ring

private lemma tendsto_inv_sqrt_log_mul_sum_inv_kappa_two :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log n) ^ (-(1 / 2 : ℝ)) *
        ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹) atTop (𝓝 0) := by
  obtain ⟨c₁, _, hc₁_pos, _, hκ⟩ := kappa_pos_bound (q := 2) (by norm_num) (by norm_num)
  let C : ℝ := c₁⁻¹ * (2 + max 1 (2 : ℝ))
  have hdom : Tendsto (fun n : ℕ ↦ C * (Real.log n) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_pos.le) _)
      (Finset.sum_nonneg fun j hj ↦ (inv_pos.mpr (kappa_pos 2 (Finset.mem_Icc.mp hj).1)).le)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hsum_le : ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ≤ C * √(n : ℝ) := by
      have h1 : ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ ≤
          c₁⁻¹ * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj ↦ by
          rw [show (-(1 / 2 : ℝ)) = -invExp 2 by simp [invExp_def]]
          exact inv_kappa_le_rpow hc₁_pos le_rfl (fun k hk ↦ (hκ k hk).1) (Finset.mem_Icc.mp hj).1
      have h2 := (abs_le.mp (abs_sum_rpow_sub_le (α := -(1 / 2 : ℝ)) (by norm_num)
        (by omega : 1 ≤ n))).2
      norm_num [Real.rpow_zero] at h2
      rw [← Real.sqrt_eq_rpow] at h2
      have hsqrt1 : (1 : ℝ) ≤ √(n : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      have hmax_le : max (1 : ℝ) 2 ≤ max (1 : ℝ) 2 * √(n : ℝ) :=
        le_mul_of_one_le_right (by norm_num) hsqrt1
      norm_num at h2 hmax_le
      have h3 : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (2 + max 1 (2 : ℝ)) * √(n : ℝ) := by norm_num; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc₁_pos.le)).trans_eq
        (by dsimp only [C]; ring))
    have hsplit : ((n : ℝ) * Real.log n) ^ (-(1 / 2 : ℝ)) =
        (√(n : ℝ))⁻¹ * (Real.log n) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow hn_pos.le hlog_pos.le, Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
    calc ((n : ℝ) * Real.log n) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹
        ≤ ((√(n : ℝ))⁻¹ * (Real.log n) ^ (-(1 / 2 : ℝ))) * (C * √(n : ℝ)) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C * (Real.log n) ^ (-(1 / 2 : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']

private lemma tendsto_inv_mul_sum_Icc_rpow_mul {β L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) / n) ^ (-β) * u j)
      atTop (𝓝 (L / (1 - β))) := by
  have h1β : 0 < 1 - β := by linarith
  have hpure : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, ((j : ℝ) / n) ^ (-β))
      atTop (𝓝 (1 - β)⁻¹) := by
    have herr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - β)) *
        (∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-β) - (1 - β)⁻¹ * (n : ℝ) ^ (1 - β))) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop h1β).comp tendsto_natCast_atTop_atTop).const_mul
        (max 1 (1 - β)⁻¹)
      rw [mul_zero] at h0
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      have hbound := abs_sum_rpow_sub_le (α := -β) (by linarith) hn
      rw [max_eq_left (by linarith : -β ≤ 0), Real.rpow_zero, mul_one,
        show -β + 1 = 1 - β by ring] at hbound
      simp only [Function.comp_apply]
      rw [mul_comm (max 1 (1 - β)⁻¹) _]
      exact mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hn_pos.le _)
    refine (herr.add_const (1 - β)⁻¹).congr' ?_ |>.trans (by rw [zero_add])
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_neg : (n : ℝ) ^ (-(1 - β)) * (n : ℝ) ^ (1 - β) = 1 := by
      rw [Real.rpow_neg hn_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne']
    rw [mul_sub, ← mul_assoc _ (1 - β)⁻¹, mul_comm ((n : ℝ) ^ (-(1 - β))) (1 - β)⁻¹,
      mul_assoc, hrpow_neg, mul_one, sub_add_cancel]
    rw [Finset.sum_congr rfl fun j _ ↦ div_rpow_neg (Nat.cast_nonneg j) hn_pos.le,
      ← Finset.sum_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹ _, mul_assoc,
      show (n : ℝ)⁻¹ * (n : ℝ) ^ β = (n : ℝ) ^ (-(1 - β)) by
        rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; ring,
      mul_comm]
  have hres := tendsto_weighted_sum_Icc (w := fun n j ↦ (n : ℝ)⁻¹ * ((j : ℝ) / n) ^ (-β))
    (fun n j _ _ ↦ by
      rcases n.eq_zero_or_pos with rfl | _
      · simp
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
    (hpure.congr fun n ↦ Finset.mul_sum _ _ _)
    (fun j _ ↦ by
      have h0 := ((tendsto_rpow_neg_atTop h1β).comp tendsto_natCast_atTop_atTop).const_mul
        ((j : ℝ) ^ (-β))
      rw [mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      simp only [Function.comp_apply]
      calc (j : ℝ) ^ (-β) * (n : ℝ) ^ (-(1 - β))
          = (j : ℝ) ^ (-β) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ β) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
        _ = (n : ℝ)⁻¹ * ((j : ℝ) ^ (-β) * (n : ℝ) ^ β) := by
            rw [Real.rpow_neg_one (n : ℝ)]; ring
        _ = (n : ℝ)⁻¹ * ((j : ℝ) / n) ^ (-β) := by
            rw [div_rpow_neg (Nat.cast_nonneg j) hn_pos.le])
    hu
  rw [div_eq_mul_inv, mul_comm L _]
  refine hres.congr fun n ↦ ?_
  rw [Finset.mul_sum]; simp_rw [mul_assoc]

private lemma tendsto_meanOrderCoeff {q : ℝ≥0∞} (hq1 : 1 < q) (hqt : q ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ meanOrderCoeff q n) atTop (𝓝 (q.toReal - 1)⁻¹) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hq1_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq1
  have hlim := tendsto_inv_mul_sum_Icc_rpow_mul (invExp_pos hq0 hqt) (invExp_lt_one hq1)
    (tendsto_rpow_div_kappa hq1.le hqt)
  rw [show (q.toReal)⁻¹ / (1 - invExp q) = (q.toReal - 1)⁻¹ by
    rw [invExp_eq_inv_toReal q]; field_simp [hq_pos.ne', (sub_pos.mpr hq1_real).ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [meanOrderCoeff_def]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  rw [div_rpow_neg hj_pos.le hn_pos.le, Real.rpow_neg hj_pos.le]
  field_simp [(Real.rpow_pos_of_pos hj_pos _).ne', (Real.rpow_pos_of_pos hn_pos _).ne']

private lemma tendsto_inv_mul_sum_rpow_div_kappa_sq {q : ℝ≥0∞} (hq2 : 2 < q) (hqt : q ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, ((n : ℝ) ^ invExp q / kappa q j) ^ 2)
      atTop (𝓝 (q.toReal * (q.toReal - 2))⁻¹) := by
  have hq1 : 1 < q := lt_trans (by norm_num) hq2
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hq2_real : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq2
  have h2inv_lt : 2 * invExp q < 1 := by
    have hlt := invExp_strictAnti_of_pos (by norm_num : (2 : ℝ≥0∞) ≠ 0) hq2
    have h2 : invExp 2 = 1 / 2 := by simp [invExp_def]
    linarith
  have hlim := tendsto_inv_mul_sum_Icc_rpow_mul (mul_pos two_pos (invExp_pos hq0 hqt)) h2inv_lt
    ((tendsto_rpow_div_kappa hq1.le hqt).pow 2)
  rw [show (q.toReal)⁻¹ ^ 2 / (1 - 2 * invExp q) = (q.toReal * (q.toReal - 2))⁻¹ by
    rw [invExp_eq_inv_toReal q]; field_simp [hq_pos.ne', (sub_pos.mpr hq2_real).ne']] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  have hsq_j : (j : ℝ) ^ (2 * invExp q) = ((j : ℝ) ^ invExp q) ^ 2 := by
    rw [← Real.rpow_natCast ((j : ℝ) ^ invExp q) 2, ← Real.rpow_mul hj_pos.le, mul_comm]; norm_cast
  have hsq_n : (n : ℝ) ^ (2 * invExp q) = ((n : ℝ) ^ invExp q) ^ 2 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ invExp q) 2, ← Real.rpow_mul hn_pos.le, mul_comm]; norm_cast
  rw [div_rpow_neg hj_pos.le hn_pos.le, Real.rpow_neg hj_pos.le, hsq_j, hsq_n]
  field_simp [(Real.rpow_pos_of_pos hj_pos _).ne', (Real.rpow_pos_of_pos hn_pos _).ne',
    (kappa_pos q (Finset.mem_Icc.mp hj).1).ne']

private lemma tendsto_clt_gt_two_var_weights {q : ℝ≥0∞} (hq2 : 2 < q) (hqt : q ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)) ^ 2)
      atTop (𝓝 (cltSigmaSq q.toReal)) := by
  have hq1 : 1 < q := lt_trans (by norm_num) hq2
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hqt
  have hq2_real : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq2
  have hsub := (tendsto_inv_mul_sum_rpow_div_kappa_sq hq2 hqt).sub
    ((tendsto_meanOrderCoeff hq1 hqt).pow 2)
  rw [show (q.toReal * (q.toReal - 2))⁻¹ - (q.toReal - 1)⁻¹ ^ 2 = cltSigmaSq q.toReal by
    rw [cltSigmaSq_def]
    field_simp [hq_pos.ne', (sub_pos.mpr hq2_real).ne', (by linarith : q.toReal - 1 ≠ 0)]
    ring] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsplit : ∑ j ∈ Finset.range n,
      ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)) ^ 2 =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, (((n : ℝ) ^ invExp q / kappa q j) ^ 2 -
        2 * meanOrderCoeff q n * ((n : ℝ) ^ invExp q / kappa q j) + meanOrderCoeff q n ^ 2) := by
    have hterm : ∀ j ∈ Finset.range n,
        ((√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)) ^ 2 =
        (n : ℝ)⁻¹ * (((n : ℝ) ^ invExp q / kappa q (j + 1)) ^ 2 -
          2 * meanOrderCoeff q n * ((n : ℝ) ^ invExp q / kappa q (j + 1)) +
          meanOrderCoeff q n ^ 2) := fun j _ ↦ by
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Icc_one_eq_sum_range_succ]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    show n + 1 - 1 = n by omega, nsmul_eq_mul, ← Finset.mul_sum (Finset.Icc 1 n) _
      (2 * meanOrderCoeff q n)]
  have hμ : ∑ j ∈ Finset.Icc 1 n, (n : ℝ) ^ invExp q / kappa q j = n * meanOrderCoeff q n := by
    rw [meanOrderCoeff_def, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  rw [hμ]; field_simp [hn_pos.ne']; ring

private lemma tendsto_sum_rpow_cube_neg_div_three_halves {q : ℝ≥0∞} (hq2 : 2 < q) (hqt : q ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 * invExp q - 3 / 2) *
        ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(3 * invExp q))) atTop (𝓝 0) := by
  have hinv_pos : 0 < invExp q := invExp_pos (lt_trans (by norm_num) hq2).ne' hqt
  have h3inv_lt : 3 * invExp q < 3 / 2 := by
    have hlt := invExp_strictAnti_of_pos (by norm_num : (2 : ℝ≥0∞) ≠ 0) hq2
    have h2 : invExp 2 = 1 / 2 := by simp [invExp_def]
    linarith
  rcases lt_trichotomy (3 * invExp q) 1 with hlt | heq | hgt
  · have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (1 - 3 * invExp q)⁻¹
    have h2 := ((tendsto_rpow_neg_atTop (by linarith : 0 < 3 / 2 - 3 * invExp q)).comp
      tendsto_natCast_atTop_atTop).const_mul (max 1 (1 - 3 * invExp q)⁻¹)
    have hdom : Tendsto (fun n : ℕ ↦ (1 - 3 * invExp q)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        max 1 (1 - 3 * invExp q)⁻¹ * (n : ℝ) ^ (3 * invExp q - 3 / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub, mul_zero, add_zero] using h1.add h2
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg n) _) (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _))
      ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hbound := (abs_le.mp (abs_sum_rpow_sub_le (α := -(3 * invExp q)) (by linarith) hn)).2
    rw [max_eq_left (by linarith : -(3 * invExp q) ≤ 0), Real.rpow_zero, mul_one] at hbound
    have hsum_le : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(3 * invExp q)) ≤
        (1 - 3 * invExp q)⁻¹ * (n : ℝ) ^ (1 - 3 * invExp q) + max 1 (1 - 3 * invExp q)⁻¹ := by
      rw [show -(3 * invExp q) + 1 = 1 - 3 * invExp q by ring] at hbound; linarith
    refine (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
    rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (3 * invExp q - 3 / 2)) _, mul_assoc,
      ← Real.rpow_add hn_pos]
    ring_nf
  · have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
    have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    have hdom : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + Real.log n)) atTop (𝓝 0) := by
      have h12 := h1.add h2; rw [add_zero] at h12
      refine h12.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      simp only [Function.comp_apply]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_inv_mul]; ring
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg n) _) (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _))
      ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hhar := (abs_le.mp (abs_harmonic_sub_log_le hn)).2
    have hsum_le : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-1 : ℝ) ≤ 1 + Real.log n := by
      simp_rw [Real.rpow_neg_one]; linarith
    simp_rw [heq]
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · obtain ⟨C, _, hC⟩ := exists_sum_rpow_Icc_le_of_lt_neg_one (α := -(3 * invExp q)) (by linarith)
    have hdom : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (3 * invExp q - 3 / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_sub] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 3 / 2 - 3 * invExp q)).comp
          tendsto_natCast_atTop_atTop).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg n) _) (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _))
      ?_ hdom
    filter_upwards with n
    exact (mul_le_mul_of_nonneg_left (hC n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq
      (mul_comm _ _)

private lemma tendsto_clt_gt_two_cube_weights {q : ℝ≥0∞} (hq2 : 2 < q) (hqt : q ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n,
        |(√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)| ^ 3)
      atTop (𝓝 0) := by
  have hq1 : 1 < q := lt_trans (by norm_num) hq2
  obtain ⟨c₁, _, hc₁_pos, _, hκ⟩ := kappa_pos_bound hq1.le hqt
  have hterm1 := (tendsto_sum_rpow_cube_neg_div_three_halves hq2 hqt).const_mul (4 * c₁⁻¹ ^ 3)
  have hterm2 := (((tendsto_meanOrderCoeff hq1 hqt).abs.pow 3).const_mul 4).mul
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  have hdom : Tendsto (fun n : ℕ ↦
      4 * c₁⁻¹ ^ 3 * ((n : ℝ) ^ (3 * invExp q - 3 / 2) *
        ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(3 * invExp q))) +
      4 * |meanOrderCoeff q n| ^ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using hterm1.add hterm2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) ?_ hdom
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcube (a b : ℝ) : |a - b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 3).trans (by
      nlinarith [sq_nonneg (|a| - |b|), abs_nonneg a, abs_nonneg b])
  have hrt : |(√(n : ℝ))⁻¹| ^ 3 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hterm : ∀ j ∈ Finset.range n,
      |(√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)| ^ 3 ≤
      4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) ^ invExp q / kappa q (j + 1)) ^ 3 +
        4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * |meanOrderCoeff q n| ^ 3 := fun j _ ↦ by
    have hc := hcube ((n : ℝ) ^ invExp q / kappa q (j + 1)) (meanOrderCoeff q n)
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hn_pos.le _)
      (kappa_pos q (Nat.succ_pos j)).le)] at hc
    rw [abs_mul, mul_pow, hrt]
    linarith [mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hn_pos.le (-(3 / 2 : ℝ)))]
  have hpow_half : (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    conv_lhs => congr; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  have hsum_κ : ∑ j ∈ Finset.Icc 1 n, ((n : ℝ) ^ invExp q / kappa q j) ^ 3 ≤
      c₁⁻¹ ^ 3 * (n : ℝ) ^ (3 * invExp q) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(3 * invExp q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hκj := inv_kappa_le_rpow hc₁_pos le_rfl (fun k hk ↦ (hκ k hk).1) hj1
    have hn_pow : ((n : ℝ) ^ invExp q) ^ 3 = (n : ℝ) ^ (3 * invExp q) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ invExp q) 3, ← Real.rpow_mul hn_pos.le, mul_comm]
      norm_cast
    have hj_pow : ((j : ℝ) ^ (-invExp q)) ^ 3 = (j : ℝ) ^ (-(3 * invExp q)) := by
      rw [← Real.rpow_natCast ((j : ℝ) ^ (-invExp q)) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; ring
    calc ((n : ℝ) ^ invExp q / kappa q j) ^ 3
        = ((n : ℝ) ^ invExp q) ^ 3 * (kappa q j)⁻¹ ^ 3 := by rw [div_eq_mul_inv, mul_pow]
      _ ≤ (n : ℝ) ^ (3 * invExp q) * (c₁⁻¹ * (j : ℝ) ^ (-invExp q)) ^ 3 := by
          rw [hn_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr
            (kappa_pos q hj1).le) hκj 3) (Real.rpow_nonneg hn_pos.le _)
      _ = c₁⁻¹ ^ 3 * (n : ℝ) ^ (3 * invExp q) * (j : ℝ) ^ (-(3 * invExp q)) := by
          rw [mul_pow, hj_pow]; ring
  have hpow_comb : (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (3 * invExp q) =
      (n : ℝ) ^ (3 * invExp q - 3 / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc ∑ j ∈ Finset.range n,
        |(√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)| ^ 3
      ≤ ∑ j ∈ Finset.range n, (4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) *
          ((n : ℝ) ^ invExp q / kappa q (j + 1)) ^ 3 +
          4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * |meanOrderCoeff q n| ^ 3) := Finset.sum_le_sum hterm
    _ = 4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ((n : ℝ) ^ invExp q / kappa q j) ^ 3 +
          4 * |meanOrderCoeff q n| ^ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← sum_Icc_one_eq_sum_range_succ
            (fun j ↦ ((n : ℝ) ^ invExp q / kappa q j) ^ 3), ← hpow_half]; ring
    _ ≤ 4 * (n : ℝ) ^ (-(3 / 2 : ℝ)) * (c₁⁻¹ ^ 3 * (n : ℝ) ^ (3 * invExp q) *
          ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(3 * invExp q))) +
          4 * |meanOrderCoeff q n| ^ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_κ (mul_nonneg (by norm_num)
          (Real.rpow_nonneg hn_pos.le _))) le_rfl
    _ = _ := by rw [← hpow_comb]; ring

/-! ### 5. Main Central Limit Theorems for $\|\widetilde{X}^{(n)}\|_\infty$ -/

/-- Fluctuation limit theorem for $1 \le q < 2$: for random vectors $\widetilde{X}^{(n)}$
uniformly distributed on $\widetilde{\mathbb{D}}_{q,1}^n$,
$$n^{1 - 1/q} \big(\|\widetilde{X}^{(n)}\|_\infty - \mu_{q,n}\big)
\xrightarrow[n\to\infty]{\mathrm{d}}
R_q \overset{\mathrm{d}}{=} \sum_{j=1}^\infty \frac{E_j - 1}{\kappa_q(j)}.$$ -/
theorem tendstoInDistribution_lInfNorm_sub_mean_lt_two
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    {R : Ω' → ℝ} (hR : HasLaw R (maxCoordLimitMeasure q) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (1 - invExp q) * (lInfNorm (X n ω) - meanOrderCoeff q n))
      atTop R P P' := by
  have hqt : q ≠ ⊤ := ne_top_of_lt (hq2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤))
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 - invExp q)
  let S : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, (ω j - 1) / kappa q (j + 1)
  have hS_dist : TendstoInDistribution S atTop R (fun _ ↦ infExpProdMeasure) P' := by
    have h0 := tendstoInDistribution_sum_div_kappa_maxCoordLimitRV hq1 hq2
    have hpm : (⟨infExpProdMeasure.map (maxCoordLimitRV q), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨P'.map R, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by
        change infExpProdMeasure.map (maxCoordLimitRV q) = P'.map R
        rw [← maxCoordLimitMeasure_def, hR.map_eq])
    refine ⟨h0.forall_aemeasurable, hR.aemeasurable, ?_⟩
    simpa only [hpm] using h0.tendsto
  refine tendstoInDistribution_lInfNorm_sub_of_slutsky hX a (meanOrderCoeff q) S hS_dist ?_
  intro ε hε
  have hc_lim : Tendsto (fun n : ℕ ↦ |a n * meanOrderCoeff q n| / √(n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_half_mul_sum_inv_kappa hq1 hq2).abs
    rw [abs_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - invExp q) * (n : ℝ) ^ invExp q = 1 := by
      rw [mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one,
        inv_mul_cancel₀ hn_pos.ne']
    have hrew : a n * meanOrderCoeff q n = ∑ j ∈ Finset.Icc 1 n, (kappa q j)⁻¹ := by
      dsimp only [a]
      rw [meanOrderCoeff_def, ← mul_assoc, mul_comm ((n : ℝ) ^ (1 - invExp q)) (n : ℝ)⁻¹,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv ((n : ℝ) ^ invExp q) (kappa q j), ← mul_assoc, h1, one_mul]
    rw [hrew, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg hn_pos.le,
      ← Real.sqrt_eq_rpow, inv_mul_eq_div]
  refine (tendsto_measureReal_abs_mul_expAvgDen_sub_one_ge hc_lim hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, S, Real.dist_eq]
  have hnum_eq : a n * (maxCoordNum q n ω - meanOrderCoeff q n) = S n ω := by
    rw [maxCoordNum_sub_meanOrderCoeff hqt n ω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow1 : (n : ℝ) ^ (1 - invExp q) * (n : ℝ)⁻¹ * (n : ℝ) ^ invExp q = 1 := by
      rw [mul_comm ((n : ℝ) ^ (1 - invExp q)), mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel,
        Real.rpow_one, inv_mul_cancel₀ hn_pos.ne']
    calc a n * ((n : ℝ)⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1)) * (ω j - 1))
        = ((n : ℝ) ^ (1 - invExp q) * (n : ℝ)⁻¹ * (n : ℝ) ^ invExp q) *
            ((ω j - 1) / kappa q (j + 1)) := by dsimp only [a]; ring
      _ = (ω j - 1) / kappa q (j + 1) := by rw [hpow1, one_mul]
  rw [hnum_eq, sub_sub_cancel_left, abs_neg]

/-- Canonical-measure specialization of `tendstoInDistribution_lInfNorm_sub_mean_lt_two`. -/
theorem tendstoInDistribution_lInfNorm_sub_mean_lt_two_self
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q < 2) :
    TendstoInDistribution
      (fun (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) ↦
        ((n + 1 : ℕ) : ℝ) ^ (1 - invExp q) * (lInfNorm x - meanOrderCoeff q (n + 1)))
      atTop (maxCoordLimitRV q)
      (fun n ↦ normalizedLorentzUniformMeasure q 1 (n + 1)) infExpProdMeasure :=
  tendstoInDistribution_lInfNorm_self_of
    (fun _ _ hX ↦ tendstoInDistribution_lInfNorm_sub_mean_lt_two hq1 hq2 hX
      (hasLaw_maxCoordLimitRV q))

/-- Gumbel limit at $q = 1$: $\|\widetilde{X}^{(n)}\|_\infty - H_n + \gamma$ converges in
distribution to the standard Gumbel law `gumbelMeasure 0 1`. -/
theorem tendstoInDistribution_lInfNorm_sub_mean_one_add_eulerMascheroni
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure 1 1 n) (P n))
    {G : Ω' → ℝ} (hG : HasLaw G (TauCeti.Probability.gumbelMeasure 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ lInfNorm (X n ω) - meanOrderCoeff 1 n + Real.eulerMascheroniConstant)
      atTop G P P' := by
  have hshift := (tendstoInDistribution_lInfNorm_sub_mean_lt_two (q := 1) le_rfl (by norm_num) hX
    (hasLaw_maxCoordLimitRV 1)).continuous_comp (g := fun t : ℝ ↦ t + Real.eulerMascheroniConstant)
    (continuous_id.add continuous_const)
  have hpm : (⟨infExpProdMeasure.map ((fun t ↦ t + Real.eulerMascheroniConstant) ∘
        maxCoordLimitRV 1), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map G, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective
    (isGumbel_maxCoordLimitRV_add_eulerMascheroni.map_eq.trans hG.map_eq.symm)
  have hrew : ∀ n : ℕ,
      (fun ω ↦ lInfNorm (X n ω) - meanOrderCoeff 1 n + Real.eulerMascheroniConstant) =
        (fun t ↦ t + Real.eulerMascheroniConstant) ∘
          (fun ω ↦ (n : ℝ) ^ (1 - invExp 1) * (lInfNorm (X n ω) - meanOrderCoeff 1 n)) :=
    fun n ↦ funext fun ω ↦ by simp [invExp_one]
  refine ⟨fun n ↦ by rw [hrew n]; exact hshift.forall_aemeasurable n, hG.aemeasurable, ?_⟩
  have ht := hshift.tendsto; rw [hpm] at ht
  refine ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (P n).map _ = (P n).map _; rw [hrew n]

/-- Fluctuation limit theorem at $q = 2$: for random vectors $\widetilde{X}^{(n)}$ uniformly
distributed on $\widetilde{\mathbb{D}}_{2,1}^n$,
$$\frac{\sqrt{n}}{\sqrt{\log n}} \big(\|\widetilde{X}^{(n)}\|_\infty - \mu_{2,n}\big)
\xrightarrow[n\to\infty]{\mathrm{d}} \mathscr{N}(0, 1/4).$$ -/
theorem tendstoInDistribution_lInfNorm_sub_mean_two
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure 2 1 n) (P n))
    {R : Ω' → ℝ} (hR : HasLaw R (gaussianReal 0 (1 / 4 : ℝ≥0)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ) / √(Real.log n)) * (lInfNorm (X n ω) - meanOrderCoeff 2 n))
      atTop R P P' := by
  let a : ℕ → ℝ := fun n ↦ √(n : ℝ) / √(Real.log n)
  let c : ℕ → ℕ → ℝ := fun n j ↦ (√(Real.log n))⁻¹ * (kappa 2 (j + 1))⁻¹
  let S : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, c n j * (ω j - 1)
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop
      (𝓝 (((1 / 4 : ℝ≥0) : ℝ))) := by
    have hlim := tendsto_inv_log_mul_sum_inv_kappa_two_sq
    norm_num at hlim ⊢
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [sum_Icc_one_eq_sum_range_succ (fun j ↦ (kappa 2 j ^ 2)⁻¹), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]; rw [mul_pow, inv_pow, Real.sq_sqrt hlog_pos.le, inv_pow]
  have hc_cube : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, |c n j| ^ 3) atTop (𝓝 0) := by
    refine tendsto_inv_log_rpow_three_halves_mul_sum_inv_kappa_two_cube.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [sum_Icc_one_eq_sum_range_succ (fun j ↦ (kappa 2 j)⁻¹ ^ 3), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    have hrt : (√(Real.log n))⁻¹ ^ 3 = (Real.log n ^ (3 / 2 : ℝ))⁻¹ := by
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hlog_pos.le]
      congr 2; ring
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr (kappa_pos 2 (Nat.succ_pos j)).le), mul_pow, hrt]
  have hS_dist : TendstoInDistribution S atTop R (fun _ ↦ infExpProdMeasure) P' :=
    tendstoInDistribution_sum_mul_of_tendsto_sum_abs_pow_three
      (integral_centered_eval_infExpProdMeasure 0) (integral_sq_centered_eval_infExpProdMeasure 0)
      iIndepFun_centered_eval_infExpProdMeasure identDistrib_centered_eval_infExpProdMeasure
      hc_sq hc_cube hR
  refine tendstoInDistribution_lInfNorm_sub_of_slutsky hX a (meanOrderCoeff 2) S
    hS_dist ?_
  intro ε hε
  have hc_lim : Tendsto (fun n : ℕ ↦ |a n * meanOrderCoeff 2 n| / √(n : ℝ)) atTop (𝓝 0) := by
    have h0 := tendsto_inv_sqrt_log_mul_sum_inv_kappa_two.abs
    rw [abs_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hdiv_eq : a n * meanOrderCoeff 2 n / √(n : ℝ) =
        ((n : ℝ) * Real.log n) ^ (-(1 / 2 : ℝ)) * ∑ j ∈ Finset.Icc 1 n, (kappa 2 j)⁻¹ := by
      dsimp only [a]
      rw [meanOrderCoeff_def, show invExp 2 = 1 / 2 by simp [invExp_def], ← Real.sqrt_eq_rpow,
        Real.mul_rpow hn_pos.le hlog_pos.le, Real.rpow_neg hn_pos.le, Real.rpow_neg hlog_pos.le,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      simp_rw [div_eq_mul_inv (√(n : ℝ)) (kappa 2 _), ← Finset.mul_sum]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hlog_pos).ne']
      rw [Real.sq_sqrt hn_pos.le]
    rw [← hdiv_eq, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (tendsto_measureReal_abs_mul_expAvgDen_sub_one_ge hc_lim hε).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, S, Real.dist_eq]
  have hnum_eq : a n * (maxCoordNum 2 n ω - meanOrderCoeff 2 n) = S n ω := by
    rw [maxCoordNum_sub_meanOrderCoeff (by norm_num) n ω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a, c]
    rw [show invExp 2 = 1 / 2 by simp [invExp_def], ← Real.sqrt_eq_rpow]
    have hcoeff : (√(n : ℝ) / √(Real.log n)) * ((n : ℝ)⁻¹ * (√(n : ℝ) / kappa 2 (j + 1))) =
        (√(Real.log n))⁻¹ * (kappa 2 (j + 1))⁻¹ := by
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hlog_pos).ne',
        (kappa_pos 2 (Nat.succ_pos j)).ne']
      rw [Real.sq_sqrt hn_pos.le]
    calc (√(n : ℝ) / √(Real.log n)) * ((n : ℝ)⁻¹ * (√(n : ℝ) / kappa 2 (j + 1)) * (ω j - 1))
        = (√(n : ℝ) / √(Real.log n) * ((n : ℝ)⁻¹ * (√(n : ℝ) / kappa 2 (j + 1)))) *
            (ω j - 1) := by ring
      _ = (√(Real.log n))⁻¹ * (kappa 2 (j + 1))⁻¹ * (ω j - 1) := by rw [hcoeff]
  rw [hnum_eq, sub_sub_cancel_left, abs_neg]

/-- Canonical-measure specialization of `tendstoInDistribution_lInfNorm_sub_mean_two`. -/
theorem tendstoInDistribution_lInfNorm_sub_mean_two_self :
    TendstoInDistribution
      (fun (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) ↦
        (√((n + 1 : ℕ) : ℝ) / √(Real.log ((n + 1 : ℕ) : ℝ))) *
          (lInfNorm x - meanOrderCoeff 2 (n + 1)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ normalizedLorentzUniformMeasure 2 1 (n + 1)) (gaussianReal 0 (1 / 4 : ℝ≥0)) :=
  tendstoInDistribution_lInfNorm_self_of
    (fun _ _ hX ↦ tendstoInDistribution_lInfNorm_sub_mean_two hX HasLaw.id)

/-- Fluctuation limit theorem for $2 < q < \infty$: for random vectors $\widetilde{X}^{(n)}$
uniformly distributed on $\widetilde{\mathbb{D}}_{q,1}^n$,
$$\sqrt{n} \big(\|\widetilde{X}^{(n)}\|_\infty - \mu_{q,n}\big) \xrightarrow[n\to\infty]{\mathrm{d}}
\mathscr{N}(0, \sigma_q^2).$$ -/
theorem tendstoInDistribution_lInfNorm_sub_mean_gt_two
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {q : ℝ≥0∞} (hq2 : 2 < q) (hqt : q ≠ ⊤)
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (normalizedLorentzUniformMeasure q 1 n) (P n))
    {R : Ω' → ℝ} (hR : HasLaw R (gaussianReal 0 (cltSigmaSq q.toReal).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lInfNorm (X n ω) - meanOrderCoeff q n))
      atTop R P P' := by
  have hq2_real : 2 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq2
  have hv_eq : ((cltSigmaSq q.toReal).toNNReal : ℝ) = cltSigmaSq q.toReal :=
    Real.coe_toNNReal _ (cltSigmaSq_pos hq2_real).le
  let a : ℕ → ℝ := fun n ↦ √(n : ℝ)
  let c : ℕ → ℕ → ℝ := fun n j ↦
    (√(n : ℝ))⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n)
  let S : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, c n j * (ω j - 1)
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop
      (𝓝 ((cltSigmaSq q.toReal).toNNReal : ℝ)) := by
    rw [hv_eq]; exact tendsto_clt_gt_two_var_weights hq2 hqt
  have hc_cube : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, |c n j| ^ 3) atTop (𝓝 0) :=
    tendsto_clt_gt_two_cube_weights hq2 hqt
  have hS_dist : TendstoInDistribution S atTop R (fun _ ↦ infExpProdMeasure) P' :=
    tendstoInDistribution_sum_mul_of_tendsto_sum_abs_pow_three
      (integral_centered_eval_infExpProdMeasure 0) (integral_sq_centered_eval_infExpProdMeasure 0)
      iIndepFun_centered_eval_infExpProdMeasure identDistrib_centered_eval_infExpProdMeasure
      hc_sq hc_cube hR
  refine tendstoInDistribution_lInfNorm_sub_of_slutsky hX a (meanOrderCoeff q) S hS_dist ?_
  intro ε hε
  have hc_lim : Tendsto (fun n : ℕ ↦ |meanOrderCoeff q n| / √(n : ℝ)) atTop (𝓝 0) := by
    have hμ := (tendsto_meanOrderCoeff (lt_trans (by norm_num) hq2) hqt).abs
    simpa [Function.comp_def] using
      hμ.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htail : Tendsto (fun n : ℕ ↦
      infExpProdMeasure.real {ω | ε ≤ |(meanOrderCoeff q n / √(n : ℝ)) * ω n|}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [mul_zero] using hc_lim.const_mul ε⁻¹)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hint_abs : Integrable (fun ω : ℕ → ℝ ↦ |(meanOrderCoeff q n / √(n : ℝ)) * ω n|)
        infExpProdMeasure :=
      ((memLp_eval_infExpProdMeasure n).integrable one_le_two).const_mul _ |>.norm
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_abs ε
    have hint_val : ∫ ω, |(meanOrderCoeff q n / √(n : ℝ)) * ω n| ∂infExpProdMeasure =
        |meanOrderCoeff q n| / √(n : ℝ) := by
      have hpos_ae : ∀ᵐ ω ∂infExpProdMeasure,
          |(meanOrderCoeff q n / √(n : ℝ)) * ω n| = |meanOrderCoeff q n / √(n : ℝ)| * ω n := by
        filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
          (hasLaw_eval_infExpProdMeasure n)] with ω hω
        rw [abs_mul, abs_of_pos hω]
      rw [integral_congr_ae hpos_ae, integral_const_mul,
        (hasLaw_eval_infExpProdMeasure n).integral_eq]
      simp only [TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one, mul_one,
        abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
    rw [hint_val] at hmark; rwa [← div_eq_inv_mul, le_div_iff₀' hε]
  refine htail.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, S, Real.dist_eq]
  have hsqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; exact Real.sq_sqrt hn_pos.le
  have hden_id : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ω k - 1 =
      (n : ℝ)⁻¹ * (∑ j ∈ Finset.range n, (ω j - 1)) + (n : ℝ)⁻¹ * ω n := by
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hdiff : (a n * (maxCoordNum q n ω - meanOrderCoeff q n) -
      a n * meanOrderCoeff q n * (expAvgDen n ω - 1)) - S n ω =
      -((meanOrderCoeff q n / √(n : ℝ)) * ω n) := by
    dsimp only [a, S, c, expAvgDen]
    rw [maxCoordNum_sub_meanOrderCoeff hqt n ω, hden_id, Finset.mul_sum, mul_add, ← mul_assoc,
      mul_comm (√(n : ℝ) * meanOrderCoeff q n) _, ← mul_assoc, mul_comm (n : ℝ)⁻¹ _, hsqrt_inv,
      mul_assoc ((√(n : ℝ))⁻¹), Finset.mul_sum, ← mul_assoc, mul_comm _ (n : ℝ)⁻¹, ← mul_assoc,
      mul_comm (n : ℝ)⁻¹, hsqrt_inv, div_eq_mul_inv, mul_comm _ (√(n : ℝ))⁻¹]
    have hsum1 : ∑ j ∈ Finset.range n,
        √(n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1)) * (ω j - 1)) -
        (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, meanOrderCoeff q n * (ω j - 1) =
        ∑ j ∈ Finset.range n, (√(n : ℝ))⁻¹ *
          ((n : ℝ) ^ invExp q / kappa q (j + 1) - meanOrderCoeff q n) * (ω j - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc √(n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) ^ invExp q / kappa q (j + 1)) * (ω j - 1)) -
            (√(n : ℝ))⁻¹ * (meanOrderCoeff q n * (ω j - 1))
          = (√(n : ℝ) * (n : ℝ)⁻¹) * ((n : ℝ) ^ invExp q / kappa q (j + 1)) * (ω j - 1) -
            (√(n : ℝ))⁻¹ * meanOrderCoeff q n * (ω j - 1) := by ring
        _ = _ := by rw [hsqrt_inv]; ring
    linarith [hsum1]
  rw [hdiff, abs_neg]

/-- Canonical-measure specialization of `tendstoInDistribution_lInfNorm_sub_mean_gt_two`. -/
theorem tendstoInDistribution_lInfNorm_sub_mean_gt_two_self
    {q : ℝ≥0∞} (hq2 : 2 < q) (hqt : q ≠ ⊤) :
    TendstoInDistribution
      (fun (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) ↦
        √((n + 1 : ℕ) : ℝ) * (lInfNorm x - meanOrderCoeff q (n + 1)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ normalizedLorentzUniformMeasure q 1 (n + 1))
      (gaussianReal 0 (cltSigmaSq q.toReal).toNNReal) :=
  tendstoInDistribution_lInfNorm_self_of
    (fun _ _ hX ↦ tendstoInDistribution_lInfNorm_sub_mean_gt_two hq2 hqt hX HasLaw.id)

end Papers.arxiv_2303_04728

end
