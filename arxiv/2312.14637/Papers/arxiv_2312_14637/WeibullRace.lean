module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Fry, Tom Brighton, and Silvio Fanzon, "Faster identification of faster Formula 1 drivers
via time-rank duality", arXiv:2312.14637 (v2), https://arxiv.org/abs/2312.14637 (Economics
Letters, 237, 111671, 2024, https://doi.org/10.1016/j.econlet.2024.111671). Original paper
copyright (c) 2023-2024 John Fry, Tom Brighton, and Silvio Fanzon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Rate-parameterized Weibull races and winning probabilities

This module formalizes the rate-parameterized Weibull distribution $\mathrm{Weibull}(\lambda, k)$
with survival function $\Pr(T \ge x) = e^{-\lambda x^k}$ for $x \ge 0$ and density
$f(x) = k \lambda x^{k-1} e^{-\lambda x^k}$ for $x > 0$, together with the laws of minimum
finishing times, pairwise comparison probabilities, and multi-car race-winning probabilities for
independent Weibull finishing times sharing a common shape parameter $k > 0$.

In `TauCeti.Probability.weibullMeasure k s`, the parameters are shape $k$ and scale $s$ with
survival $\exp(-(x / s)^k)$, so the rate-parameterized law corresponds to scale
$s = \lambda^{-1/k}$. At unit shape $k = 1$, `rateWeibullMeasure lam 1` coincides with the
exponential distribution `expMeasure lam`.

## Main declarations

* `Papers.arxiv_2312_14637.rateWeibullPDFReal`, `Papers.arxiv_2312_14637.rateWeibullPDF`,
  `Papers.arxiv_2312_14637.rateWeibullMeasure`: the real density, `ℝ≥0∞` density, and measure on `ℝ`
  for the rate-parameterized Weibull distribution $\mathrm{Weibull}(\lambda, k)$.
* `rateWeibullPDFReal_of_pos`, `cdf_rateWeibullMeasure_eq`,
  `Papers.arxiv_2312_14637.measureReal_Ici_rateWeibullMeasure`: explicit density, cumulative
  distribution function, and survival formulas for $\mathrm{Weibull}(\lambda, k)$.
* `rateWeibullMeasure_one_eq_expMeasure`: identification of the unit-shape case
  $\mathrm{Weibull}(\lambda, 1)$ with `ProbabilityTheory.expMeasure lam`.
* `Papers.arxiv_2312_14637.hasLaw_min_rateWeibullMeasure`,
  `Papers.arxiv_2312_14637.hasLaw_finsetInf_rateWeibullMeasure`: the minimum of independent
  $\mathrm{Weibull}(\lambda_i, k)$ random variables has law
  $\mathrm{Weibull}(\sum_i \lambda_i, k)$.
* `Papers.arxiv_2312_14637.measureReal_le_of_indepFun_rateWeibullMeasure`,
  `Papers.arxiv_2312_14637.measureReal_lt_of_indepFun_rateWeibullMeasure`: for independent
  $X \sim \mathrm{Weibull}(\lambda_X, k)$ and $Y \sim \mathrm{Weibull}(\lambda_Y, k)$,
  $\Pr(X \le Y) = \Pr(X < Y) = \lambda_X / (\lambda_X + \lambda_Y)$.
* `Papers.arxiv_2312_14637.measureReal_forall_le_rateWeibullMeasure`,
  `measureReal_le_min_rateWeibullMeasure`: in an $n$-car race with independent
  finishing times $T_i \sim \mathrm{Weibull}(\lambda_i, k)$, car $j$ wins with probability
  $\lambda_j / \sum_i \lambda_i$.
* `Papers.arxiv_2312_14637.rateWeibullRaceMeasure`: canonical product probability measure witnessing
  jointly independent rate-parameterized Weibull finishing times.

## Source correspondence

* Appendix, lines 298–335 (`arXiv:2312.14637v2`):
  * Survival function $\Pr(T \ge x) = e^{-\lambda x^k}$ (line 317):
    `Papers.arxiv_2312_14637.measureReal_Ici_rateWeibullMeasure`,
    `Papers.arxiv_2312_14637.measureReal_Ioi_rateWeibullMeasure`.
  * Cumulative distribution function $1 - e^{-\lambda x^k}$ (line 323):
    `Papers.arxiv_2312_14637.cdf_rateWeibullMeasure_eq`.
  * Density $f(x) = k \lambda x^{k-1} e^{-\lambda x^k}$ (line 325):
    `Papers.arxiv_2312_14637.rateWeibullPDFReal_of_pos`.
  * Special case $k = 1$ recovering the exponential distribution (line 298):
    `Papers.arxiv_2312_14637.rateWeibullMeasure_one_eq_expMeasure`.
  * Proposition 2(i) (lines 301–304, proof lines 317–324):
    `Papers.arxiv_2312_14637.hasLaw_min_rateWeibullMeasure`,
    `Papers.arxiv_2312_14637.hasLaw_finsetInf_rateWeibullMeasure`.
  * Proposition 2(ii) (lines 305–308, proof lines 325–331):
    `Papers.arxiv_2312_14637.measureReal_le_of_indepFun_rateWeibullMeasure`,
    `Papers.arxiv_2312_14637.measureReal_lt_of_indepFun_rateWeibullMeasure`.
  * Proposition 2(iii) (lines 309–313, proof lines 332–335):
    `Papers.arxiv_2312_14637.measureReal_forall_le_rateWeibullMeasure`,
    `Papers.arxiv_2312_14637.measureReal_le_min_rateWeibullMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2312_14637

/-! ### Rate-parameterized Weibull density and measure -/

/-- The real-valued density of the rate-parameterized Weibull law $\mathrm{Weibull}(\lambda, k)$,
defined via `TauCeti.Probability.weibullPDFReal` with shape $k$ and scale $\lambda^{-1/k}$. -/
def rateWeibullPDFReal (lam k x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal k (lam ^ (-1 / k)) x

/-- The `ℝ≥0∞`-valued density of the rate-parameterized Weibull law $\mathrm{Weibull}(\lambda, k)$,
defined via `TauCeti.Probability.weibullPDF` with shape $k$ and scale $\lambda^{-1/k}$. -/
def rateWeibullPDF (lam k x : ℝ) : ℝ≥0∞ :=
  TauCeti.Probability.weibullPDF k (lam ^ (-1 / k)) x

/-- The rate-parameterized Weibull measure $\mathrm{Weibull}(\lambda, k)$ on `ℝ`, defined via
`TauCeti.Probability.weibullMeasure` with shape $k$ and scale $\lambda^{-1/k}$. -/
def rateWeibullMeasure (lam k : ℝ) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure k (lam ^ (-1 / k))

/-- Defining equation for `rateWeibullPDFReal` in terms of `TauCeti.Probability.weibullPDFReal`. -/
theorem rateWeibullPDFReal_def (lam k x : ℝ) :
    rateWeibullPDFReal lam k x = TauCeti.Probability.weibullPDFReal k (lam ^ (-1 / k)) x := by
  rfl

/-- Defining equation for `rateWeibullPDF` in terms of `TauCeti.Probability.weibullPDF`. -/
theorem rateWeibullPDF_def (lam k x : ℝ) :
    rateWeibullPDF lam k x = TauCeti.Probability.weibullPDF k (lam ^ (-1 / k)) x := by
  rfl

/-- Defining equation for `rateWeibullMeasure` in terms of `TauCeti.Probability.weibullMeasure`. -/
theorem rateWeibullMeasure_def (lam k : ℝ) :
    rateWeibullMeasure lam k = TauCeti.Probability.weibullMeasure k (lam ^ (-1 / k)) := by
  rfl

private lemma rpow_neg_one_div_rpow {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) :
    (lam ^ (-1 / k)) ^ k = lam⁻¹ := by
  rw [← Real.rpow_mul hlam.le, div_mul_cancel₀ _ hk.ne', Real.rpow_neg_one]

private lemma neg_div_rpow_eq_neg_mul_rpow {lam k x : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hx : 0 ≤ x) :
    -(x / lam ^ (-1 / k)) ^ k = -lam * x ^ k := by
  have hs : 0 < lam ^ (-1 / k) := Real.rpow_pos_of_pos hlam (-1 / k)
  rw [Real.div_rpow hx hs.le, rpow_neg_one_div_rpow hlam hk, div_inv_eq_mul]
  ring

/-- For positive rate $\lambda > 0$, shape $k > 0$, and evaluation point $x > 0$, the real density
of $\mathrm{Weibull}(\lambda, k)$ is $k \lambda x^{k-1} e^{-\lambda x^k}$. -/
@[simp]
theorem rateWeibullPDFReal_of_pos {lam k x : ℝ} (hlam : 0 < lam) (hk : 0 < k) (hx : 0 < x) :
    rateWeibullPDFReal lam k x = k * lam * x ^ (k - 1) * Real.exp (-lam * x ^ k) := by
  have hs : 0 < lam ^ (-1 / k) := Real.rpow_pos_of_pos hlam (-1 / k)
  have hsk : (lam ^ (-1 / k)) ^ k = lam⁻¹ := rpow_neg_one_div_rpow hlam hk
  rw [rateWeibullPDFReal_def, TauCeti.Probability.weibullPDFReal_of_pos hk hs hx,
    neg_div_rpow_eq_neg_mul_rpow hlam hk hx.le, Real.div_rpow hx.le hs.le,
    Real.rpow_sub_one hs.ne', hsk]
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hs0 : lam ^ (-1 / k) ≠ 0 := hs.ne'
  field_simp

/-- The rate-parameterized Weibull density vanishes on the nonpositive half-line. -/
@[simp]
theorem rateWeibullPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (lam k : ℝ) :
    rateWeibullPDFReal lam k x = 0 := by
  rw [rateWeibullPDFReal_def, TauCeti.Probability.weibullPDFReal_of_nonpos hx]

/-- The real-valued rate-parameterized Weibull density is everywhere nonnegative. -/
theorem rateWeibullPDFReal_nonneg (lam k x : ℝ) : 0 ≤ rateWeibullPDFReal lam k x := by
  rw [rateWeibullPDFReal_def]
  exact TauCeti.Probability.weibullPDFReal_nonneg k (lam ^ (-1 / k)) x

/-- For positive rate $\lambda > 0$ and shape $k > 0$, `rateWeibullMeasure lam k` is a
probability measure. -/
theorem isProbabilityMeasure_rateWeibullMeasure {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) :
    IsProbabilityMeasure (rateWeibullMeasure lam k) := by
  rw [rateWeibullMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk
    (Real.rpow_pos_of_pos hlam (-1 / k))

instance (lam k : ℝ) : IsFiniteMeasure (rateWeibullMeasure lam k) := by
  rw [rateWeibullMeasure_def]
  infer_instance

/-- Every rate-parameterized Weibull measure assigns measure zero to singletons. -/
theorem nullSingletonClass_rateWeibullMeasure (lam k : ℝ) :
    NullSingletonClass (rateWeibullMeasure lam k) := by
  rw [rateWeibullMeasure_def, TauCeti.Probability.weibullMeasure_def]
  infer_instance

instance (lam k : ℝ) : NullSingletonClass (rateWeibullMeasure lam k) :=
  nullSingletonClass_rateWeibullMeasure lam k

/-- The cumulative distribution function of `rateWeibullMeasure lam k` for $\lambda > 0$ and
$k > 0$ is $0$ for $x \le 0$ and $1 - e^{-\lambda x^k}$ for $x > 0$. -/
theorem cdf_rateWeibullMeasure_eq {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) (x : ℝ) :
    cdf (rateWeibullMeasure lam k) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-lam * x ^ k) := by
  have hs : 0 < lam ^ (-1 / k) := Real.rpow_pos_of_pos hlam (-1 / k)
  rw [rateWeibullMeasure_def, TauCeti.Probability.cdf_weibullMeasure_eq hk hs x]
  split_ifs with hx
  · rfl
  · rw [neg_div_rpow_eq_neg_mul_rpow hlam hk (not_le.mp hx).le]

/-- For $\lambda > 0$, $k > 0$, and $x \ge 0$, the strict upper-tail probability of
`rateWeibullMeasure lam k` is $\exp(-\lambda x^k)$. -/
theorem measureReal_Ioi_rateWeibullMeasure {lam k x : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hx : 0 ≤ x) :
    (rateWeibullMeasure lam k).real (Ioi x) = Real.exp (-lam * x ^ k) := by
  have _ : IsProbabilityMeasure (rateWeibullMeasure lam k) :=
    isProbabilityMeasure_rateWeibullMeasure hlam hk
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_rateWeibullMeasure_eq hlam hk x]
  split_ifs with hxle
  · have hx0 : x = 0 := le_antisymm hxle hx
    subst hx0
    rw [Real.zero_rpow hk.ne', mul_zero, Real.exp_zero, sub_zero]
  · ring

/-- For $\lambda > 0$, $k > 0$, and $x \ge 0$, the closed upper-tail (survival) probability of
`rateWeibullMeasure lam k` is $\Pr(T \ge x) = \exp(-\lambda x^k)$. -/
theorem measureReal_Ici_rateWeibullMeasure {lam k x : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hx : 0 ≤ x) :
    (rateWeibullMeasure lam k).real (Ici x) = Real.exp (-lam * x ^ k) := by
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, measureReal_Ioi_rateWeibullMeasure hlam hk hx]

/-- At unit shape $k = 1$, `rateWeibullMeasure lam 1` coincides with the exponential law
`expMeasure lam`. -/
@[simp]
theorem rateWeibullMeasure_one_eq_expMeasure (lam : ℝ) :
    rateWeibullMeasure lam 1 = expMeasure lam := by
  rw [rateWeibullMeasure_def, div_one, Real.rpow_neg_one,
    TauCeti.Probability.weibullMeasure_one_eq_expMeasure, inv_inv]

/-! ### Minimum of independent rate-parameterized Weibull random variables -/

section Minimum

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ι → Ω → ℝ} {lam : ι → ℝ} {k : ℝ}

/-- If $T_1, \dots, T_n$ are independent with $T_i \sim \mathrm{Weibull}(\lambda_i, k)$ for
$\lambda_i > 0$ and $k > 0$, then $\min_i T_i \sim \mathrm{Weibull}(\sum_i \lambda_i, k)$. -/
theorem hasLaw_min_rateWeibullMeasure [Fintype ι] [Nonempty ι]
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (lam i) k) P)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    HasLaw (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω))
      (rateWeibullMeasure (∑ i, lam i) k) P := by
  have _ (i : ι) : IsProbabilityMeasure (rateWeibullMeasure (lam i) k) :=
    isProbabilityMeasure_rateWeibullMeasure (hlam i) hk
  have hsum_pos : 0 < ∑ i, lam i := Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty
  have _ : IsProbabilityMeasure (rateWeibullMeasure (∑ i, lam i) k) :=
    isProbabilityMeasure_rateWeibullMeasure hsum_pos hk
  have _ : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  have hmin : AEMeasurable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω)) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i ↦ (hlaw i).aemeasurable
  refine ⟨hmin, Measure.eq_of_cdf _ _ ?_⟩
  ext x
  rw [TauCeti.Probability.cdf_min_indep hindep hlaw x, cdf_rateWeibullMeasure_eq hsum_pos hk x]
  simp_rw [cdf_rateWeibullMeasure_eq (hlam _) hk x]
  by_cases hx : x ≤ 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, sub_sub_cancel]
    rw [← Real.exp_sum]
    congr 2
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- For any nonempty finite index set $s$, the minimum $\inf'_{i \in s} T_i$ of independent
$\mathrm{Weibull}(\lambda_i, k)$ random variables has law
$\mathrm{Weibull}(\sum_{i \in s} \lambda_i, k)$. -/
theorem hasLaw_finsetInf_rateWeibullMeasure {s : Finset ι} (hs : s.Nonempty)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (lam i) k) P)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    HasLaw (fun ω ↦ s.inf' hs (fun i ↦ T i ω))
      (rateWeibullMeasure (∑ i ∈ s, lam i) k) P := by
  have _ : Nonempty s := hs.to_subtype
  have hindep' : iIndepFun (fun i : s ↦ T i.1) P := hindep.precomp Subtype.val_injective
  have hlaw' : ∀ i : s, HasLaw (T i.1) (rateWeibullMeasure (lam i.1) k) P := fun i ↦ hlaw i.1
  have hlam' : ∀ i : s, 0 < lam i.1 := fun i ↦ hlam i.1
  have hmin := hasLaw_min_rateWeibullMeasure hindep' hlaw' hlam' hk
  have hsum : (∑ i : s, lam i.1) = ∑ i ∈ s, lam i := Finset.sum_coe_sort s lam
  rw [hsum] at hmin
  have hinf (ω : Ω) :
      Finset.univ.inf' Finset.univ_nonempty (fun i : s ↦ T i.1 ω) =
        s.inf' hs (fun i ↦ T i ω) := by
    apply le_antisymm
    · refine Finset.le_inf' hs _ fun i hi ↦ ?_
      exact Finset.inf'_le (f := fun j : s ↦ T j.1 ω) (Finset.mem_univ ⟨i, hi⟩)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      exact Finset.inf'_le (f := fun j ↦ T j ω) i.2
  exact hmin.congr (ae_of_all _ fun ω ↦ (hinf ω).symm)

end Minimum

/-! ### Pairwise comparison probability for independent rate-parameterized Weibull variables -/

section Pairwise

private lemma rateWeibullPDFReal_mul_cdf_eq {lamX lamY k : ℝ}
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hk : 0 < k) (y : ℝ) :
    rateWeibullPDFReal lamY k y * cdf (rateWeibullMeasure lamX k) y =
      rateWeibullPDFReal lamY k y -
        (lamY / (lamX + lamY)) * rateWeibullPDFReal (lamX + lamY) k y := by
  have hsum : 0 < lamX + lamY := add_pos hlamX hlamY
  by_cases hy : y ≤ 0
  · simp [rateWeibullPDFReal_of_nonpos hy]
  · have hypos : 0 < y := not_le.mp hy
    rw [cdf_rateWeibullMeasure_eq hlamX hk y, ite_eq_right hy,
      rateWeibullPDFReal_of_pos hlamY hk hypos,
      rateWeibullPDFReal_of_pos hsum hk hypos]
    have hexp :
        Real.exp (-lamY * y ^ k) * Real.exp (-lamX * y ^ k) =
          Real.exp (-(lamX + lamY) * y ^ k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hsum_ne : lamX + lamY ≠ 0 := hsum.ne'
    calc
      k * lamY * y ^ (k - 1) * Real.exp (-lamY * y ^ k) *
          (1 - Real.exp (-lamX * y ^ k)) =
          k * lamY * y ^ (k - 1) * Real.exp (-lamY * y ^ k) -
            k * lamY * y ^ (k - 1) *
              (Real.exp (-lamY * y ^ k) * Real.exp (-lamX * y ^ k)) := by
        ring
      _ = k * lamY * y ^ (k - 1) * Real.exp (-lamY * y ^ k) -
            k * lamY * y ^ (k - 1) * Real.exp (-(lamX + lamY) * y ^ k) := by
        rw [hexp]
      _ = k * lamY * y ^ (k - 1) * Real.exp (-lamY * y ^ k) -
            (lamY / (lamX + lamY)) *
              (k * (lamX + lamY) * y ^ (k - 1) * Real.exp (-(lamX + lamY) * y ^ k)) := by
        congr 1
        field_simp

private lemma integral_cdf_rateWeibullMeasure {lamX lamY k : ℝ}
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hk : 0 < k) :
    ∫ y, cdf (rateWeibullMeasure lamX k) y ∂rateWeibullMeasure lamY k =
      lamX / (lamX + lamY) := by
  have hsum : 0 < lamX + lamY := add_pos hlamX hlamY
  have hsY : 0 < lamY ^ (-1 / k) := Real.rpow_pos_of_pos hlamY (-1 / k)
  have hsXY : 0 < (lamX + lamY) ^ (-1 / k) := Real.rpow_pos_of_pos hsum (-1 / k)
  have hintY : Integrable (rateWeibullPDFReal lamY k) := by
    rw [funext (rateWeibullPDFReal_def lamY k)]
    exact TauCeti.Probability.integrable_weibullPDFReal k (lamY ^ (-1 / k))
  have hintXY : Integrable (rateWeibullPDFReal (lamX + lamY) k) := by
    rw [funext (rateWeibullPDFReal_def (lamX + lamY) k)]
    exact TauCeti.Probability.integrable_weibullPDFReal k ((lamX + lamY) ^ (-1 / k))
  have hvalY : ∫ y, rateWeibullPDFReal lamY k y = 1 := by
    simp_rw [rateWeibullPDFReal_def]
    exact TauCeti.Probability.integral_weibullPDFReal hk hsY
  have hvalXY : ∫ y, rateWeibullPDFReal (lamX + lamY) k y = 1 := by
    simp_rw [rateWeibullPDFReal_def]
    exact TauCeti.Probability.integral_weibullPDFReal hk hsXY
  rw [rateWeibullMeasure_def, TauCeti.Probability.integral_weibullMeasure_eq]
  simp_rw [smul_eq_mul, ← rateWeibullPDFReal_def,
    rateWeibullPDFReal_mul_cdf_eq hlamX hlamY hk]
  rw [integral_sub hintY (hintXY.const_mul _), integral_const_mul, hvalY, hvalXY, mul_one]
  have hsum_ne : lamX + lamY ≠ 0 := hsum.ne'
  field_simp
  ring

private lemma prod_measureReal_le_rateWeibullMeasure {lamX lamY k : ℝ}
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hk : 0 < k) :
    ((rateWeibullMeasure lamX k).prod (rateWeibullMeasure lamY k)).real
      {z : ℝ × ℝ | z.1 ≤ z.2} = lamX / (lamX + lamY) := by
  have _ : IsProbabilityMeasure (rateWeibullMeasure lamX k) :=
    isProbabilityMeasure_rateWeibullMeasure hlamX hk
  have _ : IsProbabilityMeasure (rateWeibullMeasure lamY k) :=
    isProbabilityMeasure_rateWeibullMeasure hlamY hk
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} :=
    measurableSet_le measurable_fst measurable_snd
  have hpre (y : ℝ) : (fun x ↦ (x, y)) ⁻¹' {z : ℝ × ℝ | z.1 ≤ z.2} = Iic y := rfl
  have hint : Integrable (cdf (rateWeibullMeasure lamX k)) (rateWeibullMeasure lamY k) := by
    refine Integrable.of_bound (monotone_cdf _).measurable.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ y)]
    exact cdf_le_one _ y
  have hlint :
      ((rateWeibullMeasure lamX k).prod (rateWeibullMeasure lamY k))
        {z : ℝ × ℝ | z.1 ≤ z.2} =
        ∫⁻ y, ENNReal.ofReal (cdf (rateWeibullMeasure lamX k) y)
          ∂rateWeibullMeasure lamY k := by
    rw [Measure.prod_apply_symm hmeas]
    refine lintegral_congr fun y ↦ ?_
    rw [hpre y, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, hlint,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ cdf_nonneg _ y)
      hint.aestronglyMeasurable,
    integral_cdf_rateWeibullMeasure hlamX hlamY hk]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {lamX lamY k : ℝ}

/-- If $X \sim \mathrm{Weibull}(\lambda_X, k)$ and $Y \sim \mathrm{Weibull}(\lambda_Y, k)$ are
independent with $\lambda_X, \lambda_Y, k > 0$, then
$\Pr(X \le Y) = \lambda_X / (\lambda_X + \lambda_Y)$. -/
theorem measureReal_le_of_indepFun_rateWeibullMeasure
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (rateWeibullMeasure lamX k) P)
    (hY : HasLaw Y (rateWeibullMeasure lamY k) P)
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hk : 0 < k) :
    P.real {ω | X ω ≤ Y ω} = lamX / (lamX + lamY) := by
  have _ : IsProbabilityMeasure (rateWeibullMeasure lamX k) :=
    isProbabilityMeasure_rateWeibullMeasure hlamX hk
  have _ : IsFiniteMeasure P := hX.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((rateWeibullMeasure lamX k).prod (rateWeibullMeasure lamY k)) P :=
    hXY.hasLaw_prod hX hY
  rw [hprod.measureReal_eq (p := fun z : ℝ × ℝ ↦ z.1 ≤ z.2)
    (measurableSet_le measurable_fst measurable_snd)]
  exact prod_measureReal_le_rateWeibullMeasure hlamX hlamY hk

/-- If $X \sim \mathrm{Weibull}(\lambda_X, k)$ and $Y \sim \mathrm{Weibull}(\lambda_Y, k)$ are
independent with $\lambda_X, \lambda_Y, k > 0$, then
$\Pr(X < Y) = \lambda_X / (\lambda_X + \lambda_Y)$. -/
theorem measureReal_lt_of_indepFun_rateWeibullMeasure
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (rateWeibullMeasure lamX k) P)
    (hY : HasLaw Y (rateWeibullMeasure lamY k) P)
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) (hk : 0 < k) :
    P.real {ω | X ω < Y ω} = lamX / (lamX + lamY) := by
  have _ : IsProbabilityMeasure (rateWeibullMeasure lamX k) :=
    isProbabilityMeasure_rateWeibullMeasure hlamX hk
  have _ : IsProbabilityMeasure (rateWeibullMeasure lamY k) :=
    isProbabilityMeasure_rateWeibullMeasure hlamY hk
  have _ : IsFiniteMeasure P := hX.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((rateWeibullMeasure lamX k).prod (rateWeibullMeasure lamY k)) P :=
    hXY.hasLaw_prod hX hY
  rw [hprod.measureReal_eq (p := fun z : ℝ × ℝ ↦ z.1 < z.2)
    (measurableSet_lt measurable_fst measurable_snd)]
  have hlt_eq_le :
      ((rateWeibullMeasure lamX k).prod (rateWeibullMeasure lamY k))
        {z : ℝ × ℝ | z.1 < z.2} =
      ((rateWeibullMeasure lamX k).prod (rateWeibullMeasure lamY k))
        {z : ℝ × ℝ | z.1 ≤ z.2} := by
    rw [Measure.prod_apply_symm (measurableSet_lt measurable_fst measurable_snd),
      Measure.prod_apply_symm (measurableSet_le measurable_fst measurable_snd)]
    refine lintegral_congr fun y ↦ ?_
    exact measure_congr Iio_ae_eq_Iic
  rw [measureReal_def, hlt_eq_le, ← measureReal_def,
    prod_measureReal_le_rateWeibullMeasure hlamX hlamY hk]

end Pairwise

/-! ### Multi-car Weibull race-winning probability -/

section RaceWin

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
  {T : ι → Ω → ℝ} {lam : ι → ℝ} {k : ℝ}

/-- In a race with finitely many independent cars whose finishing times satisfy
$T_i \sim \mathrm{Weibull}(\lambda_i, k)$ with $\lambda_i > 0$ and $k > 0$, the probability that
car $j$ has the minimum finishing time ($\forall i, T_j \le T_i$) is
$\lambda_j / \sum_i \lambda_i$. -/
theorem measureReal_forall_le_rateWeibullMeasure (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (lam i) k) P)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = lam j / ∑ i, lam i := by
  classical
  have _ : IsProbabilityMeasure (rateWeibullMeasure (lam j) k) :=
    isProbabilityMeasure_rateWeibullMeasure (hlam j) hk
  have _ : IsProbabilityMeasure P := (hlaw j).isProbabilityMeasure
  let s : Finset ι := Finset.univ.erase j
  by_cases hs : s.Nonempty
  · have _ : Nonempty s := hs.to_subtype
    have hset : {ω | ∀ i, T j ω ≤ T i ω} = {ω | T j ω ≤ s.inf' hs (fun i ↦ T i ω)} := by
      ext ω
      simp only [mem_ofPred_eq, Finset.le_inf'_iff, s, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨fun h i _ ↦ h i, fun h i ↦ by
        by_cases hij : i = j
        · subst hij; exact le_rfl
        · exact h i hij⟩
    have hdisj : Disjoint ({j} : Finset ι) s :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j Finset.univ)
    have hindep_sets :=
      hindep.indepFun_finset₀ ({j} : Finset ι) s hdisj (fun i ↦ (hlaw i).aemeasurable)
    have hmeas_left :
        Measurable (fun g : ({j} : Finset ι) → ℝ ↦ g ⟨j, Finset.mem_singleton_self j⟩) :=
      measurable_pi_apply _
    have hmeas_right :
        Measurable (fun g : s → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty g) := by
      simp_rw [Finset.inf'_univ_eq_ciInf]
      exact Measurable.iInf fun i ↦ measurable_pi_apply i
    have hinf_eq (ω : Ω) :
        Finset.univ.inf' Finset.univ_nonempty (fun i : s ↦ T i.1 ω) =
          s.inf' hs (fun i ↦ T i ω) := by
      apply le_antisymm
      · refine Finset.le_inf' hs _ fun i hi ↦ ?_
        exact Finset.inf'_le (f := fun m : s ↦ T m.1 ω) (Finset.mem_univ ⟨i, hi⟩)
      · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
        exact Finset.inf'_le (f := fun m ↦ T m ω) i.2
    have hleft :
        ((fun g : ({j} : Finset ι) → ℝ ↦ g ⟨j, Finset.mem_singleton_self j⟩) ∘
          fun a (i : ({j} : Finset ι)) ↦ T i a) = T j := rfl
    have hright :
        ((fun g : s → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty g) ∘
          fun a (i : s) ↦ T i a) = fun ω ↦ s.inf' hs (fun i ↦ T i ω) :=
      funext hinf_eq
    have hindep_pair : IndepFun (T j) (fun ω ↦ s.inf' hs (fun i ↦ T i ω)) P := by
      simpa only [hleft, hright] using hindep_sets.comp hmeas_left hmeas_right
    have hlaw_inf :
        HasLaw (fun ω ↦ s.inf' hs (fun i ↦ T i ω)) (rateWeibullMeasure (∑ i ∈ s, lam i) k) P :=
      hasLaw_finsetInf_rateWeibullMeasure hs hindep hlaw hlam hk
    have hsum_s_pos : 0 < ∑ i ∈ s, lam i := Finset.sum_pos (fun i _ ↦ hlam i) hs
    rw [hset,
      measureReal_le_of_indepFun_rateWeibullMeasure hindep_pair (hlaw j) hlaw_inf
        (hlam j) hsum_s_pos hk,
      Finset.add_sum_erase Finset.univ lam (Finset.mem_univ j)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hall (i : ι) : i = j := by
      by_contra hij
      have hmem : i ∈ s := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [hs] at hmem
      exact Finset.notMem_empty i hmem
    have hset : {ω | ∀ i, T j ω ≤ T i ω} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro i
      rw [hall i]
    have hsum : (∑ i, lam i) = lam j := by
      rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ j),
        show Finset.univ.erase j = s from rfl, hs, Finset.sum_empty, add_zero]
    rw [hset, probReal_univ, hsum, div_self (hlam j).ne']

/-- In a nonempty finite Weibull race with independent finishing times
$T_i \sim \mathrm{Weibull}(\lambda_i, k)$, the probability that car $j$'s time is at most the
overall race minimum $\min_i T_i$ is $\lambda_j / \sum_i \lambda_i$. -/
theorem measureReal_le_min_rateWeibullMeasure [Nonempty ι] (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (lam i) k) P)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    P.real {ω | T j ω ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω)} =
      lam j / ∑ i, lam i := by
  have hset :
      {ω | T j ω ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω)} =
        {ω | ∀ i, T j ω ≤ T i ω} := by
    ext ω
    simp [Finset.le_inf'_iff]
  rw [hset, measureReal_forall_le_rateWeibullMeasure j hindep hlaw hlam hk]

end RaceWin

/-! ### Canonical product probability space for a rate-parameterized Weibull race -/

section CanonicalModel

variable {ι : Type*} [Fintype ι] {lam : ι → ℝ} {k : ℝ}

/-- The canonical product measure on `ι → ℝ` under which coordinate $i$ is independently
distributed according to `rateWeibullMeasure (lam i) k`. -/
def rateWeibullRaceMeasure (lam : ι → ℝ) (k : ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun i ↦ rateWeibullMeasure (lam i) k)

/-- Defining equation for `rateWeibullRaceMeasure` as the product measure of the marginal
`rateWeibullMeasure` laws. -/
theorem rateWeibullRaceMeasure_def (lam : ι → ℝ) (k : ℝ) :
    rateWeibullRaceMeasure lam k = Measure.pi (fun i ↦ rateWeibullMeasure (lam i) k) := by
  rfl

/-- For positive rates $\lambda_i > 0$ and shape $k > 0$, `rateWeibullRaceMeasure lam k` is a
probability measure on `ι → ℝ`. -/
theorem isProbabilityMeasure_rateWeibullRaceMeasure (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    IsProbabilityMeasure (rateWeibullRaceMeasure lam k) := by
  have _ (i : ι) : IsProbabilityMeasure (rateWeibullMeasure (lam i) k) :=
    isProbabilityMeasure_rateWeibullMeasure (hlam i) hk
  rw [rateWeibullRaceMeasure_def]
  infer_instance

/-- Under `rateWeibullRaceMeasure lam k`, the coordinate projections `ω ↦ ω i` are mutually
independent. -/
theorem iIndepFun_eval_rateWeibullRaceMeasure (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) (rateWeibullRaceMeasure lam k) := by
  have _ (i : ι) : IsProbabilityMeasure (rateWeibullMeasure (lam i) k) :=
    isProbabilityMeasure_rateWeibullMeasure (hlam i) hk
  rw [rateWeibullRaceMeasure_def]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- Under `rateWeibullRaceMeasure lam k`, each coordinate projection `ω ↦ ω i` has law
`rateWeibullMeasure (lam i) k`. -/
theorem hasLaw_eval_rateWeibullRaceMeasure (hlam : ∀ i, 0 < lam i) (hk : 0 < k) (i : ι) :
    HasLaw (fun (ω : ι → ℝ) ↦ ω i) (rateWeibullMeasure (lam i) k)
      (rateWeibullRaceMeasure lam k) := by
  have _ (m : ι) : IsProbabilityMeasure (rateWeibullMeasure (lam m) k) :=
    isProbabilityMeasure_rateWeibullMeasure (hlam m) hk
  rw [rateWeibullRaceMeasure_def]
  exact (measurePreserving_eval (fun m ↦ rateWeibullMeasure (lam m) k) i).hasLaw

/-- Under the canonical product measure `rateWeibullRaceMeasure lam k`, the probability that
coordinate $j$ is minimal among all coordinates is $\lambda_j / \sum_i \lambda_i$. -/
theorem measureReal_forall_le_rateWeibullRaceMeasure (j : ι)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    (rateWeibullRaceMeasure lam k).real {ω | ∀ i, ω j ≤ ω i} = lam j / ∑ i, lam i :=
  measureReal_forall_le_rateWeibullMeasure j
    (iIndepFun_eval_rateWeibullRaceMeasure hlam hk)
    (hasLaw_eval_rateWeibullRaceMeasure hlam hk) hlam hk

end CanonicalModel

end Papers.arxiv_2312_14637
