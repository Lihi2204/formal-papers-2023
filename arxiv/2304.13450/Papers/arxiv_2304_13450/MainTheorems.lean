module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyu Tang, "A Simple Observation on
   Heisenberg-Like Uncertainty Principles", arXiv:2304.13450, https://arxiv.org/abs/2304.13450,
   DOI: https://doi.org/10.1007/s10958-022-06221-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13450.ChirpGaussian
public import Papers.arxiv_2304_13450.SelfDualGaussian

import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Main Uncertainty Ratio Theorems on Schwartz Space

This module proves the main theorems on the Heisenberg-like $L^p$ uncertainty ratios $F_q$ and
$F_{q,p}$ on $\mathscr{S}(\mathbb{R}, \mathbb{C})$:
* Hausdorff–Young bounds on Schwartz space
  (`Papers.arxiv_2304_13450.norm_fourier_toLp_conjExponent_le`,
  `Papers.arxiv_2304_13450.norm_toLp_conjExponent_le_fourier`);
* the $L^2$ interpolation bound and lower bound $F_q(f) \ge 1$ for $1 < q < 2$, together with
  surjectivity $\mathrm{Im}(F_q) = (0, \infty)$ for $2 < q$ and unboundedness of
  $F_q(g_c)$ as $c \to \infty$;
* the general $(q, p)$ dichotomy for $1 < q < p$: when $1/p + 1/q \ge 1$, the image of $F_{q,p}$
  is an infinite interval in $[1, \infty)$, and when $1/p + 1/q < 1$, the image of $F_{q,p}$ is
  all of $(0, \infty)$ via $F_{q,p}(g_c) \to 0$ as $c \to \infty$.

## Main declarations

* `Papers.arxiv_2304_13450.norm_fourier_toLp_conjExponent_le`: Hausdorff–Young inequality
  $\|\hat{f}\|_{q'} \le \|f\|_q$ for $f \in \mathscr{S}(\mathbb{R}, \mathbb{C})$ and
  $1 \le q \le 2$.
* `Papers.arxiv_2304_13450.norm_toLp_conjExponent_le_fourier`: dual Hausdorff–Young inequality
  $\|f\|_{q'} \le \|\hat{f}\|_q$ for $f \in \mathscr{S}(\mathbb{R}, \mathbb{C})$ and
  $1 \le q \le 2$.
* `Papers.arxiv_2304_13450.norm_toLp_two_le_rpow_mul_rpow_conj`: log-convexity bound
  $\|f\|_2 \le \|f\|_q^{1/2} \|f\|_{q'}^{1/2}$ for $1 < q$.
* `Papers.arxiv_2304_13450.norm_toLp_two_le_rpow_mul_fourier`: bound
  $\|f\|_2 \le \|f\|_q^{1/2} \|\hat{f}\|_q^{1/2}$ for $1 < q < 2$.
* `Papers.arxiv_2304_13450.one_le_heisenbergRatio_of_one_lt_lt_two`: $1 \le F_q(f)$ for
  $1 < q < 2$ and $f \neq 0$.
* `Papers.arxiv_2304_13450.tendsto_heisenbergRatio_selfDualGaussian_atTop`: $F_q(g_c) \to \infty$
  as $c \to \infty$ for $2 < q$.
* `Papers.arxiv_2304_13450.image_heisenbergRatio_eq_Ioi_of_two_lt`:
  $\mathrm{Im}(F_q) = (0, \infty)$ for $2 < q$.
* `Papers.arxiv_2304_13450.image_heisenbergRatio_of_one_lt_lt_two`: $\mathrm{Im}(F_q)$ is an
  infinite interval contained in $[1, \infty)$ for $1 < q < 2$.
* `Papers.arxiv_2304_13450.norm_toLp_le_interp_two`: $L^p$ interpolation between $q$ and $2$ for
  $1 < q < p < 2$.
* `Papers.arxiv_2304_13450.heisenbergRatio_rpow_le_heisenbergLpRatio`: comparison
  $F_q(f)^{(1/q - 1/p)/(1/q - 1/2)} \le F_{q,p}(f)$ for $1 < q < p < 2$ and $f \neq 0$.
* `Papers.arxiv_2304_13450.one_le_heisenbergLpRatio_of_lt_two`: $1 \le F_{q,p}(f)$ for
  $1 < q < p < 2$ and $f \neq 0$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_conjExponent_le`: reduction
  $F_{q,p'}(f) \le F_{q,p}(f)$ for $2 \le p$ and $f \neq 0$.
* `Papers.arxiv_2304_13450.conjExponent_two_erratum_counterexample`: boundary witness at
  $q = 3/2, p = 2$ showing $p' < 2$ need not hold when $2 \le p$ and $1 \le 1/p + 1/q$.
* `Papers.arxiv_2304_13450.conjExponent_three_erratum_counterexample`: boundary witness at
  $q = 3/2, p = 3$ showing $q < p'$ need not hold when $2 \le p$ and $1 \le 1/p + 1/q$.
* `Papers.arxiv_2304_13450.one_le_heisenbergLpRatio_of_le_inv_add`: $1 \le F_{q,p}(f)$ for all
  $1 < q < p$ with $1 \le 1/p + 1/q$ and $f \neq 0$.
* `Papers.arxiv_2304_13450.tendsto_heisenbergLpRatio_selfDualGaussian_atTop_nhds_zero`:
  $F_{q,p}(g_c) \to 0$ as $c \to \infty$ when $1 < q < p$ and $1/p + 1/q < 1$.
* `Papers.arxiv_2304_13450.image_heisenbergLpRatio_of_one_le_inv_add`: for $1 < q < p$ with
  $1/p + 1/q \ge 1$, $\mathrm{Im}(F_{q,p})$ is an infinite interval contained in $[1, \infty)$.
* `Papers.arxiv_2304_13450.image_heisenbergLpRatio_eq_Ioi_of_inv_add_lt_one`: for $1 < q < p$
  with $1/p + 1/q < 1$, $\mathrm{Im}(F_{q,p}) = (0, \infty)$.

## Source correspondence

Formalizes the main theorems and Sections 3–5 syntheses of Yiyu Tang,
*A solution to a question by A.Wigderson and Y.Wigderson* (`arXiv:2304.13450v1`):
* Section 1 first Theorem and Section 3 (line 168):
  `Papers.arxiv_2304_13450.tendsto_heisenbergRatio_selfDualGaussian_atTop`,
  `Papers.arxiv_2304_13450.image_heisenbergRatio_eq_Ioi_of_two_lt`.
* Section 1 first Theorem and Section 4 (`\label{q_between_1_and_2}`, lines 171–188):
  `Papers.arxiv_2304_13450.norm_fourier_toLp_conjExponent_le`,
  `Papers.arxiv_2304_13450.norm_toLp_conjExponent_le_fourier`,
  `Papers.arxiv_2304_13450.norm_toLp_two_le_rpow_mul_rpow_conj`,
  `Papers.arxiv_2304_13450.norm_toLp_two_le_rpow_mul_fourier`,
  `Papers.arxiv_2304_13450.one_le_heisenbergRatio_of_one_lt_lt_two`,
  `Papers.arxiv_2304_13450.image_heisenbergRatio_of_one_lt_lt_two`.
* Section 5.1.1 (`\eqref{interpolation ineq}`, `\eqref{interpolation ineq 2}`, lines 220–241):
  `Papers.arxiv_2304_13450.norm_toLp_le_interp_two`,
  `Papers.arxiv_2304_13450.heisenbergRatio_rpow_le_heisenbergLpRatio`,
  `Papers.arxiv_2304_13450.one_le_heisenbergLpRatio_of_lt_two`.
* Section 5.1.2 (lines 243–249): `Papers.arxiv_2304_13450.heisenbergLpRatio_conjExponent_le`,
  `Papers.arxiv_2304_13450.one_le_heisenbergLpRatio_of_le_inv_add`, and boundary witnesses
  `Papers.arxiv_2304_13450.conjExponent_two_erratum_counterexample`,
  `Papers.arxiv_2304_13450.conjExponent_three_erratum_counterexample`.
* Section 1 Theorem `\label{generalpq}` (lines 77–83) and Section 5.2 (line 268):
  `Papers.arxiv_2304_13450.tendsto_heisenbergLpRatio_selfDualGaussian_atTop_nhds_zero`,
  `Papers.arxiv_2304_13450.image_heisenbergLpRatio_of_one_le_inv_add`,
  `Papers.arxiv_2304_13450.image_heisenbergLpRatio_eq_Ioi_of_inv_add_lt_one`.

## Formalization Notes

* `arXiv:2304.13450v1`, Section 5.1.2 (line 249): under the assumptions $1 < q < p$, $q < 2 \le p$,
  and $1/p + 1/q \ge 1$, the reduction $F_{q,p}(f) \ge F_{q,p'}(f)$ does not always enter the
  strict range $1 < q < p' < 2$ of Section 5.1.1, even though line 249 writes
  "$1 < q \le p' < 2$". Specifically, at $p = 2$ one has $p' = 2$ (so $p' < 2$ fails, witnessed by
  `Papers.arxiv_2304_13450.conjExponent_two_erratum_counterexample` at $q = 3/2, p = 2$), and at
  $1/p + 1/q = 1$ one has $p' = q$ (so $q < p'$ fails, witnessed by
  `Papers.arxiv_2304_13450.conjExponent_three_erratum_counterexample` at $q = 3/2, p = 3$). In
  both boundary cases $F_{q,p}(f) \ge 1$ still holds directly ($F_{q,2}(f) = F_q(f) \ge 1$ and
  $F_{q,q}(f) = 1$), and `Papers.arxiv_2304_13450.one_le_heisenbergLpRatio_of_le_inv_add`
  handles all three regimes explicitly.
-/

public section

namespace Papers.arxiv_2304_13450

open MeasureTheory Filter SchwartzMap
open scoped ENNReal FourierTransform SchwartzMap Topology

/-- Hausdorff–Young inequality on `𝓢(ℝ, ℂ)`: for `1 ≤ q ≤ 2`,
`‖(𝓕 f).toLp q.conjExponent volume‖ ≤ ‖f.toLp q volume‖`. -/
theorem norm_fourier_toLp_conjExponent_le (f : 𝓢(ℝ, ℂ)) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ‖(𝓕 f).toLp q.conjExponent volume‖ ≤ ‖f.toLp q volume‖ := by
  rw [norm_toLp, norm_toLp, fourier_coe]
  exact ENNReal.toReal_mono (f.eLpNorm_lt_top q volume).ne
    (f.integrable.eLpNorm_fourier_le hq1 hq2)

/-- Dual Hausdorff–Young inequality on `𝓢(ℝ, ℂ)`: for `1 ≤ q ≤ 2`,
`‖f.toLp q.conjExponent volume‖ ≤ ‖(𝓕 f).toLp q volume‖`. -/
theorem norm_toLp_conjExponent_le_fourier (f : 𝓢(ℝ, ℂ)) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    ‖f.toLp q.conjExponent volume‖ ≤ ‖(𝓕 f).toLp q volume‖ := by
  rw [← norm_toLp_fourier_fourier f q.conjExponent]
  exact norm_fourier_toLp_conjExponent_le (𝓕 f) hq1 hq2

private lemma norm_toLp_nonneg (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) : 0 ≤ ‖f.toLp p volume‖ := by
  rw [norm_toLp]
  exact ENNReal.toReal_nonneg

private lemma ennreal_ofReal_conjExponent {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal p.conjExponent :=
  (Real.HolderConjugate.conjExponent hp).ennrealOfReal.conjExponent_eq

/-- Log-convexity interpolation of the `L^2` norm between conjugate exponents `q` and
`q.conjExponent` for `1 < q`. -/
theorem norm_toLp_two_le_rpow_mul_rpow_conj (f : 𝓢(ℝ, ℂ)) {q : ℝ} (hq1 : 1 < q) :
    ‖f.toLp 2 volume‖ ≤
      ‖f.toLp (ENNReal.ofReal q) volume‖ ^ (1 / 2 : ℝ) *
        ‖f.toLp (ENNReal.ofReal q.conjExponent) volume‖ ^ (1 / 2 : ℝ) := by
  have hconj : q.HolderConjugate q.conjExponent := Real.HolderConjugate.conjExponent hq1
  have hθ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hinv : (2 : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - 1 / 2) * (ENNReal.ofReal q)⁻¹ +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal q.conjExponent)⁻¹ := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_add, hconj.inv_add_inv_ennreal,
      mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  simpa only [h12] using
    MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq hθ hinv
      ((f.coeFn_toLp 2 volume).trans (f.coeFn_toLp (ENNReal.ofReal q) volume).symm)
      ((f.coeFn_toLp 2 volume).trans (f.coeFn_toLp (ENNReal.ofReal q.conjExponent) volume).symm)

/-- For `1 < q < 2`, `‖f‖_2 ≤ ‖f‖_q ^ (1/2) * ‖𝓕 f‖_q ^ (1/2)`. -/
theorem norm_toLp_two_le_rpow_mul_fourier (f : 𝓢(ℝ, ℂ)) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ‖f.toLp 2 volume‖ ≤
      ‖f.toLp (ENNReal.ofReal q) volume‖ ^ (1 / 2 : ℝ) *
        ‖(𝓕 f).toLp (ENNReal.ofReal q) volume‖ ^ (1 / 2 : ℝ) := by
  have hhy : ‖f.toLp (ENNReal.ofReal q.conjExponent) volume‖ ≤
      ‖(𝓕 f).toLp (ENNReal.ofReal q) volume‖ := by
    rw [← ennreal_ofReal_conjExponent hq1]
    exact norm_toLp_conjExponent_le_fourier f (ENNReal.one_le_ofReal.mpr hq1.le)
      (by simpa using ENNReal.ofReal_le_ofReal hq2.le)
  refine (norm_toLp_two_le_rpow_mul_rpow_conj f hq1).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_toLp_nonneg f _) hhy (by norm_num))
    (Real.rpow_nonneg (norm_toLp_nonneg f _) _)

/-- For `1 < q < 2` and any nonzero `f : 𝓢(ℝ, ℂ)`, `1 ≤ heisenbergRatio f (ENNReal.ofReal q)`. -/
theorem one_le_heisenbergRatio_of_one_lt_lt_two {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2)
    {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) :
    1 ≤ heisenbergRatio f (ENNReal.ofReal q) := by
  have h2 : ‖f.toLp 2 volume‖ ^ 2 ≤
      ‖f.toLp (ENNReal.ofReal q) volume‖ * ‖(𝓕 f).toLp (ENNReal.ofReal q) volume‖ := by
    have hsq : ‖f.toLp 2 volume‖ ^ 2 ≤
        (‖f.toLp (ENNReal.ofReal q) volume‖ ^ (1 / 2 : ℝ) *
          ‖(𝓕 f).toLp (ENNReal.ofReal q) volume‖ ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_toLp_nonneg f 2) (norm_toLp_two_le_rpow_mul_fourier f hq1 hq2) 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (norm_toLp_nonneg f _), ← Real.rpow_mul (norm_toLp_nonneg (𝓕 f) _)]
    norm_num
  have hden : 0 < ‖f.toLp 2 volume‖ ^ 2 := sq_pos_of_pos (norm_toLp_pos hf two_pos)
  rw [heisenbergRatio_eq_div]
  exact (one_le_div hden).mpr h2

private lemma tendsto_coe_Ioi_atTop : Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right b 1)⟩,
      fun _ hc ↦ (le_max_left b 1).trans hc⟩

/-- For `2 < q`, `heisenbergRatio · (ENNReal.ofReal q)` along the self-dual Gaussian family
`selfDualGaussian c` tends to `+∞` as `c → +∞`. -/
theorem tendsto_heisenbergRatio_selfDualGaussian_atTop {q : ℝ} (hq : 2 < q) :
    Tendsto
      (fun c : Set.Ioi (0 : ℝ) ↦ heisenbergRatio (selfDualGaussian c.2) (ENNReal.ofReal q))
      atTop atTop := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  have hexp : 0 < 1 - 2 / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hq
  set K : ℝ := (1 / q) ^ (1 / q) / 4
  have hK : 0 < K := by positivity
  have htend : Tendsto (fun c : Set.Ioi (0 : ℝ) ↦ K * (c : ℝ) ^ (1 - 2 / q)) atTop atTop :=
    ((tendsto_rpow_atTop hexp).const_mul_atTop hK).comp tendsto_coe_Ioi_atTop
  refine tendsto_atTop_mono (fun c ↦ ?_) htend
  refine le_trans ?_ (le_heisenbergRatio_selfDualGaussian_of_two_lt c.2 hq)
  have hc0 : 0 < (c : ℝ) := c.2
  have hden_pos : 0 < Real.sqrt 2 + 2 * (c : ℝ) / Real.sqrt ((c : ℝ) ^ 4 + 1) := by positivity
  have hden_le : Real.sqrt 2 + 2 * (c : ℝ) / Real.sqrt ((c : ℝ) ^ 4 + 1) ≤ 4 := by
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsq : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 4 + 1 := by
      nlinarith [sq_nonneg ((c : ℝ) ^ 2 - 1), sq_nonneg (c : ℝ)]
    have hdiv : (c : ℝ) / Real.sqrt ((c : ℝ) ^ 4 + 1) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.le_sqrt_of_sq_le hsq)
    rw [mul_div_assoc]
    linarith
  have hnum_nn : 0 ≤ (1 / q) ^ (1 / q) * (c : ℝ) ^ (1 - 2 / q) := by positivity
  calc
    K * (c : ℝ) ^ (1 - 2 / q) = (1 / q) ^ (1 / q) * (c : ℝ) ^ (1 - 2 / q) / 4 := by
      simp only [K]; ring
    _ ≤ (1 / q) ^ (1 / q) * (c : ℝ) ^ (1 - 2 / q) /
          (Real.sqrt 2 + 2 * (c : ℝ) / Real.sqrt ((c : ℝ) ^ 4 + 1)) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden_le

/-- For `2 < q`, the image of `heisenbergRatio · (ENNReal.ofReal q)` on `𝓢(ℝ, ℂ) \ {0}` is all
of `(0, ∞)`. -/
theorem image_heisenbergRatio_eq_Ioi_of_two_lt {q : ℝ} (hq : 2 < q) :
    (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f (ENNReal.ofReal q)) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ =
      Set.Ioi 0 := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  refine Set.Subset.antisymm (image_heisenbergRatio_subset_Ioi (ENNReal.ofReal_pos.mpr hq0)) ?_
  intro y hy0
  set C : ℝ := Real.sqrt 2 * (1 / q) ^ (1 / q)
  have hC : 0 < C := by positivity
  set x : ℝ := min (y / 2) (C / 2)
  have hx_mem : x ∈ Set.Ioo 0 C := by
    refine ⟨lt_min (half_pos hy0) (half_pos hC), ?_⟩
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hC)
  have hx_in : x ∈ (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f (ENNReal.ofReal q)) ''
      ({0} : Set 𝓢(ℝ, ℂ))ᶜ :=
    Ioo_subset_image_heisenbergRatio_of_two_lt hq hx_mem
  obtain ⟨c, hc, hcz⟩ := exists_heisenbergRatio_selfDualGaussian_gt hq y
  have hz_in : heisenbergRatio (selfDualGaussian hc) (ENNReal.ofReal q) ∈
      (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f (ENNReal.ofReal q)) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ :=
    ⟨selfDualGaussian hc, selfDualGaussian_ne_zero hc, rfl⟩
  have hord :=
    ordConnected_image_heisenbergRatio (ENNReal.one_le_ofReal.mpr (by linarith : (1 : ℝ) ≤ q))
  have hxy : x ≤ y := (min_le_left _ _).trans (half_lt_self hy0).le
  exact hord.out hx_in hz_in ⟨hxy, hcz.le⟩

/-- For `1 < q < 2`, the image of `heisenbergRatio · (ENNReal.ofReal q)` on `𝓢(ℝ, ℂ) \ {0}` is an
infinite interval contained in `[1, ∞)`. -/
theorem image_heisenbergRatio_of_one_lt_lt_two {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    let S := (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f (ENNReal.ofReal q)) ''
      ({0} : Set 𝓢(ℝ, ℂ))ᶜ
    S ⊆ Set.Ici 1 ∧ Set.OrdConnected S ∧ S.Infinite := by
  dsimp only
  refine ⟨?_, ordConnected_image_heisenbergRatio (ENNReal.one_le_ofReal.mpr hq1.le), ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact one_le_heisenbergRatio_of_one_lt_lt_two hq1 hq2 hf
  · exact (Set.Ioi_infinite _).mono (Ioi_subset_image_heisenbergRatio_of_one_lt_lt_two hq1 hq2)

private lemma interp_two_one_sub {q p : ℝ} (hq0 : 0 < q) (hp2 : p < 2) (hqp : q < p) :
    1 - (1 / q - 1 / p) / (1 / q - 1 / 2) = (1 / p - 1 / 2) / (1 / q - 1 / 2) := by
  have hq2 : q < 2 := lt_trans hqp hp2
  have h2q : (2 - q : ℝ) ≠ 0 := by linarith
  field_simp [hq0.ne', (lt_trans hq0 hqp).ne', h2q]
  ring

/-- Log-convexity interpolation of `‖f‖_p` between `‖f‖_q` and `‖f‖_2` when `1 < q < p < 2`. -/
theorem norm_toLp_le_interp_two (f : 𝓢(ℝ, ℂ)) {q p : ℝ} (hq1 : 1 < q) (hqp : q < p)
    (hp2 : p < 2) :
    ‖f.toLp (ENNReal.ofReal p) volume‖ ≤
      ‖f.toLp (ENNReal.ofReal q) volume‖ ^ ((1 / p - 1 / 2) / (1 / q - 1 / 2)) *
        ‖f.toLp 2 volume‖ ^ ((1 / q - 1 / p) / (1 / q - 1 / 2)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p2 : 0 < 1 / p - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hp2)
  have h1qp : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqp)
  have h1q2 : 0 < 1 / q - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 (lt_trans hqp hp2))
  set θ : ℝ := (1 / q - 1 / p) / (1 / q - 1 / 2)
  have h1sub : 1 - θ = (1 / p - 1 / 2) / (1 / q - 1 / 2) := interp_two_one_sub hq0 hp2 hqp
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg h1qp.le h1q2.le, ?_⟩
    rw [← sub_nonneg, h1sub]
    exact div_nonneg h1p2.le h1q2.le
  have h2q : (2 - q : ℝ) ≠ 0 := by linarith [lt_trans hqp hp2]
  have hinv : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * (ENNReal.ofReal q)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2), ← ENNReal.ofReal_mul hθ.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ.2) (inv_nonneg.mpr hq0.le))
        (mul_nonneg hθ.1 (by norm_num))]
    congr 1
    rw [h1sub]
    dsimp only [θ]
    field_simp [hq0.ne', hp0.ne', h2q]
    ring
  rw [← h1sub]
  exact MeasureTheory.Lp.norm_le_norm_rpow_mul_norm_rpow_of_ae_eq hθ hinv
    ((f.coeFn_toLp (ENNReal.ofReal p) volume).trans (f.coeFn_toLp (ENNReal.ofReal q) volume).symm)
    ((f.coeFn_toLp (ENNReal.ofReal p) volume).trans (f.coeFn_toLp 2 volume).symm)

/-- Comparison `F_q(f) ^ ((1/q - 1/p)/(1/q - 1/2)) ≤ F_{q,p}(f)` for `1 < q < p < 2` and
nonzero `f : 𝓢(ℝ, ℂ)`. -/
theorem heisenbergRatio_rpow_le_heisenbergLpRatio {q p : ℝ} (hq1 : 1 < q) (hqp : q < p)
    (hp2 : p < 2) {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) :
    heisenbergRatio f (ENNReal.ofReal q) ^ ((1 / q - 1 / p) / (1 / q - 1 / 2)) ≤
      heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hp0 : 0 < p := lt_trans hq0 hqp
  set θ : ℝ := (1 / q - 1 / p) / (1 / q - 1 / 2)
  have h1sub : 1 - θ = (1 / p - 1 / 2) / (1 / q - 1 / 2) := interp_two_one_sub hq0 hp2 hqp
  have hf_interp := norm_toLp_le_interp_two f hq1 hqp hp2
  have hFf_interp := norm_toLp_le_interp_two (𝓕 f) hq1 hqp hp2
  rw [← h1sub] at hf_interp hFf_interp
  set a : ℝ := ‖f.toLp (ENNReal.ofReal q) volume‖
  set b : ℝ := ‖(𝓕 f).toLp (ENNReal.ofReal q) volume‖
  set c : ℝ := ‖f.toLp 2 volume‖
  set d : ℝ := ‖(𝓕 f).toLp 2 volume‖
  set u : ℝ := ‖f.toLp (ENNReal.ofReal p) volume‖
  set v : ℝ := ‖(𝓕 f).toLp (ENNReal.ofReal p) volume‖
  have ha_pos : 0 < a := norm_toLp_pos hf (ENNReal.ofReal_pos.mpr hq0)
  have hb_pos : 0 < b := norm_fourier_toLp_pos hf (ENNReal.ofReal_pos.mpr hq0)
  have hc_pos : 0 < c := norm_toLp_pos hf two_pos
  have hd_pos : 0 < d := norm_fourier_toLp_pos hf two_pos
  have hu_pos : 0 < u := norm_toLp_pos hf (ENNReal.ofReal_pos.mpr hp0)
  have hv_pos : 0 < v := norm_fourier_toLp_pos hf (ENNReal.ofReal_pos.mpr hp0)
  have huv_le : u * v ≤ (a * b) ^ (1 - θ) * (c * d) ^ θ := by
    calc
      u * v ≤ (a ^ (1 - θ) * c ^ θ) * (b ^ (1 - θ) * d ^ θ) :=
        mul_le_mul hf_interp hFf_interp (by positivity) (by positivity)
      _ = (a ^ (1 - θ) * b ^ (1 - θ)) * (c ^ θ * d ^ θ) := by ring
      _ = (a * b) ^ (1 - θ) * (c * d) ^ θ := by
        rw [Real.mul_rpow ha_pos.le hb_pos.le, Real.mul_rpow hc_pos.le hd_pos.le]
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hcd_pos : 0 < c * d := mul_pos hc_pos hd_pos
  have hmul_le : (a * b) ^ θ * (u * v) ≤ (a * b) * (c * d) ^ θ := by
    calc
      (a * b) ^ θ * (u * v) ≤ (a * b) ^ θ * ((a * b) ^ (1 - θ) * (c * d) ^ θ) :=
        mul_le_mul_of_nonneg_left huv_le (by positivity)
      _ = ((a * b) ^ θ * (a * b) ^ (1 - θ)) * (c * d) ^ θ := by ring
      _ = (a * b) ^ (θ + (1 - θ)) * (c * d) ^ θ := by rw [← Real.rpow_add hab_pos]
      _ = (a * b) * (c * d) ^ θ := by norm_num
  rw [heisenbergRatio_def, heisenbergLpRatio_def, heisenbergLpRatio_def]
  change (a * b / (c * d)) ^ θ ≤ a * b / (u * v)
  rw [Real.div_rpow hab_pos.le hcd_pos.le]
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hcd_pos _) (mul_pos hu_pos hv_pos)).mpr hmul_le

/-- For `1 < q < p < 2` and any nonzero `f : 𝓢(ℝ, ℂ)`,
`1 ≤ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)`. -/
theorem one_le_heisenbergLpRatio_of_lt_two {q p : ℝ} (hq1 : 1 < q) (hqp : q < p) (hp2 : p < 2)
    {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) :
    1 ≤ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq2 : q < 2 := lt_trans hqp hp2
  have h1qp : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hqp)
  have h1q2 : 0 < 1 / q - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt hq0 hq2)
  have hFq : 1 ≤ heisenbergRatio f (ENNReal.ofReal q) :=
    one_le_heisenbergRatio_of_one_lt_lt_two hq1 hq2 hf
  have hrpow : 1 ≤ heisenbergRatio f (ENNReal.ofReal q) ^ ((1 / q - 1 / p) / (1 / q - 1 / 2)) :=
    Real.one_le_rpow hFq (div_nonneg h1qp.le h1q2.le)
  exact hrpow.trans (heisenbergRatio_rpow_le_heisenbergLpRatio hq1 hqp hp2 hf)

/-- For `2 ≤ p` and nonzero `f : 𝓢(ℝ, ℂ)`,
`heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p.conjExponent) ≤`
`heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)`. -/
theorem heisenbergLpRatio_conjExponent_le {q p : ℝ} (hp2 : 2 ≤ p) {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) :
    heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p.conjExponent) ≤
      heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p) := by
  have hp1 : 1 < p := lt_of_lt_of_le one_lt_two hp2
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hconj : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp1
  have hp'1 : 1 < p.conjExponent := hconj.symm.lt
  have hp'2 : p.conjExponent ≤ 2 := by
    rw [Real.conjExponent]
    rw [div_le_iff₀ (sub_pos.mpr hp1)]
    linarith
  have hhy1 : ‖(𝓕 f).toLp (ENNReal.ofReal p) volume‖ ≤
      ‖f.toLp (ENNReal.ofReal p.conjExponent) volume‖ := by
    have heq : (ENNReal.ofReal p.conjExponent).conjExponent = ENNReal.ofReal p :=
      hconj.symm.ennrealOfReal.conjExponent_eq
    rw [← heq]
    exact norm_fourier_toLp_conjExponent_le f (ENNReal.one_le_ofReal.mpr hp'1.le)
      (by simpa using ENNReal.ofReal_le_ofReal hp'2)
  have hhy2 : ‖f.toLp (ENNReal.ofReal p) volume‖ ≤
      ‖(𝓕 f).toLp (ENNReal.ofReal p.conjExponent) volume‖ := by
    have heq : (ENNReal.ofReal p.conjExponent).conjExponent = ENNReal.ofReal p :=
      hconj.symm.ennrealOfReal.conjExponent_eq
    rw [← heq]
    exact norm_toLp_conjExponent_le_fourier f (ENNReal.one_le_ofReal.mpr hp'1.le)
      (by simpa using ENNReal.ofReal_le_ofReal hp'2)
  have hden_le :
      ‖f.toLp (ENNReal.ofReal p) volume‖ * ‖(𝓕 f).toLp (ENNReal.ofReal p) volume‖ ≤
        ‖f.toLp (ENNReal.ofReal p.conjExponent) volume‖ *
          ‖(𝓕 f).toLp (ENNReal.ofReal p.conjExponent) volume‖ := by
    calc
      ‖f.toLp (ENNReal.ofReal p) volume‖ * ‖(𝓕 f).toLp (ENNReal.ofReal p) volume‖ ≤
          ‖(𝓕 f).toLp (ENNReal.ofReal p.conjExponent) volume‖ *
            ‖f.toLp (ENNReal.ofReal p.conjExponent) volume‖ :=
        mul_le_mul hhy2 hhy1 (norm_toLp_nonneg (𝓕 f) _) (norm_toLp_nonneg (𝓕 f) _)
      _ = ‖f.toLp (ENNReal.ofReal p.conjExponent) volume‖ *
            ‖(𝓕 f).toLp (ENNReal.ofReal p.conjExponent) volume‖ := mul_comm _ _
  have hden_pos :
      0 < ‖f.toLp (ENNReal.ofReal p) volume‖ * ‖(𝓕 f).toLp (ENNReal.ofReal p) volume‖ :=
    mul_pos (norm_toLp_pos hf (ENNReal.ofReal_pos.mpr hp0))
      (norm_fourier_toLp_pos hf (ENNReal.ofReal_pos.mpr hp0))
  rw [heisenbergLpRatio_def, heisenbergLpRatio_def]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (norm_toLp_nonneg f _) (norm_toLp_nonneg (𝓕 f) _)) hden_pos hden_le

/-- Boundary witness at `q = 3 / 2, p = 2` showing that `1 < q < p`, `q < 2 ≤ p`, and
`1 ≤ 1 / p + 1 / q` do not imply `p.conjExponent < 2`. -/
theorem conjExponent_two_erratum_counterexample :
    let q : ℝ := 3 / 2
    let p : ℝ := 2
    1 < q ∧ q < p ∧ q < 2 ∧ 2 ≤ p ∧ 1 ≤ 1 / p + 1 / q ∧ ¬ p.conjExponent < 2 := by
  norm_num [Real.conjExponent]

/-- Boundary witness at `q = 3 / 2, p = 3` showing that `1 < q < p`, `q < 2 ≤ p`, and
`1 ≤ 1 / p + 1 / q` do not imply `q < p.conjExponent`. -/
theorem conjExponent_three_erratum_counterexample :
    let q : ℝ := 3 / 2
    let p : ℝ := 3
    1 < q ∧ q < p ∧ q < 2 ∧ 2 ≤ p ∧ 1 ≤ 1 / p + 1 / q ∧ ¬ q < p.conjExponent := by
  norm_num [Real.conjExponent]

/-- For `1 < q < p` with `1 ≤ 1 / p + 1 / q` and any nonzero `f : 𝓢(ℝ, ℂ)`,
`1 ≤ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)`. -/
theorem one_le_heisenbergLpRatio_of_le_inv_add {q p : ℝ} (hq1 : 1 < q) (hqp : q < p)
    (hsum : 1 ≤ 1 / p + 1 / q) {f : 𝓢(ℝ, ℂ)} (hf : f ≠ 0) :
    1 ≤ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hq2 : q < 2 := by
    have h1pq : 1 / p < 1 / q := one_div_lt_one_div_of_lt hq0 hqp
    have h12q : 1 / 2 < 1 / q := by linarith
    exact (one_div_lt_one_div two_pos hq0).mp h12q
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact one_le_heisenbergLpRatio_of_lt_two hq1 hqp hp2 hf
  · simpa only [← heisenbergRatio_def, ENNReal.ofReal_ofNat] using
      one_le_heisenbergRatio_of_one_lt_lt_two hq1 hq2 hf
  · refine le_trans ?_ (heisenbergLpRatio_conjExponent_le hp2.le hf)
    have hconj : p.HolderConjugate p.conjExponent :=
      Real.HolderConjugate.conjExponent (lt_trans one_lt_two hp2)
    have hp'0 : 0 < p.conjExponent := hconj.symm.pos
    have hp'2 : p.conjExponent < 2 := by
      rw [Real.conjExponent, div_lt_iff₀ (sub_pos.mpr (lt_trans one_lt_two hp2))]
      linarith
    have hqp' : q ≤ p.conjExponent := by
      have h1_eq : 1 / p + 1 / p.conjExponent = 1 := by simpa using hconj.one_div_add_one_div
      have h1le : 1 / p.conjExponent ≤ 1 / q := by linarith
      exact (one_div_le_one_div hp'0 hq0).mp h1le
    rcases eq_or_lt_of_le hqp' with rfl | hlt
    · rw [heisenbergLpRatio_self hf (ENNReal.ofReal_pos.mpr hq0)]
    · exact one_le_heisenbergLpRatio_of_lt_two hq1 hlt hp'2 hf

private lemma tendsto_mul_rpow_Ioi_nhds_zero {C α : ℝ} (hα : α < 0) :
    Tendsto (fun c : Set.Ioi (0 : ℝ) ↦ C * (c : ℝ) ^ α) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(-α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (neg_pos.mpr hα)
  have hC0 : Tendsto (fun x : ℝ ↦ C * x ^ α) atTop (nhds 0) := by
    simpa [neg_neg, mul_zero] using h0.const_mul C
  exact hC0.comp tendsto_coe_Ioi_atTop

/-- When `1 < q < p` and `1 / p + 1 / q < 1`, `heisenbergLpRatio` along the self-dual Gaussian
family `selfDualGaussian c` tends to `0` as `c → +∞`. -/
theorem tendsto_heisenbergLpRatio_selfDualGaussian_atTop_nhds_zero {q p : ℝ} (hq : 1 < q)
    (hqp : q < p) (hsum : 1 / p + 1 / q < 1) :
    Tendsto
      (fun c : Set.Ioi (0 : ℝ) ↦
        heisenbergLpRatio (selfDualGaussian c.2) (ENNReal.ofReal q) (ENNReal.ofReal p))
      atTop (nhds 0) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hnonneg : ∀ c : Set.Ioi (0 : ℝ),
      0 ≤ heisenbergLpRatio (selfDualGaussian c.2) (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    fun c ↦ (heisenbergLpRatio_pos (selfDualGaussian_ne_zero c.2)
      (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_pos.mpr hp0)).le
  rcases le_or_gt q 2 with hq2 | hq2
  · have hp2 : 2 < p := by
      have h1q : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
      have h1p : 1 / p < 1 / 2 := by linarith
      exact (one_div_lt_one_div hp0 two_pos).mp h1p
    obtain ⟨C, -, hbd⟩ := heisenbergLpRatio_selfDualGaussian_le_of_le_two hq hq2 hp2
    have htend : Tendsto (fun c : Set.Ioi (0 : ℝ) ↦ C * (c : ℝ) ^ (2 * (1 / q + 1 / p - 1)))
        atTop (nhds 0) :=
      tendsto_mul_rpow_Ioi_nhds_zero (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))] with c hc
    exact hbd hc
  · obtain ⟨C, -, hbd⟩ := heisenbergLpRatio_selfDualGaussian_le_of_two_lt hq2 hqp
    have hα : 2 * (1 / p - 1 / q) < 0 := by
      have h1 : 1 / p < 1 / q := one_div_lt_one_div_of_lt hq0 hqp
      linarith
    have htend : Tendsto (fun c : Set.Ioi (0 : ℝ) ↦ C * (c : ℝ) ^ (2 * (1 / p - 1 / q)))
        atTop (nhds 0) :=
      tendsto_mul_rpow_Ioi_nhds_zero hα
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))] with c hc
    exact hbd hc

/-- When `1 < q < p` and `1 ≤ 1 / p + 1 / q`, the image of
`heisenbergLpRatio · (ENNReal.ofReal q) (ENNReal.ofReal p)` on `𝓢(ℝ, ℂ) \ {0}` is an infinite
interval contained in `[1, ∞)`. -/
theorem image_heisenbergLpRatio_of_one_le_inv_add {q p : ℝ} (hq1 : 1 < q) (hqp : q < p)
    (hsum : 1 ≤ 1 / p + 1 / q) :
    let S := (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)) ''
      ({0} : Set 𝓢(ℝ, ℂ))ᶜ
    Set.OrdConnected S ∧ S.Infinite ∧ S ⊆ Set.Ici 1 := by
  dsimp only
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hp1 : 1 ≤ p := (lt_trans hq1 hqp).le
  refine ⟨ordConnected_image_heisenbergLpRatio (ENNReal.one_le_ofReal.mpr hq1.le)
    (ENNReal.one_le_ofReal.mpr hp1), ?_, ?_⟩
  · exact (Set.Ioi_infinite _).mono (Ioi_subset_image_heisenbergLpRatio_chirp hq0 hqp)
  · rintro _ ⟨f, hf, rfl⟩
    exact one_le_heisenbergLpRatio_of_le_inv_add hq1 hqp hsum hf

/-- When `1 < q < p` and `1 / p + 1 / q < 1`, the image of
`heisenbergLpRatio · (ENNReal.ofReal q) (ENNReal.ofReal p)` on `𝓢(ℝ, ℂ) \ {0}` is all of
`(0, ∞)`. -/
theorem image_heisenbergLpRatio_eq_Ioi_of_inv_add_lt_one {q p : ℝ} (hq1 : 1 < q) (hqp : q < p)
    (hsum : 1 / p + 1 / q < 1) :
    (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)) ''
      ({0} : Set 𝓢(ℝ, ℂ))ᶜ = Set.Ioi 0 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hp0 : 0 < p := lt_trans hq0 hqp
  refine Set.Subset.antisymm
    (image_heisenbergLpRatio_subset_Ioi (ENNReal.ofReal_pos.mpr hq0) (ENNReal.ofReal_pos.mpr hp0))
    ?_
  intro y hy0
  set C : ℝ := (1 / q) ^ (1 / q) / (1 / p) ^ (1 / p)
  set z : ℝ := max y (C + 1)
  have hz_mem : z ∈ Set.Ioi C := lt_of_lt_of_le (lt_add_one C) (le_max_right y (C + 1))
  have hz_in : z ∈ (fun f : 𝓢(ℝ, ℂ) ↦
      heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ :=
    Ioi_subset_image_heisenbergLpRatio_chirp hq0 hqp hz_mem
  obtain ⟨c, hc, hcx⟩ := exists_heisenbergLpRatio_selfDualGaussian_lt hq1 hqp hsum hy0
  have hx_in : heisenbergLpRatio (selfDualGaussian hc) (ENNReal.ofReal q) (ENNReal.ofReal p) ∈
      (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)) ''
        ({0} : Set 𝓢(ℝ, ℂ))ᶜ :=
    ⟨selfDualGaussian hc, selfDualGaussian_ne_zero hc, rfl⟩
  have hord := ordConnected_image_heisenbergLpRatio (ENNReal.one_le_ofReal.mpr hq1.le)
    (ENNReal.one_le_ofReal.mpr (lt_trans hq1 hqp).le)
  exact hord.out hx_in hz_in ⟨hcx.le, le_max_left y (C + 1)⟩

end Papers.arxiv_2304_13450
