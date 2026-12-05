module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanaa Zitane, Delfim F. M. Torres, "Finite
   time stability of tempered fractional systems with time delays", arXiv:2311.06608,
   https://arxiv.org/abs/2311.06608, DOI: https://doi.org/10.1016/j.chaos.2023.114265. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Tempered
public import TauCeti.Analysis.Matrix.SingularValues

/-!
# Preliminaries on Tempered Fractional Operators, Integral Inequalities, and Matrix Norms

Develops the operator, integral-inequality, and matrix-norm foundations for H. Zitane and
D. F. M. Torres, *Finite time stability of tempered fractional systems with time delays*
(`arXiv:2311.06608v1`).

Section 2 of the paper recalls the left-sided tempered Riemann–Liouville fractional integral, the
Caputo tempered fractional derivative, the tempered fractional Gronwall inequality with its
one-parameter Mittag–Leffler bound, Hölder's inequality for conjugate $L^p$ exponents, and a
discrete power-sum Jensen inequality. Sections 3 and 4 analyze finite-time stability on
$\mathbb{R}^n$ equipped with the vector maximum norm while denoting by $\lambda_{\max}(A)$ and
$\lambda_{\max}(B)$ the largest singular values of the system matrices $A$ and $B$. This module
provides the continuous-trajectory tempered Gronwall specialization, measure-space and open-interval
Hölder inequalities, the sharp discrete power-sum Jensen inequality for $p \ge 1$ together with a
counterexample on $0 \le p < 1$, and both the Euclidean operator-norm characterization of the
largest singular value and the maximum-norm operator infrastructure (row-sum formula, rank-one
constant-first-row family, and the explicit $2 \times 2$ Example 1 matrix witnessing that largest
singular value does not bound maximum-norm matrix-vector products).

## Main declarations

- `Papers.arxiv_2311_06608.tempered_gronwall_mittagLeffler_of_continuousOn`: Mittag–Leffler bound
  for a
  nonnegative continuous function on $[0, t_f]$ satisfying the tempered fractional Volterra
  integral inequality with nonnegative nondecreasing forcing and weight.
- `Papers.arxiv_2311_06608.integrable_mul_of_integrable_abs_rpow`,
  `Papers.arxiv_2311_06608.integral_abs_mul_le_rpow_integral_mul_rpow_integral`,
  `Papers.arxiv_2311_06608.integrableOn_Ioo_mul_of_integrableOn_rpow`,
  `Papers.arxiv_2311_06608.setIntegral_Ioo_mul_le_rpow_mul_rpow`: Hölder integrability and
  integral bounds on
  general measure spaces and on open intervals $(0, t)$.
- `Papers.arxiv_2311_06608.rpow_sum_le_nat_rpow_mul_sum_rpow`,
  `Papers.arxiv_2311_06608.rpow_add_three_le`,
  `Papers.arxiv_2311_06608.exists_not_rpow_sum_le_nat_rpow_mul_sum_rpow_of_nonneg`: discrete
  power-sum Jensen
  inequality $\left(\sum_{k=1}^n m_k\right)^p \le n^{p - 1} \sum_{k=1}^n m_k^p$ for $p \ge 1$, its
  three-term specialization, and a counterexample in the range $0 \le p < 1$.
- `Papers.arxiv_2311_06608.euclideanMatrixCLM`,
  `Papers.arxiv_2311_06608.norm_euclideanMatrixCLM_eq_singularValues_zero`: continuous linear
  operator on
  `EuclideanSpace ℝ (Fin n)` associated to an $n \times n$ real matrix and identification of its
  operator norm with its largest singular value `(Matrix.toEuclideanLin A).singularValues 0`.
- `Papers.arxiv_2311_06608.maxNormMatrixCLM`,
  `Papers.arxiv_2311_06608.norm_maxNormMatrixCLM_le_of_row_sum_le`,
  `Papers.arxiv_2311_06608.norm_maxNormMatrixCLM_eq_ciSup_row_sum`: continuous linear operator on
  `Fin n → ℝ` (equipped with the maximum norm) and its $\ell^\infty$ row-sum operator norm formula.
- `Papers.arxiv_2311_06608.firstRowConstMatrix`,
  `Papers.arxiv_2311_06608.singularValues_zero_firstRowConstMatrix`,
  `Papers.arxiv_2311_06608.mulVec_firstRowConstMatrix_ones`,
  `Papers.arxiv_2311_06608.singularValues_zero_matrix_three_neg_four`,
  `Papers.arxiv_2311_06608.exists_maxNorm_mulVec_gt_singularValues_zero_mul_norm`: largest
  singular value and
  constant-vector action of the constant-first-row matrix family, and the explicit $2 \times 2$
  matrix $B = \begin{pmatrix} 3 & -4 \\ 0 & 0 \end{pmatrix}$ with $y = (1, -1)^\top$ where
  $\sigma_0(B)\,\|y\|_\infty = 5 < 7 = \|B y\|_\infty$.

## Source correspondence

* `Zitane_Torres-rv3.tex` (`arXiv:2311.06608v1`):
  - Section 2, Definition 1 (lines 196–210, tempered fractional integral):
    `MeasureTheory.temperedRLIntegral`, `MeasureTheory.TemperedRLIntegrable`.
  - Section 2, Definition 2 (`\label{GPF}`, lines 212–225, Caputo tempered fractional derivative and
    first-order tempered differential operator with normalized factor $d = 1$ from Remark 1, lines
    227–235): `MeasureTheory.temperedFirstDeriv`, `MeasureTheory.temperedCaputoDeriv`.
  - Section 2, Remark 2 (lines 237–240, reduction to the left Caputo fractional derivative at
    $\rho = 0$): `MeasureTheory.temperedCaputoDeriv_zero_rho`.
  - Section 2, Lemma 1 (`\label{Gronwall}` and `\label{GrenwalMittga}`, lines 245–276, tempered
    Gronwall inequality and Mittag–Leffler bound, generalized to $\rho \ge 0$ without requiring a
    separate uniform upper-bound constant on $h$):
    `MeasureTheory.ae_tempered_fractional_gronwall_Ico`,
    `MeasureTheory.ae_tempered_fractional_gronwall_Ici`,
    `MeasureTheory.tempered_fractional_gronwall_Icc_of_intervalIntegrable`,
    `MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Icc`,
    `MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Ico`,
    `MeasureTheory.tempered_fractional_gronwall_mittagLeffler_Ici`,
    `Papers.arxiv_2311_06608.tempered_gronwall_mittagLeffler_of_continuousOn`.
  - Section 2, Lemma 2 (`\label{Holder}`, lines 281–298, Hölder's inequality):
    `Papers.arxiv_2311_06608.integrable_mul_of_integrable_abs_rpow`,
    `Papers.arxiv_2311_06608.integral_abs_mul_le_rpow_integral_mul_rpow_integral`,
    `Papers.arxiv_2311_06608.integrableOn_Ioo_mul_of_integrableOn_rpow`,
    `Papers.arxiv_2311_06608.setIntegral_Ioo_mul_le_rpow_mul_rpow`.
  - Section 2, Lemma 3 (`\label{Jensen}`, lines 300–308, discrete power-sum Jensen inequality):
    `Papers.arxiv_2311_06608.rpow_sum_le_nat_rpow_mul_sum_rpow`,
    `Papers.arxiv_2311_06608.rpow_add_three_le`,
    `Papers.arxiv_2311_06608.exists_not_rpow_sum_le_nat_rpow_mul_sum_rpow_of_nonneg`.
  - Sections 3 and 4 (lines 339–345, 457–459, 473–478, 848–859, vector maximum norm vs. matrix
    largest singular value): `Papers.arxiv_2311_06608.euclideanMatrixCLM`,
    `Papers.arxiv_2311_06608.norm_euclideanMatrixCLM_eq_singularValues_zero`,
    `Papers.arxiv_2311_06608.maxNormMatrixCLM`,
    `Papers.arxiv_2311_06608.norm_maxNormMatrixCLM_le_of_row_sum_le`,
    `Papers.arxiv_2311_06608.norm_maxNormMatrixCLM_eq_ciSup_row_sum`,
    `Papers.arxiv_2311_06608.firstRowConstMatrix`,
    `Papers.arxiv_2311_06608.singularValues_zero_firstRowConstMatrix`,
    `Papers.arxiv_2311_06608.mulVec_firstRowConstMatrix_ones`,
    `Papers.arxiv_2311_06608.singularValues_zero_matrix_three_neg_four`,
    `Papers.arxiv_2311_06608.exists_maxNorm_mulVec_gt_singularValues_zero_mul_norm`.

## Formalization Notes

* **Section 2, Lemma 3 (`\label{Jensen}`, lines 300–308)**: The compiled statement writes $p \ge 0$
  for $\left(\sum_{k=1}^n m_k\right)^p \le n^{p - 1} \sum_{k=1}^n m_k^p$. On $0 \le p < 1$ the map
  $x \mapsto x^p$ is concave rather than convex on $[0, \infty)$, reversing the inequality for
  non-identical summands;
  `Papers.arxiv_2311_06608.exists_not_rpow_sum_le_nat_rpow_mul_sum_rpow_of_nonneg`
  exhibits $n = 2$, $m = (9, 1)$, $p = 1 / 2$, where $2^{-1/2}(3 + 1) = \sqrt{8} < \sqrt{10}$. The
  sharp condition $p \ge 1$ (which holds in Section 3 where $p = q = 1 + 1 / \alpha > 2$) is proved
  in `Papers.arxiv_2311_06608.rpow_sum_le_nat_rpow_mul_sum_rpow`.
* **Sections 3 and 4 (lines 341–344, 457–459, 473–478, 848–859)**: Section 3 fixes $\|\cdot\|$ on
  $\mathbb{R}^n$ to be the maximum norm while defining $\lambda_{\max}(A)$ and $\lambda_{\max}(B)$
  as the largest singular values, and line 475 bounds $\|B y(s - \tau)\|$ by
  $\lambda_{\max}(B)\,\|y(s - \tau)\|$. Largest singular value equals the Euclidean ($\ell^2$)
  operator norm (`Papers.arxiv_2311_06608.norm_euclideanMatrixCLM_eq_singularValues_zero`),
  whereas the
  induced maximum-norm ($\ell^\infty$) operator norm is the maximum absolute row sum
  (`Papers.arxiv_2311_06608.norm_maxNormMatrixCLM_eq_ciSup_row_sum`). For the matrix
  $B = \begin{pmatrix} 3 & -4 \\ 0 & 0 \end{pmatrix}$ of Example 1 and $y = (1, -1)^\top$,
  `Papers.arxiv_2311_06608.exists_maxNorm_mulVec_gt_singularValues_zero_mul_norm` shows
  $\sigma_0(B) = 5$, $\|y\|_\infty = 1$, and $\|B y\|_\infty = 7 > 5$.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2311_06608

/-! ### 1. Continuous-Trajectory Tempered Gronwall Specialization -/

/-- **Mittag–Leffler tempered fractional Gronwall bound for continuous trajectories on $[0, t_f]$**:
for $\alpha > 0$, $\rho \ge 0$, $g$ continuous on $[0, t_f]$ and nonnegative on $(0, t_f]$ with
$g(0) \le f(0)$, and $f, h$ nonnegative and nondecreasing on $[0, t_f]$, the tempered Volterra
integral inequality on $(0, t_f]$ implies
$g(t) \le f(t)\,E_\alpha(h(t)\,\Gamma(\alpha)\,t^\alpha)$ for every $t \in [0, t_f]$. -/
theorem tempered_gronwall_mittagLeffler_of_continuousOn {α ρ tf : ℝ} {f g h : ℝ → ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ)
    (hg_cont : ContinuousOn g (Icc 0 tf)) (hg_nn : ∀ s ∈ Ioc 0 tf, 0 ≤ g s)
    (hf_nn : ∀ s ∈ Icc 0 tf, 0 ≤ f s) (hf_mono : MonotoneOn f (Icc 0 tf))
    (hh_nn : ∀ s ∈ Icc 0 tf, 0 ≤ h s) (hh_mono : MonotoneOn h (Icc 0 tf))
    (h0 : g 0 ≤ f 0)
    (hstep : ∀ r ∈ Ioc 0 tf,
      g r ≤ f r + h r *
        ∫ s in (0 : ℝ)..r, Real.exp (-ρ * (r - s)) * (r - s) ^ (α - 1) * g s) :
    ∀ t ∈ Icc 0 tf, g t ≤ f t * Real.mittagLefflerOne α (h t * Real.Gamma α * t ^ α) :=
  fun _ ht ↦
    tempered_fractional_gronwall_mittagLeffler_Icc hα hρ hg_nn
      (hg_cont.intervalIntegrable_of_Icc (ht.1.trans ht.2))
      hf_nn hf_mono hh_nn hh_mono h0 hstep ht

/-! ### 2. Hölder's Inequality on Measure Spaces and Open Intervals -/

section Holder

/-- Integrability part of Hölder's inequality for conjugate real exponents $g, q > 1$ satisfying
$1 / g + 1 / q = 1$: if $|h|^g$ and $|k|^q$ are integrable on $(\alpha, \mu)$ for a.e. strongly
measurable $h, k : \alpha \to \mathbb{R}$, then $r \mapsto h(r)\,k(r)$ is integrable with respect to
$\mu$. -/
theorem integrable_mul_of_integrable_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g q : ℝ} {h k : α → ℝ}
    (hg : 1 < g) (hq : 1 < q) (hgq : 1 / g + 1 / q = 1)
    (hh_meas : AEStronglyMeasurable h μ) (hk_meas : AEStronglyMeasurable k μ)
    (hh : Integrable (fun r ↦ |h r| ^ g) μ) (hk : Integrable (fun r ↦ |k r| ^ q) μ) :
    Integrable (fun r ↦ h r * k r) μ := by
  have hgq_conj : g.HolderConjugate q :=
    ⟨by simpa only [one_div, inv_one] using hgq, zero_lt_one.trans hg, zero_lt_one.trans hq⟩
  refine ((hh.div_const g).add (hk.div_const q)).mono' (hh_meas.mul hk_meas)
    (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact Real.young_inequality_of_nonneg (abs_nonneg (h r)) (abs_nonneg (k r)) hgq_conj

/-- Norm-bound part of Hölder's inequality for conjugate real exponents $g, q > 1$ satisfying
$1 / g + 1 / q = 1$: if $|h|^g$ and $|k|^q$ are integrable on $(\alpha, \mu)$ for a.e. strongly
measurable $h, k : \alpha \to \mathbb{R}$, then
$\int |h(r)\,k(r)|\,\mathrm{d}\mu(r) \le
\left(\int |h(r)|^g\,\mathrm{d}\mu(r)\right)^{1 / g}
\left(\int |k(r)|^q\,\mathrm{d}\mu(r)\right)^{1 / q}$. -/
theorem integral_abs_mul_le_rpow_integral_mul_rpow_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g q : ℝ} {h k : α → ℝ}
    (hg : 1 < g) (hq : 1 < q) (hgq : 1 / g + 1 / q = 1)
    (hh_meas : AEStronglyMeasurable h μ) (hk_meas : AEStronglyMeasurable k μ)
    (hh : Integrable (fun r ↦ |h r| ^ g) μ) (hk : Integrable (fun r ↦ |k r| ^ q) μ) :
    (∫ r, |h r * k r| ∂μ) ≤
      (∫ r, |h r| ^ g ∂μ) ^ (1 / g) * (∫ r, |k r| ^ q ∂μ) ^ (1 / q) := by
  have hg_pos : 0 < g := zero_lt_one.trans hg
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hgq_conj : g.HolderConjugate q :=
    ⟨by simpa only [one_div, inv_one] using hgq, hg_pos, hq_pos⟩
  have hh_lp : MemLp h (ENNReal.ofReal g) μ := by
    refine (integrable_norm_rpow_iff hh_meas (ENNReal.ofReal_pos.mpr hg_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hg_pos.le] using hh
  have hk_lq : MemLp k (ENNReal.ofReal q) μ := by
    refine (integrable_norm_rpow_iff hk_meas (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using hk
  simpa only [Real.norm_eq_abs, abs_mul] using
    MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hgq_conj hh_lp hk_lq

private lemma aestronglyMeasurable_of_integrableOn_rpow_Ioo {t p : ℝ} {f : ℝ → ℝ}
    (hp : 0 < p) (hf_nn : ∀ s ∈ Ioo 0 t, 0 ≤ f s)
    (hf : IntegrableOn (fun s ↦ f s ^ p) (Ioo 0 t)) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 t)) := by
  have hcont : Continuous fun x : ℝ ↦ x ^ (1 / p) := Real.continuous_rpow_const (by positivity)
  refine (hcont.comp_aestronglyMeasurable hf.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [← Real.rpow_mul (hf_nn s hs), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Integrability on $(0, t)$ for products of nonnegative functions $h, k$ with integrable $g$-th
and $q$-th powers under conjugate exponents $g, q > 1$, $1 / g + 1 / q = 1$. -/
theorem integrableOn_Ioo_mul_of_integrableOn_rpow {t g q : ℝ} {h k : ℝ → ℝ}
    (hg : 1 < g) (hq : 1 < q) (hgq : 1 / g + 1 / q = 1)
    (hh_nn : ∀ s ∈ Ioo 0 t, 0 ≤ h s) (hk_nn : ∀ s ∈ Ioo 0 t, 0 ≤ k s)
    (hh : IntegrableOn (fun s ↦ h s ^ g) (Ioo 0 t))
    (hk : IntegrableOn (fun s ↦ k s ^ q) (Ioo 0 t)) :
    IntegrableOn (fun s ↦ h s * k s) (Ioo 0 t) := by
  have hh_abs : Integrable (fun s ↦ |h s| ^ g) (volume.restrict (Ioo 0 t)) :=
    hh.congr_fun (fun s hs ↦ by rw [abs_of_nonneg (hh_nn s hs)]) measurableSet_Ioo
  have hk_abs : Integrable (fun s ↦ |k s| ^ q) (volume.restrict (Ioo 0 t)) :=
    hk.congr_fun (fun s hs ↦ by rw [abs_of_nonneg (hk_nn s hs)]) measurableSet_Ioo
  exact integrable_mul_of_integrable_abs_rpow hg hq hgq
    (aestronglyMeasurable_of_integrableOn_rpow_Ioo (zero_lt_one.trans hg) hh_nn hh)
    (aestronglyMeasurable_of_integrableOn_rpow_Ioo (zero_lt_one.trans hq) hk_nn hk)
    hh_abs hk_abs

/-- Hölder's inequality on $(0, t)$ for nonnegative functions $h, k : \mathbb{R} \to \mathbb{R}$
with integrable $g$-th and $q$-th powers under conjugate exponents $g, q > 1$,
$1 / g + 1 / q = 1$:
$\int_{(0, t)} h(s)\,k(s)\,\mathrm{d}s \le
\left(\int_{(0, t)} h(s)^g\,\mathrm{d}s\right)^{1 / g}
\left(\int_{(0, t)} k(s)^q\,\mathrm{d}s\right)^{1 / q}$. -/
theorem setIntegral_Ioo_mul_le_rpow_mul_rpow {t g q : ℝ} {h k : ℝ → ℝ}
    (hg : 1 < g) (hq : 1 < q) (hgq : 1 / g + 1 / q = 1)
    (hh_nn : ∀ s ∈ Ioo 0 t, 0 ≤ h s) (hk_nn : ∀ s ∈ Ioo 0 t, 0 ≤ k s)
    (hh : IntegrableOn (fun s ↦ h s ^ g) (Ioo 0 t))
    (hk : IntegrableOn (fun s ↦ k s ^ q) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, h s * k s) ≤
      (∫ s in Ioo 0 t, h s ^ g) ^ (1 / g) * (∫ s in Ioo 0 t, k s ^ q) ^ (1 / q) := by
  have hh_abs : Integrable (fun s ↦ |h s| ^ g) (volume.restrict (Ioo 0 t)) :=
    hh.congr_fun (fun s hs ↦ by rw [abs_of_nonneg (hh_nn s hs)]) measurableSet_Ioo
  have hk_abs : Integrable (fun s ↦ |k s| ^ q) (volume.restrict (Ioo 0 t)) :=
    hk.congr_fun (fun s hs ↦ by rw [abs_of_nonneg (hk_nn s hs)]) measurableSet_Ioo
  have hbound := integral_abs_mul_le_rpow_integral_mul_rpow_integral hg hq hgq
    (aestronglyMeasurable_of_integrableOn_rpow_Ioo (zero_lt_one.trans hg) hh_nn hh)
    (aestronglyMeasurable_of_integrableOn_rpow_Ioo (zero_lt_one.trans hq) hk_nn hk)
    hh_abs hk_abs
  have h_lhs : (∫ s in Ioo 0 t, |h s * k s|) = ∫ s in Ioo 0 t, h s * k s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      abs_of_nonneg (mul_nonneg (hh_nn s hs) (hk_nn s hs))
  have h_rhs₁ : (∫ s in Ioo 0 t, |h s| ^ g) = ∫ s in Ioo 0 t, h s ^ g :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [abs_of_nonneg (hh_nn s hs)]
  have h_rhs₂ : (∫ s in Ioo 0 t, |k s| ^ q) = ∫ s in Ioo 0 t, k s ^ q :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [abs_of_nonneg (hk_nn s hs)]
  rwa [h_lhs, h_rhs₁, h_rhs₂] at hbound

end Holder

/-! ### 3. Discrete Power-Sum Jensen Inequality and $0 \le p < 1$ Counterexample -/

section Jensen

/-- **Discrete power-sum Jensen inequality** for $p \ge 1$: for any $n \in \mathbb{N}$ and
nonnegative real numbers $m_0, \dots, m_{n - 1}$,
$\left(\sum_{k=0}^{n - 1} m_k\right)^p \le n^{p - 1} \sum_{k=0}^{n - 1} m_k^p$. -/
theorem rpow_sum_le_nat_rpow_mul_sum_rpow {n : ℕ} {m : Fin n → ℝ} {p : ℝ}
    (hm : ∀ k, 0 ≤ m k) (hp : 1 ≤ p) :
    (∑ k, m k) ^ p ≤ (n : ℝ) ^ (p - 1) * ∑ k, m k ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_nn : 0 ≤ ∑ k, m k := Finset.sum_nonneg fun k _ ↦ hm k
    have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) m (fun _ _ ↦ by positivity)
      (by simp [hn_pos.ne']) (fun k _ ↦ hm k) hp
    simp only [← Finset.mul_sum] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hn_pos.le p)
    have hlhs : (n : ℝ) ^ p * ((n : ℝ)⁻¹ * ∑ k, m k) ^ p = (∑ k, m k) ^ p := by
      rw [← Real.mul_rpow hn_pos.le (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nn),
        ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hrhs : (n : ℝ) ^ p * ((n : ℝ)⁻¹ * ∑ k, m k ^ p) =
        (n : ℝ) ^ (p - 1) * ∑ k, m k ^ p := by
      rw [← mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub_one hn_pos.ne']
    rwa [hlhs, hrhs] at hmul

/-- Three-summand specialization of the discrete power-sum Jensen inequality for $p \ge 1$:
$(m_1 + m_2 + m_3)^p \le 3^{p - 1}(m_1^p + m_2^p + m_3^p)$ for $m_1, m_2, m_3 \ge 0$. -/
theorem rpow_add_three_le {m₁ m₂ m₃ p : ℝ}
    (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm₃ : 0 ≤ m₃) (hp : 1 ≤ p) :
    (m₁ + m₂ + m₃) ^ p ≤ (3 : ℝ) ^ (p - 1) * (m₁ ^ p + m₂ ^ p + m₃ ^ p) := by
  have h := rpow_sum_le_nat_rpow_mul_sum_rpow (n := 3) (m := ![m₁, m₂, m₃])
    (by simp [Fin.forall_fin_succ, hm₁, hm₂, hm₃]) hp
  simpa [Fin.sum_univ_three, ← add_assoc] using h

/-- **Sharpness of $p \ge 1$ in the discrete power-sum Jensen inequality**: there exist
$n \in \mathbb{N}$, nonnegative reals $m : \mathrm{Fin}\,n \to \mathbb{R}$, and $p \ge 0$ (namely
$n = 2$, $m = (9, 1)$, $p = 1 / 2$) such that
$n^{p - 1} \sum_{k=0}^{n - 1} m_k^p < \left(\sum_{k=0}^{n - 1} m_k\right)^p$. -/
theorem exists_not_rpow_sum_le_nat_rpow_mul_sum_rpow_of_nonneg :
    ∃ (n : ℕ) (m : Fin n → ℝ) (p : ℝ),
      (∀ k, 0 ≤ m k) ∧ 0 ≤ p ∧
        (n : ℝ) ^ (p - 1) * ∑ k, m k ^ p < (∑ k, m k) ^ p := by
  refine ⟨2, ![(9 : ℝ), 1], 1 / 2, by simp [Fin.forall_fin_succ], by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h9, Real.one_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    show (3 : ℝ) + 1 = 4 by norm_num, show (9 : ℝ) + 1 = 10 by norm_num]
  have hlhs_nn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 4 := by positivity
  have hlhs_sq : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 4) ^ 2 = 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hrhs_sq : ((10 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 10 := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)

end Jensen

/-! ### 4. Matrix Largest Singular Value and Maximum-Norm Operator Infrastructure -/

section MatrixNorms

/-- Continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` induced by the real $n \times n$
matrix `A`. -/
noncomputable def euclideanMatrixCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

/-- Definitional unfolding of `Papers.arxiv_2311_06608.euclideanMatrixCLM`. -/
lemma euclideanMatrixCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    euclideanMatrixCLM A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := rfl

@[simp, grind =] theorem euclideanMatrixCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanMatrixCLM A x = Matrix.toEuclideanLin A x := rfl

/-- The Euclidean operator norm of `euclideanMatrixCLM A` equals the largest singular value
`(Matrix.toEuclideanLin A).singularValues 0` of `A`. -/
theorem norm_euclideanMatrixCLM_eq_singularValues_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖euclideanMatrixCLM A‖ = (Matrix.toEuclideanLin A).singularValues 0 := by
  let T := Matrix.toEuclideanLin A
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (T.singularValues_nonneg 0) fun x ↦ ?_
    rw [euclideanMatrixCLM_apply]
    exact T.norm_apply_le_singularValues_mul_norm (by simp)
  · refine T.singularValues_le_of_norm_apply_le (norm_nonneg _) (fun x ↦ ?_) 0
    rw [← euclideanMatrixCLM_apply]
    exact (euclideanMatrixCLM A).le_opNorm x

/-- Continuous linear endomorphism of `Fin n → ℝ` (with the coordinate maximum norm) given by
matrix-vector multiplication `x ↦ A.mulVec x`. -/
noncomputable def maxNormMatrixCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (Matrix.mulVecLin A).toContinuousLinearMap

/-- Definitional unfolding of `Papers.arxiv_2311_06608.maxNormMatrixCLM`. -/
lemma maxNormMatrixCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxNormMatrixCLM A = (Matrix.mulVecLin A).toContinuousLinearMap := rfl

@[simp, grind =] theorem maxNormMatrixCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    maxNormMatrixCLM A x = A.mulVec x := rfl

/-- If every absolute row sum $\sum_j |A_{i j}|$ of `A` is bounded above by $C \ge 0$, then the
maximum-norm operator norm `‖maxNormMatrixCLM A‖` is at most $C$. -/
theorem norm_maxNormMatrixCLM_le_of_row_sum_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ C) :
    ‖maxNormMatrixCLM A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [maxNormMatrixCLM_apply, pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin n, A i j * x j|
      ≤ ∑ j : Fin n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A i j| * ‖x j‖ := by simp only [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |A i j| * ‖x‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j : Fin n, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg x)

/-- For $n \ne 0$, the induced maximum-norm operator norm of `A` equals its maximum absolute row
sum $\sup_i \sum_j |A_{i j}|$. -/
theorem norm_maxNormMatrixCLM_eq_ciSup_row_sum {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖maxNormMatrixCLM A‖ = ⨆ i : Fin n, ∑ j : Fin n, |A i j| := by
  have hbdd : BddAbove (Set.range fun i : Fin n ↦ ∑ j : Fin n, |A i j|) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ ⨆ i : Fin n, ∑ j : Fin n, |A i j| :=
      le_ciSup_of_le hbdd 0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact norm_maxNormMatrixCLM_le_of_row_sum_le A hnn fun i ↦ le_ciSup hbdd i
  · refine ciSup_le fun i ↦ ?_
    let x : Fin n → ℝ := fun j ↦ if 0 ≤ A i j then 1 else -1
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      dsimp only [x]
      split_ifs <;> simp
    have hmul_eq : (A.mulVec x) i = ∑ j : Fin n, |A i j| := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [x]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    calc ∑ j : Fin n, |A i j|
        ≤ |(∑ j : Fin n, |A i j|)| := le_abs_self _
      _ = ‖(maxNormMatrixCLM A x) i‖ := by rw [maxNormMatrixCLM_apply, hmul_eq, Real.norm_eq_abs]
      _ ≤ ‖maxNormMatrixCLM A x‖ := norm_le_pi_norm (maxNormMatrixCLM A x) i
      _ ≤ ‖maxNormMatrixCLM A‖ * ‖x‖ := (maxNormMatrixCLM A).le_opNorm x
      _ ≤ ‖maxNormMatrixCLM A‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      _ = ‖maxNormMatrixCLM A‖ := mul_one _

/-- Rank-one $n \times n$ real matrix whose first row has constant entry $b$ and whose remaining
rows vanish. -/
def firstRowConstMatrix (n : ℕ) (b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 0 then b else 0

/-- Definitional unfolding of `Papers.arxiv_2311_06608.firstRowConstMatrix`. -/
lemma firstRowConstMatrix_def (n : ℕ) (b : ℝ) :
    firstRowConstMatrix n b = Matrix.of fun i _ ↦ if i.val = 0 then b else 0 := rfl

@[simp, grind =] theorem firstRowConstMatrix_apply (n : ℕ) (b : ℝ) (i j : Fin n) :
    firstRowConstMatrix n b i j = if i.val = 0 then b else 0 := rfl

/-- Action of `firstRowConstMatrix n b` on a constant vector $(c, \dots, c)^\top$: the $0$-th
coordinate equals $n b c$ and all other coordinates vanish. -/
theorem mulVec_firstRowConstMatrix_ones {n : ℕ} (b c : ℝ) :
    (firstRowConstMatrix n b).mulVec (fun _ ↦ c) =
      fun i ↦ if i.val = 0 then (n : ℝ) * b * c else 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · simp [firstRowConstMatrix_apply, hi, mul_assoc]
  · simp [firstRowConstMatrix_apply, hi]

/-- For $n > 0$ and $b \ge 0$, the largest singular value of `firstRowConstMatrix n b` is
$b\sqrt{n}$. -/
theorem singularValues_zero_firstRowConstMatrix {n : ℕ} {b : ℝ} (hn : 0 < n) (hb : 0 ≤ b) :
    (Matrix.toEuclideanLin (firstRowConstMatrix n b)).singularValues 0 = b * Real.sqrt n := by
  rw [← norm_euclideanMatrixCLM_eq_singularValues_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let i₀ : Fin n := ⟨0, hn⟩
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hy_sq : ‖euclideanMatrixCLM (firstRowConstMatrix n b) x‖ ^ 2 ≤
        (b * Real.sqrt n * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_eq : (∑ i : Fin n,
          ‖(euclideanMatrixCLM (firstRowConstMatrix n b) x).ofLp i‖ ^ 2) =
          (b * ∑ j : Fin n, x.ofLp j) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · rw [euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs,
            Matrix.mulVec, dotProduct]
          simp only [firstRowConstMatrix_apply, i₀, ↓reduceIte, ← Finset.mul_sum]
        · intro i _ hi
          have hval : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
          rw [euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
          simp [firstRowConstMatrix_apply, hval]
        · exact fun h ↦ absurd (Finset.mem_univ i₀) h
      have hcs : (∑ j : Fin n, (1 : ℝ) * x.ofLp j) ^ 2 ≤
          (∑ _ : Fin n, (1 : ℝ) ^ 2) * ∑ j : Fin n, x.ofLp j ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hx_sq : ∑ j : Fin n, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hsum_eq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, ← hx_sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg b)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hy_sq
  · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (Real.sqrt n)⁻¹)
    have hu_norm : ‖u‖ = 1 := by
      have hu_sq : ‖u‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [u, Real.norm_eq_abs, sq_abs, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn_pos.le,
          mul_inv_cancel₀ hn_pos.ne', one_pow]
      exact (pow_left_inj₀ (norm_nonneg u) zero_le_one two_ne_zero).mp hu_sq
    have hu_i₀ : (euclideanMatrixCLM (firstRowConstMatrix n b) u).ofLp i₀ = b * Real.sqrt n := by
      rw [euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM]
      change ((firstRowConstMatrix n b).mulVec (fun _ ↦ (Real.sqrt n)⁻¹)) i₀ = b * Real.sqrt n
      rw [mulVec_firstRowConstMatrix_ones]
      simp only [i₀, ↓reduceIte]
      calc (n : ℝ) * b * (Real.sqrt n)⁻¹
          = b * (Real.sqrt n * Real.sqrt n * (Real.sqrt n)⁻¹) := by
            rw [Real.mul_self_sqrt hn_pos.le]; ring
        _ = b * Real.sqrt n := by rw [mul_inv_cancel_right₀ hsqrt_pos.ne']
    have hle_u : b * Real.sqrt n ≤ ‖euclideanMatrixCLM (firstRowConstMatrix n b) u‖ := by
      calc b * Real.sqrt n
          ≤ |b * Real.sqrt n| := le_abs_self _
        _ = ‖(euclideanMatrixCLM (firstRowConstMatrix n b) u).ofLp i₀‖ := by
            rw [hu_i₀, Real.norm_eq_abs]
        _ ≤ ‖euclideanMatrixCLM (firstRowConstMatrix n b) u‖ :=
            PiLp.norm_apply_le (euclideanMatrixCLM (firstRowConstMatrix n b) u) i₀
    calc b * Real.sqrt n
        ≤ ‖euclideanMatrixCLM (firstRowConstMatrix n b) u‖ := hle_u
      _ ≤ ‖euclideanMatrixCLM (firstRowConstMatrix n b)‖ * ‖u‖ :=
          (euclideanMatrixCLM (firstRowConstMatrix n b)).le_opNorm u
      _ = ‖euclideanMatrixCLM (firstRowConstMatrix n b)‖ := by rw [hu_norm, mul_one]

/-- The $2 \times 2$ real matrix $B = \begin{pmatrix} 3 & -4 \\ 0 & 0 \end{pmatrix}$ has largest
singular value $\sigma_0(B) = 5$. -/
theorem singularValues_zero_matrix_three_neg_four :
    (Matrix.toEuclideanLin (Matrix.of ![![(3 : ℝ), -4], ![0, 0]])).singularValues 0 = 5 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), -4], ![0, 0]]
  change (Matrix.toEuclideanLin B).singularValues 0 = 5
  rw [← norm_euclideanMatrixCLM_eq_singularValues_zero]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsq : ‖euclideanMatrixCLM B x‖ ^ 2 ≤ (5 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec, dotProduct, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (4 * x.ofLp 0 + 3 * x.ofLp 1)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ), -4 / 5]
    have hu_norm : ‖u‖ = 1 := by
      have hu_sq : ‖u‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      exact (pow_left_inj₀ (norm_nonneg u) zero_le_one two_ne_zero).mp hu_sq
    have hBu : ‖euclideanMatrixCLM B u‖ = 5 := by
      have hBu_sq : ‖euclideanMatrixCLM B u‖ ^ 2 = 5 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, euclideanMatrixCLM_def, Matrix.ofLp_toEuclideanCLM,
          Matrix.mulVec, dotProduct, B, u, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hBu_sq
    calc (5 : ℝ) = ‖euclideanMatrixCLM B u‖ := hBu.symm
      _ ≤ ‖euclideanMatrixCLM B‖ * ‖u‖ := (euclideanMatrixCLM B).le_opNorm u
      _ = ‖euclideanMatrixCLM B‖ := by rw [hu_norm, mul_one]

/-- **Failure of largest-singular-value domination in the maximum norm**: for the explicit
$2 \times 2$ matrix $B = \begin{pmatrix} 3 & -4 \\ 0 & 0 \end{pmatrix}$ and vector
$y = (1, -1)^\top \in \mathbb{R}^2$, the largest singular value is $\sigma_0(B) = 5$ and
$\|y\|_\infty = 1$, whereas $\|B y\|_\infty = 7 > \sigma_0(B)\,\|y\|_\infty$. -/
theorem exists_maxNorm_mulVec_gt_singularValues_zero_mul_norm :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ),
      B = Matrix.of ![![(3 : ℝ), -4], ![0, 0]] ∧
      y = ![(1 : ℝ), -1] ∧
      (Matrix.toEuclideanLin B).singularValues 0 = 5 ∧
      ‖y‖ = 1 ∧
      ‖B.mulVec y‖ = 7 ∧
      (Matrix.toEuclideanLin B).singularValues 0 * ‖y‖ < ‖B.mulVec y‖ := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), -4], ![0, 0]]
  let y : Fin 2 → ℝ := ![(1 : ℝ), -1]
  have hy : ‖y‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp [y]
    · simpa [y] using norm_le_pi_norm y 0
  have hBy : ‖B.mulVec y‖ = 7 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i <;>
        simp [B, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · have h0 : (7 : ℝ) = ‖(B.mulVec y) 0‖ := by
        simp [B, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      exact h0.trans_le (norm_le_pi_norm (B.mulVec y) 0)
  have hσ : (Matrix.toEuclideanLin B).singularValues 0 = 5 :=
    singularValues_zero_matrix_three_neg_four
  refine ⟨B, y, rfl, rfl, hσ, hy, hBy, ?_⟩
  rw [hσ, hy, hBy]
  norm_num

end MatrixNorms

end Papers.arxiv_2311_06608
