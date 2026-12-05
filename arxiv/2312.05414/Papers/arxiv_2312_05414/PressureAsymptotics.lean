module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaosong Liu, "Fisher zeros and critical
   behavior for the Ising model on Sierpinski gasket", arXiv:2312.05414,
   https://arxiv.org/abs/2312.05414. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05414/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2312_05414.MeasureConvergence
public import Papers.arxiv_2312_05414.UniversalDistance

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Section 7: Analyticity and Asymptotic Behavior of the Pressure Function

Formalization of Section 7 (`The Pressure Function`) and Theorem 1.1 of Shaosong Liu, *Fisher
Zeros and its Critical Behavior for
the Ising Model on Sierpinski Gasket* (`arXiv:2312.05414`), under standard Lean axioms.

We define the finite-stage potential $m_n(x) = \frac{1}{3^n} \log |M_n(x)|$, the limiting
logarithmic potential $m(x) = \sum_{j=0}^{\infty} \frac{1}{3^{j+1}} \sum_{\omega \in f^{-j}(-1)}
\log |x - \omega|$ associated to $\mu_\infty$, and the thermodynamic pressure function
$p(y) = \lim_{n \to \infty} \frac{1}{4 \cdot 3^n} \log |Z_n(y)| = \frac{1}{4} m(y^4) -
\frac{1}{4} \log y$ on $(0, \infty)$. Using the universal positive gap
$\mathrm{dist}(\overline{\mathfrak{P}}, [0, \infty)) > Q$ from Section 6, we prove pointwise
convergence $m_n(x) \to m(x)$ outside $\overline{\text{allZerosSet}}$ and
`finitePressure n y → pressureFun y` on $(0, \infty)$, establish the integral representations
$m(x) = \int_{\mathbb{C}} \log |x - t| \, d\mu_\infty(t)$ and
$p(y) = \int_{\mathbb{C}} \log |y - t| \, d\zeta_\infty(t)$ (eqs. (7.2) and (1.6)), establish
real-analyticity of $m(x)$ on $[0, \infty)$ and of $p(y)$ on $(0, \infty)$ together with the
Case-1 disproof at $y = 0$ ($\lim_{y \to 0^+} p(y) = +\infty$), prove
$\lim_{x \to \infty} (m(x) - \log x) = 0$, and deduce Theorem 1.1:
$\lim_{y \to \infty} |p(y) - \frac{3}{4} \log y| = 0$.

## Main declarations

- `Papers.arxiv_2312_05414.finitePotentialM`: finite-stage potential
  $m_n(x) = \frac{1}{3^n} \log \|M_n(x)\|$.
- `Papers.arxiv_2312_05414.potentialM`: limiting logarithmic potential
  $m(x) = \sum_{j=0}^{\infty} \frac{1}{3^{j+1}} \sum_{\omega \in f^{-j}(-1)} \log \|x - \omega\|$.
- `Papers.arxiv_2312_05414.pressureFun`: thermodynamic pressure function
  $p(y) = \frac{1}{4} m(y^4) - \frac{1}{4} \log y$ for $y \in (0, \infty)$.
- `Papers.arxiv_2312_05414.tendsto_finitePotentialM`,
  `Papers.arxiv_2312_05414.tendsto_finitePressure`: convergence of finite-stage potentials and
  finite-stage pressures (`\label{def of pressure}`, eq. (7.1)).
- `Papers.arxiv_2312_05414.analyticOn_potentialM`,
  `Papers.arxiv_2312_05414.analyticOn_pressureFun`: real-analyticity of $m$ on $[0, \infty)$
  and sharp repair of Theorem 1.1 giving real-analyticity of $p$ on $(0, \infty)$.
- `Papers.arxiv_2312_05414.tendsto_pressureFun_nhdsWithin_zero_atTop`,
  `Papers.arxiv_2312_05414.not_continuousWithinAt_pressureFun_Ici_zero`,
  `Papers.arxiv_2312_05414.not_analyticOn_pressureFun_Ici_zero`,
  `Papers.arxiv_2312_05414.not_analyticOn_update_pressureFun_Ici_zero`: Case-1 disproof of
  Theorem 1.1's literal claim on $[0, \infty)$ at $y = 0$.
- `Papers.arxiv_2312_05414.potentialM_eq_setIntegral_muLimitMeasure`,
  `Papers.arxiv_2312_05414.pressureFun_eq_setIntegral_zetaLimitMeasure`: integral
  representations eqs. (7.2) and (1.6) over
  $\mathbb{C} = \widehat{\mathbb{C}} \setminus \{\infty\}$.
- `Papers.arxiv_2312_05414.tendsto_potentialM_sub_log`,
  `Papers.arxiv_2312_05414.tendsto_pressureFun_sub_three_quarters_log`: logarithmic asymptotics
  $\lim_{x \to \infty} (m(x) - \log x) = 0$ and
  $\lim_{y \to \infty} |p(y) - \frac{3}{4} \log y| = 0$ (Section 7 & Theorem 1.1).

## Source correspondence

- `\label{def of pressure}` (Section 1.3, eq. (1.1), eq. (1.6)): `finitePressure`, `pressureFun`,
  `tendsto_finitePressure`, `pressureFun_eq_setIntegral_zetaLimitMeasure`.
- `\label{pressure function and log}` (Theorem 1.1): `analyticOn_pressureFun`,
  `tendsto_pressureFun_sub_three_quarters_log`, `tendsto_pressureFun_nhdsWithin_zero_atTop`,
  `not_continuousWithinAt_pressureFun_Ici_zero`, `not_analyticOn_pressureFun_Ici_zero`,
  `not_analyticOn_update_pressureFun_Ici_zero`.
- Section 7 (`The Pressure Function`, eqs. (7.1)–(7.14)): `finitePotentialM`, `potentialM`,
  `tendsto_finitePotentialM`, `potentialM_eq_setIntegral_muLimitMeasure`,
  `analyticOn_potentialM`, `tendsto_potentialM_sub_log`,
  `tendsto_pressureFun_sub_three_quarters_log`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 1.1 (`L72`, claiming analyticity on
$[0, \infty)$ at $y = 0$, and the display typo at `L1277` writing $m(y)$ for $\frac{1}{4} m(y^4)$).
-/

@[expose] public section

namespace Papers.arxiv_2312_05414

open Complex Filter Metric Set Topology Polynomial

/-! ### Definitions of $m_n$, $m$, and the Thermodynamic Pressure $p$ -/

/-- Finite-stage logarithmic potential $m_n(x) = \frac{1}{3^n} \log |M_n(x)|$ (eq. (7.1)). -/
noncomputable def finitePotentialM (n : ℕ) (x : ℂ) : ℝ :=
  (1 / (3 : ℝ) ^ n) * Real.log ‖Polynomial.aeval x (polyM n)‖

theorem finitePotentialM_def (n : ℕ) (x : ℂ) :
    finitePotentialM n x = (1 / (3 : ℝ) ^ n) * Real.log ‖Polynomial.aeval x (polyM n)‖ := rfl

/-- Limiting logarithmic potential $m(x) = \sum_{j=0}^{\infty} \frac{1}{3^{j+1}}
\sum_{\omega \in f^{-j}(-1)} \log |x - \omega|$ (eqs. (7.2)–(7.3)). -/
noncomputable def potentialM (x : ℂ) : ℝ :=
  ∑' j : ℕ, (1 / (3 : ℝ) ^ (j + 1)) * ∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖

theorem potentialM_def (x : ℂ) :
    potentialM x =
      ∑' j : ℕ, (1 / (3 : ℝ) ^ (j + 1)) * ∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖ := rfl

/-- Thermodynamic pressure function $p(y) = \lim_{n \to \infty} \frac{1}{4 \cdot 3^n} \log |Z_n(y)|
= \frac{1}{4} m(y^4) - \frac{1}{4} \log y$ for $y > 0$ (eqs. (1.1), (1.6), (7.14)). -/
noncomputable def pressureFun (y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * potentialM ((y : ℂ) ^ 4) - (1 / 4 : ℝ) * Real.log y

theorem pressureFun_def (y : ℝ) :
    pressureFun y = (1 / 4 : ℝ) * potentialM ((y : ℂ) ^ 4) - (1 / 4 : ℝ) * Real.log y := rfl

/-! ### Fiber Containment and Linear Norm Bounds -/

private lemma fiberF_neg_one_subset_preimageAt :
    ∀ j : ℕ, (fiberF j (-1) : Set ℂ) ⊆ preimageAt j
  | 0 => by
      intro z hz
      rw [Finset.mem_coe, mem_fiberF_neg_one] at hz
      simpa [mem_preimageAt_zero] using hz.2
  | m + 1 => by
      intro z hz
      rw [Finset.mem_coe, mem_fiberF_neg_one] at hz
      rw [mem_preimageAt_succ]
      refine ⟨?_, fiberF_neg_one_subset_preimageAt m ?_⟩
      · simpa using hz.1 0 (Nat.succ_pos m)
      · rw [Finset.mem_coe, mem_fiberF_neg_one]
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · have h := hz.1 (k + 1) (Nat.succ_lt_succ hk)
          rwa [Function.iterate_succ_apply] at h
        · have h := hz.2
          rwa [Function.iterate_succ_apply] at h

private lemma fiberF_neg_three_subset_polePreimageAt :
    ∀ n : ℕ, (fiberF n (-3) : Set ℂ) ⊆ polePreimageAt n
  | 0 => by
      intro z hz
      rw [Finset.mem_coe, mem_fiberF_neg_three] at hz
      simpa [mem_polePreimageAt_zero] using hz.2
  | m + 1 => by
      intro z hz
      rw [Finset.mem_coe, mem_fiberF_neg_three] at hz
      rw [mem_polePreimageAt_succ]
      refine ⟨?_, fiberF_neg_three_subset_polePreimageAt m ?_⟩
      · simpa using hz.1 0 (Nat.succ_pos m)
      · rw [Finset.mem_coe, mem_fiberF_neg_three]
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · have h := hz.1 (k + 1) (Nat.succ_lt_succ hk)
          rwa [Function.iterate_succ_apply] at h
        · have h := hz.2
          rwa [Function.iterate_succ_apply] at h

private lemma fiberF_neg_one_subset_allZerosSet (j : ℕ) :
    (fiberF j (-1) : Set ℂ) ⊆ allZerosSet := fun _ hz ↦
  preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨j, fiberF_neg_one_subset_preimageAt j hz⟩)

private lemma fiberF_neg_three_subset_allZerosSet (n : ℕ) :
    (fiberF n (-3) : Set ℂ) ⊆ allZerosSet := fun _ hz ↦
  mem_allZerosSet.mpr (Or.inr ⟨n, fiberF_neg_three_subset_polePreimageAt n hz⟩)

private lemma exists_const_norm_le_of_mem_preimage_union :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ j : ℕ, ∀ z ∈ preimageAt j ∪ polePreimageAt j,
      ‖z‖ ≤ C₀ + 5 * (j : ℝ) := by
  obtain ⟨R₀, hR₀, hseed_bound⟩ := exists_bound_seedSet
  refine ⟨16 + R₀, by linarith, fun j ↦ ?_⟩
  induction j with
  | zero =>
      intro z hz
      rcases hz with h1 | h3
      · rw [mem_preimageAt_zero] at h1
        rw [h1, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonpos (by norm_num)]
        simp; linarith
      · rw [mem_polePreimageAt_zero] at h3
        rw [h3, show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonpos (by norm_num)]
        simp; linarith
  | succ m ih =>
      intro z hz
      have hz_all : z ∈ allZerosSet := by
        rcases hz with h1 | h3
        · exact preimageSetP_subset_allZerosSet (mem_preimageSetP.mpr ⟨m + 1, h1⟩)
        · exact mem_allZerosSet.mpr (Or.inr ⟨m + 1, h3⟩)
      rcases le_or_gt z.re 16 with hz_le16 | hz_gt16
      · obtain ⟨hlo, hhi, him⟩ := hseed_bound z ⟨hz_all, hz_le16⟩
        have hre_abs : |z.re| ≤ 16 := abs_le.mpr ⟨by linarith, hhi⟩
        calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ ≤ 16 + R₀ := by linarith
          _ ≤ 16 + R₀ + 5 * ((m + 1 : ℕ) : ℝ) := by
              linarith [show (0 : ℝ) ≤ 5 * ((m + 1 : ℕ) : ℝ) by positivity]
      · have hz_step : z ≠ -3 ∧ ratF z ∈ preimageAt m ∪ polePreimageAt m := by
          rcases hz with h1 | h3
          · exact ⟨h1.1, Or.inl h1.2⟩
          · exact ⟨h3.1, Or.inr h3.2⟩
        have hy_gt11 : 11 < (ratF z).re := by
          by_contra hy_le
          push Not at hy_le
          linarith [re_le_sixteen_of_ratF_re_le_eleven hz_step.1 hy_le]
        have hy_ten : ratF z ∈ rightHalfPlaneTen := by
          rw [mem_rightHalfPlaneTen]; linarith
        have hz_eq_h : z = invBranchH (ratF z) := by
          rcases eq_invBranchH_or_eq_sub_invBranchH_of_ratF_eq hy_ten hz_step.1 rfl with h1 | h2
          · exact h1
          · exfalso
            have hnorm := norm_sub_invBranchH_add_four_lt_one hy_ten
            have hre_sub : (ratF z + 1 - invBranchH (ratF z) + 3).re < 1 :=
              lt_of_le_of_lt (Complex.re_le_norm _) hnorm
            rw [← h2] at hre_sub
            simp at hre_sub
            linarith
        have hh_step : ‖invBranchH (ratF z)‖ ≤ ‖ratF z‖ + 5 := by
          have hnorm := norm_sub_invBranchH_add_four_lt_one hy_ten
          have htri : ‖invBranchH (ratF z)‖ - ‖ratF z + 4‖ ≤ ‖invBranchH (ratF z) - (ratF z + 4)‖ :=
            norm_sub_norm_le _ _
          have hnorm_eq :
              ‖invBranchH (ratF z) - (ratF z + 4)‖ = ‖ratF z + 1 - invBranchH (ratF z) + 3‖ := by
            rw [← norm_neg]; congr 1; ring
          have h4 : ‖ratF z + 4‖ ≤ ‖ratF z‖ + 4 := by
            simpa using norm_add_le (ratF z) 4
          linarith
        have hih := ih (ratF z) hz_step.2
        rw [hz_eq_h]
        push_cast
        linarith

private lemma abs_realLog_le_of_bounds {r δ M : ℝ} (hδ : 0 < δ) (hlo : δ ≤ r) (hhi : r ≤ M) :
    |Real.log r| ≤ |Real.log δ| + M := by
  have hr_pos : 0 < r := lt_of_lt_of_le hδ hlo
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.log δ ≤ Real.log r := Real.log_le_log hδ hlo
    have h2 : -|Real.log δ| ≤ Real.log δ := neg_abs_le _
    linarith [show 0 ≤ M from le_trans hδ.le (le_trans hlo hhi)]
  · have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    linarith [abs_nonneg (Real.log δ)]

private lemma summable_two_thirds_mul_linear (A B : ℝ) :
    Summable (fun j : ℕ ↦ ((2 : ℝ) / 3) ^ j * (A + B * (j : ℝ))) := by
  have h1 : Summable (fun j : ℕ ↦ A * ((2 : ℝ) / 3) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left A
  have h2 : Summable (fun j : ℕ ↦ B * ((j : ℝ) * ((2 : ℝ) / 3) ^ j)) := by
    have h2' :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2 : ℝ) / 3‖ < 1)).mul_left B
    simpa only [pow_one] using h2'
  simpa using (h1.add h2).congr fun j ↦ by ring

private lemma tendsto_two_thirds_mul_linear (A B : ℝ) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) / 3) ^ n * (A + B * (n : ℝ))) atTop (nhds 0) :=
  (summable_two_thirds_mul_linear A B).tendsto_atTop_zero

private lemma coeff_div_three_pow_le (j : ℕ) :
    (1 / (3 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ j ≤ ((2 : ℝ) / 3) ^ j := by
  rw [div_pow, pow_succ]
  calc (1 / ((3 : ℝ) ^ j * 3)) * (2 : ℝ) ^ j
      = ((2 : ℝ) ^ j / (3 : ℝ) ^ j) / 3 := by ring
    _ ≤ (2 : ℝ) ^ j / (3 : ℝ) ^ j := div_le_self (by positivity) (by norm_num)

/-! ### Convergence of Finite-Stage Potentials $m_n \to m$ and Pressures $p_n \to p$ -/

/-- Summability of the series defining `potentialM x` for every
$x \notin \overline{\text{allZerosSet}}$. -/
theorem summable_potentialM {x : ℂ} (hx : x ∉ closure allZerosSet) :
    Summable (fun j : ℕ ↦ (1 / (3 : ℝ) ^ (j + 1)) * ∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx)
  obtain ⟨C₀, _, hnorm_le⟩ := exists_const_norm_le_of_mem_preimage_union
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦
      ((2 : ℝ) / 3) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)))
    (by simpa [add_assoc] using summable_two_thirds_mul_linear (|Real.log δ| + (‖x‖ + C₀)) 5) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hsum_le :
      |∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖| ≤
        (2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
    calc |∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖|
        ≤ ∑ ω ∈ fiberF j (-1), |Real.log ‖x - ω‖| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ fiberF j (-1), (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have hω_all : ω ∈ allZerosSet := fiberF_neg_one_subset_allZerosSet j hω
          have hδ_le : δ ≤ ‖x - ω‖ := by
            by_contra hlt
            push Not at hlt
            have hmem : ω ∈ Metric.ball x δ := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
            exact hball hmem (subset_closure hω_all)
          have hω_bound := hnorm_le j ω (Or.inl (fiberF_neg_one_subset_preimageAt j hω))
          have hhi : ‖x - ω‖ ≤ ‖x‖ + C₀ + 5 * (j : ℝ) := by
            calc ‖x - ω‖ ≤ ‖x‖ + ‖ω‖ := norm_sub_le x ω
              _ ≤ ‖x‖ + (C₀ + 5 * (j : ℝ)) := by linarith
              _ = ‖x‖ + C₀ + 5 * (j : ℝ) := by ring
          simpa only [add_assoc] using abs_realLog_le_of_bounds hδ hδ_le hhi
      _ = (2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
          rw [Finset.sum_const, card_fiberF_neg_one, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (1 / (3 : ℝ) ^ (j + 1)) * |∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖|
      ≤ (1 / (3 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
        have hnonneg : 0 ≤ |Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ) := by positivity
        calc (1 / (3 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)))
            = ((1 / (3 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ j) *
                (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by ring
          _ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) :=
              mul_le_mul_of_nonneg_right (coeff_div_three_pow_le j) hnonneg

/-- Pointwise convergence $m_n(x) = \frac{1}{3^n} \log \|M_n(x)\| \to m(x)$ for every
$x \notin \overline{\text{allZerosSet}}$ (and in particular for all $x \in [0, \infty)$). -/
theorem tendsto_finitePotentialM {x : ℂ} (hx : x ∉ closure allZerosSet) :
    Tendsto (fun n : ℕ ↦ finitePotentialM n x) atTop (nhds (potentialM x)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx)
  obtain ⟨C₀, _, hnorm_le⟩ := exists_const_norm_le_of_mem_preimage_union
  have hdecomp : ∀ n : ℕ, finitePotentialM n x =
      (1 / (3 : ℝ) ^ n) * ∑ ω ∈ fiberF n (-3), Real.log ‖x - ω‖ +
        ∑ j ∈ Finset.range n,
          (1 / (3 : ℝ) ^ (j + 1)) * ∑ ω ∈ fiberF j (-1), Real.log ‖x - ω‖ := by
    intro n
    have hne3 : ∀ ω ∈ fiberF n (-3), x - ω ≠ 0 := by
      intro ω hω h0
      rw [← sub_eq_zero.mp h0] at hω
      exact hx (subset_closure (fiberF_neg_three_subset_allZerosSet n hω))
    have hne1 : ∀ j : ℕ, ∀ ω ∈ fiberF j (-1), x - ω ≠ 0 := by
      intro j ω hω h0
      rw [← sub_eq_zero.mp h0] at hω
      exact hx (subset_closure (fiberF_neg_one_subset_allZerosSet j hω))
    rw [finitePotentialM_def, aeval_polyM_eq_prod, norm_mul, norm_prod, norm_prod]
    simp_rw [norm_pow, norm_prod]
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun ω hω ↦ norm_ne_zero_iff.mpr (hne3 ω hω))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _
          (Finset.prod_ne_zero_iff.mpr fun ω hω ↦ norm_ne_zero_iff.mpr (hne1 j ω hω))),
      Real.log_prod (fun ω hω ↦ norm_ne_zero_iff.mpr (hne3 ω hω)),
      Real.log_prod (fun j _ ↦ pow_ne_zero _
        (Finset.prod_ne_zero_iff.mpr fun ω hω ↦ norm_ne_zero_iff.mpr (hne1 j ω hω))),
      mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [Real.log_pow,
      Real.log_prod (fun ω hω ↦ norm_ne_zero_iff.mpr (hne1 j ω hω)),
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hpow3 : (3 : ℝ) ^ (n - j - 1) * (3 : ℝ) ^ j * 3 = (3 : ℝ) ^ n := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    field_simp [pow_ne_zero j (by norm_num : (3 : ℝ) ≠ 0)]
    linear_combination (∑ i ∈ fiberF j (-1), Real.log ‖x - i‖) * hpow3
  have hpole_zero :
      Tendsto (fun n : ℕ ↦ (1 / (3 : ℝ) ^ n) * ∑ ω ∈ fiberF n (-3), Real.log ‖x - ω‖)
        atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦
        ((2 : ℝ) / 3) ^ n * (|Real.log δ| + (‖x‖ + C₀) + 5 * (n : ℝ))) ?_
      (by simpa [add_assoc] using tendsto_two_thirds_mul_linear (|Real.log δ| + (‖x‖ + C₀)) 5)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hsum_le :
        |∑ ω ∈ fiberF n (-3), Real.log ‖x - ω‖| ≤
          (2 : ℝ) ^ n * (|Real.log δ| + (‖x‖ + C₀) + 5 * (n : ℝ)) := by
      calc |∑ ω ∈ fiberF n (-3), Real.log ‖x - ω‖|
          ≤ ∑ ω ∈ fiberF n (-3), |Real.log ‖x - ω‖| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ fiberF n (-3), (|Real.log δ| + (‖x‖ + C₀) + 5 * (n : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            have hω_all : ω ∈ allZerosSet := fiberF_neg_three_subset_allZerosSet n hω
            have hδ_le : δ ≤ ‖x - ω‖ := by
              by_contra hlt
              push Not at hlt
              have hmem : ω ∈ Metric.ball x δ := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
              exact hball hmem (subset_closure hω_all)
            have hω_bound := hnorm_le n ω (Or.inr (fiberF_neg_three_subset_polePreimageAt n hω))
            have hhi : ‖x - ω‖ ≤ ‖x‖ + C₀ + 5 * (n : ℝ) := by
              calc ‖x - ω‖ ≤ ‖x‖ + ‖ω‖ := norm_sub_le x ω
                _ ≤ ‖x‖ + (C₀ + 5 * (n : ℝ)) := by linarith
                _ = ‖x‖ + C₀ + 5 * (n : ℝ) := by ring
            simpa only [add_assoc] using abs_realLog_le_of_bounds hδ hδ_le hhi
        _ = (2 : ℝ) ^ n * (|Real.log δ| + (‖x‖ + C₀) + 5 * (n : ℝ)) := by
            rw [Finset.sum_const, card_fiberF_neg_three, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (1 / (3 : ℝ) ^ n) * |∑ ω ∈ fiberF n (-3), Real.log ‖x - ω‖|
        ≤ (1 / (3 : ℝ) ^ n) * ((2 : ℝ) ^ n * (|Real.log δ| + (‖x‖ + C₀) + 5 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 : ℝ) / 3) ^ n * (|Real.log δ| + (‖x‖ + C₀) + 5 * (n : ℝ)) := by
          rw [div_pow]; ring
  have hseries := (summable_potentialM hx).hasSum.tendsto_sum_nat
  simpa [hdecomp, potentialM_def] using hpole_zero.add hseries

/-- Convergence of the finite-stage Ising pressure $\frac{1}{4 \cdot 3^n} \log \|Z_n(y)\| \to p(y)$
for every $y \in (0, \infty)$ (`\label{def of pressure}`, eq. (1.1)). -/
theorem tendsto_finitePressure {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ finitePressure n (y : ℂ)) atTop (nhds (pressureFun y)) := by
  obtain ⟨Q, hQ, hdist⟩ := exists_pos_dist_closure_allZerosSet_nonnegReal
  have hy4_not_cl : ((y : ℂ) ^ 4) ∉ closure allZerosSet := by
    intro hmem
    have hd := hdist ((y : ℂ) ^ 4) hmem (y ^ 4) (by positivity)
    have hcast : ((y : ℂ) ^ 4) = ((y ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, dist_self] at hd
    linarith
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hM_ne : ∀ n : ℕ, Polynomial.aeval ((y : ℂ) ^ 4) (polyM n) ≠ 0 := by
    intro n h0
    have h_all : ((y : ℂ) ^ 4) ∈ allZerosSet := by
      rw [aeval_polyM_eq_prod, mul_eq_zero, Finset.prod_eq_zero_iff,
        Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨ω, hω, hsub⟩ | ⟨j, _, hpow⟩
      · rw [sub_eq_zero.mp hsub]
        exact fiberF_neg_three_subset_allZerosSet n hω
      · rw [pow_eq_zero_iff (Nat.ne_of_gt (Nat.one_le_pow _ 3 (by decide))),
          Finset.prod_eq_zero_iff] at hpow
        obtain ⟨ω, hω, hsub⟩ := hpow
        rw [sub_eq_zero.mp hsub]
        exact fiberF_neg_one_subset_allZerosSet j hω
    exact hy4_not_cl (subset_closure h_all)
  have hformula : ∀ n : ℕ,
      finitePressure n (y : ℂ) =
        (Real.log 2) / (4 * (3 : ℝ) ^ n) +
          (1 / 4 : ℝ) * finitePotentialM n ((y : ℂ) ^ 4) - (1 / 4 : ℝ) * Real.log y := by
    intro n
    rw [finitePressure_def, partitionFun_eq_two_mul_polyM_div n hy_ne, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hy.le,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num),
      Real.log_div (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr (hM_ne n)))
        (pow_ne_zero _ hy.ne'),
      Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr (hM_ne n)),
      Real.log_pow, finitePotentialM_def]
    push_cast
    field_simp [pow_ne_zero n (by norm_num : (3 : ℝ) ≠ 0)]
  have hlog2_zero : Tendsto (fun n : ℕ ↦ (Real.log 2) / (4 * (3 : ℝ) ^ n)) atTop (nhds 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ (Real.log 2 / 4) * ((1 / 3 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).const_mul (Real.log 2 / 4)
    refine hgeom.congr fun n ↦ ?_
    rw [div_pow, one_pow]
    ring
  have hmain := (hlog2_zero.add ((tendsto_finitePotentialM hy4_not_cl).const_mul (1 / 4 : ℝ))).sub
    (tendsto_const_nhds (x := (1 / 4 : ℝ) * Real.log y))
  simpa [hformula, pressureFun_def] using hmain

/-! ### Real-Analyticity of $m$ on $[0, \infty)$ and $p$ on $(0, \infty)$ -/

private lemma norm_log_div_le_one_of_ball {x₀ x ω : ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hω : Q < dist ω x₀) (hx : x ∈ Metric.ball x₀ (Q / 2)) :
    (x - ω) / (x₀ - ω) ∈ Complex.slitPlane ∧
      ‖Complex.log ((x - ω) / (x₀ - ω))‖ ≤ 1 := by
  have hx₀ω_ne : x₀ - ω ≠ 0 := by
    intro h
    rw [dist_comm, dist_eq_norm, h, norm_zero] at hω
    linarith
  have hx_dist : ‖x - x₀‖ < Q / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hquot_sub : (x - ω) / (x₀ - ω) - 1 = (x - x₀) / (x₀ - ω) := by
    rw [div_sub_one hx₀ω_ne]; congr 1; ring
  have hquot_norm : ‖(x - ω) / (x₀ - ω) - 1‖ < 1 / 2 := by
    rw [hquot_sub, norm_div]
    rw [dist_comm, dist_eq_norm] at hω
    rw [div_lt_iff₀ (lt_trans hQ hω)]
    linarith
  have hre_gt : (1 / 2 : ℝ) < ((x - ω) / (x₀ - ω)).re := by
    have hre_abs : |(((x - ω) / (x₀ - ω) - 1)).re| < 1 / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hquot_norm
    simp only [sub_re, one_re] at hre_abs
    linarith [(abs_lt.mp hre_abs).1]
  have hslit : (x - ω) / (x₀ - ω) ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]
    exact Or.inl (lt_trans (by norm_num) hre_gt)
  let S : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re}
  have hS_conv : Convex ℝ S := convex_halfSpace_re_gt (1 / 2)
  have hderiv : ∀ w ∈ S, HasDerivWithinAt Complex.log w⁻¹ S w := by
    intro w hw
    have hw' : (1 / 2 : ℝ) < w.re := hw
    have hw_slit : w ∈ Complex.slitPlane := by
      rw [Complex.slitPlane_eq_union]; exact Or.inl (lt_trans (by norm_num) hw')
    exact (Complex.hasDerivAt_log hw_slit).hasDerivWithinAt
  have hbound : ∀ w ∈ S, ‖w⁻¹‖ ≤ 2 := by
    intro w hw
    have hw_norm : (1 / 2 : ℝ) < ‖w‖ := lt_of_lt_of_le hw (Complex.re_le_norm w)
    rw [norm_inv, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hlog_bound := hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (show (1 : ℂ) ∈ S by simp [S]; norm_num) hre_gt
  rw [Complex.log_one, sub_zero] at hlog_bound
  exact ⟨hslit, by linarith⟩

/-- The limiting potential $x \mapsto m(x)$ is real-analytic on $[0, \infty)$ (Section 7). -/
theorem analyticOn_potentialM :
    AnalyticOn ℝ (fun x : ℝ ↦ potentialM (x : ℂ)) (Set.Ici 0) := by
  obtain ⟨Q, hQ, hdist⟩ := exists_pos_dist_closure_allZerosSet_nonnegReal
  obtain ⟨C₀, _, hnorm_le⟩ := exists_const_norm_le_of_mem_preimage_union
  intro x₀ hx₀
  let U : Set ℂ := Metric.ball (x₀ : ℂ) (Q / 2)
  let g : ℕ → ℂ → ℂ := fun j x ↦
    (((1 / (3 : ℝ) ^ (j + 1) : ℝ)) : ℂ) * ∑ ω ∈ fiberF j (-1),
      ((Real.log ‖(x₀ : ℂ) - ω‖ : ℂ) + Complex.log ((x - ω) / ((x₀ : ℂ) - ω)))
  have hterm_prop : ∀ j : ℕ, ∀ ω ∈ fiberF j (-1), ∀ x ∈ U,
      (x - ω) / ((x₀ : ℂ) - ω) ∈ Complex.slitPlane ∧
        ‖Complex.log ((x - ω) / ((x₀ : ℂ) - ω))‖ ≤ 1 := by
    intro j ω hω x hx
    exact norm_log_div_le_one_of_ball hQ
      (hdist ω (subset_closure (fiberF_neg_one_subset_allZerosSet j hω)) x₀ hx₀) hx
  have hg_diff : ∀ j : ℕ, DifferentiableOn ℂ (g j) U := by
    intro j x hx
    refine (differentiableAt_const _).differentiableWithinAt.mul ?_
    refine DifferentiableWithinAt.fun_sum fun ω hω ↦ ?_
    refine (differentiableAt_const _).differentiableWithinAt.add ?_
    have hquot_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (z - ω) / ((x₀ : ℂ) - ω)) x :=
      (differentiableAt_id.sub (differentiableAt_const ω)).div_const _
    exact (Complex.differentiableAt_log (hterm_prop j ω hω x hx).1).comp x hquot_diff
      |>.differentiableWithinAt
  have hg_bound : ∀ j : ℕ, ∀ x ∈ U,
      ‖g j x‖ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) := by
    intro j x hx
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsum_le :
        ‖∑ ω ∈ fiberF j (-1),
            ((Real.log ‖(x₀ : ℂ) - ω‖ : ℂ) + Complex.log ((x - ω) / ((x₀ : ℂ) - ω)))‖ ≤
          (2 : ℝ) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) := by
      calc ‖∑ ω ∈ fiberF j (-1),
              ((Real.log ‖(x₀ : ℂ) - ω‖ : ℂ) + Complex.log ((x - ω) / ((x₀ : ℂ) - ω)))‖
          ≤ ∑ ω ∈ fiberF j (-1),
              ‖(Real.log ‖(x₀ : ℂ) - ω‖ : ℂ) + Complex.log ((x - ω) / ((x₀ : ℂ) - ω))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ fiberF j (-1), (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            have hd := hdist ω (subset_closure (fiberF_neg_one_subset_allZerosSet j hω)) x₀ hx₀
            rw [dist_comm, dist_eq_norm] at hd
            have hω_bound := hnorm_le j ω (Or.inl (fiberF_neg_one_subset_preimageAt j hω))
            have hhi : ‖(x₀ : ℂ) - ω‖ ≤ |x₀| + C₀ + 5 * (j : ℝ) := by
              calc ‖(x₀ : ℂ) - ω‖ ≤ ‖(x₀ : ℂ)‖ + ‖ω‖ := norm_sub_le _ _
                _ ≤ |x₀| + (C₀ + 5 * (j : ℝ)) := by
                    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
                _ = |x₀| + C₀ + 5 * (j : ℝ) := by ring
            have hlog1 : |Real.log ‖(x₀ : ℂ) - ω‖| ≤ |Real.log Q| + (|x₀| + C₀) + 5 * (j : ℝ) := by
              simpa only [add_assoc] using abs_realLog_le_of_bounds hQ hd.le hhi
            have hlog2 := (hterm_prop j ω hω x hx).2
            calc ‖(Real.log ‖(x₀ : ℂ) - ω‖ : ℂ) + Complex.log ((x - ω) / ((x₀ : ℂ) - ω))‖
                ≤ ‖(Real.log ‖(x₀ : ℂ) - ω‖ : ℂ)‖ + ‖Complex.log ((x - ω) / ((x₀ : ℂ) - ω))‖ :=
                  norm_add_le _ _
              _ = |Real.log ‖(x₀ : ℂ) - ω‖| + ‖Complex.log ((x - ω) / ((x₀ : ℂ) - ω))‖ := by
                  rw [Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ) := by linarith
        _ = (2 : ℝ) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) := by
            rw [Finset.sum_const, card_fiberF_neg_one, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (1 / (3 : ℝ) ^ (j + 1)) *
            ‖∑ ω ∈ fiberF j (-1),
              ((Real.log ‖(x₀ : ℂ) - ω‖ : ℂ) + Complex.log ((x - ω) / ((x₀ : ℂ) - ω)))‖
        ≤ (1 / (3 : ℝ) ^ (j + 1)) *
            ((2 : ℝ) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) := by
          have hnonneg : 0 ≤ |Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ) := by positivity
          calc (1 / (3 : ℝ) ^ (j + 1)) *
                  ((2 : ℝ) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)))
              = ((1 / (3 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ j) *
                  (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) := by ring
            _ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)) :=
                mul_le_mul_of_nonneg_right (coeff_div_three_pow_le j) hnonneg
  have hsum_bound := summable_two_thirds_mul_linear (|Real.log Q| + (|x₀| + C₀ + 1)) 5
  have hunif : TendstoUniformlyOn (fun t : Finset ℕ ↦ fun x ↦ ∑ j ∈ t, g j x)
      (fun x ↦ ∑' j : ℕ, g j x) atTop U :=
    tendstoUniformlyOn_tsum hsum_bound hg_bound
  have hG_diff : DifferentiableOn ℂ (fun x ↦ ∑' j : ℕ, g j x) U :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun t ↦
      DifferentiableOn.fun_sum fun j _ ↦ hg_diff j) Metric.isOpen_ball
  have hG_analytic : AnalyticAt ℂ (fun x ↦ ∑' j : ℕ, g j x) (x₀ : ℂ) :=
    (hG_diff.analyticOnNhd Metric.isOpen_ball) (x₀ : ℂ)
      (Metric.mem_ball_self (half_pos hQ))
  have hre_eq : ∀ t : ℝ, (t : ℂ) ∈ U → ((∑' j : ℕ, g j (t : ℂ))).re = potentialM (t : ℂ) := by
    intro t ht
    have hsumm_g : Summable (fun j : ℕ ↦ g j (t : ℂ)) :=
      Summable.of_norm_bounded (g := fun j : ℕ ↦
          ((2 : ℝ) / 3) ^ j * (|Real.log Q| + (|x₀| + C₀ + 1) + 5 * (j : ℝ)))
        hsum_bound fun j ↦ hg_bound j (t : ℂ) ht
    rw [Complex.re_tsum hsumm_g, potentialM_def]
    refine tsum_congr fun j ↦ ?_
    dsimp [g]
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [add_re, ofReal_re, Complex.log_re, norm_div]
    have hx₀ω_pos : 0 < ‖(x₀ : ℂ) - ω‖ := by
      have hd := hdist ω (subset_closure (fiberF_neg_one_subset_allZerosSet j hω)) x₀ hx₀
      rw [dist_comm, dist_eq_norm] at hd
      linarith
    have htx_pos : 0 < ‖(t : ℂ) - ω‖ := by
      have hquot_ne : ((t : ℂ) - ω) / ((x₀ : ℂ) - ω) ≠ 0 :=
        Complex.slitPlane_ne_zero (hterm_prop j ω hω (t : ℂ) ht).1
      exact norm_pos_iff.mpr (div_ne_zero_iff.mp hquot_ne).1
    rw [Real.log_div htx_pos.ne' hx₀ω_pos.ne']
    ring
  have hre_analytic := hG_analytic.re_ofReal.analyticWithinAt (s := Set.Ici 0)
  have hev_eq : (fun t : ℝ ↦ potentialM (t : ℂ)) =ᶠ[nhds x₀]
      (fun t : ℝ ↦ ((∑' j : ℕ, g j (t : ℂ))).re) := by
    have hnhds : {t : ℝ | (t : ℂ) ∈ U} ∈ nhds x₀ :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hQ)))
    filter_upwards [hnhds] with t ht
    exact (hre_eq t ht).symm
  exact hre_analytic.congr_of_eventuallyEq (hev_eq.filter_mono nhdsWithin_le_nhds)
    hev_eq.self_of_nhds

/-- **Theorem 1.1 (analyticity)**: the pressure function
$p(y) = \frac{1}{4} m(y^4) - \frac{1}{4} \log y$ is real-analytic on $(0, \infty)$. -/
theorem analyticOn_pressureFun : AnalyticOn ℝ pressureFun (Set.Ioi 0) := by
  have hpow4 : AnalyticOn ℝ (fun y : ℝ ↦ y ^ 4) (Set.Ioi 0) :=
    fun y _ ↦ (analyticAt_id.pow 4).analyticWithinAt
  have hmaps : Set.MapsTo (fun y : ℝ ↦ y ^ 4) (Set.Ioi 0) (Set.Ici 0) :=
    fun y hy ↦ pow_nonneg (le_of_lt hy) 4
  have hm_comp : AnalyticOn ℝ (fun y : ℝ ↦ potentialM (((y ^ 4 : ℝ) : ℂ))) (Set.Ioi 0) :=
    analyticOn_potentialM.comp hpow4 hmaps
  have hm_comp' : AnalyticOn ℝ (fun y : ℝ ↦ potentialM ((y : ℂ) ^ 4)) (Set.Ioi 0) := by
    refine hm_comp.congr fun y _ ↦ ?_
    push_cast; rfl
  have hlog : AnalyticOn ℝ Real.log (Set.Ioi 0) := by
    intro y hy
    have hslit : (y : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.slitPlane_eq_union]; exact Or.inl hy
    have hclog : AnalyticAt ℂ Complex.log (y : ℂ) :=
      (DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (Complex.differentiableAt_log hz).differentiableWithinAt)
        Complex.isOpen_slitPlane) (y : ℂ) hslit
    have hre := hclog.re_ofReal.analyticWithinAt (s := Set.Ioi 0)
    have hev : Real.log =ᶠ[nhds y] (fun t : ℝ ↦ (Complex.log (t : ℂ)).re) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [← Complex.ofReal_log ht.le, Complex.ofReal_re]
    exact hre.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
  exact ((analyticOn_const.mul hm_comp').sub (analyticOn_const.mul hlog)).congr fun y _ ↦ rfl

/-! ### Logarithmic Asymptotics of $m(x)$ and $p(y)$ (Section 7 & Theorem 1.1) -/

private lemma hasSum_weight_fiberF :
    HasSum (fun j : ℕ ↦ (1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ)) 1 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (1 / 3 : ℝ)
  have heq : (fun j : ℕ ↦ (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ j)) =
      (fun j : ℕ ↦ (1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ)) := by
    ext j
    rw [card_fiberF_neg_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ', div_pow]
    ring
  rw [← heq]
  convert hg using 1
  ring

private lemma potentialM_sub_log_eq_tsum {x : ℝ} (hx : 0 < x) :
    potentialM (x : ℂ) - Real.log x =
      ∑' j : ℕ, (1 / (3 : ℝ) ^ (j + 1)) *
        ∑ ω ∈ fiberF j (-1), Real.log ‖1 - ω / (x : ℂ)‖ := by
  obtain ⟨Q, hQ, hdist⟩ := exists_pos_dist_closure_allZerosSet_nonnegReal
  have hx_not_cl : (x : ℂ) ∉ closure allZerosSet := by
    intro hmem
    have hd := hdist (x : ℂ) hmem x hx.le
    rw [dist_self] at hd
    linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsumm1 := summable_potentialM hx_not_cl
  have hsumm2 : Summable (fun j : ℕ ↦
      (1 / (3 : ℝ) ^ (j + 1)) * (((fiberF j (-1)).card : ℝ) * Real.log x)) := by
    simpa [mul_assoc] using hasSum_weight_fiberF.summable.mul_right (Real.log x)
  have hlogx_eq : Real.log x =
      ∑' j : ℕ, (1 / (3 : ℝ) ^ (j + 1)) * (((fiberF j (-1)).card : ℝ) * Real.log x) := by
    have h := hasSum_weight_fiberF.mul_right (Real.log x)
    simpa [mul_assoc] using h.tsum_eq.symm
  rw [potentialM_def, hlogx_eq, ← hsumm1.tsum_sub hsumm2]
  refine tsum_congr fun j ↦ ?_
  rw [← mul_sub, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω ↦ ?_
  have hquot_eq : (1 : ℂ) - ω / (x : ℂ) = ((x : ℂ) - ω) / (x : ℂ) := by
    rw [one_sub_div hx_ne]
  have hxω_ne : (x : ℂ) - ω ≠ 0 := by
    intro h0
    rw [← sub_eq_zero.mp h0] at hω
    exact hx_not_cl (subset_closure (fiberF_neg_one_subset_allZerosSet j hω))
  rw [hquot_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le,
    Real.log_div (norm_ne_zero_iff.mpr hxω_ne) hx.ne']

private lemma abs_realLog_norm_one_sub_le_of_half {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    |Real.log ‖(1 : ℂ) - w‖| ≤ 2 * ‖w‖ := by
  have hlo : 1 / 2 ≤ ‖(1 : ℂ) - w‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := norm_sub_norm_le 1 w
    rw [norm_one] at htri
    linarith
  have hhi : ‖(1 : ℂ) - w‖ ≤ 1 + ‖w‖ := by
    simpa using norm_sub_le (1 : ℂ) w
  have hpos : 0 < ‖(1 : ℂ) - w‖ := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.log (1 - ‖w‖) ≤ Real.log ‖(1 : ℂ) - w‖ := by
      refine Real.log_le_log (by linarith) ?_
      have htri : ‖(1 : ℂ)‖ - ‖w‖ ≤ ‖(1 : ℂ) - w‖ := norm_sub_norm_le 1 w
      rw [norm_one] at htri
      linarith
    have h2 : -2 * ‖w‖ ≤ Real.log (1 - ‖w‖) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - ‖w‖))
      rw [Real.log_inv] at hinv
      have hdiv : (1 - ‖w‖)⁻¹ - 1 ≤ 2 * ‖w‖ := by
        have hne : 1 - ‖w‖ ≠ 0 := by linarith
        have h1m : ((1 - ‖w‖)⁻¹ - 1) * (1 - ‖w‖) ≤ (2 * ‖w‖) * (1 - ‖w‖) := by
          rw [sub_mul, inv_mul_cancel₀ hne, one_mul]
          nlinarith [norm_nonneg w]
        exact le_of_mul_le_mul_right h1m (by linarith)
      linarith
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hpos
    linarith [norm_nonneg w]

/-- Asymptotic logarithmic behavior $\lim_{x \to \infty} (m(x) - \log x) = 0$ (Section 7,
eq. (7.13)). -/
theorem tendsto_potentialM_sub_log :
    Tendsto (fun x : ℝ ↦ potentialM (x : ℂ) - Real.log x) atTop (nhds 0) := by
  obtain ⟨Q, hQ, hdist⟩ := exists_pos_dist_closure_allZerosSet_nonnegReal
  obtain ⟨C₀, hC₀, hnorm_le⟩ := exists_const_norm_le_of_mem_preimage_union
  let A₀ : ℝ := |Real.log Q| + 1 + C₀
  let B₀ : ℝ := 5
  let tailWeight : ℕ → ℝ := fun N ↦
    ∑' k : ℕ, ((2 : ℝ) / 3) ^ (N + k) * (A₀ + B₀ * ((N + k : ℕ) : ℝ))
  have hsumm_full := summable_two_thirds_mul_linear A₀ B₀
  have htail_lim : Tendsto tailWeight atTop (nhds 0) := by
    have hrem := hsumm_full.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ, tailWeight N =
        (∑' j : ℕ, ((2 : ℝ) / 3) ^ j * (A₀ + B₀ * (j : ℝ))) -
          ∑ j ∈ Finset.range N, ((2 : ℝ) / 3) ^ j * (A₀ + B₀ * (j : ℝ)) := by
      intro N
      rw [eq_sub_iff_add_eq', ← hsumm_full.sum_add_tsum_nat_add N]
      dsimp [tailWeight]
      congr 1
      refine tsum_congr fun k ↦ ?_
      rw [Nat.add_comm k N]
    have h0 : Tendsto (fun N : ℕ ↦
        (∑' j : ℕ, ((2 : ℝ) / 3) ^ j * (A₀ + B₀ * (j : ℝ))) -
          ∑ j ∈ Finset.range N, ((2 : ℝ) / 3) ^ j * (A₀ + B₀ * (j : ℝ))) atTop (nhds 0) := by
      have hc : Tendsto (fun _ : ℕ ↦ ∑' j : ℕ, ((2 : ℝ) / 3) ^ j * (A₀ + B₀ * (j : ℝ)))
          atTop (nhds _) := tendsto_const_nhds
      simpa only [sub_self] using hc.sub hrem
    exact h0.congr fun N ↦ (heq N).symm
  have hsqrt_top : Tendsto (fun x : ℝ ↦ Nat.floor (Real.sqrt x)) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun B ↦
      ⟨(max B 0) ^ 2, fun x hx ↦ by
        have h1 : max B 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right B 0)]
          exact Real.sqrt_le_sqrt hx
        exact le_trans (le_max_left B 0) h1⟩)
  have hhead_lim : Tendsto (fun x : ℝ ↦ 2 * (C₀ + 5 * Real.sqrt x) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 2 * C₀ * x⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 * C₀)
    have h2 : Tendsto (fun x : ℝ ↦ 10 * Real.sqrt x * x⁻¹) atTop (nhds 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_atTop.mpr fun B ↦
          ⟨(max B 0) ^ 2, fun x hx ↦ by
            have h1' : max B 0 ≤ Real.sqrt x := by
              rw [← Real.sqrt_sq (le_max_right B 0)]
              exact Real.sqrt_le_sqrt hx
            exact le_trans (le_max_left B 0) h1'⟩)
      have hsq10 : Tendsto (fun x : ℝ ↦ 10 * (Real.sqrt x)⁻¹) atTop (nhds 0) := by
        simpa using hsq.const_mul 10
      refine hsq10.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hx_sq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx.le).symm
      calc 10 * (Real.sqrt x)⁻¹ = 10 * Real.sqrt x * (Real.sqrt x * Real.sqrt x)⁻¹ := by
            field_simp [hsqrt_ne]
        _ = 10 * Real.sqrt x * x⁻¹ := by rw [← hx_sq]
    have h12 : Tendsto (fun x : ℝ ↦ 2 * C₀ * x⁻¹ + 10 * Real.sqrt x * x⁻¹) atTop (nhds 0) := by
      simpa using h1.add h2
    refine h12.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [div_eq_mul_inv]
    ring
  have hlog_pow_lim :
      Tendsto (fun x : ℝ ↦ ((2 : ℝ) / 3) ^ (Nat.floor (Real.sqrt x)) * Real.log x)
        atTop (nhds 0) := by
    have hexp_lim :
        Tendsto (fun x : ℝ ↦ Real.exp (-Real.log (3 / 2 : ℝ) * (Real.sqrt x - 1)) * Real.log x)
          atTop (nhds 0) := by
      have hc : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
      have hmul_c : Tendsto (fun u : ℝ ↦ Real.log (3 / 2 : ℝ) * u) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_id
      have h1 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-Real.log (3 / 2 : ℝ) * u))
          atTop (nhds 0) := by
        have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hmul_c).const_mul
          ((Real.log (3 / 2 : ℝ))⁻¹ ^ 2)
        rw [mul_zero] at h0
        refine h0.congr fun u ↦ ?_
        have hc_ne : Real.log (3 / 2 : ℝ) ≠ 0 := hc.ne'
        simp only [Function.comp_apply, neg_mul]
        field_simp [hc_ne]
      have h2 : Tendsto (fun u : ℝ ↦ u ^ 1 * Real.exp (-Real.log (3 / 2 : ℝ) * u))
          atTop (nhds 0) := by
        have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul_c).const_mul
          ((Real.log (3 / 2 : ℝ))⁻¹)
        rw [mul_zero] at h0
        refine h0.congr fun u ↦ ?_
        have hc_ne : Real.log (3 / 2 : ℝ) ≠ 0 := hc.ne'
        simp only [Function.comp_apply, neg_mul, pow_one]
        field_simp [hc_ne]
      have h3 : Tendsto (fun u : ℝ ↦ Real.exp (-Real.log (3 / 2 : ℝ) * u))
          atTop (nhds 0) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hmul_c).congr fun u ↦ by
          simp [neg_mul]
      have h_rpow :
          Tendsto (fun u : ℝ ↦ Real.exp (-Real.log (3 / 2 : ℝ) * u) * (u + 1) ^ 2)
            atTop (nhds 0) := by
        have hsum123 := (h1.add (h2.const_mul 2)).add h3
        rw [mul_zero, add_zero, add_zero] at hsum123
        refine hsum123.congr fun u ↦ ?_
        ring
      have hsqrt_sub : Tendsto (fun x : ℝ ↦ Real.sqrt x - 1) atTop atTop :=
        (Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (Filter.tendsto_atTop_atTop.mpr fun B ↦
            ⟨(max B 0) ^ 2, fun x hx ↦ by
              have h1' : max B 0 ≤ Real.sqrt x := by
                rw [← Real.sqrt_sq (le_max_right B 0)]
                exact Real.sqrt_le_sqrt hx
              exact le_trans (le_max_left B 0) h1'⟩))
      refine squeeze_zero_norm' ?_ (h_rpow.comp hsqrt_sub)
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlog_le : Real.log x ≤ ((Real.sqrt x - 1) + 1) ^ 2 := by
        have hsq : ((Real.sqrt x - 1) + 1) ^ 2 = x := by
          ring_nf; exact Real.sq_sqrt hx_pos.le
        rw [hsq]
        linarith [Real.log_le_sub_one_of_pos hx_pos]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hlog_pos)]
      exact mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos _).le
    refine squeeze_zero_norm' ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hlog_pos)]
    refine mul_le_mul_of_nonneg_right ?_ hlog_pos
    have hbase : ((2 : ℝ) / 3) = Real.exp (-Real.log (3 / 2 : ℝ)) := by
      rw [← Real.log_inv, show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num,
        Real.exp_log (by norm_num)]
    rw [hbase, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hfloor : Real.sqrt x - 1 ≤ (Nat.floor (Real.sqrt x) : ℝ) :=
      (Nat.sub_one_lt_floor (Real.sqrt x)).le
    have hc : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    nlinarith
  have hbound_lim := (hhead_lim.add (hlog_pow_lim.const_mul 3)).add (htail_lim.comp hsqrt_top)
  rw [mul_zero, add_zero, add_zero] at hbound_lim
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_ge_atTop (max 4 ((2 * C₀ + 10) ^ 2 + 1))] with x hx
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := by linarith
  have hx_big : (2 * C₀ + 10) ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hsmall_x : C₀ + 5 * Real.sqrt x ≤ x / 2 := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_le : 2 * C₀ + 10 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * C₀ + 10 by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.mul_self_sqrt hx_pos.le]
  let N : ℕ := Nat.floor (Real.sqrt x)
  have hN_le : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  rw [potentialM_sub_log_eq_tsum hx_pos]
  let f : ℕ → ℝ := fun j ↦
    (1 / (3 : ℝ) ^ (j + 1)) * ∑ ω ∈ fiberF j (-1), Real.log ‖1 - ω / (x : ℂ)‖
  have hx_not_cl : (x : ℂ) ∉ closure allZerosSet := by
    intro hmem
    have hd := hdist (x : ℂ) hmem x hx_pos.le
    rw [dist_self] at hd
    linarith
  have hsumm_f : Summable f := by
    have h1 := summable_potentialM hx_not_cl
    have h2 : Summable (fun j : ℕ ↦
        (1 / (3 : ℝ) ^ (j + 1)) * (((fiberF j (-1)).card : ℝ) * Real.log x)) := by
      simpa [mul_assoc] using hasSum_weight_fiberF.summable.mul_right (Real.log x)
    refine (h1.sub h2).congr fun j ↦ ?_
    dsimp [f]
    rw [← mul_sub, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hquot_eq : (1 : ℂ) - ω / (x : ℂ) = ((x : ℂ) - ω) / (x : ℂ) := by
      rw [one_sub_div hx_ne]
    have hxω_ne : (x : ℂ) - ω ≠ 0 := by
      intro h0
      rw [← sub_eq_zero.mp h0] at hω
      exact hx_not_cl (subset_closure (fiberF_neg_one_subset_allZerosSet j hω))
    rw [hquot_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
      Real.log_div (norm_ne_zero_iff.mpr hxω_ne) hx_pos.ne']
  rw [← hsumm_f.sum_add_tsum_nat_add N, Real.norm_eq_abs]
  have hhead_bound : |∑ j ∈ Finset.range N, f j| ≤ 2 * (C₀ + 5 * Real.sqrt x) / x := by
    have hsum_w :
        ∑ j ∈ Finset.range N, (1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ) ≤ 1 := by
      calc ∑ j ∈ Finset.range N, (1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ)
          ≤ ∑' j : ℕ, (1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ) :=
            hasSum_weight_fiberF.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
        _ = 1 := hasSum_weight_fiberF.tsum_eq
    calc |∑ j ∈ Finset.range N, f j|
        ≤ ∑ j ∈ Finset.range N, |f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N,
            ((1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ)) *
              (2 * (C₀ + 5 * Real.sqrt x) / x) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < N := Finset.mem_range.mp hj
          have hj_le : (j : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hj_lt.le) hN_le
          dsimp [f]
          rw [abs_mul, abs_of_pos (by positivity)]
          have hinner :
              |∑ ω ∈ fiberF j (-1), Real.log ‖1 - ω / (x : ℂ)‖| ≤
                ((fiberF j (-1)).card : ℝ) * (2 * (C₀ + 5 * Real.sqrt x) / x) := by
            calc |∑ ω ∈ fiberF j (-1), Real.log ‖1 - ω / (x : ℂ)‖|
                ≤ ∑ ω ∈ fiberF j (-1), |Real.log ‖1 - ω / (x : ℂ)‖| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ ∈ fiberF j (-1), (2 * (C₀ + 5 * Real.sqrt x) / x) := by
                  refine Finset.sum_le_sum fun ω hω ↦ ?_
                  have hω_norm : ‖ω‖ ≤ C₀ + 5 * Real.sqrt x := by
                    have h1 := hnorm_le j ω (Or.inl (fiberF_neg_one_subset_preimageAt j hω))
                    linarith
                  have hdiv_le : ‖ω / (x : ℂ)‖ ≤ 1 / 2 := by
                    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
                      div_le_iff₀ hx_pos]
                    linarith
                  calc |Real.log ‖1 - ω / (x : ℂ)‖|
                      ≤ 2 * ‖ω / (x : ℂ)‖ := abs_realLog_norm_one_sub_le_of_half hdiv_le
                    _ ≤ 2 * (C₀ + 5 * Real.sqrt x) / x := by
                        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le,
                          ← mul_div_assoc]
                        exact div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hω_norm (show (0 : ℝ) ≤ 2 by norm_num))
                          hx_pos.le
              _ = ((fiberF j (-1)).card : ℝ) * (2 * (C₀ + 5 * Real.sqrt x) / x) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          calc (1 / (3 : ℝ) ^ (j + 1)) * |∑ ω ∈ fiberF j (-1), Real.log ‖1 - ω / (x : ℂ)‖|
              ≤ (1 / (3 : ℝ) ^ (j + 1)) *
                  (((fiberF j (-1)).card : ℝ) * (2 * (C₀ + 5 * Real.sqrt x) / x)) :=
                mul_le_mul_of_nonneg_left hinner (by positivity)
            _ = ((1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ)) *
                  (2 * (C₀ + 5 * Real.sqrt x) / x) := by ring
      _ = (∑ j ∈ Finset.range N, (1 / (3 : ℝ) ^ (j + 1)) * ((fiberF j (-1)).card : ℝ)) *
            (2 * (C₀ + 5 * Real.sqrt x) / x) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (2 * (C₀ + 5 * Real.sqrt x) / x) :=
          mul_le_mul_of_nonneg_right hsum_w (by positivity)
      _ = 2 * (C₀ + 5 * Real.sqrt x) / x := one_mul _
  have htail_entry : ∀ k : ℕ,
      |f (k + N)| ≤ ((2 : ℝ) / 3) ^ (N + k) * Real.log x +
        ((2 : ℝ) / 3) ^ (N + k) * (A₀ + B₀ * ((N + k : ℕ) : ℝ)) := by
    intro k
    dsimp [f]
    rw [abs_mul, abs_of_pos (by positivity)]
    have hinner :
        |∑ ω ∈ fiberF (k + N) (-1), Real.log ‖1 - ω / (x : ℂ)‖| ≤
          (2 : ℝ) ^ (k + N) * (Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ))) := by
      calc |∑ ω ∈ fiberF (k + N) (-1), Real.log ‖1 - ω / (x : ℂ)‖|
          ≤ ∑ ω ∈ fiberF (k + N) (-1), |Real.log ‖1 - ω / (x : ℂ)‖| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ fiberF (k + N) (-1), (Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            have hd := hdist ω (subset_closure (fiberF_neg_one_subset_allZerosSet (k + N) hω))
              x hx_pos.le
            rw [dist_comm, dist_eq_norm] at hd
            have hlo : Q / x ≤ ‖(1 : ℂ) - ω / (x : ℂ)‖ := by
              have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
              have hquot_eq : (1 : ℂ) - ω / (x : ℂ) = ((x : ℂ) - ω) / (x : ℂ) := by
                rw [one_sub_div hx_ne]
              rw [hquot_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
              exact div_le_div_of_nonneg_right hd.le hx_pos.le
            have hω_bound := hnorm_le (k + N) ω
              (Or.inl (fiberF_neg_one_subset_preimageAt (k + N) hω))
            have hhi : ‖(1 : ℂ) - ω / (x : ℂ)‖ ≤ 1 + C₀ + 5 * ((N + k : ℕ) : ℝ) := by
              have h1 : ‖(1 : ℂ) - ω / (x : ℂ)‖ ≤ 1 + ‖ω‖ / x := by
                have := norm_sub_le (1 : ℂ) (ω / (x : ℂ))
                rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at this
                exact this
              have h2 : ‖ω‖ / x ≤ ‖ω‖ / 1 :=
                div_le_div_of_nonneg_left (norm_nonneg ω) zero_lt_one (by linarith)
              have hcast : ((k + N : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) := by
                push_cast; ring
              rw [hcast] at hω_bound
              linarith
            have hlog_bound := abs_realLog_le_of_bounds (div_pos hQ hx_pos) hlo hhi
            rw [Real.log_div hQ.ne' hx_pos.ne'] at hlog_bound
            have habs_sub : |Real.log Q - Real.log x| ≤ |Real.log Q| + Real.log x := by
              calc |Real.log Q - Real.log x|
                  ≤ |Real.log Q| + |Real.log x| := abs_sub (Real.log Q) (Real.log x)
                _ = |Real.log Q| + Real.log x := by
                    rw [abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ x))]
            dsimp [A₀, B₀]
            linarith
        _ = (2 : ℝ) ^ (k + N) * (Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ))) := by
            rw [Finset.sum_const, card_fiberF_neg_one, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hcoeff :
        (1 / (3 : ℝ) ^ (k + N + 1)) * (2 : ℝ) ^ (k + N) ≤ ((2 : ℝ) / 3) ^ (N + k) := by
      rw [Nat.add_comm k N, div_pow, pow_succ]
      calc (1 / ((3 : ℝ) ^ (N + k) * 3)) * (2 : ℝ) ^ (N + k)
          = ((2 : ℝ) ^ (N + k) / (3 : ℝ) ^ (N + k)) / 3 := by ring
        _ ≤ (2 : ℝ) ^ (N + k) / (3 : ℝ) ^ (N + k) := div_le_self (by positivity) (by norm_num)
    have hnonneg : 0 ≤ Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
      dsimp [A₀, B₀]
      positivity
    calc (1 / (3 : ℝ) ^ (k + N + 1)) *
            |∑ ω ∈ fiberF (k + N) (-1), Real.log ‖1 - ω / (x : ℂ)‖|
        ≤ (1 / (3 : ℝ) ^ (k + N + 1)) *
            ((2 : ℝ) ^ (k + N) * (Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((1 / (3 : ℝ) ^ (k + N + 1)) * (2 : ℝ) ^ (k + N)) *
            (Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ))) := by ring
      _ ≤ ((2 : ℝ) / 3) ^ (N + k) * (Real.log x + (A₀ + B₀ * ((N + k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = ((2 : ℝ) / 3) ^ (N + k) * Real.log x +
            ((2 : ℝ) / 3) ^ (N + k) * (A₀ + B₀ * ((N + k : ℕ) : ℝ)) := by ring
  have hsumm_g1 : Summable (fun k : ℕ ↦ ((2 : ℝ) / 3) ^ (N + k) * Real.log x) := by
    have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (((2 : ℝ) / 3) ^ N * Real.log x)
    exact hg.congr fun k ↦ by rw [pow_add]; ring
  have hsumm_g2 : Summable (fun k : ℕ ↦
      ((2 : ℝ) / 3) ^ (N + k) * (A₀ + B₀ * ((N + k : ℕ) : ℝ))) :=
    (summable_nat_add_iff N).mpr hsumm_full |>.congr fun k ↦ by
      rw [Nat.add_comm N k]
  have htail_bound :
      |∑' k : ℕ, f (k + N)| ≤ 3 * (((2 : ℝ) / 3) ^ N * Real.log x) + tailWeight N := by
    have htsum_le : |∑' k : ℕ, f (k + N)| ≤ ∑' k : ℕ, |f (k + N)| :=
      Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm (((summable_nat_add_iff N).mpr hsumm_f).norm)
    have htsum_rhs :
        (∑' k : ℕ, |f (k + N)|) ≤
          ∑' k : ℕ, (((2 : ℝ) / 3) ^ (N + k) * Real.log x +
            ((2 : ℝ) / 3) ^ (N + k) * (A₀ + B₀ * ((N + k : ℕ) : ℝ))) :=
      (((summable_nat_add_iff N).mpr hsumm_f).norm).tsum_le_tsum htail_entry
        (hsumm_g1.add hsumm_g2)
    have hgeom_eq : (∑' k : ℕ, ((2 : ℝ) / 3) ^ (N + k) * Real.log x) =
        3 * (((2 : ℝ) / 3) ^ N * Real.log x) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (((2 : ℝ) / 3) ^ N * Real.log x)
      have heq : (fun k : ℕ ↦ (((2 : ℝ) / 3) ^ N * Real.log x) * ((2 : ℝ) / 3) ^ k) =
          (fun k : ℕ ↦ ((2 : ℝ) / 3) ^ (N + k) * Real.log x) := by
        ext k; rw [pow_add]; ring
      rw [← heq, hg.tsum_eq]
      ring
    rw [hsumm_g1.tsum_add hsumm_g2, hgeom_eq] at htsum_rhs
    exact le_trans htsum_le htsum_rhs
  have htri := abs_add_le (∑ j ∈ Finset.range N, f j) (∑' k : ℕ, f (k + N))
  dsimp only [Function.comp_apply]
  change |∑ j ∈ Finset.range N, f j + ∑' k : ℕ, f (k + N)| ≤
    2 * (C₀ + 5 * Real.sqrt x) / x + 3 * (((2 : ℝ) / 3) ^ N * Real.log x) + tailWeight N
  linarith

/-- **Theorem 1.1 (critical asymptotic)**: as $y \to \infty$,
the thermodynamic pressure function satisfies
$\lim_{y \to \infty} \left|p(y) - \frac{3}{4} \log y\right| = 0$. -/
theorem tendsto_pressureFun_sub_three_quarters_log :
    Tendsto (fun y : ℝ ↦ |pressureFun y - (3 / 4 : ℝ) * Real.log y|) atTop (nhds 0) := by
  have hpow4_top : Tendsto (fun y : ℝ ↦ y ^ 4) atTop atTop :=
    tendsto_pow_atTop (by decide : 4 ≠ 0)
  have hm_pow4 :
      Tendsto (fun y : ℝ ↦ |potentialM ((y : ℂ) ^ 4) - Real.log (y ^ 4)|) atTop (nhds 0) := by
    have h1 := (tendsto_potentialM_sub_log.comp hpow4_top).norm
    rw [norm_zero] at h1
    refine h1.congr fun y ↦ ?_
    simp [Real.norm_eq_abs]
  have hm_quarter :
      Tendsto (fun y : ℝ ↦ (1 / 4 : ℝ) * |potentialM ((y : ℂ) ^ 4) - Real.log (y ^ 4)|)
        atTop (nhds 0) := by
    simpa using hm_pow4.const_mul (1 / 4 : ℝ)
  refine hm_quarter.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hlog4 : Real.log (y ^ 4) = 4 * Real.log y := by
    rw [Real.log_pow]; norm_num
  have heq : pressureFun y - (3 / 4 : ℝ) * Real.log y =
      (1 / 4 : ℝ) * (potentialM ((y : ℂ) ^ 4) - Real.log (y ^ 4)) := by
    rw [pressureFun_def, hlog4]
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]

/-! ### Case-1 Disproof of Theorem 1.1 (`L72`) at $y = 0$ -/

/-- As $y \to 0^+$, the thermodynamic pressure $p(y) = \frac{1}{4} m(y^4) - \frac{1}{4} \log y$
diverges to $+\infty$ (Theorem 1.1, `L72`, Case-1 disproof at $y = 0$). -/
theorem tendsto_pressureFun_nhdsWithin_zero_atTop :
    Tendsto pressureFun (𝓝[>] (0 : ℝ)) atTop := by
  have hm_cont : ContinuousWithinAt (fun x : ℝ ↦ potentialM (x : ℂ)) (Set.Ici 0) 0 :=
    (analyticOn_potentialM 0 self_mem_Ici).continuousWithinAt
  have hpow_maps : Tendsto (fun y : ℝ ↦ y ^ 4) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ici 0] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        Eventually.of_forall fun y ↦ show (0 : ℝ) ≤ y ^ 4 by positivity⟩
  have hm_lim :
      Tendsto (fun y : ℝ ↦ (1 / 4 : ℝ) * potentialM ((y : ℂ) ^ 4)) (𝓝[>] (0 : ℝ))
        (nhds ((1 / 4 : ℝ) * potentialM 0)) := by
    simpa only [Function.comp_apply, Complex.ofReal_pow, Complex.ofReal_zero] using
      (hm_cont.tendsto.comp hpow_maps).const_mul (1 / 4 : ℝ)
  rw [Filter.tendsto_atTop]
  intro b
  have hm_bdd : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      (1 / 4 : ℝ) * potentialM 0 - 1 ≤ (1 / 4 : ℝ) * potentialM ((y : ℂ) ^ 4) :=
    hm_lim (Ici_mem_nhds (by linarith))
  have hlog_bdd : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      b - ((1 / 4 : ℝ) * potentialM 0 - 1) ≤ -(1 / 4 : ℝ) * Real.log y := by
    have hneg := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 4)
    refine (Filter.tendsto_atTop.mp hneg (b - ((1 / 4 : ℝ) * potentialM 0 - 1))).mono
      fun y hy ↦ by dsimp only [Function.comp_apply] at hy; linarith
  filter_upwards [hm_bdd, hlog_bdd] with y hy1 hy2
  rw [pressureFun_def]; linarith

/-- **Theorem 1.1 (`L72`) Case-1 disproof**: $p(y)$ is not continuous within $[0, \infty)$ at
$y = 0$. -/
theorem not_continuousWithinAt_pressureFun_Ici_zero :
    ¬ ContinuousWithinAt pressureFun (Set.Ici 0) 0 := by
  intro hc
  have hlim : Tendsto pressureFun (𝓝[>] (0 : ℝ)) (nhds (pressureFun 0)) :=
    hc.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_pressureFun_nhdsWithin_zero_atTop _ hlim

/-- **Theorem 1.1 (`L72`) Case-1 disproof (arbitrary value at $0$)**: for every $c \in \mathbb{R}$,
redefining $p(0) = c$ still fails to make $p$ real-analytic on $[0, \infty)$. -/
theorem not_analyticOn_update_pressureFun_Ici_zero (c : ℝ) :
    ¬ AnalyticOn ℝ (Function.update pressureFun 0 c) (Set.Ici 0) := by
  intro ha
  have hc : ContinuousWithinAt (Function.update pressureFun 0 c) (Set.Ici 0) 0 :=
    (ha 0 self_mem_Ici).continuousWithinAt
  have hlim : Tendsto (Function.update pressureFun 0 c) (𝓝[>] (0 : ℝ)) (nhds c) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have ht : Tendsto (Function.update pressureFun 0 c) (𝓝[>] (0 : ℝ)) atTop := by
    refine tendsto_pressureFun_nhdsWithin_zero_atTop.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (Function.update_of_ne (ne_of_gt hy) c pressureFun).symm
  exact not_tendsto_nhds_of_tendsto_atTop ht _ hlim

/-- **Theorem 1.1 (`L72`) Case-1 disproof**: $p$ is not real-analytic on $[0, \infty)$
(sharp repair: `analyticOn_pressureFun` on $(0, \infty)$). -/
theorem not_analyticOn_pressureFun_Ici_zero :
    ¬ AnalyticOn ℝ pressureFun (Set.Ici 0) := by
  simpa using not_analyticOn_update_pressureFun_Ici_zero (pressureFun 0)

section IntegralFormulas

open MeasureTheory
open scoped Papers.arxiv_2312_05414 OnePoint ENNReal NNReal

private lemma integrable_finsetDiracMeasure (f : OnePoint ℂ → ℝ) (S : Finset ℂ) :
    Integrable f (finsetDiracMeasure S) := by
  rw [finsetDiracMeasure_def]
  refine integrable_finsetSum_measure.mpr fun ω _ ↦ ?_
  rw [diracSphere_def]
  exact integrable_dirac (by simp)

private lemma integral_finsetDiracMeasure (f : OnePoint ℂ → ℝ) (S : Finset ℂ) :
    ∫ t, f t ∂finsetDiracMeasure S = ∑ ω ∈ S, f (↑ω : OnePoint ℂ) := by
  rw [finsetDiracMeasure_def, integral_finsetSum_measure fun ω _ ↦ by
    rw [diracSphere_def]; exact integrable_dirac (by simp)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [diracSphere_def, integral_dirac]

private lemma setIntegral_sub_toSignedMeasure_compl_infty
    {μ₁ μ₂ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : OnePoint ℂ → ℝ} (hf_infty : f (∞ : OnePoint ℂ) = 0)
    (hf₁ : Integrable f μ₁) (hf₂ : Integrable f μ₂) :
    (∫ᵛ t in ({(∞ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)),
        f t ∂<•(μ₁.toSignedMeasure - μ₂.toSignedMeasure)) =
      (∫ t, f t ∂μ₁) - ∫ t, f t ∂μ₂ := by
  let S : Set (OnePoint ℂ) := ({(∞ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))
  have hS : MeasurableSet S := (MeasurableSet.singleton (∞ : OnePoint ℂ)).compl
  have h_int₁ : μ₁.toSignedMeasure.Integrable f := by
    change MeasureTheory.Integrable f μ₁.toSignedMeasure.variation
    rwa [Measure.variation_toSignedMeasure]
  have h_int₂ : μ₂.toSignedMeasure.Integrable f := by
    change MeasureTheory.Integrable f μ₂.toSignedMeasure.variation
    rwa [Measure.variation_toSignedMeasure]
  rw [VectorMeasure.restrict_sub,
    VectorMeasure.integral_sub_vectorMeasure h_int₁.integrableOn h_int₂.integrableOn]
  have h_eq : ∀ (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ],
      μ.toSignedMeasure.Integrable f →
      (∫ᵛ t in S, f t ∂<•μ.toSignedMeasure) = ∫ t, f t ∂μ := by
    intro μ _ hμ
    have hcompl : (∫ᵛ t in Sᶜ, f t ∂<•μ.toSignedMeasure) = 0 := by
      refine VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have ht_eq : t = (∞ : OnePoint ℂ) := by simpa [S] using ht
      rw [ht_eq, hf_infty]
    have hsum := VectorMeasure.setIntegral_add_compl (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
      hS hμ
    rw [hcompl, add_zero] at hsum
    rw [hsum, VectorMeasure.integral_toSignedMeasure]
  rw [h_eq μ₁ h_int₁, h_eq μ₂ h_int₂]

/-- **Section 7 (eq. (7.2))**: integral representation of the logarithmic potential $m(x)$ over
$\mathbb{C} = \widehat{\mathbb{C}} \setminus \{\infty\}$ against the limiting Laplacian signed
measure $\mu_\infty$, for every $x \notin \overline{\mathrm{allZerosSet}}$. -/
theorem potentialM_eq_setIntegral_muLimitMeasure {x : ℂ} (hx : x ∉ closure allZerosSet) :
    (∫ᵛ t in ({(∞ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)),
        OnePoint.elim t (0 : ℝ) (fun z : ℂ ↦ Real.log ‖x - z‖) ∂<•muLimitMeasure) =
      potentialM x := by
  let f : OnePoint ℂ → ℝ := fun t ↦ OnePoint.elim t (0 : ℝ) (fun z : ℂ ↦ Real.log ‖x - z‖)
  have hf_infty : f (∞ : OnePoint ℂ) = 0 := rfl
  have hf_neg : Integrable f diracInfty := by
    rw [diracInfty_def]
    exact integrable_dirac (by simp)
  have hint_neg : ∫ t, f t ∂diracInfty = 0 := by
    rw [diracInfty_def, integral_dirac, hf_infty]
  let μj : ℕ → Measure (OnePoint ℂ) := fun j ↦
    (1 / (3 : ℝ≥0) ^ (j + 1)) • finsetDiracMeasure (fiberF j (-1))
  have hf_j : ∀ j : ℕ, Integrable f (μj j) := fun j ↦
    (integrable_finsetDiracMeasure f (fiberF j (-1))).smul_measure_nnreal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hx)
  obtain ⟨C₀, _, hnorm_le⟩ := exists_const_norm_le_of_mem_preimage_union
  have hnorm_bound : ∀ j : ℕ,
      ∫ t, ‖f t‖ ∂μj j ≤ ((2 : ℝ) / 3) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
    intro j
    dsimp [μj]
    rw [integral_smul_nnreal_measure, integral_finsetDiracMeasure, NNReal.smul_def, smul_eq_mul]
    push_cast
    have hsum_le :
        ∑ ω ∈ fiberF j (-1), ‖f (↑ω : OnePoint ℂ)‖ ≤
          (2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
      calc ∑ ω ∈ fiberF j (-1), ‖f (↑ω : OnePoint ℂ)‖
          ≤ ∑ _ ∈ fiberF j (-1), (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            have hω_all : ω ∈ allZerosSet := fiberF_neg_one_subset_allZerosSet j hω
            have hδ_le : δ ≤ ‖x - ω‖ := by
              by_contra hlt
              push Not at hlt
              have hmem : ω ∈ Metric.ball x δ := by
                rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
              exact hball hmem (subset_closure hω_all)
            have hω_bound := hnorm_le j ω (Or.inl (fiberF_neg_one_subset_preimageAt j hω))
            have hhi : ‖x - ω‖ ≤ ‖x‖ + C₀ + 5 * (j : ℝ) := by
              calc ‖x - ω‖ ≤ ‖x‖ + ‖ω‖ := norm_sub_le x ω
                _ ≤ ‖x‖ + (C₀ + 5 * (j : ℝ)) := by linarith
                _ = ‖x‖ + C₀ + 5 * (j : ℝ) := by ring
            have hlog := abs_realLog_le_of_bounds hδ hδ_le hhi
            have hfω : f (↑ω : OnePoint ℂ) = Real.log ‖x - ω‖ := rfl
            rw [hfω, Real.norm_eq_abs]
            linarith
        _ = (2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
            rw [Finset.sum_const, card_fiberF_neg_one, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hnonneg : 0 ≤ |Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ) := by positivity
    calc (1 / (3 : ℝ) ^ (j + 1)) * ∑ ω ∈ fiberF j (-1), ‖f (↑ω : OnePoint ℂ)‖
        ≤ (1 / (3 : ℝ) ^ (j + 1)) *
            ((2 : ℝ) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((1 / (3 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ j) * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) := by
          ring
      _ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log δ| + (‖x‖ + C₀) + 5 * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (coeff_div_three_pow_le j) hnonneg
  have hsumm_norm : Summable (fun j : ℕ ↦ ∫ t, ‖f t‖ ∂μj j) :=
    Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_bound
      (by simpa [add_assoc] using summable_two_thirds_mul_linear (|Real.log δ| + (‖x‖ + C₀)) 5)
  have hf_sum : Integrable f (Measure.sum μj) := integrable_sum_measure hf_j hsumm_norm
  have hf_pos : Integrable f muLimitPosMeasure := by
    rw [muLimitPosMeasure_def]
    exact hf_sum
  have hint_pos : ∫ t, f t ∂muLimitPosMeasure = potentialM x := by
    rw [muLimitPosMeasure_def, integral_sum_measure hf_sum, potentialM_def]
    refine tsum_congr fun j ↦ ?_
    dsimp [μj]
    rw [integral_smul_nnreal_measure, integral_finsetDiracMeasure, NNReal.smul_def, smul_eq_mul]
    push_cast
    rfl
  have := isFiniteMeasure_muLimitPos
  have := isFiniteMeasure_diracInfty
  rw [muLimitMeasure_def, setIntegral_sub_toSignedMeasure_compl_infty hf_infty hf_pos hf_neg,
    hint_pos, hint_neg, sub_zero]

private lemma pairwiseDisjoint_quarticFiber_aux (S : Set ℂ) :
    S.PairwiseDisjoint quarticFiber := by
  intro w₁ _ w₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_quarticFiber] at hz₁ hz₂
  exact hne (hz₁.symm.trans hz₂)

private lemma sum_quarticFiber_log {u w : ℂ} (hw : w ≠ 0) (hu : u ^ 4 ≠ w) :
    ∑ ω ∈ quarticFiber w, Real.log ‖u - ω‖ = Real.log ‖u ^ 4 - w‖ := by
  let P : ℂ[X] := X ^ 4 - C w
  have hP_monic : P.Monic := by
    refine (monic_X_pow 4).sub_of_left (lt_of_le_of_lt degree_C_le ?_)
    rw [degree_X_pow]
    decide
  have hP_deg : P.natDegree = 4 := by
    dsimp [P]
    rw [natDegree_sub_C, natDegree_X_pow]
  have hP_nodup : P.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    have hcard_fin : P.roots.toFinset.card = 4 := card_quarticFiber hw
    have hcard_le : P.roots.card ≤ 4 := by
      simpa [hP_deg] using Polynomial.card_roots' P
    have hle_fin : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    omega
  have hP_prod : P = ∏ ω ∈ quarticFiber w, (X - C ω) := by
    have hs := (IsAlgClosed.splits P).eq_prod_roots
    rw [hP_monic.leadingCoeff, map_one, one_mul] at hs
    change P = (Multiset.map (fun ω ↦ X - C ω) P.roots.toFinset.val).prod
    rw [Multiset.toFinset_val, hP_nodup.dedup]
    exact hs
  have heval : u ^ 4 - w = ∏ ω ∈ quarticFiber w, (u - ω) := by
    have h := congr_arg (fun q : ℂ[X] ↦ q.eval u) hP_prod
    simpa [P, eval_prod] using h
  have hne : ∀ ω ∈ quarticFiber w, ‖u - ω‖ ≠ 0 := by
    intro ω hω h0
    rw [norm_eq_zero, sub_eq_zero] at h0
    rw [mem_quarticFiber] at hω
    exact hu (by rw [h0, hω])
  rw [heval, norm_prod, Real.log_prod hne]

/-- **Section 1.3 (eq. (1.6))**: integral representation of the thermodynamic pressure function
$p(y)$ over $\mathbb{C} = \widehat{\mathbb{C}} \setminus \{\infty\}$ against the limiting
Laplacian signed measure $\zeta_\infty$, for every $y \in (0, \infty)$. -/
theorem pressureFun_eq_setIntegral_zetaLimitMeasure {y : ℝ} (hy : 0 < y) :
    (∫ᵛ t in ({(∞ : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)),
        OnePoint.elim t (0 : ℝ) (fun z : ℂ ↦ Real.log ‖(y : ℂ) - z‖) ∂<•zetaLimitMeasure) =
      pressureFun y := by
  let g : OnePoint ℂ → ℝ := fun t ↦ OnePoint.elim t (0 : ℝ) (fun z : ℂ ↦ Real.log ‖(y : ℂ) - z‖)
  have hg_infty : g (∞ : OnePoint ℂ) = 0 := rfl
  have hg_neg : Integrable g zetaNegMeasure := by
    rw [zetaNegMeasure_def]
    exact (integrable_dirac (by simp)).smul_measure_nnreal.add_measure
      (integrable_dirac (by simp)).smul_measure_nnreal
  have hint_neg : ∫ t, g t ∂zetaNegMeasure = (1 / 4 : ℝ) * Real.log y := by
    rw [zetaNegMeasure_def, diracSphere_def, diracInfty_def,
      integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
        (integrable_dirac (by simp)).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, hg_infty,
      NNReal.smul_def, smul_eq_mul, NNReal.smul_def, smul_eq_mul]
    push_cast
    have hg0 : g (↑(0 : ℂ) : OnePoint ℂ) = Real.log y := by
      change Real.log ‖(y : ℂ) - 0‖ = Real.log y
      rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hy.le]
    rw [hg0, mul_zero, add_zero]
  let νj : ℕ → Measure (OnePoint ℂ) := fun j ↦
    (1 / (4 * (3 : ℝ≥0) ^ (j + 1))) • finsetDiracMeasure (fiberZ_neg1 j)
  have hg_j : ∀ j : ℕ, Integrable g (νj j) := fun j ↦
    (integrable_finsetDiracMeasure g (fiberZ_neg1 j)).smul_measure_nnreal
  obtain ⟨Q, hQ, hdist⟩ := exists_pos_dist_closure_allZerosSet_nonnegReal
  obtain ⟨C₀, _, hnorm_le⟩ := exists_const_norm_le_of_mem_preimage_union
  let My : ℝ := y ^ 3 + y ^ 2 * (2 * y + 1) + y * (2 * y + 1) ^ 2 + (2 * y + 1) ^ 3
  have hMy_pos : 0 < My := by dsimp [My]; positivity
  let δy : ℝ := min 1 (Q / My)
  have hδy_pos : 0 < δy := lt_min one_pos (div_pos hQ hMy_pos)
  have hnorm_bound : ∀ j : ℕ,
      ∫ t, ‖g t‖ ∂νj j ≤ ((2 : ℝ) / 3) ^ j * (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ)) := by
    intro j
    dsimp [νj]
    rw [integral_smul_nnreal_measure, integral_finsetDiracMeasure, NNReal.smul_def, smul_eq_mul]
    push_cast
    have hsum_le :
        ∑ ω ∈ fiberZ_neg1 j, ‖g (↑ω : OnePoint ℂ)‖ ≤
          4 * (2 : ℝ) ^ j * (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ)) := by
      calc ∑ ω ∈ fiberZ_neg1 j, ‖g (↑ω : OnePoint ℂ)‖
          ≤ ∑ _ ∈ fiberZ_neg1 j, (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ)) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            rw [fiberZ_neg1_def, Finset.mem_biUnion] at hω
            rcases hω with ⟨w, hw, hωw⟩
            rw [mem_quarticFiber] at hωw
            have hδ_le : δy ≤ ‖(y : ℂ) - ω‖ := by
              rcases le_or_gt (2 * y + 1) ‖ω‖ with hbig | hsmall
              · have htri : ‖ω‖ - ‖(y : ℂ)‖ ≤ ‖(y : ℂ) - ω‖ := by
                  rw [norm_sub_rev]; exact norm_sub_norm_le ω (y : ℂ)
                rw [Complex.norm_real, Real.norm_of_nonneg hy.le] at htri
                exact le_trans (min_le_left _ _) (by linarith)
              · have hpoly_eq : (y : ℂ) ^ 4 - w =
                    ((y : ℂ) - ω) * ((y : ℂ) ^ 3 + (y : ℂ) ^ 2 * ω + (y : ℂ) * ω ^ 2 + ω ^ 3) := by
                  rw [← hωw]; ring
                have hQ_lt : Q < ‖(y : ℂ) ^ 4 - w‖ := by
                  have hd := hdist w (subset_closure (fiberF_neg_one_subset_allZerosSet j hw))
                    (y ^ 4) (by positivity)
                  rw [dist_comm, dist_eq_norm] at hd
                  simpa using hd
                have hfac_le :
                    ‖(y : ℂ) ^ 3 + (y : ℂ) ^ 2 * ω + (y : ℂ) * ω ^ 2 + ω ^ 3‖ ≤ My := by
                  have h1 := norm_add_le ((y : ℂ) ^ 3 + (y : ℂ) ^ 2 * ω + (y : ℂ) * ω ^ 2) (ω ^ 3)
                  have h2 := norm_add_le ((y : ℂ) ^ 3 + (y : ℂ) ^ 2 * ω) ((y : ℂ) * ω ^ 2)
                  have h3 := norm_add_le ((y : ℂ) ^ 3) ((y : ℂ) ^ 2 * ω)
                  have hy_norm : ‖(y : ℂ)‖ = y := by
                    rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
                  simp only [norm_mul, norm_pow, hy_norm] at h1 h2 h3
                  have hω2 : ‖ω‖ ^ 2 ≤ (2 * y + 1) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg ω) hsmall.le 2
                  have hω3 : ‖ω‖ ^ 3 ≤ (2 * y + 1) ^ 3 :=
                    pow_le_pow_left₀ (norm_nonneg ω) hsmall.le 3
                  dsimp [My]
                  nlinarith [norm_nonneg ω]
                have hQ_le : Q ≤ ‖(y : ℂ) - ω‖ * My := by
                  have hm := hpoly_eq ▸ hQ_lt
                  rw [norm_mul] at hm
                  exact le_trans hm.le (mul_le_mul_of_nonneg_left hfac_le (norm_nonneg _))
                exact le_trans (min_le_right _ _) ((div_le_iff₀ hMy_pos).mpr hQ_le)
            have hω_le : ‖ω‖ ≤ 1 + C₀ + 5 * (j : ℝ) := by
              have hw_norm := hnorm_le j w (Or.inl (fiberF_neg_one_subset_preimageAt j hw))
              have hpow4 : ‖ω‖ ^ 4 = ‖w‖ := by rw [← norm_pow, hωw]
              rcases le_or_gt ‖ω‖ 1 with h1 | h1
              · linarith [norm_nonneg w]
              · have hle4 : ‖ω‖ ≤ ‖ω‖ ^ 4 :=
                  le_self_pow₀ h1.le (by decide : 4 ≠ 0)
                linarith
            have hhi : ‖(y : ℂ) - ω‖ ≤ y + 1 + C₀ + 5 * (j : ℝ) := by
              have hy_norm : ‖(y : ℂ)‖ = y := by
                rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
              calc ‖(y : ℂ) - ω‖ ≤ ‖(y : ℂ)‖ + ‖ω‖ := norm_sub_le (y : ℂ) ω
                _ ≤ y + (1 + C₀ + 5 * (j : ℝ)) := by linarith
                _ = y + 1 + C₀ + 5 * (j : ℝ) := by ring
            have hlog := abs_realLog_le_of_bounds hδy_pos hδ_le hhi
            have hgω : g (↑ω : OnePoint ℂ) = Real.log ‖(y : ℂ) - ω‖ := rfl
            rw [hgω, Real.norm_eq_abs]
            linarith
        _ = 4 * (2 : ℝ) ^ j * (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ)) := by
            rw [Finset.sum_const, card_fiberZ_neg1, nsmul_eq_mul]
            push_cast
            ring
    have hcoeff : (1 / (4 * (3 : ℝ) ^ (j + 1))) * (4 * (2 : ℝ) ^ j) ≤ ((2 : ℝ) / 3) ^ j := by
      calc (1 / (4 * (3 : ℝ) ^ (j + 1))) * (4 * (2 : ℝ) ^ j)
          = (1 / (3 : ℝ) ^ (j + 1)) * (2 : ℝ) ^ j := by ring
        _ ≤ ((2 : ℝ) / 3) ^ j := coeff_div_three_pow_le j
    have hnonneg : 0 ≤ |Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ) := by positivity
    calc (1 / (4 * (3 : ℝ) ^ (j + 1))) * ∑ ω ∈ fiberZ_neg1 j, ‖g (↑ω : OnePoint ℂ)‖
        ≤ (1 / (4 * (3 : ℝ) ^ (j + 1))) *
            (4 * (2 : ℝ) ^ j * (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((1 / (4 * (3 : ℝ) ^ (j + 1))) * (4 * (2 : ℝ) ^ j)) *
            (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ)) := by ring
      _ ≤ ((2 : ℝ) / 3) ^ j * (|Real.log δy| + (y + 1 + C₀) + 5 * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
  have hsumm_norm : Summable (fun j : ℕ ↦ ∫ t, ‖g t‖ ∂νj j) :=
    Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_bound
      (by simpa [add_assoc] using summable_two_thirds_mul_linear (|Real.log δy| + (y + 1 + C₀)) 5)
  have hg_sum : Integrable g (Measure.sum νj) := integrable_sum_measure hg_j hsumm_norm
  have hg_pos : Integrable g zetaLimitPosMeasure := by
    rw [zetaLimitPosMeasure_def]
    exact hg_sum
  have hy4_not_cl : ((y : ℂ) ^ 4) ∉ closure allZerosSet := by
    intro hmem
    have hd := hdist ((y : ℂ) ^ 4) hmem (y ^ 4) (by positivity)
    have hcast : ((y : ℂ) ^ 4) = ((y ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, dist_self] at hd
    linarith
  have hint_pos : ∫ t, g t ∂zetaLimitPosMeasure = (1 / 4 : ℝ) * potentialM ((y : ℂ) ^ 4) := by
    rw [zetaLimitPosMeasure_def, integral_sum_measure hg_sum, potentialM_def, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp [νj]
    rw [integral_smul_nnreal_measure, integral_finsetDiracMeasure, NNReal.smul_def, smul_eq_mul]
    push_cast
    have hsum_q :
        ∑ ω ∈ fiberZ_neg1 j, g (↑ω : OnePoint ℂ) =
          ∑ w ∈ fiberF j (-1), Real.log ‖(y : ℂ) ^ 4 - w‖ := by
      rw [fiberZ_neg1_def, Finset.sum_biUnion (pairwiseDisjoint_quarticFiber_aux _)]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw0 : w ≠ 0 := fun h0 ↦ zero_notMem_fiberF_neg_one j (h0 ▸ hw)
      have hyw : (y : ℂ) ^ 4 ≠ w := fun h0 ↦
        hy4_not_cl (subset_closure (h0 ▸ fiberF_neg_one_subset_allZerosSet j hw))
      simpa [g] using sum_quarticFiber_log hw0 hyw
    rw [hsum_q]
    ring
  have := isFiniteMeasure_zetaLimitPos
  have := isFiniteMeasure_zetaNeg
  rw [zetaLimitMeasure_def, setIntegral_sub_toSignedMeasure_compl_infty hg_infty hg_pos hg_neg,
    hint_pos, hint_neg, pressureFun_def]

end IntegralFormulas

end Papers.arxiv_2312_05414

end
