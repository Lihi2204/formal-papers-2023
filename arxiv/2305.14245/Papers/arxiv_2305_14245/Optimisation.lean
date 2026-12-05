module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Optimal Resetting Strategies for Mean First Passage Time

Formalization of Section 4.1 and Appendix E of García-Valladares et al. (`arXiv:2305.14245v2`),
analyzing the minimization of the disorder-averaged mean first passage time
$\tau^{(1)}(p; \alpha_+, \alpha_-)$.

## Main results

- `hasDerivAt_mfptPlus_left`, `strictMonoOn_mfptPlus_left`, `hasDerivAt_mfptPlus_right`,
  `strictAntiOn_mfptPlus_right`: strict monotonicity of $F_1(\alpha_+, \alpha_-)$ in $\alpha_+$
  and strict antitonicity in $\alpha_-$.
- `mfptEnsemble_zero_gt_half`, `mfptEnsemble_one_gt_half`, `tendsto_mfptEnsemble_zero`,
  `tendsto_mfptEnsemble_one`: sharp lower bound $1/2$ and extreme limits at $p \in \{0, 1\}$.
- `mfptEnsemble_symm`, `tendsto_mfptEnsemble_boundary`, `exists_globalMin_mfptEnsemble`:
  reflection symmetry $p \leftrightarrow 1 - p$, boundary divergence, and existence of an interior
  global minimizer $(\widetilde{\alpha}_+, \widetilde{\alpha}_-) \in (0, \infty)^2$ for
  $p \in (0, 1)$ satisfying the first-order stationarity conditions.
- `mfptEnsemble_eq_symm_add_anti`, `optimalHomogeneousRate_mem_Ioo`,
  `optimalHomogeneousRate_eq`, `optimalHomogeneousRate_unique_min`, `grad_mfptAnti_at_opt`,
  `hessian_mfptSymm_at_opt`, `nearHalf_linear_stationarity`, `nearHalf_secondOrder_identity`,
  `nearHalf_secondOrder_expansion`: exact perturbation analysis near maximum uncertainty
  $p = 1/2 + \delta p$.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Section 4.1
  (`eq:MFPT1`–`eq:MFPT-opt`) and Appendix E (`ap:asymp-MFPT`, `eq:F-symm`–`eq:tau-near12-coeffs`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

open Asymptotics Filter Set
open scoped Topology

/-! ### Auxiliary elementary inequalities and identities -/

private lemma x_cosh_sub_sinh_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x := by
  have hmono : StrictMonoOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun u ↦ u * Real.cosh u - Real.sinh u) (t * Real.sinh t) t := by
      convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
        using 1
      ring
    rw [hd.deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 = 0 := by simp
  linarith [hmono self_mem_Ici hx.le hx]

private lemma x_sinh_sub_two_cosh_sub_one_pos {x : ℝ} (hx : 0 < x) :
    0 < x * Real.sinh x - 2 * (Real.cosh x - 1) := by
  have hmono : StrictMonoOn (fun t ↦ t * Real.sinh t - 2 * (Real.cosh t - 1)) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun u ↦ u * Real.sinh u - 2 * (Real.cosh u - 1))
        (t * Real.cosh t - Real.sinh t) t := by
      convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_sinh t)).sub
        (((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2) using 1
      ring
    rw [hd.deriv]
    exact x_cosh_sub_sinh_pos ht
  have h0 : (0 : ℝ) * Real.sinh 0 - 2 * (Real.cosh 0 - 1) = 0 := by simp
  linarith [hmono self_mem_Ici hx.le hx]

private lemma sinh_gt_self {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hmono : StrictMonoOn (fun t ↦ Real.sinh t - t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun u ↦ Real.sinh u - u) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
    rw [hd.deriv]
    exact sub_pos.mpr (Real.one_lt_cosh.mpr ht.ne')
  have h0 : Real.sinh 0 - 0 = 0 := by simp
  linarith [hmono self_mem_Ici hx.le hx]

private lemma half_lt_cosh_sub_one_div_sq {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < (Real.cosh x - 1) / x ^ 2 := by
  have hmono : StrictMonoOn (fun t ↦ Real.cosh t - 1 - t ^ 2 / 2) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun u ↦ Real.cosh u - 1 - u ^ 2 / 2) (Real.sinh t - t) t := by
      convert ((Real.hasDerivAt_cosh t).sub_const 1).sub
        ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    rw [hd.deriv]
    exact sub_pos.mpr (sinh_gt_self ht)
  have h0 : Real.cosh 0 - 1 - (0 : ℝ) ^ 2 / 2 = 0 := by simp
  have hgt : 0 < Real.cosh x - 1 - x ^ 2 / 2 := by
    linarith [hmono self_mem_Ici hx.le hx]
  rw [div_lt_div_iff₀ zero_lt_two (sq_pos_of_pos hx)]
  linarith

private lemma mfptPlus_eq_split {αPlus αMinus : ℝ} (hPlus : αPlus ≠ 0) :
    mfptPlus αPlus αMinus =
      (Real.cosh αPlus - 1) / αPlus ^ 2 + Real.sinh αPlus / (αPlus * αMinus) := by
  rw [mfptPlus_def]
  field_simp [hPlus]
  ring

private lemma mfptPlus_gt_half {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    (1 / 2 : ℝ) < mfptPlus αPlus αMinus := by
  rw [mfptPlus_eq_split hPlus.ne']
  have h1 : (1 / 2 : ℝ) < (Real.cosh αPlus - 1) / αPlus ^ 2 := half_lt_cosh_sub_one_div_sq hPlus
  have h2 : 0 < Real.sinh αPlus / (αPlus * αMinus) :=
    div_pos (Real.sinh_pos_iff.mpr hPlus) (mul_pos hPlus hMinus)
  linarith

private lemma mfptPlus_gt_inv {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    αMinus⁻¹ < mfptPlus αPlus αMinus := by
  rw [mfptPlus_eq_split hPlus.ne']
  have h1 : 0 < (Real.cosh αPlus - 1) / αPlus ^ 2 := by
    linarith [half_lt_cosh_sub_one_div_sq hPlus]
  have h2 : αMinus⁻¹ < Real.sinh αPlus / (αPlus * αMinus) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hMinus (mul_pos hPlus hMinus), one_mul]
    have hsinh := sinh_gt_self hPlus
    nlinarith
  linarith

private lemma mfptPlus_ge_exp_bound {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    (Real.exp αPlus / 2 - 1) / αPlus ^ 2 ≤ mfptPlus αPlus αMinus := by
  rw [mfptPlus_eq_split hPlus.ne']
  have hcosh : Real.exp αPlus / 2 ≤ Real.cosh αPlus := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-αPlus)
    linarith
  have h1 : (Real.exp αPlus / 2 - 1) / αPlus ^ 2 ≤ (Real.cosh αPlus - 1) / αPlus ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg αPlus)
  have h2 : 0 ≤ Real.sinh αPlus / (αPlus * αMinus) :=
    div_nonneg (Real.sinh_pos_iff.mpr hPlus).le (mul_pos hPlus hMinus).le
  linarith

private lemma tendsto_sinh_div_self :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivWithinAt Real.sinh 1 (Ioi 0) 0 := by
    simpa using (Real.hasDerivAt_sinh 0).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hset : Ioi (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp
  rw [hset] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [slope_def_field]

private lemma tendsto_cosh_sub_one_div_sq :
    Tendsto (fun x : ℝ ↦ (Real.cosh x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using
        tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id (x := (0 : ℝ))).div_const 2)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_pos hx zero_lt_two
  have hsq : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sinh (x / 2) / (x / 2)) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.mul ((tendsto_sinh_div_self.comp hhalf).pow 2)
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
  have hcosh : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2)
    have hsq2 := Real.cosh_sq_sub_sinh_sq (x / 2)
    have hx2 : 2 * (x / 2) = x := by ring
    rw [hx2] at h2
    linarith
  rw [hcosh]
  field_simp [hx0]

/-! ### 1. Monotonicity of $F_1(\alpha_+, \alpha_-)$ and extreme cases $p = 0, 1$ -/

/-- Partial derivative of the quenched MFPT $F_1(\alpha_+, \alpha_-)$ with respect to $\alpha_+$. -/
theorem hasDerivAt_mfptPlus_left {αPlus αMinus : ℝ} (hPlus : αPlus ≠ 0) (hMinus : αMinus ≠ 0) :
    HasDerivAt (fun x ↦ mfptPlus x αMinus)
      ((αPlus * Real.sinh αPlus - 2 * (Real.cosh αPlus - 1)) / αPlus ^ 3 +
        (αPlus * Real.cosh αPlus - Real.sinh αPlus) / (αPlus ^ 2 * αMinus)) αPlus := by
  have h1 : HasDerivAt (fun x ↦ (Real.cosh x - 1) / x ^ 2)
      ((Real.sinh αPlus * αPlus ^ 2 - (Real.cosh αPlus - 1) * (2 * αPlus)) / (αPlus ^ 2) ^ 2)
      αPlus := by
    refine ((Real.hasDerivAt_cosh αPlus).sub_const 1).div ?_ (pow_ne_zero 2 hPlus)
    convert hasDerivAt_pow 2 αPlus using 1
    ring
  have h2 : HasDerivAt (fun x ↦ Real.sinh x / (x * αMinus))
      ((Real.cosh αPlus * (αPlus * αMinus) - Real.sinh αPlus * (1 * αMinus)) /
        (αPlus * αMinus) ^ 2) αPlus :=
    (Real.hasDerivAt_sinh αPlus).div ((hasDerivAt_id' αPlus).mul_const αMinus)
      (mul_ne_zero hPlus hMinus)
  have hev : (fun x ↦ mfptPlus x αMinus) =ᶠ[𝓝 αPlus]
      (fun x ↦ (Real.cosh x - 1) / x ^ 2 + Real.sinh x / (x * αMinus)) := by
    filter_upwards [eventually_ne_nhds hPlus] with x hx
    exact mfptPlus_eq_split hx
  refine (h1.add h2).congr_of_eventuallyEq hev |>.congr_deriv ?_
  field_simp [hPlus, hMinus]

/-- For $\alpha_+, \alpha_- > 0$, $\partial_{\alpha_+} F_1(\alpha_+, \alpha_-) > 0$. -/
theorem deriv_mfptPlus_left_pos {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    0 < deriv (fun x ↦ mfptPlus x αMinus) αPlus := by
  rw [(hasDerivAt_mfptPlus_left hPlus.ne' hMinus.ne').deriv]
  have ht1 : 0 < (αPlus * Real.sinh αPlus - 2 * (Real.cosh αPlus - 1)) / αPlus ^ 3 :=
    div_pos (x_sinh_sub_two_cosh_sub_one_pos hPlus) (pow_pos hPlus 3)
  have ht2 : 0 < (αPlus * Real.cosh αPlus - Real.sinh αPlus) / (αPlus ^ 2 * αMinus) :=
    div_pos (x_cosh_sub_sinh_pos hPlus) (mul_pos (sq_pos_of_pos hPlus) hMinus)
  linarith

/-- For fixed $\alpha_- > 0$, $\alpha_+ \mapsto F_1(\alpha_+, \alpha_-)$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_mfptPlus_left {αMinus : ℝ} (hMinus : 0 < αMinus) :
    StrictMonoOn (fun αPlus ↦ mfptPlus αPlus αMinus) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · intro x hx
    exact (hasDerivAt_mfptPlus_left hx.ne' hMinus.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact deriv_mfptPlus_left_pos hx hMinus

/-- Partial derivative of the quenched MFPT $F_1(\alpha_+, \alpha_-)$ with respect to $\alpha_-$. -/
theorem hasDerivAt_mfptPlus_right {αPlus αMinus : ℝ} (hPlus : αPlus ≠ 0) (hMinus : αMinus ≠ 0) :
    HasDerivAt (fun y ↦ mfptPlus αPlus y) (-Real.sinh αPlus / (αPlus * αMinus ^ 2)) αMinus := by
  have h1 : HasDerivAt (fun y ↦ (Real.cosh αPlus - 1) / αPlus ^ 2 + Real.sinh αPlus / (αPlus * y))
      (0 + (0 * (αPlus * αMinus) - Real.sinh αPlus * (αPlus * 1)) / (αPlus * αMinus) ^ 2)
      αMinus :=
    (hasDerivAt_const αMinus _).add
      ((hasDerivAt_const αMinus _).div ((hasDerivAt_id' αMinus).const_mul αPlus)
        (mul_ne_zero hPlus hMinus))
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ mfptPlus_eq_split hPlus)
    |>.congr_deriv ?_
  field_simp [hPlus, hMinus]
  ring

/-- For $\alpha_+, \alpha_- > 0$, $\partial_{\alpha_-} F_1(\alpha_+, \alpha_-) < 0$. -/
theorem deriv_mfptPlus_right_neg {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    deriv (fun y ↦ mfptPlus αPlus y) αMinus < 0 := by
  rw [(hasDerivAt_mfptPlus_right hPlus.ne' hMinus.ne').deriv]
  rw [neg_div, neg_lt_zero]
  exact div_pos (Real.sinh_pos_iff.mpr hPlus) (mul_pos hPlus (sq_pos_of_pos hMinus))

/-- For fixed $\alpha_+ > 0$, $\alpha_- \mapsto F_1(\alpha_+, \alpha_-)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_mfptPlus_right {αPlus : ℝ} (hPlus : 0 < αPlus) :
    StrictAntiOn (fun αMinus ↦ mfptPlus αPlus αMinus) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun y hy ↦ ?_
  · intro y hy
    exact (hasDerivAt_mfptPlus_right hPlus.ne' hy.ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hy
    exact deriv_mfptPlus_right_neg hPlus hy

/-- At $p = 0$ (target certainly on the left), the ensemble MFPT strictly exceeds $1/2$ for all
$\alpha_+, \alpha_- > 0$. -/
theorem mfptEnsemble_zero_gt_half {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    (1 / 2 : ℝ) < mfptEnsemble 0 αPlus αMinus := by
  simpa [mfptEnsemble_apply] using mfptPlus_gt_half hMinus hPlus

/-- At $p = 1$ (target certainly on the right), the ensemble MFPT strictly exceeds $1/2$ for all
$\alpha_+, \alpha_- > 0$. -/
theorem mfptEnsemble_one_gt_half {αPlus αMinus : ℝ} (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    (1 / 2 : ℝ) < mfptEnsemble 1 αPlus αMinus := by
  simpa [mfptEnsemble_apply] using mfptPlus_gt_half hPlus hMinus

/-- For $p = 0$, the ensemble MFPT converges to $1/2$ as $\alpha_+ \to +\infty$ and
$\alpha_- \to 0^+$. -/
theorem tendsto_mfptEnsemble_zero :
    Tendsto (fun q : ℝ × ℝ ↦ mfptEnsemble 0 q.1 q.2) (atTop ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun q : ℝ × ℝ ↦ (Real.cosh q.2 - 1) / q.2 ^ 2)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_cosh_sub_one_div_sq.comp tendsto_snd
  have h2 : Tendsto (fun q : ℝ × ℝ ↦ (Real.sinh q.2 / q.2) * q.1⁻¹)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 (1 * 0)) :=
    (tendsto_sinh_div_self.comp tendsto_snd).mul
      (tendsto_inv_atTop_zero.comp tendsto_fst)
  have hsum : Tendsto
      (fun q : ℝ × ℝ ↦ (Real.cosh q.2 - 1) / q.2 ^ 2 + (Real.sinh q.2 / q.2) * q.1⁻¹)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 (1 / 2 + 1 * 0)) := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  have hev : ∀ᶠ q : ℝ × ℝ in atTop ×ˢ 𝓝[>] 0, 0 < q.2 :=
    tendsto_snd self_mem_nhdsWithin
  filter_upwards [hev] with q hq2
  simp only [mfptEnsemble_apply, zero_mul, sub_zero, one_mul, zero_add]
  rw [mfptPlus_eq_split hq2.ne']
  ring

/-- For $p = 1$, the ensemble MFPT converges to $1/2$ as $\alpha_+ \to 0^+$ and
$\alpha_- \to +\infty$. -/
theorem tendsto_mfptEnsemble_one :
    Tendsto (fun q : ℝ × ℝ ↦ mfptEnsemble 1 q.1 q.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun q : ℝ × ℝ ↦ (Real.cosh q.1 - 1) / q.1 ^ 2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 / 2)) :=
    tendsto_cosh_sub_one_div_sq.comp tendsto_fst
  have h2 : Tendsto (fun q : ℝ × ℝ ↦ (Real.sinh q.1 / q.1) * q.2⁻¹)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 * 0)) :=
    (tendsto_sinh_div_self.comp tendsto_fst).mul
      (tendsto_inv_atTop_zero.comp tendsto_snd)
  have hsum : Tendsto
      (fun q : ℝ × ℝ ↦ (Real.cosh q.1 - 1) / q.1 ^ 2 + (Real.sinh q.1 / q.1) * q.2⁻¹)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (1 / 2 + 1 * 0)) := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < q.1 :=
    tendsto_fst self_mem_nhdsWithin
  filter_upwards [hev] with q hq1
  simp only [mfptEnsemble_apply, one_mul, sub_self, zero_mul, add_zero]
  rw [mfptPlus_eq_split hq1.ne']
  ring

/-! ### 2. Symmetry and existence of a global minimizer for $p \in (0, 1)$ -/

/-- Left-right reflection symmetry of the disorder-averaged MFPT under $p \leftrightarrow 1 - p$
and $\alpha_+ \leftrightarrow \alpha_-$. -/
theorem mfptEnsemble_symm (p αPlus αMinus : ℝ) :
    mfptEnsemble (1 - p) αMinus αPlus = mfptEnsemble p αPlus αMinus := by
  simp only [mfptEnsemble_apply]
  ring

private lemma tendsto_exp_half_sub_one_div_sq :
    Tendsto (fun x : ℝ ↦ (Real.exp x / 2 - 1) / x ^ 2) atTop atTop := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hinv : Tendsto (fun x : ℝ ↦ -((x ^ 2)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hpow).neg
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp x / x ^ 2 / 2) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 2).atTop_div_const zero_lt_two
  refine (hexp.atTop_add hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']
  ring

/-- For $p \in (0, 1)$, $\tau^{(1)}(p; \alpha_+, \alpha_-) \to +\infty$ as $\alpha_+ \to 0^+$,
$\alpha_- \to 0^+$, or $\max(\alpha_+, \alpha_-) \to +\infty$ within $(0, \infty)^2$. -/
theorem tendsto_mfptEnsemble_boundary {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2)
      ((comap Prod.fst (𝓝[>] 0) ⊔ comap Prod.snd (𝓝[>] 0) ⊔
        comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hleft : Tendsto (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2)
      (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
    have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ)
        (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝[>] 0) :=
      tendsto_comap.comp (tendsto_id.mono_left inf_le_left)
    have hinv : Tendsto (fun q : ℝ × ℝ ↦ (1 - p) * q.1⁻¹)
        (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hfst).const_mul_atTop h1p
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [mem_inf_of_right (mem_principal_self (Ioi 0 ×ˢ Ioi 0))] with q hq
    simp only [mem_prod, mem_Ioi] at hq
    rw [mfptEnsemble_apply]
    have hpos : 0 ≤ p * mfptPlus q.1 q.2 :=
      mul_nonneg hp0.le (by linarith [mfptPlus_gt_half hq.1 hq.2])
    have hge : (1 - p) * q.1⁻¹ ≤ (1 - p) * mfptPlus q.2 q.1 :=
      mul_le_mul_of_nonneg_left (mfptPlus_gt_inv hq.2 hq.1).le h1p.le
    linarith
  have hright : Tendsto (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2)
      (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
    have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ)
        (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝[>] 0) :=
      tendsto_comap.comp (tendsto_id.mono_left inf_le_left)
    have hinv : Tendsto (fun q : ℝ × ℝ ↦ p * q.2⁻¹)
        (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsnd).const_mul_atTop hp0
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [mem_inf_of_right (mem_principal_self (Ioi 0 ×ˢ Ioi 0))] with q hq
    simp only [mem_prod, mem_Ioi] at hq
    rw [mfptEnsemble_apply]
    have hpos : 0 ≤ (1 - p) * mfptPlus q.2 q.1 :=
      mul_nonneg h1p.le (by linarith [mfptPlus_gt_half hq.2 hq.1])
    have hge : p * q.2⁻¹ ≤ p * mfptPlus q.1 q.2 :=
      mul_le_mul_of_nonneg_left (mfptPlus_gt_inv hq.1 hq.2).le hp0.le
    linarith
  have htop : Tendsto (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2)
      (comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
    rw [tendsto_atTop]
    intro B
    have hev :=
      (tendsto_exp_half_sub_one_div_sq.const_mul_atTop (lt_min hp0 h1p)).eventually_gt_atTop B
    rw [eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    have hmem1 : {q : ℝ × ℝ | max (1 : ℝ) R ≤ max q.1 q.2} ∈
        comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop :=
      ⟨Ici (max 1 R), eventually_ge_atTop (max 1 R), fun _ h ↦ h⟩
    filter_upwards [inter_mem_inf hmem1 (mem_principal_self (Ioi 0 ×ˢ Ioi 0))] with q hq
    rcases hq with ⟨hmax, hpos_mem⟩
    simp only [mem_ofPred_eq] at hmax
    simp only [mem_prod, mem_Ioi] at hpos_mem
    rw [mfptEnsemble_apply]
    have hnonneg1 : 0 ≤ p * mfptPlus q.1 q.2 :=
      mul_nonneg hp0.le (by linarith [mfptPlus_gt_half hpos_mem.1 hpos_mem.2])
    have hnonneg2 : 0 ≤ (1 - p) * mfptPlus q.2 q.1 :=
      mul_nonneg h1p.le (by linarith [mfptPlus_gt_half hpos_mem.2 hpos_mem.1])
    rcases le_max_iff.mp hmax with hq1R | hq2R
    · have hB : B < min p (1 - p) * ((Real.exp q.1 / 2 - 1) / q.1 ^ 2) :=
        hR q.1 ((le_max_right 1 R).trans hq1R)
      have h1le : 1 ≤ q.1 := (le_max_left 1 R).trans hq1R
      have hsub : 0 ≤ Real.exp q.1 / 2 - 1 := by linarith [Real.add_one_le_exp q.1]
      have hfrac_nonneg : 0 ≤ (Real.exp q.1 / 2 - 1) / q.1 ^ 2 := by positivity
      have hstep1 : min p (1 - p) * ((Real.exp q.1 / 2 - 1) / q.1 ^ 2) ≤
          p * mfptPlus q.1 q.2 :=
        (mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) hfrac_nonneg).trans
          (mul_le_mul_of_nonneg_left (mfptPlus_ge_exp_bound hpos_mem.1 hpos_mem.2) hp0.le)
      linarith
    · have hB : B < min p (1 - p) * ((Real.exp q.2 / 2 - 1) / q.2 ^ 2) :=
        hR q.2 ((le_max_right 1 R).trans hq2R)
      have h1le : 1 ≤ q.2 := (le_max_left 1 R).trans hq2R
      have hsub : 0 ≤ Real.exp q.2 / 2 - 1 := by linarith [Real.add_one_le_exp q.2]
      have hfrac_nonneg : 0 ≤ (Real.exp q.2 / 2 - 1) / q.2 ^ 2 := by positivity
      have hstep1 : min p (1 - p) * ((Real.exp q.2 / 2 - 1) / q.2 ^ 2) ≤
          (1 - p) * mfptPlus q.2 q.1 :=
        (mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) hfrac_nonneg).trans
          (mul_le_mul_of_nonneg_left (mfptPlus_ge_exp_bound hpos_mem.2 hpos_mem.1) h1p.le)
      linarith
  simp only [inf_sup_right]
  exact (hleft.sup hright).sup htop

/-- Any interior minimizer $(\alpha_+, \alpha_-) \in (0, \infty)^2$ of the ensemble MFPT satisfies
the first-order stationarity conditions $\partial_{\alpha_+} \tau^{(1)} = 0$ and
$\partial_{\alpha_-} \tau^{(1)} = 0$. -/
theorem mfptEnsemble_firstOrder_of_isMinOn {p αPlus αMinus : ℝ}
    (hPlus : 0 < αPlus) (hMinus : 0 < αMinus)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2)
      (Ioi 0 ×ˢ Ioi 0) (αPlus, αMinus)) :
    deriv (fun x ↦ mfptEnsemble p x αMinus) αPlus = 0 ∧
      deriv (fun y ↦ mfptEnsemble p αPlus y) αMinus = 0 := by
  refine ⟨IsLocalMin.deriv_eq_zero ?_, IsLocalMin.deriv_eq_zero ?_⟩
  · refine Filter.Eventually.mono (Ioi_mem_nhds hPlus) fun x hx ↦
      hmin (mk_mem_prod hx hMinus)
  · refine Filter.Eventually.mono (Ioi_mem_nhds hMinus) fun y hy ↦
      hmin (mk_mem_prod hPlus hy)

/-- Existence of an interior global minimizer $(\widetilde{\alpha}_+, \widetilde{\alpha}_-) \in
(0, \infty)^2$ of $\tau^{(1)}(p; \alpha_+, \alpha_-)$ for every $p \in (0, 1)$, together with the
first-order optimality equations. -/
theorem exists_globalMin_mfptEnsemble {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ αPlus > 0, ∃ αMinus > 0,
      (∀ a > 0, ∀ b > 0, mfptEnsemble p αPlus αMinus ≤ mfptEnsemble p a b) ∧
      deriv (fun x ↦ mfptEnsemble p x αMinus) αPlus = 0 ∧
      deriv (fun y ↦ mfptEnsemble p αPlus y) αMinus = 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set M₀ : ℝ := mfptEnsemble p 1 1
  have hM₀_pos : 0 < M₀ := by
    simp only [M₀, mfptEnsemble_apply]
    have h1 := mfptPlus_gt_half zero_lt_one zero_lt_one
    nlinarith
  set δ : ℝ := min 1 (min ((1 - p) / (M₀ + 1)) (p / (M₀ + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hev :=
    (tendsto_exp_half_sub_one_div_sq.const_mul_atTop (lt_min hp0 h1p)).eventually_gt_atTop M₀
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max 1 R₀
  have hone_le_R : 1 ≤ R := le_max_left 1 R₀
  have hδ_le_R : δ ≤ R := hδ_le_one.trans hone_le_R
  set K : Set (ℝ × ℝ) := Icc δ R ×ˢ Icc δ R
  have h11_mem : ((1 : ℝ), (1 : ℝ)) ∈ K := ⟨⟨hδ_le_one, hone_le_R⟩, ⟨hδ_le_one, hone_le_R⟩⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2) K := by
    intro q hq
    have hq1 : q.1 ≠ 0 := (lt_of_lt_of_le hδ_pos hq.1.1).ne'
    have hq2 : q.2 ≠ 0 := (lt_of_lt_of_le hδ_pos hq.2.1).ne'
    have hev1 : ∀ᶠ z : ℝ × ℝ in 𝓝 q, mfptPlus z.1 z.2 =
        (Real.cosh z.1 - 1) / z.1 ^ 2 + Real.sinh z.1 / (z.1 * z.2) := by
      filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hq1)] with z hz
      exact mfptPlus_eq_split hz
    have hc1 : ContinuousAt (fun z : ℝ × ℝ ↦ mfptPlus z.1 z.2) q := by
      rw [continuousAt_congr hev1]
      fun_prop (disch := positivity)
    have hev2 : ∀ᶠ z : ℝ × ℝ in 𝓝 q, mfptPlus z.2 z.1 =
        (Real.cosh z.2 - 1) / z.2 ^ 2 + Real.sinh z.2 / (z.2 * z.1) := by
      filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hq2)] with z hz
      exact mfptPlus_eq_split hz
    have hc2 : ContinuousAt (fun z : ℝ × ℝ ↦ mfptPlus z.2 z.1) q := by
      rw [continuousAt_congr hev2]
      fun_prop (disch := positivity)
    simp only [mfptEnsemble_apply]
    exact ((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).continuousWithinAt
  obtain ⟨⟨αPlus, αMinus⟩, hmemK, hminK⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(1, 1), h11_mem⟩ hcont
  have hPlus_pos : 0 < αPlus := lt_of_lt_of_le hδ_pos hmemK.1.1
  have hMinus_pos : 0 < αMinus := lt_of_lt_of_le hδ_pos hmemK.2.1
  have hglobal : ∀ a > 0, ∀ b > 0, mfptEnsemble p αPlus αMinus ≤ mfptEnsemble p a b := by
    intro a ha b hb
    by_cases hab : (a, b) ∈ K
    · exact hminK hab
    · have hle_M₀ : mfptEnsemble p αPlus αMinus ≤ M₀ := hminK h11_mem
      have hM₀_le : M₀ ≤ mfptEnsemble p a b := by
        by_cases ha_lt : a < δ
        · have ha_le : a ≤ (1 - p) / (M₀ + 1) :=
            ha_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hmul : M₀ + 1 ≤ (1 - p) * a⁻¹ := by
            rw [le_div_iff₀ (by positivity)] at ha_le
            rw [← div_eq_mul_inv, le_div_iff₀ ha]
            linarith
          rw [mfptEnsemble_apply]
          have hpos : 0 ≤ p * mfptPlus a b :=
            mul_nonneg hp0.le (by linarith [mfptPlus_gt_half ha hb])
          have hge : (1 - p) * a⁻¹ ≤ (1 - p) * mfptPlus b a :=
            mul_le_mul_of_nonneg_left (mfptPlus_gt_inv hb ha).le h1p.le
          linarith
        · by_cases hb_lt : b < δ
          · have hb_le : b ≤ p / (M₀ + 1) :=
              hb_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hmul : M₀ + 1 ≤ p * b⁻¹ := by
              rw [le_div_iff₀ (by positivity)] at hb_le
              rw [← div_eq_mul_inv, le_div_iff₀ hb]
              linarith
            rw [mfptEnsemble_apply]
            have hpos : 0 ≤ (1 - p) * mfptPlus b a :=
              mul_nonneg h1p.le (by linarith [mfptPlus_gt_half hb ha])
            have hge : p * b⁻¹ ≤ p * mfptPlus a b :=
              mul_le_mul_of_nonneg_left (mfptPlus_gt_inv ha hb).le hp0.le
            linarith
          · push Not at ha_lt hb_lt
            have hgtR : R < a ∨ R < b := by
              by_contra hleR
              push Not at hleR
              exact hab ⟨⟨ha_lt, hleR.1⟩, ⟨hb_lt, hleR.2⟩⟩
            rcases hgtR with haR | hbR
            · have ha1 : 1 ≤ a := hone_le_R.trans haR.le
              have hsub : 0 ≤ Real.exp a / 2 - 1 := by linarith [Real.add_one_le_exp a]
              have hfrac_nonneg : 0 ≤ (Real.exp a / 2 - 1) / a ^ 2 := by positivity
              have hB : M₀ < min p (1 - p) * ((Real.exp a / 2 - 1) / a ^ 2) :=
                hR₀ a ((le_max_right 1 R₀).trans haR.le)
              have hstep : min p (1 - p) * ((Real.exp a / 2 - 1) / a ^ 2) ≤
                  p * mfptPlus a b :=
                (mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) hfrac_nonneg).trans
                  (mul_le_mul_of_nonneg_left (mfptPlus_ge_exp_bound ha hb) hp0.le)
              rw [mfptEnsemble_apply]
              have hpos : 0 ≤ (1 - p) * mfptPlus b a :=
                mul_nonneg h1p.le (by linarith [mfptPlus_gt_half hb ha])
              linarith
            · have hb1 : 1 ≤ b := hone_le_R.trans hbR.le
              have hsub : 0 ≤ Real.exp b / 2 - 1 := by linarith [Real.add_one_le_exp b]
              have hfrac_nonneg : 0 ≤ (Real.exp b / 2 - 1) / b ^ 2 := by positivity
              have hB : M₀ < min p (1 - p) * ((Real.exp b / 2 - 1) / b ^ 2) :=
                hR₀ b ((le_max_right 1 R₀).trans hbR.le)
              have hstep : min p (1 - p) * ((Real.exp b / 2 - 1) / b ^ 2) ≤
                  (1 - p) * mfptPlus b a :=
                (mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) hfrac_nonneg).trans
                  (mul_le_mul_of_nonneg_left (mfptPlus_ge_exp_bound hb ha) h1p.le)
              rw [mfptEnsemble_apply]
              have hpos : 0 ≤ p * mfptPlus a b :=
                mul_nonneg hp0.le (by linarith [mfptPlus_gt_half ha hb])
              linarith
      exact hle_M₀.trans hM₀_le
  have hminOn : IsMinOn (fun q : ℝ × ℝ ↦ mfptEnsemble p q.1 q.2)
      (Ioi 0 ×ˢ Ioi 0) (αPlus, αMinus) := fun q hq ↦ hglobal q.1 hq.1 q.2 hq.2
  obtain ⟨hd1, hd2⟩ := mfptEnsemble_firstOrder_of_isMinOn hPlus_pos hMinus_pos hminOn
  exact ⟨αPlus, hPlus_pos, αMinus, hMinus_pos, hglobal, hd1, hd2⟩

/-! ### 3. Perturbation analysis near maximum uncertainty $p = 1/2 + \delta p$ -/

/-- Symmetric-antisymmetric decomposition of the ensemble MFPT around $p = 1/2$
(Appendix E, `eq:F-symm`). -/
theorem mfptEnsemble_eq_symm_add_anti (δp αPlus αMinus : ℝ) :
    mfptEnsemble (1 / 2 + δp) αPlus αMinus =
      mfptSymm αPlus αMinus + mfptAnti αPlus αMinus * δp := by
  simp only [mfptEnsemble_apply, mfptSymm_def, mfptAnti_def]
  ring

/-- The optimal homogeneous inverse length scale
$\widetilde{\alpha}_{\mathrm{h}} = 2 + W_0(-2e^{-2})$ lies strictly between $1$ and $2$. -/
theorem optimalHomogeneousRate_mem_Ioo :
    1 < optimalHomogeneousRate ∧ optimalHomogeneousRate < 2 := by
  rw [optimalHomogeneousRate_def]
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have harg_gt : -Real.exp (-1) < -2 * Real.exp (-2) := by
    have heq : -2 * Real.exp (-2) = (-2 * Real.exp (-1)) * Real.exp (-1) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [heq]
    have h1 : -1 < -2 * Real.exp (-1) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have : 2 * (Real.exp 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hpos]
        exact hexp1_gt
      linarith
    nlinarith [Real.exp_pos (-1)]
  have harg_lt : -2 * Real.exp (-2) < 0 := by
    have := Real.exp_pos (-2)
    linarith
  have hW_gt : -1 < Real.lambertW (-2 * Real.exp (-2)) := Real.lambertW_neg_one_lt harg_gt
  have hW_lt : Real.lambertW (-2 * Real.exp (-2)) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn harg_gt.le (neg_nonpos.mpr (Real.exp_pos (-1)).le) harg_lt
  exact ⟨by linarith, by linarith⟩

/-- Fixed-point equation
$\widetilde{\alpha}_{\mathrm{h}} = 2(1 - e^{-\widetilde{\alpha}_{\mathrm{h}}})$
for the optimal homogeneous resetting rate (Appendix E, `eq:alpha-sym`). -/
theorem optimalHomogeneousRate_eq :
    optimalHomogeneousRate = 2 * (1 - Real.exp (-optimalHomogeneousRate)) := by
  set αh := optimalHomogeneousRate
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have harg_ge : -Real.exp (-1) ≤ -2 * Real.exp (-2) := by
    have heq : -2 * Real.exp (-2) = (-2 * Real.exp (-1)) * Real.exp (-1) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [heq]
    have h1 : -1 ≤ -2 * Real.exp (-1) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpos]
        exact hexp1_gt.le
      linarith
    nlinarith [Real.exp_pos (-1)]
  have hmul : (αh - 2) * Real.exp (αh - 2) = -2 * Real.exp (-2) := by
    have hdef : αh - 2 = Real.lambertW (-2 * Real.exp (-2)) := by
      simp [αh, optimalHomogeneousRate_def]
    rw [hdef]
    exact Real.lambertW_mul_exp harg_ge
  have hcancel : (αh - 2) * Real.exp αh = -2 := by
    have hexp_sub : Real.exp (αh - 2) = Real.exp αh * Real.exp (-2) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hexp_sub] at hmul
    exact mul_right_cancel₀ (Real.exp_ne_zero (-2)) (by linarith)
  have hmul_neg : (αh - 2) * (Real.exp αh * Real.exp (-αh)) = -2 * Real.exp (-αh) := by
    have h := congrArg (· * Real.exp (-αh)) hcancel
    linarith
  have hexp_cancel : Real.exp αh * Real.exp (-αh) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp_cancel, mul_one] at hmul_neg
  linarith

private lemma exp_optimalHomogeneousRate :
    Real.exp optimalHomogeneousRate = 2 / (2 - optimalHomogeneousRate) := by
  have heq := optimalHomogeneousRate_eq
  have hne : 2 - optimalHomogeneousRate ≠ 0 := by
    linarith [optimalHomogeneousRate_mem_Ioo.2]
  have hneg : Real.exp (-optimalHomogeneousRate) = (2 - optimalHomogeneousRate) / 2 := by
    linarith
  rw [Real.exp_neg] at hneg
  rw [eq_div_iff hne]
  have hpos : 0 < Real.exp optimalHomogeneousRate := Real.exp_pos _
  field_simp [hpos.ne'] at hneg
  linarith

/-- Uniqueness of the global minimizer $\widetilde{\alpha}_{\mathrm{h}}$ of the homogeneous
MFPT $\tau^{(1)}_{\mathrm{h}}(\alpha) = (e^\alpha - 1)/\alpha^2$ on $(0, \infty)$. -/
theorem optimalHomogeneousRate_unique_min {α : ℝ} (hα : 0 < α)
    (hne : α ≠ optimalHomogeneousRate) :
    mfptHomogeneous optimalHomogeneousRate < mfptHomogeneous α := by
  set αh := optimalHomogeneousRate
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  let g : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((t - 1) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ u - 2) 1 t := (hasDerivAt_id' t).sub_const 2
    convert (h1.mul (Real.hasDerivAt_exp t)).add_const 2 using 1
    ring
  have hg_zero : g αh = 0 := by
    simp only [g]
    rw [exp_optimalHomogeneousRate]
    have hne2 : 2 - αh ≠ 0 := by linarith
    field_simp [hne2]
    ring
  have hg_anti_01 : StrictAntiOn g (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [ht.2]) (Real.exp_pos t)
  have hg_mono_1 : StrictMonoOn g (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact mul_pos (by linarith [mem_Ioi.mp ht]) (Real.exp_pos t)
  have hmfpt_deriv : ∀ t > 0, HasDerivAt mfptHomogeneous (g t / t ^ 3) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ (Real.exp u - 1) / u ^ 2)
        ((Real.exp t * t ^ 2 - (Real.exp t - 1) * (2 * t)) / (t ^ 2) ^ 2) t := by
      refine ((Real.hasDerivAt_exp t).sub_const 1).div ?_ (pow_ne_zero 2 ht.ne')
      convert hasDerivAt_pow 2 t using 1
      ring
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall mfptHomogeneous_def)
      |>.congr_deriv ?_
    simp only [g]
    field_simp [ht.ne']
    ring
  have hanti_left : StrictAntiOn mfptHomogeneous (Ioc 0 αh) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 αh) ?_ fun t ht ↦ ?_
    · intro t ht
      exact (hmfpt_deriv t ht.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc] at ht
      rw [(hmfpt_deriv t ht.1).deriv]
      refine div_neg_of_neg_of_pos ?_ (pow_pos ht.1 3)
      by_cases ht1 : t ≤ 1
      · have h0 : g 0 = 0 := by simp [g]
        linarith [hg_anti_01 ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht1⟩ ht.1]
      · push Not at ht1
        linarith [hg_mono_1 ht1.le hαh1.le ht.2]
  have hmono_right : StrictMonoOn mfptHomogeneous (Ici αh) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici αh) ?_ fun t ht ↦ ?_
    · intro t ht
      exact (hmfpt_deriv t (lt_of_lt_of_le (by linarith) ht)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      rw [(hmfpt_deriv t (by linarith [mem_Ioi.mp ht])).deriv]
      refine div_pos ?_ (pow_pos (by linarith [mem_Ioi.mp ht]) 3)
      have h1t : 1 ≤ t := hαh1.le.trans (mem_Ioi.mp ht).le
      linarith [hg_mono_1 hαh1.le h1t (mem_Ioi.mp ht)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti_left ⟨hα, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hmono_right self_mem_Ici hgt.le hgt

/-- Exact gradient of the antisymmetric part $F_a(\alpha_+, \alpha_-)$ at
$(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$
(Appendix E, `ap:asymp-MFPT`). -/
theorem grad_mfptAnti_at_opt :
    let αh := optimalHomogeneousRate
    deriv (fun x ↦ mfptAnti x αh) αh = (4 - αh) / (2 * αh ^ 2 * (2 - αh)) ∧
      deriv (fun y ↦ mfptAnti αh y) αh = -(4 - αh) / (2 * αh ^ 2 * (2 - αh)) := by
  intro αh
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  have hαh0 : αh ≠ 0 := by linarith
  have h2αh0 : 2 - αh ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun x ↦ mfptAnti x αh)
      (((αh * Real.sinh αh - 2 * (Real.cosh αh - 1)) / αh ^ 3 +
        (αh * Real.cosh αh - Real.sinh αh) / (αh ^ 2 * αh)) -
       (-Real.sinh αh / (αh * αh ^ 2))) αh :=
    ((hasDerivAt_mfptPlus_left hαh0 hαh0).sub
      (hasDerivAt_mfptPlus_right hαh0 hαh0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [mfptAnti_def])
  have hval : ((αh * Real.sinh αh - 2 * (Real.cosh αh - 1)) / αh ^ 3 +
      (αh * Real.cosh αh - Real.sinh αh) / (αh ^ 2 * αh)) -
      (-Real.sinh αh / (αh * αh ^ 2)) = (4 - αh) / (2 * αh ^ 2 * (2 - αh)) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, exp_optimalHomogeneousRate]
    have h2 : (2 / (2 - αh)) ≠ 0 := div_ne_zero two_ne_zero h2αh0
    field_simp [hαh0, h2αh0, h2]
    ring
  have hd2 : HasDerivAt (fun y ↦ mfptAnti αh y) (-((4 - αh) / (2 * αh ^ 2 * (2 - αh)))) αh := by
    have hneg : (fun y ↦ mfptAnti αh y) = fun y ↦ -mfptAnti y αh := by
      ext y
      simp only [mfptAnti_def]
      ring
    rw [hneg, ← hval]
    exact hd1.neg
  rw [hd1.deriv, hval, hd2.deriv]
  refine ⟨rfl, ?_⟩
  ring

private def d1MfptPlus (x y : ℝ) : ℝ :=
  (x * Real.sinh x - 2 * (Real.cosh x - 1)) / x ^ 3 +
    (x * Real.cosh x - Real.sinh x) / (x ^ 2 * y)

private def d2MfptPlus (x y : ℝ) : ℝ :=
  -Real.sinh x / (x * y ^ 2)

private def d11MfptPlus (x y : ℝ) : ℝ :=
  (x ^ 2 * Real.cosh x - 4 * x * Real.sinh x + 6 * (Real.cosh x - 1)) / x ^ 4 +
    (x ^ 2 * Real.sinh x - 2 * x * Real.cosh x + 2 * Real.sinh x) / (x ^ 3 * y)

private def d12MfptPlus (x y : ℝ) : ℝ :=
  -(x * Real.cosh x - Real.sinh x) / (x ^ 2 * y ^ 2)

private def d22MfptPlus (x y : ℝ) : ℝ :=
  2 * Real.sinh x / (x * y ^ 3)

private lemma hasDerivAt_d1MfptPlus_left {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun u ↦ d1MfptPlus u y) (d11MfptPlus x y) x := by
  have hn1 : HasDerivAt (fun u ↦ u * Real.sinh u - 2 * (Real.cosh u - 1))
      (x * Real.cosh x - Real.sinh x) x := by
    convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_sinh x)).sub
      (((Real.hasDerivAt_cosh x).sub_const 1).const_mul 2) using 1
    ring
  have hq1 : HasDerivAt (fun u ↦ (u * Real.sinh u - 2 * (Real.cosh u - 1)) / u ^ 3)
      (((x * Real.cosh x - Real.sinh x) * x ^ 3 -
        (x * Real.sinh x - 2 * (Real.cosh x - 1)) * (3 * x ^ 2)) / (x ^ 3) ^ 2) x :=
    hn1.div (hasDerivAt_pow 3 x) (pow_ne_zero 3 hx)
  have hn2 : HasDerivAt (fun u ↦ u * Real.cosh u - Real.sinh u) (x * Real.sinh x) x := by
    convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      using 1
    ring
  have hd2 : HasDerivAt (fun u ↦ u ^ 2 * y) (2 * x * y) x := by
    convert (hasDerivAt_pow 2 x).mul_const y using 1
    ring
  have hq2 : HasDerivAt (fun u ↦ (u * Real.cosh u - Real.sinh u) / (u ^ 2 * y))
      ((x * Real.sinh x * (x ^ 2 * y) - (x * Real.cosh x - Real.sinh x) * (2 * x * y)) /
        (x ^ 2 * y) ^ 2) x :=
    hn2.div hd2 (mul_ne_zero (pow_ne_zero 2 hx) hy)
  refine (hq1.add hq2).congr_deriv ?_
  simp only [d11MfptPlus]
  field_simp [hx, hy]
  ring

private lemma hasDerivAt_d2MfptPlus_right {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun v ↦ d2MfptPlus x v) (d22MfptPlus x y) y := by
  have hd : HasDerivAt (fun v ↦ x * v ^ 2) (x * (2 * y)) y := by
    convert (hasDerivAt_pow 2 y).const_mul x using 1
    ring
  refine ((hasDerivAt_const y (-Real.sinh x)).div hd
    (mul_ne_zero hx (pow_ne_zero 2 hy))).congr_deriv ?_
  simp only [d22MfptPlus]
  field_simp [hx, hy]
  ring

private lemma hasDerivAt_d1MfptPlus_right {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun v ↦ d1MfptPlus x v) (d12MfptPlus x y) y := by
  have hd : HasDerivAt (fun v ↦ x ^ 2 * v) (x ^ 2 * 1) y :=
    (hasDerivAt_id' y).const_mul (x ^ 2)
  refine ((hasDerivAt_const y _).add
    ((hasDerivAt_const y _).div hd (mul_ne_zero (pow_ne_zero 2 hx) hy))).congr_deriv ?_
  simp only [d12MfptPlus]
  field_simp [hx, hy]
  ring

/-- Exact Hessian entries of the symmetric part $F_s(\alpha_+, \alpha_-)$ at
$(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$
(Appendix E, `ap:asymp-MFPT`). -/
theorem hessian_mfptSymm_at_opt :
    let αh := optimalHomogeneousRate
    let H₁₁ := αh * (1 + αh) / (4 * αh ^ 3 * (2 - αh))
    let H₁₂ := (-4 + αh * (3 - αh)) / (4 * αh ^ 3 * (2 - αh))
    deriv (fun x ↦ deriv (fun u ↦ mfptSymm u αh) x) αh = H₁₁ ∧
      deriv (fun y ↦ deriv (fun v ↦ mfptSymm αh v) y) αh = H₁₁ ∧
      deriv (fun y ↦ deriv (fun x ↦ mfptSymm x y) αh) αh = H₁₂ := by
  intro αh H₁₁ H₁₂
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  have hαh0 : αh ≠ 0 := by linarith
  have h2αh0 : 2 - αh ≠ 0 := by linarith
  have h2 : (2 / (2 - αh)) ≠ 0 := div_ne_zero two_ne_zero h2αh0
  have hd1_eq : ∀ᶠ x in 𝓝 αh,
      deriv (fun u ↦ mfptSymm u αh) x = (d1MfptPlus x αh + d2MfptPlus αh x) / 2 := by
    filter_upwards [eventually_ne_nhds hαh0] with x hx
    have hd : HasDerivAt (fun u ↦ mfptSymm u αh) ((d1MfptPlus x αh + d2MfptPlus αh x) / 2) x :=
      (((hasDerivAt_mfptPlus_left hx hαh0).add
        (hasDerivAt_mfptPlus_right hαh0 hx)).div_const 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [mfptSymm_def])
    exact hd.deriv
  have hH11_deriv : HasDerivAt (fun x ↦ (d1MfptPlus x αh + d2MfptPlus αh x) / 2)
      ((d11MfptPlus αh αh + d22MfptPlus αh αh) / 2) αh :=
    ((hasDerivAt_d1MfptPlus_left hαh0 hαh0).add (hasDerivAt_d2MfptPlus_right hαh0 hαh0)).div_const 2
  have hH11_val : (d11MfptPlus αh αh + d22MfptPlus αh αh) / 2 = H₁₁ := by
    simp only [H₁₁, d11MfptPlus, d22MfptPlus]
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, exp_optimalHomogeneousRate]
    field_simp [hαh0, h2αh0, h2]
    ring
  have h11 : deriv (fun x ↦ deriv (fun u ↦ mfptSymm u αh) x) αh = H₁₁ := by
    rw [Filter.EventuallyEq.deriv_eq hd1_eq, hH11_deriv.deriv, hH11_val]
  have h22 : deriv (fun y ↦ deriv (fun v ↦ mfptSymm αh v) y) αh = H₁₁ := by
    have hsym : (fun y ↦ deriv (fun v ↦ mfptSymm αh v) y) =
        fun y ↦ deriv (fun u ↦ mfptSymm u αh) y := by
      ext y
      have hcomm : (fun v ↦ mfptSymm αh v) = (fun u ↦ mfptSymm u αh) := by
        ext u
        simp only [mfptSymm_def, add_comm]
      rw [hcomm]
    rw [hsym, h11]
  have hmix_eq : ∀ᶠ y in 𝓝 αh,
      deriv (fun x ↦ mfptSymm x y) αh = (d1MfptPlus αh y + d2MfptPlus y αh) / 2 := by
    filter_upwards [eventually_ne_nhds hαh0] with y hy
    have hd : HasDerivAt (fun x ↦ mfptSymm x y) ((d1MfptPlus αh y + d2MfptPlus y αh) / 2) αh :=
      (((hasDerivAt_mfptPlus_left hαh0 hy).add
        (hasDerivAt_mfptPlus_right hy hαh0)).div_const 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [mfptSymm_def])
    exact hd.deriv
  have hH12_deriv : HasDerivAt (fun y ↦ (d1MfptPlus αh y + d2MfptPlus y αh) / 2)
      ((d12MfptPlus αh αh + d12MfptPlus αh αh) / 2) αh := by
    have hnum : HasDerivAt (fun y ↦ -Real.sinh y) (-Real.cosh αh) αh :=
      (Real.hasDerivAt_sinh αh).neg
    have hr : HasDerivAt (fun y ↦ d2MfptPlus y αh) (d12MfptPlus αh αh) αh := by
      refine (hnum.div ((hasDerivAt_id' αh).mul_const (αh ^ 2))
        (mul_ne_zero hαh0 (pow_ne_zero 2 hαh0))).congr_deriv ?_
      simp only [d12MfptPlus]
      field_simp [hαh0]
      ring
    exact ((hasDerivAt_d1MfptPlus_right hαh0 hαh0).add hr).div_const 2
  have hH12_val : (d12MfptPlus αh αh + d12MfptPlus αh αh) / 2 = H₁₂ := by
    simp only [H₁₂, d12MfptPlus]
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, exp_optimalHomogeneousRate]
    field_simp [hαh0, h2αh0, h2]
    ring
  have h12 : deriv (fun y ↦ deriv (fun x ↦ mfptSymm x y) αh) αh = H₁₂ := by
    rw [Filter.EventuallyEq.deriv_eq hmix_eq, hH12_deriv.deriv, hH12_val]
  exact ⟨h11, h22, h12⟩

/-- Linear stationarity system $\mathbb{H}_s \widetilde{\mathbf{c}} + \nabla F_a = 0$ determining
$\widetilde{\mathbf{c}} = \widetilde{c}_+ (1, -1)^T$ (Appendix E, `eq:c_opt`). -/
theorem nearHalf_linear_stationarity :
    let αh := optimalHomogeneousRate
    let H₁₁ := αh * (1 + αh) / (4 * αh ^ 3 * (2 - αh))
    let H₁₂ := (-4 + αh * (3 - αh)) / (4 * αh ^ 3 * (2 - αh))
    let grad₁ := (4 - αh) / (2 * αh ^ 2 * (2 - αh))
    H₁₁ * nearHalfLinearCoeff + H₁₂ * (-nearHalfLinearCoeff) + grad₁ = 0 := by
  intro αh H₁₁ H₁₂ grad₁
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  have hαh0 : αh ≠ 0 := by linarith
  have h2αh0 : 2 - αh ≠ 0 := by linarith
  have hden : 2 + αh * (αh - 1) ≠ 0 := by nlinarith
  simp only [H₁₁, H₁₂, grad₁, nearHalfLinearCoeff_def]
  field_simp [hαh0, h2αh0, hden]
  ring

/-- Second-order reduction coefficient identity
$\frac{1}{2} \nabla F_a \cdot \widetilde{\mathbf{c}} = -\mathcal{C}_2 < 0$
(Appendix E, `eq:tau-near12`, `eq:tau-near12-coeffs`). -/
theorem nearHalf_secondOrder_identity :
    let αh := optimalHomogeneousRate
    let grad₁ := (4 - αh) / (2 * αh ^ 2 * (2 - αh))
    (1 / 2 : ℝ) * (grad₁ * nearHalfLinearCoeff + (-grad₁) * (-nearHalfLinearCoeff)) =
      -nearHalfSecondOrderCoeff ∧ 0 < nearHalfSecondOrderCoeff := by
  intro αh grad₁
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  have hαh0 : αh ≠ 0 := by linarith
  have h2αh0 : 2 - αh ≠ 0 := by linarith
  have hden_pos : 0 < 2 + αh * (αh - 1) := by nlinarith
  refine ⟨?_, ?_⟩
  · simp only [grad₁, nearHalfLinearCoeff_def, nearHalfSecondOrderCoeff_def]
    field_simp [hαh0, h2αh0, hden_pos.ne']
    ring
  · rw [nearHalfSecondOrderCoeff_def]
    have h4αh : 0 < 4 - αh := by linarith
    have h2αh : 0 < 2 - αh := by linarith
    have hαh_pos : 0 < αh := by linarith
    positivity

private lemma third_order_taylor_bigO {r M : ℝ} (hr : 0 < r) {f f' f'' f''' : ℝ → ℝ}
    (hf1 : ∀ t ∈ Icc (-r) r, HasDerivAt f (f' t) t)
    (hf2 : ∀ t ∈ Icc (-r) r, HasDerivAt f' (f'' t) t)
    (hf3 : ∀ t ∈ Icc (-r) r, HasDerivAt f'' (f''' t) t)
    (hbound : ∀ t ∈ Icc (-r) r, ‖f''' t‖ ≤ M) :
    (fun t : ℝ ↦ f t - (f 0 + f' 0 * t + (f'' 0 / 2) * t ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 3) := by
  have h0_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg (f''' 0)).trans (hbound 0 h0_mem)
  have huIcc_sub : ∀ t ∈ Icc (-r) r, uIcc 0 t ⊆ Icc (-r) r := by
    intro t ht u hu
    rcases le_total 0 t with ht0 | ht0
    · rw [uIcc_of_le ht0] at hu
      exact ⟨by linarith [hu.1], hu.2.trans ht.2⟩
    · rw [uIcc_of_ge ht0] at hu
      exact ⟨ht.1.trans hu.1, hu.2.trans hr.le⟩
  have hu_le : ∀ {t u : ℝ}, u ∈ uIcc 0 t → ‖u‖ ≤ ‖t‖ := by
    intro t u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 t with ht0 | ht0
    · rw [uIcc_of_le ht0] at hu
      rw [abs_of_nonneg hu.1, abs_of_nonneg ht0]
      exact hu.2
    · rw [uIcc_of_ge ht0] at hu
      rw [abs_of_nonpos hu.2, abs_of_nonpos ht0]
      linarith [hu.1]
  have hb2 : ∀ t ∈ Icc (-r) r, ‖f'' t - f'' 0‖ ≤ M * ‖t‖ := by
    intro t ht
    simpa using (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hf3 u hu).hasDerivWithinAt) hbound h0_mem ht
  have hb1 : ∀ t ∈ Icc (-r) r, ‖f' t - f' 0 - f'' 0 * t‖ ≤ M * ‖t‖ ^ 2 := by
    intro t ht
    have hder : ∀ u ∈ uIcc 0 t,
        HasDerivWithinAt (fun v ↦ f' v - f' 0 - f'' 0 * v) (f'' u - f'' 0) (uIcc 0 t) u := by
      intro u hu
      have hd : HasDerivAt (fun v ↦ f' v - f' 0 - f'' 0 * v) (f'' u - f'' 0) u := by
        convert ((hf2 u (huIcc_sub t ht hu)).sub_const (f' 0)).sub
          ((hasDerivAt_id' u).const_mul (f'' 0)) using 1
        ring
      exact hd.hasDerivWithinAt
    have hbd : ∀ u ∈ uIcc 0 t, ‖f'' u - f'' 0‖ ≤ M * ‖t‖ := fun u hu ↦
      (hb2 u (huIcc_sub t ht hu)).trans (mul_le_mul_of_nonneg_left (hu_le hu) hM_nonneg)
    have hstep := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbd left_mem_uIcc right_mem_uIcc
    simp only [sub_self, mul_zero, sub_zero] at hstep
    calc ‖f' t - f' 0 - f'' 0 * t‖ ≤ M * ‖t‖ * ‖t‖ := hstep
      _ = M * ‖t‖ ^ 2 := by ring
  have hb0 : ∀ t ∈ Icc (-r) r,
      ‖f t - (f 0 + f' 0 * t + (f'' 0 / 2) * t ^ 2)‖ ≤ M * ‖t ^ 3‖ := by
    intro t ht
    have hder : ∀ u ∈ uIcc 0 t,
        HasDerivWithinAt (fun v ↦ f v - f 0 - f' 0 * v - (f'' 0 / 2) * v ^ 2)
          (f' u - f' 0 - f'' 0 * u) (uIcc 0 t) u := by
      intro u hu
      have hd : HasDerivAt (fun v ↦ f v - f 0 - f' 0 * v - (f'' 0 / 2) * v ^ 2)
          (f' u - f' 0 - f'' 0 * u) u := by
        convert (((hf1 u (huIcc_sub t ht hu)).sub_const (f 0)).sub
          ((hasDerivAt_id' u).const_mul (f' 0))).sub
          ((hasDerivAt_pow 2 u).const_mul (f'' 0 / 2)) using 1
        ring
      exact hd.hasDerivWithinAt
    have hbd : ∀ u ∈ uIcc 0 t, ‖f' u - f' 0 - f'' 0 * u‖ ≤ M * ‖t‖ ^ 2 := fun u hu ↦
      (hb1 u (huIcc_sub t ht hu)).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa using hu_le hu)) hM_nonneg)
    have hstep := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hder hbd left_mem_uIcc right_mem_uIcc
    simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hstep
    have heq : f t - f 0 - f' 0 * t - (f'' 0 / 2) * t ^ 2 =
        f t - (f 0 + f' 0 * t + (f'' 0 / 2) * t ^ 2) := by ring
    rw [heq] at hstep
    calc ‖f t - (f 0 + f' 0 * t + (f'' 0 / 2) * t ^ 2)‖ ≤ M * ‖t‖ ^ 2 * ‖t‖ := hstep
      _ = M * ‖t ^ 3‖ := by rw [norm_pow]; ring
  rw [isBigO_iff]
  refine ⟨M, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : -r < 0) hr] with t ht
  exact hb0 t ht

private lemma hasDerivAt_mfptPlus_line {α β s₁ s₂ t : ℝ}
    (h1 : α + s₁ * t ≠ 0) (h2 : β + s₂ * t ≠ 0) :
    HasDerivAt (fun u ↦ mfptPlus (α + s₁ * u) (β + s₂ * u))
      (s₁ * d1MfptPlus (α + s₁ * t) (β + s₂ * t) +
        s₂ * d2MfptPlus (α + s₁ * t) (β + s₂ * t)) t := by
  have hL : HasDerivAt (fun u ↦ α + s₁ * u) s₁ t := by
    convert (hasDerivAt_const t α).add ((hasDerivAt_id' t).const_mul s₁) using 1
    ring
  have hR : HasDerivAt (fun u ↦ β + s₂ * u) s₂ t := by
    convert (hasDerivAt_const t β).add ((hasDerivAt_id' t).const_mul s₂) using 1
    ring
  have hpow : HasDerivAt (fun u ↦ (α + s₁ * u) ^ 2) (2 * (α + s₁ * t) * s₁) t := by
    refine ((hasDerivAt_pow 2 (α + s₁ * t)).comp t hL).congr_deriv ?_
    simp
  have ha : HasDerivAt (fun u ↦ (Real.cosh (α + s₁ * u) - 1) / (α + s₁ * u) ^ 2)
      (((Real.sinh (α + s₁ * t) * s₁) * (α + s₁ * t) ^ 2 -
        (Real.cosh (α + s₁ * t) - 1) * (2 * (α + s₁ * t) * s₁)) /
        ((α + s₁ * t) ^ 2) ^ 2) t :=
    (((Real.hasDerivAt_cosh _).comp t hL).sub_const 1).div hpow (pow_ne_zero 2 h1)
  have hb : HasDerivAt (fun u ↦ Real.sinh (α + s₁ * u) / ((α + s₁ * u) * (β + s₂ * u)))
      (((Real.cosh (α + s₁ * t) * s₁) * ((α + s₁ * t) * (β + s₂ * t)) -
        Real.sinh (α + s₁ * t) * (s₁ * (β + s₂ * t) + (α + s₁ * t) * s₂)) /
        ((α + s₁ * t) * (β + s₂ * t)) ^ 2) t :=
    ((Real.hasDerivAt_sinh _).comp t hL).div (hL.mul hR) (mul_ne_zero h1 h2)
  refine ((ha.add hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · by_cases hu : α + s₁ * u = 0
    · simp [mfptPlus_def, hu]
    · exact mfptPlus_eq_split hu
  · set A : ℝ := α + s₁ * t
    set B : ℝ := β + s₂ * t
    dsimp only [d1MfptPlus, d2MfptPlus]
    field_simp [h1, h2]
    ring

private lemma hasDerivAt_d1_d2_line_zero {α s₁ s₂ : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun u ↦ d1MfptPlus (α + s₁ * u) (α + s₂ * u))
      (s₁ * d11MfptPlus α α + s₂ * d12MfptPlus α α) 0 ∧
    HasDerivAt (fun u ↦ d2MfptPlus (α + s₁ * u) (α + s₂ * u))
      (s₁ * d12MfptPlus α α + s₂ * d22MfptPlus α α) 0 := by
  have hL : HasDerivAt (fun u ↦ α + s₁ * u) s₁ 0 := by
    convert (hasDerivAt_const 0 α).add ((hasDerivAt_id' 0).const_mul s₁) using 1
    ring
  have hR : HasDerivAt (fun u ↦ α + s₂ * u) s₂ 0 := by
    convert (hasDerivAt_const 0 α).add ((hasDerivAt_id' 0).const_mul s₂) using 1
    ring
  have hαL : (fun u ↦ α + s₁ * u) 0 ≠ 0 := by simpa using hα
  have hαR : (fun u ↦ α + s₂ * u) 0 ≠ 0 := by simpa using hα
  refine ⟨?_, ?_⟩
  · have hn1 : HasDerivAt (fun u ↦ (α + s₁ * u) * Real.sinh (α + s₁ * u) -
        2 * (Real.cosh (α + s₁ * u) - 1)) ((α * Real.cosh α - Real.sinh α) * s₁) 0 := by
      refine ((hL.mul ((Real.hasDerivAt_sinh _).comp 0 hL)).sub
        ((((Real.hasDerivAt_cosh _).comp 0 hL).sub_const 1).const_mul 2)).congr_deriv ?_
      simp; ring
    have hq1 : HasDerivAt (fun u ↦ ((α + s₁ * u) * Real.sinh (α + s₁ * u) -
        2 * (Real.cosh (α + s₁ * u) - 1)) / (α + s₁ * u) ^ 3)
        (((α * Real.cosh α - Real.sinh α) * s₁ * α ^ 3 -
          (α * Real.sinh α - 2 * (Real.cosh α - 1)) * (3 * α ^ 2 * s₁)) / (α ^ 3) ^ 2) 0 := by
      refine (hn1.div ((hasDerivAt_pow 3 _).comp 0 hL) (pow_ne_zero 3 hαL)).congr_deriv ?_
      simp
    have hn2 : HasDerivAt (fun u ↦ (α + s₁ * u) * Real.cosh (α + s₁ * u) -
        Real.sinh (α + s₁ * u)) ((α * Real.sinh α) * s₁) 0 := by
      refine ((hL.mul ((Real.hasDerivAt_cosh _).comp 0 hL)).sub
        ((Real.hasDerivAt_sinh _).comp 0 hL)).congr_deriv ?_
      simp; ring
    have hq2 : HasDerivAt (fun u ↦ ((α + s₁ * u) * Real.cosh (α + s₁ * u) -
        Real.sinh (α + s₁ * u)) / ((α + s₁ * u) ^ 2 * (α + s₂ * u)))
        (((α * Real.sinh α) * s₁ * (α ^ 2 * α) -
          (α * Real.cosh α - Real.sinh α) * (2 * α * s₁ * α + α ^ 2 * s₂)) /
          (α ^ 2 * α) ^ 2) 0 := by
      refine (hn2.div (((hasDerivAt_pow 2 _).comp 0 hL).mul hR)
        (mul_ne_zero (pow_ne_zero 2 hαL) hαR)).congr_deriv ?_
      simp
    refine (hq1.add hq2).congr_deriv ?_
    simp only [d11MfptPlus, d12MfptPlus]
    field_simp [hα]
    ring
  · have hnum : HasDerivAt (fun u ↦ -Real.sinh (α + s₁ * u)) (-(Real.cosh α * s₁)) 0 := by
      refine (((Real.hasDerivAt_sinh _).comp 0 hL).neg).congr_deriv ?_
      simp
    have hq : HasDerivAt (fun u ↦ -Real.sinh (α + s₁ * u) / ((α + s₁ * u) * (α + s₂ * u) ^ 2))
        ((-(Real.cosh α * s₁) * (α * α ^ 2) -
          (-Real.sinh α) * (s₁ * α ^ 2 + α * (2 * α * s₂))) / (α * α ^ 2) ^ 2) 0 := by
      refine (hnum.div (hL.mul ((hasDerivAt_pow 2 _).comp 0 hR))
        (mul_ne_zero hαL (pow_ne_zero 2 hαR))).congr_deriv ?_
      simp
    refine hq.congr_deriv ?_
    simp only [d12MfptPlus, d22MfptPlus]
    field_simp [hα]
    ring

/-- Second-order asymptotic expansion of the disorder-averaged MFPT along the linear optimal
direction $(\widetilde{\alpha}_{\mathrm{h}} + \widetilde{c}_+ \delta p,\,
\widetilde{\alpha}_{\mathrm{h}} - \widetilde{c}_+ \delta p)$ as $\delta p \to 0$
(Appendix E, `eq:tau-near12`). -/
theorem nearHalf_secondOrder_expansion :
    let αh := optimalHomogeneousRate
    let c := nearHalfLinearCoeff
    (fun δp : ℝ ↦
      mfptEnsemble (1 / 2 + δp) (αh + c * δp) (αh - c * δp) -
        (mfptSymm αh αh - nearHalfSecondOrderCoeff * δp ^ 2)) =O[𝓝 0]
      (fun δp : ℝ ↦ δp ^ 3) := by
  intro αh c
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  have hαh_pos : 0 < αh := by linarith
  have hαh0 : αh ≠ 0 := hαh_pos.ne'
  have h2αh0 : 2 - αh ≠ 0 := by linarith
  set r : ℝ := αh / (2 * (|c| + 1))
  have hr : 0 < r := by positivity
  have habs_le : ∀ t ∈ Icc (-r) r, |c * t| ≤ αh / 2 := by
    intro t ht
    rw [abs_mul]
    have h1 : |c| * |t| ≤ (|c| + 1) * r :=
      mul_le_mul (by linarith) (abs_le.mpr ht) (abs_nonneg t) (by positivity)
    have h2 : (|c| + 1) * r = αh / 2 := by
      simp only [r]
      field_simp [(by positivity : |c| + 1 ≠ 0)]
    linarith
  have hpos_left : ∀ t ∈ Icc (-r) r, 0 < αh + c * t := fun t ht ↦ by
    linarith [(abs_le.mp (habs_le t ht)).1]
  have hpos_right : ∀ t ∈ Icc (-r) r, 0 < αh - c * t := fun t ht ↦ by
    linarith [(abs_le.mp (habs_le t ht)).2]
  let φ_alt : ℝ → ℝ := fun t ↦
    (1 / 2 + t) * ((Real.cosh (αh + c * t) - 1) / (αh + c * t) ^ 2 +
      Real.sinh (αh + c * t) / ((αh + c * t) * (αh - c * t))) +
    (1 / 2 - t) * ((Real.cosh (αh - c * t) - 1) / (αh - c * t) ^ 2 +
      Real.sinh (αh - c * t) / ((αh - c * t) * (αh + c * t)))
  have hφ_eq : ∀ t ∈ Icc (-r) r,
      mfptEnsemble (1 / 2 + t) (αh + c * t) (αh - c * t) = φ_alt t := by
    intro t ht
    simp only [φ_alt, mfptEnsemble_apply]
    rw [mfptPlus_eq_split (hpos_left t ht).ne', mfptPlus_eq_split (hpos_right t ht).ne']
    ring
  have hcont3 : ContDiffOn ℝ 3 φ_alt (Icc (-r) r) := by
    unfold φ_alt
    fun_prop (disch := intro t ht; first
      | exact pow_ne_zero 2 (hpos_left t ht).ne'
      | exact pow_ne_zero 2 (hpos_right t ht).ne'
      | exact mul_ne_zero (hpos_left t ht).ne' (hpos_right t ht).ne'
      | exact mul_ne_zero (hpos_right t ht).ne' (hpos_left t ht).ne')
  have hu : UniqueDiffOn ℝ (Icc (-r) r) := uniqueDiffOn_Icc (by linarith)
  have hcont2 : ContDiffOn ℝ 2 (derivWithin φ_alt (Icc (-r) r)) (Icc (-r) r) :=
    hcont3.derivWithin hu (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hcont1 : ContDiffOn ℝ 1
      (derivWithin (derivWithin φ_alt (Icc (-r) r)) (Icc (-r) r)) (Icc (-r) r) :=
    hcont2.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcont0 : ContDiffOn ℝ 0
      (derivWithin (derivWithin (derivWithin φ_alt (Icc (-r) r)) (Icc (-r) r)) (Icc (-r) r))
      (Icc (-r) r) :=
    hcont1.derivWithin hu (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0.continuousOn
  have hsub_half : Icc (-(r / 2)) (r / 2) ⊆ Icc (-r) r :=
    Icc_subset_Icc (by linarith) (by linarith)
  have htaylor := third_order_taylor_bigO (half_pos hr)
    (fun t ht ↦ by
      rcases ht with ⟨ht1, ht2⟩
      exact ((hcont3.differentiableOn (by norm_num)) t
        (hsub_half ⟨ht1, ht2⟩)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (by linarith) (by linarith)))
    (fun t ht ↦ by
      rcases ht with ⟨ht1, ht2⟩
      exact ((hcont2.differentiableOn (by norm_num)) t
        (hsub_half ⟨ht1, ht2⟩)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (by linarith) (by linarith)))
    (fun t ht ↦ by
      rcases ht with ⟨ht1, ht2⟩
      exact ((hcont1.differentiableOn (by norm_num)) t
        (hsub_half ⟨ht1, ht2⟩)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (by linarith) (by linarith)))
    (fun t ht ↦ hM t (hsub_half ht))
  have hφ0 : φ_alt 0 = mfptSymm αh αh := by
    rw [← hφ_eq 0 ⟨by linarith, hr.le⟩]
    simp [mfptEnsemble_apply, mfptSymm_def]
    ring
  let ψ1 (t : ℝ) : ℝ :=
    (1 / 2 + t) * (c * d1MfptPlus (αh + c * t) (αh - c * t) -
      c * d2MfptPlus (αh + c * t) (αh - c * t)) +
    (1 / 2 - t) * (-c * d1MfptPlus (αh - c * t) (αh + c * t) +
      c * d2MfptPlus (αh - c * t) (αh + c * t)) +
    (mfptPlus (αh + c * t) (αh - c * t) - mfptPlus (αh - c * t) (αh + c * t))
  have hψ1_deriv : ∀ t ∈ Ioo (-r) r, HasDerivAt φ_alt (ψ1 t) t := by
    intro t ht
    have htIcc : t ∈ Icc (-r) r := ⟨ht.1.le, ht.2.le⟩
    have hfp := hasDerivAt_mfptPlus_line (α := αh) (β := αh) (s₁ := c) (s₂ := -c) (t := t)
      (by simpa [sub_eq_add_neg] using (hpos_left t htIcc).ne')
      (by simpa [sub_eq_add_neg] using (hpos_right t htIcc).ne')
    have hfm := hasDerivAt_mfptPlus_line (α := αh) (β := αh) (s₁ := -c) (s₂ := c) (t := t)
      (by simpa [sub_eq_add_neg] using (hpos_right t htIcc).ne')
      (by simpa [sub_eq_add_neg] using (hpos_left t htIcc).ne')
    have hw1 : HasDerivAt (fun u : ℝ ↦ 1 / 2 + u) 1 t := by
      convert (hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id' t) using 1
      ring
    have hw2 : HasDerivAt (fun u : ℝ ↦ 1 / 2 - u) (-1) t := by
      convert (hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id' t) using 1
      ring
    refine (((hw1.mul hfp).add (hw2.mul hfm)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      have huIcc : u ∈ Icc (-r) r := ⟨hu.1.le, hu.2.le⟩
      simp only [φ_alt, Pi.add_apply, Pi.mul_apply, sub_eq_add_neg]
      rw [mfptPlus_eq_split (by simpa [sub_eq_add_neg] using (hpos_left u huIcc).ne'),
        mfptPlus_eq_split (by simpa [sub_eq_add_neg] using (hpos_right u huIcc).ne')]
      ring_nf
    · simp only [ψ1, sub_eq_add_neg]
      ring_nf
  have hderiv_eq_ψ1 : ∀ t ∈ Ioo (-r) r, derivWithin φ_alt (Icc (-r) r) t = ψ1 t := by
    intro t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (hψ1_deriv t ht).deriv
  have hψ1_0 : derivWithin φ_alt (Icc (-r) r) 0 = 0 := by
    rw [hderiv_eq_ψ1 0 ⟨by linarith, hr⟩]
    simp only [ψ1, mul_zero, add_zero, sub_zero]
    ring
  obtain ⟨hd1L, hd2L⟩ := hasDerivAt_d1_d2_line_zero (α := αh) (s₁ := c) (s₂ := -c) hαh0
  obtain ⟨hd1R, hd2R⟩ := hasDerivAt_d1_d2_line_zero (α := αh) (s₁ := -c) (s₂ := c) hαh0
  have hfp0 := hasDerivAt_mfptPlus_line (α := αh) (β := αh) (s₁ := c) (s₂ := -c) (t := 0)
    (by simpa using hαh0) (by simpa using hαh0)
  have hfm0 := hasDerivAt_mfptPlus_line (α := αh) (β := αh) (s₁ := -c) (s₂ := c) (t := 0)
    (by simpa using hαh0) (by simpa using hαh0)
  have hψ1_deriv2_0 : HasDerivAt ψ1
      (c ^ 2 * (d11MfptPlus αh αh - 2 * d12MfptPlus αh αh + d22MfptPlus αh αh) +
       4 * c * (d1MfptPlus αh αh - d2MfptPlus αh αh)) 0 := by
    have hw1 : HasDerivAt (fun u : ℝ ↦ 1 / 2 + u) 1 0 := by
      convert (hasDerivAt_const 0 (1 / 2 : ℝ)).add (hasDerivAt_id' 0) using 1
      ring
    have hw2 : HasDerivAt (fun u : ℝ ↦ 1 / 2 - u) (-1) 0 := by
      convert (hasDerivAt_const 0 (1 / 2 : ℝ)).sub (hasDerivAt_id' 0) using 1
      ring
    have hd1L' : HasDerivAt (fun u ↦ d1MfptPlus (αh + c * u) (αh - c * u))
        (c * d11MfptPlus αh αh + (-c) * d12MfptPlus αh αh) 0 := by
      simpa [sub_eq_add_neg] using hd1L
    have hd2L' : HasDerivAt (fun u ↦ d2MfptPlus (αh + c * u) (αh - c * u))
        (c * d12MfptPlus αh αh + (-c) * d22MfptPlus αh αh) 0 := by
      simpa [sub_eq_add_neg] using hd2L
    have hd1R' : HasDerivAt (fun u ↦ d1MfptPlus (αh - c * u) (αh + c * u))
        ((-c) * d11MfptPlus αh αh + c * d12MfptPlus αh αh) 0 := by
      simpa [sub_eq_add_neg] using hd1R
    have hd2R' : HasDerivAt (fun u ↦ d2MfptPlus (αh - c * u) (αh + c * u))
        ((-c) * d12MfptPlus αh αh + c * d22MfptPlus αh αh) 0 := by
      simpa [sub_eq_add_neg] using hd2R
    have hfp0' : HasDerivAt (fun u ↦ mfptPlus (αh + c * u) (αh - c * u))
        (c * d1MfptPlus αh αh + (-c) * d2MfptPlus αh αh) 0 := by
      simpa [sub_eq_add_neg] using hfp0
    have hfm0' : HasDerivAt (fun u ↦ mfptPlus (αh - c * u) (αh + c * u))
        ((-c) * d1MfptPlus αh αh + c * d2MfptPlus αh αh) 0 := by
      simpa [sub_eq_add_neg] using hfm0
    have hcomb := ((hw1.mul ((hd1L'.const_mul c).sub (hd2L'.const_mul c))).add
      (hw2.mul ((hd1R'.const_mul (-c)).add (hd2R'.const_mul c)))).add (hfp0'.sub hfm0')
    refine hcomb.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, mul_zero, add_zero, sub_zero]
    ring
  have hψ2_0 : derivWithin (derivWithin φ_alt (Icc (-r) r)) (Icc (-r) r) 0 =
      -2 * nearHalfSecondOrderCoeff := by
    have hev : derivWithin φ_alt (Icc (-r) r) =ᶠ[𝓝 0] ψ1 := by
      filter_upwards [Ioo_mem_nhds (by linarith : -r < 0) hr] with t ht
      exact hderiv_eq_ψ1 t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith : -r < 0) hr),
      hev.deriv_eq, hψ1_deriv2_0.deriv]
    have h2 : (2 / (2 - αh)) ≠ 0 := div_ne_zero two_ne_zero h2αh0
    have hden : 2 + αh * (αh - 1) ≠ 0 := by nlinarith
    simp only [d11MfptPlus, d12MfptPlus, d22MfptPlus, d1MfptPlus, d2MfptPlus, c,
      nearHalfLinearCoeff_def, nearHalfSecondOrderCoeff_def]
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, exp_optimalHomogeneousRate]
    field_simp [hαh0, h2αh0, h2, hden]
    dsimp only [αh]
    ring
  refine htaylor.congr' ?_ ?_
  · filter_upwards [Icc_mem_nhds (by linarith : -r < 0) hr] with t ht
    rw [hφ_eq t ht, hφ0, hψ1_0, hψ2_0]
    ring
  · exact Filter.EventuallyEq.rfl

end Papers.arxiv_2305_14245
