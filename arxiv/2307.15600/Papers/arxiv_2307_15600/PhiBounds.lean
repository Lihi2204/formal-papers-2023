module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2307_15600.AuxFunctions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds and Convexity of $\phi(k)$ and $t_0(k)$ (`arXiv:2307.15600v1`)

Formalizes Appendices B and C together with the loose bounds of Section 4.5 for $\lambda$,
$\phi(k)$, and $t_0(k)$ from Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*
(`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.exp_mul_sub_two_add_pos`,
  `Papers.arxiv_2307_15600.sq_mul_exp_lt_exp_sub_one_sq`: auxiliary exponential inequalities.
- `Papers.arxiv_2307_15600.phi_lower_bound`, `Papers.arxiv_2307_15600.hasDerivAt_phi`,
  `Papers.arxiv_2307_15600.phi_upper_bound`, `Papers.arxiv_2307_15600.phi_bounds`,
  `Papers.arxiv_2307_15600.tendsto_phi_zero_right`,
  `Papers.arxiv_2307_15600.lambdaConst_bounds`, `Papers.arxiv_2307_15600.phi_bounds_loose`:
  bounds and boundary limit for $\phi$ and $\lambda$ (Appendix B).
- `Papers.arxiv_2307_15600.phi_div_sub_one_eq`, `Papers.arxiv_2307_15600.hasDerivAt_deriv_phi`,
  `Papers.arxiv_2307_15600.deriv_deriv_phi_pos`,
  `Papers.arxiv_2307_15600.strictConvexOn_phi_Ioi`,
  `Papers.arxiv_2307_15600.phiTangentOne`, `Papers.arxiv_2307_15600.phiSecantOneTwo`,
  `Papers.arxiv_2307_15600.t0_lower_bound`, `Papers.arxiv_2307_15600.t0_upper_bound`,
  `Papers.arxiv_2307_15600.t0_bounds`, `Papers.arxiv_2307_15600.t0_bounds_loose`,
  `Papers.arxiv_2307_15600.t0_mem_Ioo`, `Papers.arxiv_2307_15600.tendsto_t0_zero_right`,
  `Papers.arxiv_2307_15600.tendsto_t0_one`: convexity of $\phi$ and bounds and boundary limits
  for $t_0$ (Appendix C).

## Source correspondence

- `minimising_rho.tex`: `\eqref{eq:t0-bounds-loose}`, `\eqref{eq:phi-bounds-loose}`.
- `appendices.tex`: `\label{appendix:phi}` (`\eqref{eq:phi-bounds-aux}`–`\eqref{eq:phi-bounds}`),
  `\label{appendix:t0}` (`\eqref{eq:phi-t0-relationship}`–`\eqref{eq:t0-bounds}`).

## Formalization Notes

In `appendices.tex` (Appendix C, line 82), the inequality $k > 0 \implies \phi(k) - \phi_1(k) > 0$
is written strictly even at the point of tangency $k = 1$, where $\phi(1) - \phi_1(1) = 0$
(`Papers.arxiv_2307_15600.phi_sub_phiTangentOne_one`). The non-strict inequality holds for all
$k > 0$ (`Papers.arxiv_2307_15600.phi_sub_phiTangentOne_nonneg`), and the strict inequality holds
for all $k > 0$ with $k \neq 1$ (`Papers.arxiv_2307_15600.phi_sub_phiTangentOne_pos`), which
suffices for the subsequent evaluation at $k / (k - 1) > 1$.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

open Filter Topology

/-! ### Appendix B: Bounds on $\phi(k)$ -/

/-- Auxiliary exponential inequality $e^x (x - 2) + x + 2 > 0$ for all $x > 0$. -/
theorem exp_mul_sub_two_add_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x * (x - 2) + x + 2 := by
  have h1 : ∀ y : ℝ, 0 < y → 0 < Real.exp y * (y - 1) + 1 := by
    intro y hy
    have hf : ∀ t : ℝ, HasDerivAt (fun t ↦ Real.exp t * (t - 1) + 1) (t * Real.exp t) t := by
      intro t
      refine (((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub_const 1)).add_const
        1).congr_deriv ?_
      simp [id]; ring
    have hmono : StrictMonoOn (fun t ↦ Real.exp t * (t - 1) + 1) (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hf t).deriv]; exact mul_pos ht (Real.exp_pos t))
    have h0 : (fun t ↦ Real.exp t * (t - 1) + 1) 0 = 0 := by simp
    rw [← h0]; exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy.le hy
  have hg : ∀ t : ℝ,
      HasDerivAt (fun t ↦ Real.exp t * (t - 2) + t + 2) (Real.exp t * (t - 1) + 1) t := by
    intro t
    refine ((((Real.hasDerivAt_exp t).mul ((hasDerivAt_id t).sub_const 2)).add
      (hasDerivAt_id t)).add_const 2).congr_deriv ?_
    simp [id]; ring
  have hmono : StrictMonoOn (fun t ↦ Real.exp t * (t - 2) + t + 2) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hg t).deriv]; exact h1 t ht)
  have h0 : (fun t ↦ Real.exp t * (t - 2) + t + 2) 0 = 0 := by simp
  rw [← h0]; exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx.le hx

/-- Auxiliary exponential inequality $x^2 e^x < (e^x - 1)^2$ for all $x > 0$. -/
theorem sq_mul_exp_lt_exp_sub_one_sq {x : ℝ} (hx : 0 < x) :
    x ^ 2 * Real.exp x < (Real.exp x - 1) ^ 2 := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun t ↦ Real.exp t + Real.exp (-t) - t ^ 2 - 2)
        (Real.exp t - Real.exp (-t) - 2 * t) t := by
    intro t
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine (((Real.hasDerivAt_exp t).add h2).sub h3).sub_const 2 |>.congr_deriv (by ring)
  have hderiv2 : ∀ t : ℝ,
      HasDerivAt (fun t ↦ Real.exp t - Real.exp (-t) - 2 * t)
        (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h2 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    refine ((Real.hasDerivAt_exp t).sub h2).sub h3 |>.congr_deriv (by ring)
  have hpos2 : ∀ t : ℝ, 0 < t → 0 < Real.exp t + Real.exp (-t) - 2 := by
    intro t ht
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have hgt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    rw [Real.exp_neg]
    have : Real.exp t + (Real.exp t)⁻¹ - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
      field_simp [he_pos.ne']; ring
    rw [this]; positivity
  have hmono1 : StrictMonoOn (fun t ↦ Real.exp t - Real.exp (-t) - 2 * t) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv2 t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hderiv2 t).deriv]; exact hpos2 t ht)
  have hpos1 : ∀ t : ℝ, 0 < t → 0 < Real.exp t - Real.exp (-t) - 2 * t := by
    intro t ht
    have h0 : (fun t ↦ Real.exp t - Real.exp (-t) - 2 * t) 0 = 0 := by simp
    rw [← h0]; exact hmono1 (by simp : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
  have hmono0 : StrictMonoOn (fun t ↦ Real.exp t + Real.exp (-t) - t ^ 2 - 2) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hderiv t).deriv]; exact hpos1 t ht)
  have h0 : (fun t ↦ Real.exp t + Real.exp (-t) - t ^ 2 - 2) 0 = 0 := by simp; ring
  have hcosh : 0 < Real.exp x + Real.exp (-x) - x ^ 2 - 2 := by
    rw [← h0]; exact hmono0 (by simp : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
  have hmul : 0 < Real.exp x * (Real.exp x + Real.exp (-x) - x ^ 2 - 2) := mul_pos hexp_pos hcosh
  have hkey : Real.exp x * (Real.exp x + Real.exp (-x) - x ^ 2 - 2) =
      (Real.exp x - 1) ^ 2 - x ^ 2 * Real.exp x := by
    rw [Real.exp_neg]; field_simp [hexp_pos.ne']; ring
  linarith

private lemma two_rpow_eq_exp (y : ℝ) : (2 : ℝ) ^ y = Real.exp (y * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

private lemma two_rpow_inv_gt_one {k : ℝ} (hk : 0 < k) : 1 < (2 : ℝ) ^ (1 / k) := by
  rw [two_rpow_eq_exp]
  exact Real.one_lt_exp_iff.mpr (mul_pos (div_pos one_pos hk) (Real.log_pos (by norm_num)))

/-- Strict lower bound $\lambda k + 1 / 2 < \phi(k)$ for all $k > 0$. -/
theorem phi_lower_bound {k : ℝ} (hk : 0 < k) : lambdaConst * k + 1 / 2 < phi k := by
  rw [lambdaConst_def, phi_of_ne_zero hk.ne']
  set x : ℝ := Real.log 2 / k with hx_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 < x := div_pos hlog2 hk
  have hexp_eq : (2 : ℝ) ^ (1 / k) = Real.exp x := by
    rw [two_rpow_eq_exp, hx_def]
    ring_nf
  have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have haux := exp_mul_sub_two_add_pos hx
  have hdenom : 0 < 2 * x * (Real.exp x - 1) := by nlinarith
  have hdiv : 0 < 1 / (Real.exp x - 1) - 1 / x + 1 / 2 := by
    have heq : 1 / (Real.exp x - 1) - 1 / x + 1 / 2 =
        (Real.exp x * (x - 2) + x + 2) / (2 * x * (Real.exp x - 1)) := by
      have h1 : Real.exp x - 1 ≠ 0 := by linarith
      field_simp [hx.ne', h1]
      ring
    rw [heq]
    exact div_pos haux hdenom
  rw [hexp_eq]
  have hinv : 1 / x = k / Real.log 2 := by
    rw [hx_def]
    field_simp [hlog2.ne', hk.ne']
  rw [hinv] at hdiv
  have hlin : (1 / Real.log 2 - 1) * k + 1 / 2 = k / Real.log 2 - k + 1 / 2 := by ring
  linarith

/-- Derivative formula for $\phi$ on $(0, \infty)$. -/
theorem hasDerivAt_phi {k : ℝ} (hk : 0 < k) :
    HasDerivAt phi
      ((2 : ℝ) ^ (1 / k) * Real.log 2 / (k ^ 2 * ((2 : ℝ) ^ (1 / k) - 1) ^ 2) - 1) k := by
  have hne : (2 : ℝ) ^ (1 / k) - 1 ≠ 0 := by
    have := two_rpow_inv_gt_one hk
    linarith
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / k ^ 2)) k := by
    simpa [one_div, neg_div] using hasDerivAt_inv hk.ne'
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (1 / t))
      ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2))) k := by
    refine (hinv.const_rpow (by norm_num : (0 : ℝ) < 2)).congr_deriv ?_
    ring
  have hsub : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (1 / t) - 1)
      ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2))) k :=
    hpow.sub_const 1
  have hrec : HasDerivAt (fun t : ℝ ↦ 1 / ((2 : ℝ) ^ (1 / t) - 1))
      ((2 : ℝ) ^ (1 / k) * Real.log 2 / (k ^ 2 * ((2 : ℝ) ^ (1 / k) - 1) ^ 2)) k := by
    refine ((hasDerivAt_const k (1 : ℝ)).div hsub hne).congr_deriv ?_
    field_simp [hk.ne', hne]
    ring
  have hfull : HasDerivAt (fun t : ℝ ↦ 1 / ((2 : ℝ) ^ (1 / t) - 1) - t + 1)
      ((2 : ℝ) ^ (1 / k) * Real.log 2 / (k ^ 2 * ((2 : ℝ) ^ (1 / k) - 1) ^ 2) - 1) k := by
    simpa using (hrec.sub (hasDerivAt_id k)).add_const 1
  have hev : (fun t : ℝ ↦ 1 / ((2 : ℝ) ^ (1 / t) - 1) - t + 1) =ᶠ[𝓝 k] phi := by
    filter_upwards [eventually_ne_nhds hk.ne'] with t ht
    exact (phi_of_ne_zero ht).symm
  exact hfull.congr_of_eventuallyEq hev.symm

/-- Upper bound $\phi(k) \le \lambda k + 2 - 1 / \ln 2$ for all $k \ge 1$. -/
theorem phi_upper_bound {k : ℝ} (hk : 1 ≤ k) :
    phi k ≤ lambdaConst * k + 2 - 1 / Real.log 2 := by
  let g : ℝ → ℝ := fun t ↦ phi t - (lambdaConst * t + 2 - 1 / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g ((2 : ℝ) ^ (1 / t) * Real.log 2 / (t ^ 2 * ((2 : ℝ) ^ (1 / t) - 1) ^ 2) -
        1 / Real.log 2) t := by
    intro t ht
    have h1 := hasDerivAt_phi ht
    have h2 : HasDerivAt (fun s : ℝ ↦ lambdaConst * s + 2 - 1 / Real.log 2) lambdaConst t := by
      simpa using (((hasDerivAt_id t).const_mul lambdaConst).add_const 2).sub_const
        (1 / Real.log 2)
    refine (h1.sub h2).congr_deriv ?_
    rw [lambdaConst_def]
    ring
  have hg_neg : ∀ t : ℝ, 0 < t → deriv g t < 0 := by
    intro t ht
    rw [(hg_deriv t ht).deriv]
    set x : ℝ := Real.log 2 / t with hx_def
    have hx : 0 < x := div_pos hlog2 ht
    have hexp_eq : (2 : ℝ) ^ (1 / t) = Real.exp x := by
      rw [two_rpow_eq_exp, hx_def]
      ring_nf
    have hsq := sq_mul_exp_lt_exp_sub_one_sq hx
    have hne1 : Real.exp x - 1 ≠ 0 := by
      have := Real.one_lt_exp_iff.mpr hx
      linarith
    have hden_pos : 0 < (Real.exp x - 1) ^ 2 * Real.log 2 := by positivity
    rw [hexp_eq]
    have hlhs : Real.exp x * Real.log 2 / (t ^ 2 * (Real.exp x - 1) ^ 2) =
        x ^ 2 * Real.exp x / ((Real.exp x - 1) ^ 2 * Real.log 2) := by
      rw [hx_def]
      field_simp [ht.ne', hlog2.ne', hne1]
    have hrhs : 1 / Real.log 2 = (Real.exp x - 1) ^ 2 / ((Real.exp x - 1) ^ 2 * Real.log 2) := by
      field_simp [hlog2.ne', hne1]
    rw [hlhs, hrhs, ← sub_div]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hanti : AntitoneOn g (Set.Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun t ht ↦ (hg_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hg_deriv t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hg_neg t (lt_trans zero_lt_one ht)).le)
  have hg1 : g 1 = 0 := by
    simp only [g, phi_one, lambdaConst_def]
    ring
  have hle : g k ≤ g 1 := hanti (by simp : (1 : ℝ) ∈ Set.Ici 1) hk hk
  rw [hg1] at hle
  linarith [hle]

/-- Combined lower and upper bounds on $\phi(k)$ for $k \ge 1$. -/
theorem phi_bounds {k : ℝ} (hk : 1 ≤ k) :
    lambdaConst * k + 1 / 2 < phi k ∧ phi k ≤ lambdaConst * k + 2 - 1 / Real.log 2 :=
  ⟨phi_lower_bound (lt_of_lt_of_le zero_lt_one hk), phi_upper_bound hk⟩

/-- Right-hand limit $\lim_{k \to 0^+} \phi(k) = 1$. -/
theorem tendsto_phi_zero_right : Tendsto phi (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun k : ℝ ↦ (1 : ℝ) / k) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun k : ℝ ↦ (2 : ℝ) ^ (1 / k)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp h1
  have h3 : Tendsto (fun k : ℝ ↦ (2 : ℝ) ^ (1 / k) - 1) (𝓝[>] 0) atTop :=
    h2.atTop_add tendsto_const_nhds
  have h4 : Tendsto (fun k : ℝ ↦ ((2 : ℝ) ^ (1 / k) - 1)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h3
  have h5 : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h6 : Tendsto (fun k : ℝ ↦ 1 / ((2 : ℝ) ^ (1 / k) - 1) - k + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa [one_div] using (h4.sub h5).add tendsto_const_nhds
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (phi_of_ne_zero (ne_of_gt hk)).symm

/-- Numerical bounds $0.44 < \lambda < 0.443$ on $\lambda = 1 / \ln 2 - 1$. -/
theorem lambdaConst_bounds : (0.44 : ℝ) < lambdaConst ∧ lambdaConst < 0.443 := by
  rw [lambdaConst_def]
  have hgt := Real.log_two_gt_d9
  have hlt := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 := by linarith
  exact ⟨by have : (1.44 : ℝ) * Real.log 2 < 1 := by linarith
            have := (lt_div_iff₀ hpos).mpr this; linarith,
         by have : 1 < (1.443 : ℝ) * Real.log 2 := by linarith
            have := (div_lt_iff₀ hpos).mpr this; linarith⟩

/-- Loose bounds $\lambda k + 0.5 < \phi(k) < \lambda k + 0.6$ for all $k \ge 1$. -/
theorem phi_bounds_loose {k : ℝ} (hk : 1 ≤ k) :
    lambdaConst * k + 0.5 < phi k ∧ phi k < lambdaConst * k + 0.6 := by
  have ⟨hlo, hhi⟩ := phi_bounds hk
  have ⟨hl1, _⟩ := lambdaConst_bounds
  rw [lambdaConst_def] at hl1
  exact ⟨by linarith, by linarith⟩

/-! ### Appendix C: Convexity of $\phi(k)$ and Bounds on $t_0(k)$ -/

/-- Algebraic relation $\phi(k / (k - 1)) = t_0(k) / (k - 1) + 1$ for $k > 1$. -/
theorem phi_div_sub_one_eq {k : ℝ} (hk : 1 < k) :
    phi (k / (k - 1)) = t0 k / (k - 1) + 1 := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k ≠ 1 := by linarith
  have hk1_sub : k - 1 ≠ 0 := by linarith
  have harg : k / (k - 1) ≠ 0 := div_ne_zero hk0 hk1_sub
  rw [phi_of_ne_zero harg, t0_of_ne_zero_of_ne_one hk0 hk1]
  have hexp : 1 / (k / (k - 1)) = 1 - 1 / k := by
    field_simp [hk0, hk1_sub]
  rw [hexp]
  have hden : (2 : ℝ) ^ (1 - 1 / k) - 1 ≠ 0 := by
    have hpos : 0 < 1 - 1 / k := by
      have : 1 / k < 1 := (div_lt_one (by linarith)).mpr hk
      linarith
    have : 1 < (2 : ℝ) ^ (1 - 1 / k) := by
      rw [two_rpow_eq_exp]
      exact Real.one_lt_exp_iff.mpr (mul_pos hpos (Real.log_pos (by norm_num)))
    linarith
  field_simp [hk1_sub, hden]

/-- Second derivative formula for $\phi$ on $(0, \infty)$. -/
theorem hasDerivAt_deriv_phi {k : ℝ} (hk : 0 < k) :
    HasDerivAt (deriv phi)
      ((2 : ℝ) ^ (1 / k) * Real.log 2 *
        (2 * k * (1 - (2 : ℝ) ^ (1 / k)) + ((2 : ℝ) ^ (1 / k) + 1) * Real.log 2) /
        (k ^ 4 * ((2 : ℝ) ^ (1 / k) - 1) ^ 3)) k := by
  have hne : (2 : ℝ) ^ (1 / k) - 1 ≠ 0 := by
    have := two_rpow_inv_gt_one hk
    linarith
  have hev : (fun t : ℝ ↦
      (2 : ℝ) ^ (1 / t) * Real.log 2 / (t ^ 2 * ((2 : ℝ) ^ (1 / t) - 1) ^ 2) - 1) =ᶠ[𝓝 k]
      deriv phi := by
    filter_upwards [eventually_gt_nhds hk] with t ht
    exact (hasDerivAt_phi ht).deriv.symm
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / k ^ 2)) k := by
    simpa [one_div, neg_div] using hasDerivAt_inv hk.ne'
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (1 / t))
      ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2))) k := by
    refine (hinv.const_rpow (by norm_num : (0 : ℝ) < 2)).congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (1 / t) * Real.log 2)
      ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2)) * Real.log 2) k :=
    hpow.mul_const (Real.log 2)
  have hsub : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (1 / t) - 1)
      ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2))) k :=
    hpow.sub_const 1
  have hsub_sq : HasDerivAt (fun t : ℝ ↦ ((2 : ℝ) ^ (1 / t) - 1) ^ 2)
      (2 * ((2 : ℝ) ^ (1 / k) - 1) * ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2)))) k := by
    have h := hsub.pow 2
    exact h.congr_deriv (by ring)
  have htsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * k) k := by
    simpa using hasDerivAt_pow 2 k
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((2 : ℝ) ^ (1 / t) - 1) ^ 2)
      (2 * k * ((2 : ℝ) ^ (1 / k) - 1) ^ 2 +
        k ^ 2 * (2 * ((2 : ℝ) ^ (1 / k) - 1) *
          ((2 : ℝ) ^ (1 / k) * Real.log 2 * (-(1 / k ^ 2))))) k :=
    htsq.mul hsub_sq
  have hden_ne : k ^ 2 * ((2 : ℝ) ^ (1 / k) - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk.ne') (pow_ne_zero 2 hne)
  have hquot := (hnum.div hden hden_ne).sub_const 1
  refine (hquot.congr_deriv ?_).congr_of_eventuallyEq hev.symm
  field_simp [hk.ne', hne]
  ring

/-- Positivity of the second derivative $\phi''(k) > 0$ for all $k > 0$. -/
theorem deriv_deriv_phi_pos {k : ℝ} (hk : 0 < k) : 0 < deriv (deriv phi) k := by
  rw [(hasDerivAt_deriv_phi hk).deriv]
  set x : ℝ := Real.log 2 / k with hx_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 < x := div_pos hlog2 hk
  have hexp_eq : (2 : ℝ) ^ (1 / k) = Real.exp x := by
    rw [two_rpow_eq_exp, hx_def]
    ring_nf
  have hgt1 : 1 < (2 : ℝ) ^ (1 / k) := two_rpow_inv_gt_one hk
  have haux := exp_mul_sub_two_add_pos hx
  have hinner : 0 < 2 * k * (1 - (2 : ℝ) ^ (1 / k)) + ((2 : ℝ) ^ (1 / k) + 1) * Real.log 2 := by
    rw [hexp_eq]
    have hlin : 2 * k * (1 - Real.exp x) + (Real.exp x + 1) * Real.log 2 =
        k * (Real.exp x * (x - 2) + x + 2) := by
      rw [hx_def]
      field_simp [hk.ne']
      ring
    rw [hlin]
    exact mul_pos hk haux
  have hpow_pos : 0 < (2 : ℝ) ^ (1 / k) := by positivity
  have hsub_pos : 0 < (2 : ℝ) ^ (1 / k) - 1 := by linarith
  exact div_pos (mul_pos (mul_pos hpow_pos hlog2) hinner)
    (mul_pos (pow_pos hk 4) (pow_pos hsub_pos 3))

/-- Strict convexity of $\phi$ on $(0, \infty)$. -/
theorem strictConvexOn_phi_Ioi : StrictConvexOn ℝ (Set.Ioi 0) phi := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_
  · intro k hk
    exact (hasDerivAt_phi hk).continuousAt.continuousWithinAt
  · intro k hk
    simpa [Function.iterate_succ, Function.iterate_zero] using deriv_deriv_phi_pos hk

/-- The tangent line $\phi_1(k) = (2 \ln 2 - 1) k + 2(1 - \ln 2)$ to $\phi$ at $k = 1$. -/
noncomputable def phiTangentOne (k : ℝ) : ℝ :=
  (2 * Real.log 2 - 1) * k + 2 * (1 - Real.log 2)

/-- Defining equation for `phiTangentOne`. -/
theorem phiTangentOne_def (k : ℝ) :
    phiTangentOne k = (2 * Real.log 2 - 1) * k + 2 * (1 - Real.log 2) :=
  rfl

/-- At $k = 1$, the tangent line $\phi_1(1)$ equals $1$. -/
@[simp, grind =]
theorem phiTangentOne_one : phiTangentOne 1 = 1 := by
  rw [phiTangentOne_def]
  ring

/-- At the point of tangency $k = 1$, $\phi(1) - \phi_1(1) = 0$. -/
@[grind =]
theorem phi_sub_phiTangentOne_one : phi 1 - phiTangentOne 1 = 0 := by
  simp

private lemma strictMonoOn_deriv_phi_Ioi : StrictMonoOn (deriv phi) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_deriv_phi ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht
      exact deriv_deriv_phi_pos ht)

private lemma deriv_phi_one : deriv phi 1 = 2 * Real.log 2 - 1 := by
  have h := (hasDerivAt_phi (by norm_num : (0 : ℝ) < 1)).deriv
  norm_num at h
  exact h

/-- Strict positivity $\phi(k) - \phi_1(k) > 0$ for all $k > 0$ with $k \neq 1$. -/
theorem phi_sub_phiTangentOne_pos {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    0 < phi k - phiTangentOne k := by
  let g : ℝ → ℝ := fun t ↦ phi t - phiTangentOne t
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (deriv phi t - (2 * Real.log 2 - 1)) t := by
    intro t ht
    have h1 : HasDerivAt phi (deriv phi t) t := by
      have h := hasDerivAt_phi ht
      rwa [h.deriv]
    have h2 : HasDerivAt phiTangentOne (2 * Real.log 2 - 1) t := by
      have heq : phiTangentOne = fun u : ℝ ↦ (2 * Real.log 2 - 1) * u + 2 * (1 - Real.log 2) := by
        ext u; exact phiTangentOne_def u
      rw [heq]
      have h := ((hasDerivAt_id t).const_mul (2 * Real.log 2 - 1)).add_const
        (2 * (1 - Real.log 2))
      simpa using h
    exact h1.sub h2
  have hg1 : g 1 = 0 := phi_sub_phiTangentOne_one
  rcases lt_or_gt_of_ne hk1 with hlt | hgt
  · have hanti : StrictAntiOn g (Set.Ioc 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
        (fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ioc] at ht
          rw [(hg_deriv t ht.1).deriv, ← deriv_phi_one]
          have := strictMonoOn_deriv_phi_Ioi ht.1 (by norm_num : (0 : ℝ) < 1) ht.2
          linarith)
    rw [← hg1]
    exact hanti ⟨hk, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · have hmono : StrictMonoOn g (Set.Ici 1) :=
      strictMonoOn_of_deriv_pos (convex_Ici 1)
        (fun t ht ↦ (hg_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(hg_deriv t (lt_trans zero_lt_one ht)).deriv, ← deriv_phi_one]
          have := strictMonoOn_deriv_phi_Ioi (by norm_num : (0 : ℝ) < 1)
            (lt_trans zero_lt_one ht) ht
          linarith)
    rw [← hg1]
    exact hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hgt.le hgt

/-- Non-negativity $\phi(k) - \phi_1(k) \ge 0$ for all $k > 0$. -/
theorem phi_sub_phiTangentOne_nonneg {k : ℝ} (hk : 0 < k) :
    0 ≤ phi k - phiTangentOne k := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [phi_sub_phiTangentOne_one]
  · exact (phi_sub_phiTangentOne_pos hk hk1).le

/-- The secant line $\phi_2(k) = (\sqrt{2} - 1) k + 2 - \sqrt{2}$ through $(1, \phi(1))$ and
$(2, \phi(2))$. -/
noncomputable def phiSecantOneTwo (k : ℝ) : ℝ :=
  (Real.sqrt 2 - 1) * k + 2 - Real.sqrt 2

/-- Defining equation for `phiSecantOneTwo`. -/
theorem phiSecantOneTwo_def (k : ℝ) :
    phiSecantOneTwo k = (Real.sqrt 2 - 1) * k + 2 - Real.sqrt 2 :=
  rfl

/-- Secant upper bound $\phi(k) \le \phi_2(k)$ on $[1, 2]$. -/
theorem phi_le_phiSecantOneTwo {k : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    phi k ≤ phiSecantOneTwo k := by
  have hconv := strictConvexOn_phi_Ioi.convexOn
  have ha : 0 ≤ 2 - k := by linarith
  have hb : 0 ≤ k - 1 := by linarith
  have hab : (2 - k) + (k - 1) = 1 := by ring
  have hcomb : (2 - k) • (1 : ℝ) + (k - 1) • (2 : ℝ) = k := by
    simp only [smul_eq_mul]
    ring
  have hineq := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    ha hb hab
  rw [hcomb, phi_one, phi_two] at hineq
  rw [phiSecantOneTwo_def]
  simp only [smul_eq_mul] at hineq
  linarith

/-- Strict lower bound $2 \ln 2 - 1 < t_0(k)$ for all $k > 1$. -/
theorem t0_lower_bound {k : ℝ} (hk : 1 < k) : 2 * Real.log 2 - 1 < t0 k := by
  have hk1_pos : 0 < k - 1 := by linarith
  have harg_gt : 1 < k / (k - 1) := by
    rw [one_lt_div hk1_pos]
    linarith
  have harg_pos : 0 < k / (k - 1) := lt_trans zero_lt_one harg_gt
  have hpos := phi_sub_phiTangentOne_pos harg_pos (ne_of_gt harg_gt)
  rw [phi_div_sub_one_eq hk, phiTangentOne_def] at hpos
  have hmul := mul_pos hk1_pos hpos
  have hlin : (k - 1) * (t0 k / (k - 1) + 1 -
      ((2 * Real.log 2 - 1) * (k / (k - 1)) + 2 * (1 - Real.log 2))) =
      t0 k - (2 * Real.log 2 - 1) := by
    field_simp [hk1_pos.ne']
    ring
  linarith

/-- Upper bound $t_0(k) \le \sqrt{2} - 1$ for all $k \ge 2$. -/
theorem t0_upper_bound {k : ℝ} (hk : 2 ≤ k) : t0 k ≤ Real.sqrt 2 - 1 := by
  have hk1 : 1 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have harg1 : 1 ≤ k / (k - 1) := by
    rw [one_le_div hk1_pos]
    linarith
  have harg2 : k / (k - 1) ≤ 2 := by
    rw [div_le_iff₀ hk1_pos]
    linarith
  have hle := phi_le_phiSecantOneTwo harg1 harg2
  rw [phi_div_sub_one_eq hk1, phiSecantOneTwo_def] at hle
  have hmul : (k - 1) * (t0 k / (k - 1) + 1) ≤
      (k - 1) * ((Real.sqrt 2 - 1) * (k / (k - 1)) + 2 - Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left hle hk1_pos.le
  have hlhs : (k - 1) * (t0 k / (k - 1) + 1) = t0 k + k - 1 := by
    field_simp [hk1_pos.ne']
    ring
  have hrhs : (k - 1) * ((Real.sqrt 2 - 1) * (k / (k - 1)) + 2 - Real.sqrt 2) =
      Real.sqrt 2 - 1 + k - 1 := by
    field_simp [hk1_pos.ne']
    ring
  linarith

/-- Combined lower and upper bounds $2 \ln 2 - 1 < t_0(k) \le \sqrt{2} - 1$ for $k \ge 2$. -/
theorem t0_bounds {k : ℝ} (hk : 2 ≤ k) : 2 * Real.log 2 - 1 < t0 k ∧ t0 k ≤ Real.sqrt 2 - 1 :=
  ⟨t0_lower_bound (by linarith), t0_upper_bound hk⟩

/-- Loose numerical bounds $0.3 < t_0(k) < 0.44$ for all $k \ge 2$. -/
theorem t0_bounds_loose {k : ℝ} (hk : 2 ≤ k) : (0.3 : ℝ) < t0 k ∧ t0 k < 0.44 := by
  have ⟨hlo, hhi⟩ := t0_bounds hk
  have hlog2 := Real.log_two_gt_d9
  have hsqrt2 : Real.sqrt 2 < 1.44 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Membership $t_0(k) \in (0, 1)$ for all $k \ge 2$. -/
theorem t0_mem_Ioo {k : ℝ} (hk : 2 ≤ k) : t0 k ∈ Set.Ioo 0 1 := by
  have ⟨hlo, hhi⟩ := t0_bounds_loose hk
  exact ⟨by linarith, by linarith⟩

/-- Right-hand limit $\lim_{k \to 0^+} t_0(k) = 1$. -/
theorem tendsto_t0_zero_right : Tendsto t0 (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun k : ℝ ↦ (1 : ℝ) / k) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun k : ℝ ↦ 1 - 1 / k) (𝓝[>] 0) atBot := by
    have : Tendsto (fun k : ℝ ↦ -(1 / k) + 1) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp h1).atBot_add tendsto_const_nhds
    exact this.congr (fun k ↦ by ring)
  have h3 : Tendsto (fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k)) (𝓝[>] 0) (𝓝 0) := by
    have hexp : Tendsto (fun k : ℝ ↦ (1 - 1 / k) * Real.log 2) (𝓝[>] 0) atBot :=
      h2.atBot_mul_const (Real.log_pos (by norm_num))
    exact (Real.tendsto_exp_atBot.comp hexp).congr (fun k ↦ (two_rpow_eq_exp _).symm)
  have h4 : Tendsto (fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k) - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    simpa using h3.sub hc
  have h5 : Tendsto (fun k : ℝ ↦ k - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub hc
  have h6 : Tendsto (fun k : ℝ ↦ (k - 1) / ((2 : ℝ) ^ (1 - 1 / k) - 1) - k) (𝓝[>] 0) (𝓝 1) := by
    have hq := h5.div h4 (by norm_num : (-1 : ℝ) ≠ 0)
    have hid : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hq.sub hid
  refine h6.congr' ?_
  have hev : ∀ᶠ k : ℝ in 𝓝[>] 0, k ∈ Set.Ioo 0 1 :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hev] with k hk
  exact (t0_of_ne_zero_of_ne_one (ne_of_gt hk.1) (ne_of_lt hk.2)).symm

/-- Two-sided limit $\lim_{k \to 1} t_0(k) = \lambda = 1 / \ln 2 - 1$. -/
theorem tendsto_t0_one : Tendsto t0 (𝓝 1) (𝓝 lambdaConst) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot : Tendsto (fun k : ℝ ↦ (k - 1) / ((2 : ℝ) ^ (1 - 1 / k) - 1))
      (𝓝[≠] 1) (𝓝 (1 / Real.log 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE
      (f := fun k : ℝ ↦ k - 1) (g := fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k) - 1)
      (f' := fun _ : ℝ ↦ (1 : ℝ))
      (g' := fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k) * Real.log 2 / k ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun k ↦ (hasDerivAt_id k).sub_const 1
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
      have hinv : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t) (1 / k ^ 2) k := by
        have h := (hasDerivAt_const k (1 : ℝ)).sub (hasDerivAt_inv hk.ne')
        refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        · simp
        · simp [one_div]
      have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ (1 - 1 / t))
          ((2 : ℝ) ^ (1 - 1 / k) * Real.log 2 / k ^ 2) k := by
        refine (hinv.const_rpow (by norm_num : (0 : ℝ) < 2)).congr_deriv ?_
        ring
      exact hpow.sub_const 1
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
      positivity
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : Continuous (fun k : ℝ ↦ k - 1) := continuous_id.sub continuous_const
      simpa using h.tendsto 1
    · have hcont : ContinuousAt (fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k) - 1) 1 := by
        have h1 : ContinuousAt (fun k : ℝ ↦ 1 - 1 / k) 1 :=
          continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
        have h2 : ContinuousAt (fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k)) 1 :=
          continuousAt_const.rpow h1 (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
        exact h2.sub continuousAt_const
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using hcont.tendsto
    · have hcont : ContinuousAt (fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k) * Real.log 2 / k ^ 2) 1 := by
        have h1 : ContinuousAt (fun k : ℝ ↦ 1 - 1 / k) 1 :=
          continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
        have h2 : ContinuousAt (fun k : ℝ ↦ (2 : ℝ) ^ (1 - 1 / k)) 1 :=
          continuousAt_const.rpow h1 (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
        exact (h2.mul continuousAt_const).div (continuousAt_id.pow 2) (by norm_num)
      have hdiv : Tendsto (fun k : ℝ ↦ (1 : ℝ) / ((2 : ℝ) ^ (1 - 1 / k) * Real.log 2 / k ^ 2))
          (𝓝[≠] 1) (𝓝 (1 / ((2 : ℝ) ^ (1 - 1 / (1 : ℝ)) * Real.log 2 / (1 : ℝ) ^ 2))) :=
        tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto)
          (by simpa using hlog2.ne')
      simpa using hdiv
  have hsub : Tendsto (fun k : ℝ ↦ (k - 1) / ((2 : ℝ) ^ (1 - 1 / k) - 1) - k)
      (𝓝[≠] 1) (𝓝 lambdaConst) := by
    rw [lambdaConst_def]
    exact hquot.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hne : Tendsto t0 (𝓝[≠] 1) (𝓝 lambdaConst) := by
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))]
      with k hk1 hk0
    exact (t0_of_ne_zero_of_ne_one hk0.ne' hk1).symm
  rw [← nhdsNE_sup_pure (1 : ℝ)]
  refine Tendsto.sup hne ?_
  rw [tendsto_pure_left]
  intro s hs
  rw [t0_one, ← lambdaConst_def]
  exact mem_of_mem_nhds hs

end

end Papers.arxiv_2307_15600
