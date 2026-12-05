module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.QuadrupleDefs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2307_01361.ParametricLower
import Papers.arxiv_2307_01361.Parametrization
import TauCeti.Analysis.Convex.FourPoint

/-!
# Power Quadruple Inequalities and Exact Constants

This module formalizes the characterization of power quadruple transformations
$\tau_\alpha(x) = x^\alpha$ ($\alpha > 0$) and their exact quadruple constants
$L^*_{\tau_\alpha} = 2^{2 - \alpha}$ for $\alpha \in [1, 2]$ from Section 2 of Christof Schötz,
*Quadruple Inequalities: Between Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`).

## Main declarations

- **Parametric power quadruple bounds**:
  - `rpow_param_abs_half_le_of_le`: strengthened half-argument parametric bound for
    $x \mapsto x^\alpha$ ($\alpha \in [1, 2]$) in the $0 \le c \le a$ regime.
  - `rpow_sub_rpow_add_le`: sharp $r$-extremal bound
    $a^\alpha - c^\alpha - ((a - b)^2 + 4 c b)^{\alpha / 2} + (c + b)^\alpha \le
    \alpha 2^{2 - \alpha} b (a - c)^{\alpha - 1}$ for $\alpha \in [1, 2]$ and $0 \le c \le a$.
  - `rpow_param_le_of_le`: full two-cosine parametric power bound for $\alpha \in [1, 2]$ and
    $0 \le c \le a$.
- **Power quadruple transformations and sharp constants**:
  - `not_isQuadrupleTransformation_rpow_of_lt_one`: $x \mapsto x^\alpha \notin \mathcal{T}$
    for $0 < \alpha < 1$.
  - `not_isQuadrupleTransformation_rpow_of_two_lt`: $x \mapsto x^\alpha \notin \mathcal{T}$
    for $\alpha > 2$.
  - `rpow_quadruple_le`, `IsCosqQuadruple.rpow_quadruple_le`: sharp power quadruple
    inequality on any pseudometric quadruple satisfying the four-point cosq condition.
  - `isQuadrupleTransformationWith_rpow`,
    `isQuadrupleTransformation_rpow_of_mem_Icc`: sufficiency for $\alpha \in [1, 2]$ with
    constant $2^{2 - \alpha}$.
  - `isQuadrupleTransformation_rpow_iff`: for $\alpha > 0$,
    $(x \mapsto x^\alpha) \in \mathcal{T} \iff \alpha \in [1, 2]$.
  - `quadrupleConstant_rpow`: for $\alpha \in [1, 2]$,
    $L^*_{\tau_\alpha} = 2^{2 - \alpha}$.

## Source correspondence

- `\label{prp:powerinequ}` (`quadruple.tex`, lines 183–189):
  `rpow_param_abs_half_le_of_le`, `rpow_sub_rpow_add_le`, `rpow_param_le_of_le`,
  `not_isQuadrupleTransformation_rpow_of_lt_one`,
  `not_isQuadrupleTransformation_rpow_of_two_lt`,
  `rpow_quadruple_le`, `IsCosqQuadruple.rpow_quadruple_le`,
  `isQuadrupleTransformationWith_rpow`, `isQuadrupleTransformation_rpow_of_mem_Icc`,
  `isQuadrupleTransformation_rpow_iff`, `quadrupleConstant_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Private algebraic and calculus helpers for `rpow` -/

private lemma sq_rpow_half {x α : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (α / 2) = x ^ α := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, show (2 : ℝ) * (α / 2) = α by ring]

private lemma sq_rpow_half_abs (x α : ℝ) : (x ^ 2) ^ (α / 2) = |x| ^ α := by
  rw [← sq_abs, sq_rpow_half (abs_nonneg x)]

private lemma sqrt_rpow_eq_rpow_half {x α : ℝ} (hx : 0 ≤ x) : (√x) ^ α = x ^ (α / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, show (1 / 2 : ℝ) * α = α / 2 by ring]

private lemma quad_cos_nonneg {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s ≤ 1) :
    0 ≤ u ^ 2 - 2 * s * u * v + v ^ 2 := by
  have hrem : 0 ≤ 2 * (1 - s) * u * v := mul_nonneg (mul_nonneg (by linarith) hu) hv
  nlinarith [sq_nonneg (u - v)]

private lemma two_div_rpow_sub_one (α : ℝ) : 2 / (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (2 - α) := by
  rw [show (2 - α : ℝ) = 1 - (α - 1) by ring, Real.rpow_sub two_pos 1 (α - 1), Real.rpow_one]

/-! ### Step A: Strengthened half-argument parametric bound for `x ^ α` -/

private lemma derivWithin_shiftedRpow {α ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    derivWithin (fun z : ℝ ↦ (z + ε) ^ α - ε ^ α) (Set.Ici 0) x = α * (x + ε) ^ (α - 1) := by
  have hxε : 0 < x + ε := by linarith
  have h1 : HasDerivAt (fun z : ℝ ↦ z + ε) 1 x := by
    simpa only [id_eq, add_zero] using (hasDerivAt_id x).add_const ε
  have h2 : HasDerivAt (fun z : ℝ ↦ (z + ε) ^ α - ε ^ α) (α * (x + ε) ^ (α - 1)) x := by
    simpa only [Function.comp_def, mul_one] using
      ((Real.hasDerivAt_rpow_const (x := x + ε) (p := α) (Or.inl hxε.ne')).comp x h1).sub_const
        (ε ^ α)
  exact h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- For $\alpha \in [1, 2]$, $0 \le c \le a$, $0 \le b$, and $s \in [-1, 1]$,
$a^\alpha - c^\alpha - |a - b|^\alpha + (c^2 - 2 s c b + b^2)^{\alpha / 2} \le
\alpha 2^{2 - \alpha} b (a - s c)^{\alpha - 1}$. -/
theorem rpow_param_abs_half_le_of_le {α a b c s : ℝ} (hα : α ∈ Set.Icc 1 2)
    (hc : 0 ≤ c) (hca : c ≤ a) (hb : 0 ≤ b) (hs : s ∈ Set.Icc (-1) 1) :
    a ^ α - c ^ α - |a - b| ^ α + (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2) ≤
      α * 2 ^ (2 - α) * b * (a - s * c) ^ (α - 1) := by
  have ha : 0 ≤ a := hc.trans hca
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1
  have hα1 : 0 ≤ α - 1 := sub_nonneg.mpr hα.1
  have hasc : 0 ≤ a - s * c := by nlinarith [hs.2]
  set q : ℝ := c ^ 2 - 2 * s * c * b + b ^ 2
  have hq : 0 ≤ q := quad_cos_nonneg hc hb hs.2
  let F : ℝ → ℝ := fun ε ↦
    (a + ε) ^ α - (c + ε) ^ α - (|a - b| + ε) ^ α + (√q + ε) ^ α -
      2 * b * (α * ((a - s * c) / 2 + ε) ^ (α - 1))
  have hF_nonpos : ∀ ε : ℝ, 0 < ε → F ε ≤ 0 := by
    intro ε hε
    let τ_ε : ℝ → ℝ := fun z ↦ (z + ε) ^ α - ε ^ α
    have hτ : IsZeroSmoothConvexConcaveDeriv 3 τ_ε :=
      (isZeroSmoothConvexConcaveDeriv_shiftedRpow hα hε).of_le (by norm_num)
    have hbound := hτ.param_abs_half_le_of_le ha hb hc hca hs
    rw [sqrtComp_apply, derivWithin_shiftedRpow hε (div_nonneg hasc zero_le_two)] at hbound
    dsimp only [F, τ_ε] at hbound ⊢
    linarith
  have hcont_α : ∀ u : ℝ, Continuous fun ε : ℝ ↦ (u + ε) ^ α := fun u ↦
    (Real.continuous_rpow_const hα0).comp (continuous_const.add continuous_id)
  have hcont_α1 : Continuous fun ε : ℝ ↦ ((a - s * c) / 2 + ε) ^ (α - 1) :=
    (Real.continuous_rpow_const hα1).comp (continuous_const.add continuous_id)
  have hF_cont : Continuous F :=
    ((((hcont_α a).sub (hcont_α c)).sub (hcont_α |a - b|)).add (hcont_α √q)).sub
      (continuous_const.mul (continuous_const.mul hcont_α1))
  have htend : Tendsto (fun n : ℕ ↦ F (1 / (n + 1 : ℝ))) atTop (𝓝 (F 0)) :=
    (hF_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hF0 : F 0 ≤ 0 :=
    le_of_tendsto htend (Eventually.of_forall fun n ↦ hF_nonpos _ (by positivity))
  dsimp only [F] at hF0
  simp only [add_zero] at hF0
  rw [sqrt_rpow_eq_rpow_half hq, Real.div_rpow hasc zero_le_two] at hF0
  have hrhs : 2 * b * (α * ((a - s * c) ^ (α - 1) / 2 ^ (α - 1))) =
      α * 2 ^ (2 - α) * b * (a - s * c) ^ (α - 1) := by
    rw [← two_div_rpow_sub_one α]
    ring
  linarith

/-! ### Step B: Sharp $r$-extremal bound for `x ^ α` -/

private lemma two_sub_mul_rpow_le {β : ℝ} (hβ1 : β < 1) :
    (2 - β) * (2 : ℝ) ^ (β - 1) ≤ (2 : ℝ) ^ (1 - β) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hprod := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hprod
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2)) h2
  set u : ℝ := 1 - β
  have hu_pos : 0 < u := sub_pos.mpr hβ1
  have hexp : 1 + u ≤ (2 : ℝ) ^ (2 * u) := by
    rw [Real.rpow_def_of_pos two_pos]
    have hmul : u ≤ Real.log 2 * (2 * u) := by nlinarith
    linarith [Real.add_one_le_exp (Real.log 2 * (2 * u))]
  have hprod := mul_le_mul_of_nonneg_right hexp (Real.rpow_pos_of_pos two_pos (-u)).le
  rw [← Real.rpow_add two_pos, show 2 * u + -u = 1 - β by dsimp [u]; ring,
    show 1 + u = 2 - β by dsimp [u]; ring, show -u = β - 1 by dsimp [u]; ring] at hprod
  exact hprod

private lemma rpow_add_le_sub_mul {β a c t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hca : c < a) (ht : 0 < t) :
    (c + t) ^ β ≤ (a + t) ^ β - β * (a - c) * (a + t) ^ (β - 1) := by
  have hat : 0 < a + t := by linarith
  have hct : 0 < c + t := by linarith
  set w : ℝ := (c + t) / (a + t)
  have hw0 : 0 ≤ w := div_nonneg hct.le hat.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hβ0.le (sub_pos.mpr hβ1).le hw0 zero_le_one
    (add_sub_cancel β 1)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_pos_of_pos hat β).le
  have hlhs : w ^ β * (a + t) ^ β = (c + t) ^ β := by
    dsimp only [w]
    rw [Real.div_rpow hct.le hat.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hat β).ne']
  have hat_split : (a + t) ^ β = (a + t) * (a + t) ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hat, Real.rpow_one]
  have hrhs : (β * w + (1 - β)) * (a + t) ^ β =
      (a + t) ^ β - β * (a - c) * (a + t) ^ (β - 1) := by
    rw [hat_split]
    dsimp only [w]
    field_simp [hat.ne']
    ring
  linarith

private lemma step_b_deriv_case1 {β a c t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hca : c < a) (ht : 0 < t) (hle : a - t - 2 * c ≤ 0) :
    (a - t - 2 * c) * ((a - t) ^ 2 + 4 * c * t) ^ ((β - 1) / 2) + (c + t) ^ β ≤
      (2 : ℝ) ^ (1 - β) * (a - c) ^ β := by
  set q : ℝ := (a - t) ^ 2 + 4 * c * t
  have hac : 0 < a - c := sub_pos.mpr hca
  have hat : 0 < a + t := by linarith
  have hq_pos : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hq_le : q ≤ (a + t) ^ 2 := by
    dsimp only [q]
    nlinarith
  have hq_rpow : (a + t) ^ (β - 1) ≤ q ^ ((β - 1) / 2) := by
    have h := Real.rpow_le_rpow_of_nonpos hq_pos hq_le (by linarith : (β - 1) / 2 ≤ 0)
    rwa [← Real.rpow_two (a + t), ← Real.rpow_mul hat.le,
      show (2 : ℝ) * ((β - 1) / 2) = β - 1 by ring] at h
  have hterm1 : (a - t - 2 * c) * q ^ ((β - 1) / 2) ≤ (a - t - 2 * c) * (a + t) ^ (β - 1) :=
    mul_le_mul_of_nonpos_left hq_rpow hle
  have hterm2 := rpow_add_le_sub_mul hβ0 hβ1 hc hca ht
  have hat_split : (a + t) ^ β = (a + t) * (a + t) ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hat, Real.rpow_one]
  have hsum : (a - t - 2 * c) * q ^ ((β - 1) / 2) + (c + t) ^ β ≤
      (2 - β) * (a - c) * (a + t) ^ (β - 1) := by
    rw [hat_split] at hterm2
    linarith
  have hat_ge : 2 * (a - c) ≤ a + t := by linarith
  have hat_rpow : (a + t) ^ (β - 1) ≤ (2 * (a - c)) ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hat_ge (by linarith)
  have h2ac : (2 - β) * (a - c) * (a + t) ^ (β - 1) ≤
      (2 - β) * (2 : ℝ) ^ (β - 1) * (a - c) ^ β := by
    have h2β_nn : 0 ≤ (2 - β) * (a - c) := mul_nonneg (by linarith) hac.le
    have hm := mul_le_mul_of_nonneg_left hat_rpow h2β_nn
    rw [Real.mul_rpow zero_le_two hac.le] at hm
    have hac_split : (a - c) * (a - c) ^ (β - 1) = (a - c) ^ β := by
      conv_rhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hac, Real.rpow_one]
    calc (2 - β) * (a - c) * (a + t) ^ (β - 1)
        ≤ (2 - β) * (a - c) * ((2 : ℝ) ^ (β - 1) * (a - c) ^ (β - 1)) := hm
      _ = (2 - β) * (2 : ℝ) ^ (β - 1) * ((a - c) * (a - c) ^ (β - 1)) := by ring
      _ = (2 - β) * (2 : ℝ) ^ (β - 1) * (a - c) ^ β := by rw [hac_split]
  have hconst := mul_le_mul_of_nonneg_right (two_sub_mul_rpow_le hβ1)
    (Real.rpow_nonneg hac.le β)
  exact hsum.trans (h2ac.trans hconst)

private lemma psi_half_nonpos {β : ℝ} (hβ1 : β < 1) :
    (2 : ℝ) ^ (1 - β) * ((1 + (1 / 2 : ℝ)) ^ β - (1 - (1 / 2 : ℝ)) ^ β) -
      2 * (1 / 2 : ℝ) ≤ 0 := by
  have h1 : (1 / 3 : ℝ) ^ β = (1 / 3) * Real.exp (Real.log (1 / 3) * (β - 1)) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [Real.rpow_def_of_pos (by norm_num)]
  have h2 : (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ β =
      (2 / 3) * Real.exp (Real.log (4 / 3) * (β - 1)) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [Real.rpow_def_of_pos (by norm_num)]
    ring
  have hexp1 := Real.add_one_le_exp (Real.log (1 / 3) * (β - 1))
  have hexp2 := Real.add_one_le_exp (Real.log (4 / 3) * (β - 1))
  have hlog_sum : Real.log (1 / 3) + 2 * Real.log (4 / 3) = Real.log (16 / 27) := by
    rw [show (2 : ℝ) * Real.log (4 / 3) = ↑(2 : ℕ) * Real.log (4 / 3) by norm_num,
      ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_neg : Real.log (16 / 27) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_term : 0 ≤ (1 - β) / 3 * (-Real.log (16 / 27)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hβ1.le) (by norm_num)) (neg_nonneg.mpr hlog_neg.le)
  have hsum_ge_one : 1 ≤ (1 / 3 : ℝ) ^ β + (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ β := by
    rw [h1, h2]
    have hlin : (1 / 3 : ℝ) * (Real.log (1 / 3) * (β - 1) + 1) +
        (2 / 3 : ℝ) * (Real.log (4 / 3) * (β - 1) + 1) =
        1 + (1 - β) / 3 * (-(Real.log (1 / 3) + 2 * Real.log (4 / 3))) := by ring
    rw [hlog_sum] at hlin
    linarith
  have hscale_pos : 0 < (3 : ℝ) ^ β * (2 : ℝ) ^ (1 - 2 * β) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsum_ge_one hscale_pos.le
  have ht1 : (1 / 3 : ℝ) ^ β * ((3 : ℝ) ^ β * (2 : ℝ) ^ (1 - 2 * β)) = (2 : ℝ) ^ (1 - 2 * β) := by
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have ht2 : (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ β * ((3 : ℝ) ^ β * (2 : ℝ) ^ (1 - 2 * β)) = 1 := by
    have h43 : (4 / 3 : ℝ) ^ β * (3 : ℝ) ^ β = (4 : ℝ) ^ β := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h4 : (4 : ℝ) ^ β = (2 : ℝ) ^ (2 * β) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    calc (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ β * ((3 : ℝ) ^ β * (2 : ℝ) ^ (1 - 2 * β))
        = (1 / 2 : ℝ) * ((4 / 3 : ℝ) ^ β * (3 : ℝ) ^ β) * (2 : ℝ) ^ (1 - 2 * β) := by ring
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (1 - 2 * β)) := by rw [h43, h4]; ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add two_pos, show 2 * β + (1 - 2 * β) = 1 by ring]
      _ = 1 := by rw [Real.rpow_one]; norm_num
  rw [one_mul, add_mul, ht1, ht2] at hmul
  have hlhs : (2 : ℝ) ^ (1 - β) * ((1 + (1 / 2 : ℝ)) ^ β - (1 - (1 / 2 : ℝ)) ^ β) =
      (2 : ℝ) ^ (1 - 2 * β) * ((3 : ℝ) ^ β - 1) := by
    rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      Real.div_rpow (by norm_num) zero_le_two, Real.div_rpow zero_le_one zero_le_two,
      Real.one_rpow]
    have h2pow : (2 : ℝ) ^ (1 - β) / (2 : ℝ) ^ β = (2 : ℝ) ^ (1 - 2 * β) := by
      rw [← Real.rpow_sub two_pos, show 1 - β - β = 1 - 2 * β by ring]
    calc (2 : ℝ) ^ (1 - β) * ((3 : ℝ) ^ β / (2 : ℝ) ^ β - 1 / (2 : ℝ) ^ β)
        = ((2 : ℝ) ^ (1 - β) / (2 : ℝ) ^ β) * ((3 : ℝ) ^ β - 1) := by ring
      _ = (2 : ℝ) ^ (1 - 2 * β) * ((3 : ℝ) ^ β - 1) := by rw [h2pow]
  rw [hlhs]
  linarith

private lemma psi_nonpos_of_mem_Icc {β u : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (2 : ℝ) ^ (1 - β) * ((1 + u) ^ β - (1 - u) ^ β) - 2 * u ≤ 0 := by
  let ψ : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (1 - β) * ((1 + x) ^ β - (1 - x) ^ β) - 2 * x
  let ψ' : ℝ → ℝ := fun x ↦
    (2 : ℝ) ^ (1 - β) * (β * (1 + x) ^ (β - 1) + β * (1 - x) ^ (β - 1)) - 2
  let ψ'' : ℝ → ℝ := fun x ↦
    (2 : ℝ) ^ (1 - β) * (β * (β - 1) * ((1 + x) ^ (β - 2) - (1 - x) ^ (β - 2)))
  have hcont : ContinuousOn ψ (Set.Icc 0 (1 / 2)) := by
    have hc1 : Continuous fun x : ℝ ↦ (1 + x) ^ β :=
      (Real.continuous_rpow_const hβ0.le).comp (continuous_const.add continuous_id)
    have hc2 : Continuous fun x : ℝ ↦ (1 - x) ^ β :=
      (Real.continuous_rpow_const hβ0.le).comp (continuous_const.sub continuous_id)
    exact ((continuous_const.mul (hc1.sub hc2)).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) ψ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 (1 / 2)) hcont
      (f' := ψ') (f'' := ψ'') ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hp1 : 0 < 1 + x := by linarith [hx.1]
      have hm1 : 0 < 1 - x := by linarith [hx.2]
      have hd_add : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x := by
        simpa only [id_eq, zero_add] using (hasDerivAt_id x).const_add 1
      have hd_sub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
        simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const x 1).sub (hasDerivAt_id x)
      have hd1 : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ β) (β * (1 + x) ^ (β - 1)) x :=
        ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hp1.ne')).comp x hd_add).congr_deriv
          (mul_one _)
      have hd2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ β) (-β * (1 - x) ^ (β - 1)) x :=
        ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hm1.ne')).comp x hd_sub).congr_deriv
          (by ring)
      have hd_lin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 2
      exact ((((hd1.sub hd2).const_mul ((2 : ℝ) ^ (1 - β))).sub hd_lin).congr_deriv
        (by dsimp only [ψ']; ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hp1 : 0 < 1 + x := by linarith [hx.1]
      have hm1 : 0 < 1 - x := by linarith [hx.2]
      have hd_add : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x := by
        simpa only [id_eq, zero_add] using (hasDerivAt_id x).const_add 1
      have hd_sub : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x := by
        simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const x 1).sub (hasDerivAt_id x)
      have hd1 : HasDerivAt (fun z : ℝ ↦ β * (1 + z) ^ (β - 1))
          (β * (β - 1) * (1 + x) ^ (β - 2)) x :=
        (((Real.hasDerivAt_rpow_const (p := β - 1)
          (Or.inl hp1.ne')).comp x hd_add).const_mul β).congr_deriv
          (by rw [show β - 1 - 1 = β - 2 by ring]; ring)
      have hd2 : HasDerivAt (fun z : ℝ ↦ β * (1 - z) ^ (β - 1))
          (-(β * (β - 1) * (1 - x) ^ (β - 2))) x :=
        (((Real.hasDerivAt_rpow_const (p := β - 1)
          (Or.inl hm1.ne')).comp x hd_sub).const_mul β).congr_deriv
          (by rw [show β - 1 - 1 = β - 2 by ring]; ring)
      exact ((((hd1.add hd2).const_mul ((2 : ℝ) ^ (1 - β))).sub_const 2).congr_deriv
        (by dsimp only [ψ'']; ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hm1 : 0 < 1 - x := by linarith [hx.2]
      have hdiff_le : (1 + x) ^ (β - 2) ≤ (1 - x) ^ (β - 2) :=
        Real.rpow_le_rpow_of_nonpos hm1 (by linarith [hx.1]) (by linarith)
      have hprod_nn : 0 ≤ β * (β - 1) * ((1 + x) ^ (β - 2) - (1 - x) ^ (β - 2)) :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hβ0.le (by linarith))
          (sub_nonpos.mpr hdiff_le)
      exact mul_nonneg (by positivity) hprod_nn
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]
    simp
  have hψ_half : ψ (1 / 2) ≤ 0 := psi_half_nonpos hβ1
  have hcomb := hconv.2 (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (by linarith [hu.2] : 0 ≤ 1 - 2 * u) (by linarith [hu.1] : 0 ≤ 2 * u) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
  rw [show 2 * u * (1 / 2) = u by ring, hψ0, mul_zero, zero_add] at hcomb
  exact hcomb.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.1]) hψ_half)

private lemma step_b_deriv_case2 {β a c t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (ht : 0 < t) (hgt : 0 < a - t - 2 * c) :
    (a - t - 2 * c) * ((a - t) ^ 2 + 4 * c * t) ^ ((β - 1) / 2) + (c + t) ^ β ≤
      (2 : ℝ) ^ (1 - β) * (a - c) ^ β := by
  have hat_pos : 0 < a - t := by linarith
  have ha_pos : 0 < a := by linarith
  set q : ℝ := (a - t) ^ 2 + 4 * c * t
  have hq_ge : (a - t) ^ 2 ≤ q := le_add_of_nonneg_right (by positivity)
  have hq_rpow : q ^ ((β - 1) / 2) ≤ (a - t) ^ (β - 1) := by
    have h := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hat_pos) hq_ge
      (by linarith : (β - 1) / 2 ≤ 0)
    rwa [← Real.rpow_two (a - t), ← Real.rpow_mul hat_pos.le,
      show (2 : ℝ) * ((β - 1) / 2) = β - 1 by ring] at h
  have h1 : (a - t - 2 * c) * q ^ ((β - 1) / 2) ≤ (a - t) ^ β - 2 * c * a ^ (β - 1) := by
    have hm := mul_le_mul_of_nonneg_left hq_rpow hgt.le
    have hat_split : (a - t) * (a - t) ^ (β - 1) = (a - t) ^ β := by
      conv_rhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hat_pos, Real.rpow_one]
    have ha_le : a ^ (β - 1) ≤ (a - t) ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hat_pos (by linarith) (by linarith)
    have h2c : 2 * c * a ^ (β - 1) ≤ 2 * c * (a - t) ^ (β - 1) :=
      mul_le_mul_of_nonneg_left ha_le (by positivity)
    calc (a - t - 2 * c) * q ^ ((β - 1) / 2)
        ≤ (a - t - 2 * c) * (a - t) ^ (β - 1) := hm
      _ = (a - t) * (a - t) ^ (β - 1) - 2 * c * (a - t) ^ (β - 1) := by ring
      _ = (a - t) ^ β - 2 * c * (a - t) ^ (β - 1) := by rw [hat_split]
      _ ≤ (a - t) ^ β - 2 * c * a ^ (β - 1) := by linarith
  have hmid : (a - t) ^ β + (c + t) ^ β ≤ (2 : ℝ) ^ (1 - β) * (a + c) ^ β := by
    have hc_mid := (Real.concaveOn_rpow hβ0.le hβ1.le).2 hat_pos.le (by positivity : 0 ≤ c + t)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc_mid
    rw [show 1 / 2 * (a - t) + 1 / 2 * (c + t) = (a + c) / 2 by ring,
      Real.div_rpow (by positivity) zero_le_two] at hc_mid
    have h2 : 2 * ((a + c) ^ β / (2 : ℝ) ^ β) = (2 : ℝ) ^ (1 - β) * (a + c) ^ β := by
      rw [show (1 - β : ℝ) = 1 - β by rfl, Real.rpow_sub two_pos, Real.rpow_one]
      ring
    linarith
  set u : ℝ := c / a
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg hc.le ha_pos.le, (div_le_iff₀ ha_pos).mpr (by linarith)⟩
  have hψ := mul_nonpos_of_nonpos_of_nonneg (psi_nonpos_of_mem_Icc hβ0 hβ1 hu_mem)
    (Real.rpow_nonneg ha_pos.le β)
  have hac_pos : (1 + u) * a = a + c := by dsimp [u]; field_simp [ha_pos.ne']
  have hac_neg : (1 - u) * a = a - c := by dsimp [u]; field_simp [ha_pos.ne']
  have h_add : (1 + u) ^ β * a ^ β = (a + c) ^ β := by
    rw [← Real.mul_rpow (by linarith [hu_mem.1]) ha_pos.le, hac_pos]
  have h_sub : (1 - u) ^ β * a ^ β = (a - c) ^ β := by
    rw [← Real.mul_rpow (by linarith [hu_mem.2]) ha_pos.le, hac_neg]
  have h_lin : 2 * u * a ^ β = 2 * c * a ^ (β - 1) := by
    have ha_split : a ^ β = a * a ^ (β - 1) := by
      conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]
    rw [ha_split]
    dsimp [u]
    field_simp [ha_pos.ne']
  have hexpand : ((2 : ℝ) ^ (1 - β) * ((1 + u) ^ β - (1 - u) ^ β) - 2 * u) * a ^ β =
      (2 : ℝ) ^ (1 - β) * (a + c) ^ β - (2 : ℝ) ^ (1 - β) * (a - c) ^ β -
        2 * c * a ^ (β - 1) := by
    calc ((2 : ℝ) ^ (1 - β) * ((1 + u) ^ β - (1 - u) ^ β) - 2 * u) * a ^ β
        = (2 : ℝ) ^ (1 - β) * ((1 + u) ^ β * a ^ β) -
            (2 : ℝ) ^ (1 - β) * ((1 - u) ^ β * a ^ β) - 2 * u * a ^ β := by ring
      _ = (2 : ℝ) ^ (1 - β) * (a + c) ^ β - (2 : ℝ) ^ (1 - β) * (a - c) ^ β -
            2 * c * a ^ (β - 1) := by rw [h_add, h_sub, h_lin]
  rw [hexpand] at hψ
  linarith

/-- For $\alpha \in [1, 2]$, $0 \le c \le a$, and $0 \le b$,
$a^\alpha - c^\alpha - ((a - b)^2 + 4 c b)^{\alpha / 2} + (c + b)^\alpha \le
\alpha 2^{2 - \alpha} b (a - c)^{\alpha - 1}$. -/
theorem rpow_sub_rpow_add_le {α a b c : ℝ} (hα : α ∈ Set.Icc 1 2)
    (hc : 0 ≤ c) (hca : c ≤ a) (hb : 0 ≤ b) :
    a ^ α - c ^ α - ((a - b) ^ 2 + 4 * c * b) ^ (α / 2) + (c + b) ^ α ≤
      α * 2 ^ (2 - α) * b * (a - c) ^ (α - 1) := by
  rcases hα.1.eq_or_lt with rfl | hα1
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, one_mul,
      show (2 - 1 : ℝ) = 1 by norm_num]
    have hge : |a - b| ≤ ((a - b) ^ 2 + 4 * c * b) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one |a - b|, ← sq_rpow_half_abs (a - b) 1]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (by positivity)) (by norm_num)
    linarith [le_abs_self (a - b)]
  · rcases hα.2.eq_or_lt with rfl | hα2
    · simp only [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, sub_self,
        Real.rpow_zero, mul_one, show (2 - 1 : ℝ) = 1 by norm_num]
      ring_nf
      exact le_rfl
    · rcases hca.eq_or_lt with rfl | hca_lt
      · rw [show (c - b) ^ 2 + 4 * c * b = (c + b) ^ 2 by ring,
          sq_rpow_half (add_nonneg hc hb)]
        simp only [sub_self, zero_sub, neg_add_cancel, Real.zero_rpow (sub_pos.mpr hα1).ne',
          mul_zero, le_rfl]
      · rcases hc.eq_or_lt with rfl | hc_pos
        · have hA := rpow_param_abs_half_le_of_le hα le_rfl hca hb
            (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
          simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, zero_add, sub_zero] at hA ⊢
          rw [sq_rpow_half hb] at hA
          rwa [sq_rpow_half_abs]
        · rcases hb.eq_or_lt with rfl | hb_pos
          · simp only [sub_zero, mul_zero, add_zero, zero_mul, sq_rpow_half (hc.trans hca)]
            linarith
          · set β : ℝ := α - 1
            have hβ0 : 0 < β := sub_pos.mpr hα1
            have hβ1 : β < 1 := by dsimp [β]; linarith
            have hα_pos : 0 < α := zero_lt_one.trans hα1
            let q : ℝ → ℝ := fun t ↦ (a - t) ^ 2 + 4 * c * t
            have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by
              dsimp only [q]
              rw [show (a - t) ^ 2 + 4 * c * t = (t + 2 * c - a) ^ 2 + 4 * c * (a - c) by ring]
              exact add_pos_of_nonneg_of_pos (sq_nonneg _)
                (mul_pos (by positivity) (sub_pos.mpr hca_lt))
            let g : ℝ → ℝ := fun t ↦
              a ^ α - c ^ α - (q t) ^ (α / 2) + (c + t) ^ α -
                α * 2 ^ (2 - α) * t * (a - c) ^ (α - 1)
            let g' : ℝ → ℝ := fun t ↦
              α * ((a - t - 2 * c) * (q t) ^ ((β - 1) / 2) + (c + t) ^ β -
                (2 : ℝ) ^ (1 - β) * (a - c) ^ β)
            have hg_cont : ContinuousOn g (Set.Icc 0 b) := by
              have hq_c : Continuous q :=
                ((continuous_const.sub continuous_id).pow 2).add
                  (continuous_const.mul continuous_id)
              have hc1 : Continuous fun t : ℝ ↦ (q t) ^ (α / 2) :=
                (Real.continuous_rpow_const (by positivity)).comp hq_c
              have hc2 : Continuous fun t : ℝ ↦ (c + t) ^ α :=
                (Real.continuous_rpow_const hα_pos.le).comp (continuous_const.add continuous_id)
              exact ((((continuous_const.sub hc1).add hc2).sub
                ((continuous_const.mul continuous_id).mul continuous_const))).continuousOn
            have hanti : AntitoneOn g (Set.Icc 0 b) := by
              refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) hg_cont (f' := g')
                ?_ ?_
              · intro t ht
                rw [interior_Icc] at ht
                have hhd_q : HasDerivAt q (-2 * (a - t - 2 * c)) t := by
                  have hsub : HasDerivAt (fun s : ℝ ↦ a - s) (-1) t := by
                    simpa only [Pi.sub_def, id_eq, zero_sub] using
                      (hasDerivAt_const t a).sub (hasDerivAt_id t)
                  have hlin : HasDerivAt (fun s : ℝ ↦ 4 * c * s) (4 * c) t := by
                    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4 * c)
                  exact (((hasDerivAt_pow 2 (a - t)).comp t hsub).add hlin).congr_deriv (by ring)
                have hhd1 : HasDerivAt (fun s : ℝ ↦ (q s) ^ (α / 2))
                    (-α * (a - t - 2 * c) * (q t) ^ ((β - 1) / 2)) t := by
                  have hc := (Real.hasDerivAt_rpow_const (p := α / 2)
                    (Or.inl (hq_pos t).ne')).comp t hhd_q
                  refine hc.congr_deriv ?_
                  rw [show α / 2 - 1 = (β - 1) / 2 by dsimp [β]; ring]
                  ring
                have hct_pos : 0 < c + t := add_pos hc_pos ht.1
                have hhd_add : HasDerivAt (fun s : ℝ ↦ c + s) 1 t := by
                  simpa only [id_eq, zero_add] using (hasDerivAt_id t).const_add c
                have hhd2 : HasDerivAt (fun s : ℝ ↦ (c + s) ^ α) (α * (c + t) ^ β) t :=
                  ((Real.hasDerivAt_rpow_const (p := α)
                    (Or.inl hct_pos.ne')).comp t hhd_add).congr_deriv (mul_one _)
                have hhd3 : HasDerivAt (fun s : ℝ ↦ α * 2 ^ (2 - α) * s * (a - c) ^ (α - 1))
                    (α * 2 ^ (2 - α) * (a - c) ^ (α - 1)) t := by
                  simpa only [id_eq, mul_one] using
                    ((hasDerivAt_id t).const_mul (α * 2 ^ (2 - α))).mul_const ((a - c) ^ (α - 1))
                exact (((((hasDerivAt_const t (a ^ α - c ^ α)).sub hhd1).add hhd2).sub
                  hhd3).congr_deriv (by
                    dsimp only [g', β]
                    rw [show 1 - (α - 1) = 2 - α by ring]
                    ring)).hasDerivWithinAt
              · intro t ht
                rw [interior_Icc] at ht
                dsimp only [g']
                have hinner : (a - t - 2 * c) * (q t) ^ ((β - 1) / 2) + (c + t) ^ β -
                    (2 : ℝ) ^ (1 - β) * (a - c) ^ β ≤ 0 := by
                  rcases le_or_gt (a - t - 2 * c) 0 with hle | hgt
                  · linarith [step_b_deriv_case1 hβ0 hβ1 hc_pos hca_lt ht.1 hle]
                  · linarith [step_b_deriv_case2 hβ0 hβ1 hc_pos ht.1 hgt]
                exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le hinner
            have hle := hanti ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos.le
            have hg0 : g 0 = 0 := by
              dsimp only [g, q]
              rw [sub_zero, mul_zero, add_zero, add_zero, mul_zero, zero_mul, sub_zero,
                sq_rpow_half (hc_pos.trans hca_lt).le]
              ring
            rw [hg0] at hle
            dsimp only [g, q] at hle
            linarith

/-! ### Step C: Full two-cosine parametric bound for `x ^ α` in the `c ≤ a` regime -/

private lemma rpow_param_le_of_sub_le {α a b c r s : ℝ} (hα : α ∈ Set.Icc 1 2)
    (hc : 0 ≤ c) (hca : c ≤ a) (hb : 0 ≤ b)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrsc : r * a - s * c ≤ a - c) :
    a ^ α - c ^ α - (a ^ 2 - 2 * r * a * b + b ^ 2) ^ (α / 2) +
        (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2) ≤
      α * 2 ^ (2 - α) * b * (a - c) ^ (α - 1) := by
  have ha : 0 ≤ a := hc.trans hca
  have hα2_nn : 0 ≤ α / 2 := by linarith [hα.1]
  have hα2_le : α / 2 ≤ 1 := by linarith [hα.2]
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (α / 2)) :=
    Real.concaveOn_rpow hα2_nn hα2_le
  set X : ℝ := a ^ 2 - 2 * r * a * b + b ^ 2
  set Y : ℝ := c ^ 2 - 2 * s * c * b + b ^ 2
  set Δ : ℝ := c ^ 2 - a ^ 2 + 2 * a * b - 2 * c * b
  have hX_nn : 0 ≤ X := quad_cos_nonneg ha hb hr.2
  have hY_nn : 0 ≤ Y := quad_cos_nonneg hc hb hs.2
  have hY_le : Y ≤ X + Δ := by
    dsimp only [X, Y, Δ]
    nlinarith [mul_le_mul_of_nonneg_left hrsc (by positivity : 0 ≤ 2 * b)]
  have hXΔ_nn : 0 ≤ X + Δ := hY_nn.trans hY_le
  have hY_rpow : Y ^ (α / 2) ≤ (X + Δ) ^ (α / 2) := Real.rpow_le_rpow hY_nn hY_le hα2_nn
  rcases le_total 0 Δ with hΔ_nn | hΔ_np
  · set Xmin : ℝ := (a - b) ^ 2
    have hXmin_le : Xmin ≤ X := by
      dsimp only [Xmin, X]
      nlinarith [hr.2, mul_nonneg ha hb]
    have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hconc.neg
      (a := X) (b := Xmin + Δ) (c := Xmin) (d := X + Δ)
      (sq_nonneg _) hXΔ_nn hXmin_le (le_add_of_nonneg_right hΔ_nn) (by ring)
    simp only [Pi.neg_apply] at h4
    have hXminΔ : Xmin + Δ = (c - b) ^ 2 := by dsimp only [Xmin, Δ]; ring
    rw [hXminΔ, sq_rpow_half_abs (a - b) α, sq_rpow_half_abs (c - b) α] at h4
    have hA := rpow_param_abs_half_le_of_le hα hc hca hb
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc (-1) 1)
    rw [show c ^ 2 - 2 * 1 * c * b + b ^ 2 = (c - b) ^ 2 by ring,
      sq_rpow_half_abs (c - b) α, one_mul] at hA
    linarith
  · set Xmax : ℝ := (a - b) ^ 2 + 4 * c * b
    have hB := rpow_sub_rpow_add_le hα hc hca hb
    rcases le_total (2 * c) (a - r * a) with h2c_le | h2c_ge
    · have hX_ge : Xmax ≤ X := by
        dsimp only [Xmax, X]
        nlinarith [mul_le_mul_of_nonneg_left h2c_le (by positivity : 0 ≤ 2 * b)]
      have hY_ub : Y ≤ (c + b) ^ 2 := by
        dsimp only [Y]
        nlinarith [hs.1, mul_nonneg hc hb]
      have hX_rpow : Xmax ^ (α / 2) ≤ X ^ (α / 2) :=
        Real.rpow_le_rpow (by positivity) hX_ge hα2_nn
      have hY_ub_rpow : Y ^ (α / 2) ≤ (c + b) ^ α := by
        simpa only [sq_rpow_half (add_nonneg hc hb)] using
          Real.rpow_le_rpow hY_nn hY_ub hα2_nn
      linarith
    · have hX_le : X ≤ Xmax := by
        dsimp only [Xmax, X]
        nlinarith [mul_le_mul_of_nonneg_left h2c_ge (by positivity : 0 ≤ 2 * b)]
      have h4 := TauCeti.add_le_add_of_convexOn_of_add_eq hconc.neg
        (a := X) (b := Xmax + Δ) (c := X + Δ) (d := Xmax)
        hXΔ_nn (show 0 ≤ Xmax by dsimp only [Xmax]; positivity) (by linarith) (by linarith)
        (by ring)
      simp only [Pi.neg_apply] at h4
      have hXmaxΔ : Xmax + Δ = (c + b) ^ 2 := by dsimp only [Xmax, Δ]; ring
      rw [hXmaxΔ, sq_rpow_half (add_nonneg hc hb)] at h4
      linarith

private lemma convexOn_neg_rpow_affine {D : Set ℝ} (hD : Convex ℝ D) {p m k : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmap : ∀ u ∈ D, 0 ≤ m * u + k) :
    ConvexOn ℝ D (fun u ↦ -(m * u + k) ^ p) := by
  refine ⟨hD, fun x hx y hy w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  simp only [smul_eq_mul]
  have haff : m * (w₁ * x + w₂ * y) + k = w₁ * (m * x + k) + w₂ * (m * y + k) := by
    linear_combination k * hw.symm
  rw [haff]
  have hc := (Real.concaveOn_rpow hp0 hp1).2 (hmap x hx) (hmap y hy) hw₁ hw₂ hw
  simp only [smul_eq_mul] at hc
  linarith

/-- For $\alpha \in [1, 2]$, $0 \le c \le a$, $0 \le b$, and $r, s \in [-1, 1]$,
$a^\alpha - c^\alpha - (a^2 - 2 r a b + b^2)^{\alpha / 2} + (c^2 - 2 s c b + b^2)^{\alpha / 2} \le
\alpha 2^{2 - \alpha} b (\max(r a - s c, a - c))^{\alpha - 1}$. -/
theorem rpow_param_le_of_le {α a b c r s : ℝ} (hα : α ∈ Set.Icc 1 2)
    (hc : 0 ≤ c) (hca : c ≤ a) (hb : 0 ≤ b)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1) :
    a ^ α - c ^ α - (a ^ 2 - 2 * r * a * b + b ^ 2) ^ (α / 2) +
        (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2) ≤
      α * 2 ^ (2 - α) * b * (max (r * a - s * c) (a - c)) ^ (α - 1) := by
  rcases (hc.trans hca).eq_or_lt with ha0 | ha_pos
  · have ha : a = 0 := ha0.symm
    have hc0 : c = 0 := le_antisymm (hca.trans_eq ha) hc
    subst ha hc0
    simp only [mul_zero, sub_zero, zero_pow two_ne_zero]
    have hnn : 0 ≤ α * 2 ^ (2 - α) * b * (max (0 : ℝ) 0) ^ (α - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hα.1) (by positivity)) hb)
        (Real.rpow_nonneg (by norm_num) _)
    linarith
  · rcases le_total (r * a - s * c) (a - c) with hle | hge
    · rw [max_eq_right hle]
      exact rpow_param_le_of_sub_le hα hc hca hb hr hs hle
    · rw [max_eq_left hge]
      set rmin : ℝ := (s - 1) * (c / a) + 1
      have hrmin_eq : rmin * a - s * c = a - c := by
        dsimp only [rmin]
        field_simp [ha_pos.ne']
        ring
      have hca_div : 0 ≤ c / a ∧ c / a ≤ 1 :=
        ⟨div_nonneg hc ha_pos.le, (div_le_one ha_pos).mpr hca⟩
      have hrmin_Icc : rmin ∈ Set.Icc (-1 : ℝ) 1 := by
        refine ⟨?_, ?_⟩ <;> dsimp only [rmin]
        · nlinarith [hs.1, hs.2, hca_div.1, hca_div.2]
        · nlinarith [hs.2, hca_div.1]
      have hrmin_le_r : rmin ≤ r := by
        have hmul : rmin * a ≤ r * a := by linarith
        exact le_of_mul_le_mul_right hmul ha_pos
      let Φ : ℝ → ℝ := fun u ↦
        a ^ α - c ^ α - (a ^ 2 - 2 * u * a * b + b ^ 2) ^ (α / 2) +
          (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2) -
          α * 2 ^ (2 - α) * b * (u * a - s * c) ^ (α - 1)
      have hΦ_rmin : Φ rmin ≤ 0 := by
        dsimp only [Φ]
        rw [hrmin_eq]
        linarith [rpow_param_le_of_sub_le hα hc hca hb hrmin_Icc hs hrmin_eq.le]
      have hΦ_one : Φ 1 ≤ 0 := by
        dsimp only [Φ]
        rw [show a ^ 2 - 2 * 1 * a * b + b ^ 2 = (a - b) ^ 2 by ring,
          sq_rpow_half_abs (a - b) α, one_mul]
        linarith [rpow_param_abs_half_le_of_le hα hc hca hb hs]
      rcases (hrmin_Icc.2).eq_or_lt with hrmin1 | hrmin_lt1
      · have hr1 : r = 1 := le_antisymm hr.2 (hrmin1 ▸ hrmin_le_r)
        rw [hr1]
        dsimp only [Φ] at hΦ_one
        linarith
      · have hconv1 : ConvexOn ℝ (Set.Icc rmin 1)
            (fun u ↦ -((-2 * a * b) * u + (a ^ 2 + b ^ 2)) ^ (α / 2)) := by
          refine convexOn_neg_rpow_affine (convex_Icc rmin 1) (by linarith [hα.1])
            (by linarith [hα.2]) fun u hu ↦ ?_
          rw [show (-2 * a * b) * u + (a ^ 2 + b ^ 2) = a ^ 2 - 2 * u * a * b + b ^ 2 by ring]
          exact quad_cos_nonneg ha_pos.le hb hu.2
        have hconv2 : ConvexOn ℝ (Set.Icc rmin 1)
            (fun u ↦ -(a * u + (-s * c)) ^ (α - 1)) := by
          refine convexOn_neg_rpow_affine (convex_Icc rmin 1) (sub_nonneg.mpr hα.1)
            (by linarith [hα.2]) fun u hu ↦ ?_
          have hmul : rmin * a ≤ u * a := mul_le_mul_of_nonneg_right hu.1 ha_pos.le
          linarith [sub_nonneg.mpr hca]
        have hK_nn : 0 ≤ α * 2 ^ (2 - α) * b :=
          mul_nonneg (mul_nonneg (zero_le_one.trans hα.1) (by positivity)) hb
        have hΦ_conv : ConvexOn ℝ (Set.Icc rmin 1) Φ := by
          have hc_sum := ((hconv1.add_const
            (a ^ α - c ^ α + (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2))).add (hconv2.smul hK_nn))
          refine hc_sum.congr fun u _ ↦ ?_
          dsimp only [Φ, Pi.add_apply, smul_eq_mul]
          rw [show (-2 * a * b) * u + (a ^ 2 + b ^ 2) = a ^ 2 - 2 * u * a * b + b ^ 2 by ring,
            show a * u + -s * c = u * a - s * c by ring]
          ring
        set w₁ : ℝ := (1 - r) / (1 - rmin)
        set w₂ : ℝ := (r - rmin) / (1 - rmin)
        have hden : 0 < 1 - rmin := sub_pos.mpr hrmin_lt1
        have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr hr.2) hden.le
        have hw₂ : 0 ≤ w₂ := div_nonneg (sub_nonneg.mpr hrmin_le_r) hden.le
        have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hden.ne']; ring
        have hr_comb : w₁ * rmin + w₂ * 1 = r := by dsimp [w₁, w₂]; field_simp [hden.ne']; ring
        have hcomb := hΦ_conv.2 ⟨le_rfl, hrmin_lt1.le⟩ ⟨hrmin_lt1.le, le_rfl⟩ hw₁ hw₂ hw_sum
        simp only [smul_eq_mul, hr_comb] at hcomb
        have hΦr : Φ r ≤ 0 := hcomb.trans (add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hw₁ hΦ_rmin)
          (mul_nonpos_of_nonneg_of_nonpos hw₂ hΦ_one))
        dsimp only [Φ] at hΦr
        linarith

/-! ### Necessity, metric power quadruple inequality, and exact constant -/

private lemma deriv_rpow_of_pos {α x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ t ^ α) x = α * x ^ (α - 1) :=
  (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).deriv

/-- For $0 < \alpha < 1$, the power function $x \mapsto x^\alpha$ is not a quadruple
transformation. -/
theorem not_isQuadrupleTransformation_rpow_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IsQuadrupleTransformation (fun x : ℝ ↦ x ^ α) := by
  intro hτ
  set L : ℝ := quadrupleConstant (fun x : ℝ ↦ x ^ α)
  have hL_nn : 0 ≤ L := quadrupleConstant_nonneg hτ
  set γ : ℝ := 1 - α
  have hγ0 : 0 < γ := sub_pos.mpr hα1
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  set B : ℝ := 2 * L + 3
  have hB2 : 2 ≤ B := by dsimp [B]; linarith
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  set ε : ℝ := B ^ (-(1 / γ))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hB_pos _
  have hε_le_half : ε ≤ 1 / 2 := by
    have hexp : -(1 / γ) ≤ -1 := by
      have h1 : 1 < 1 / γ := (one_lt_div hγ0).mpr hγ1
      linarith
    calc ε = B ^ (-(1 / γ)) := rfl
      _ ≤ B ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 hexp
      _ = B⁻¹ := Real.rpow_neg_one B
      _ ≤ 2⁻¹ := inv_anti₀ zero_lt_two hB2
      _ = 1 / 2 := by norm_num
  have h1mε_ge : 1 / 2 ≤ 1 - ε := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have habs : |ε - 1| = 1 - ε := by rw [abs_of_neg (by linarith)]; ring
  have hd_abs : deriv (fun x : ℝ ↦ x ^ α) |ε - 1| = α * (1 - ε) ^ (α - 1) := by
    rw [habs, deriv_rpow_of_pos h1mε_pos]
  have hd_ne : deriv (fun x : ℝ ↦ x ^ α) |ε - 1| ≠ 0 := by
    rw [hd_abs]
    exact mul_ne_zero hα0.ne' (Real.rpow_pos_of_pos h1mε_pos _).ne'
  have hlb := quadrupleConstant_ge_deriv_sub_div_abs hτ hε_pos zero_lt_one (by linarith) hd_ne
  rw [deriv_rpow_of_pos hε_pos, deriv_rpow_of_pos zero_lt_one, Real.one_rpow, mul_one,
    hd_abs] at hlb
  have hden_pos : 0 < α * (1 - ε) ^ (α - 1) := mul_pos hα0 (Real.rpow_pos_of_pos h1mε_pos _)
  rw [div_le_iff₀ hden_pos] at hlb
  have hε_pow : ε ^ (α - 1) = B := by
    dsimp only [ε]
    rw [← Real.rpow_mul hB_pos.le, show -(1 / γ) * (α - 1) = 1 by
      have : α - 1 = -γ := by dsimp [γ]; ring
      rw [this]; field_simp [hγ0.ne'], Real.rpow_one]
  have h1mε_pow : (1 - ε) ^ (α - 1) ≤ 2 := by
    have h1 : (1 - ε) ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1mε_ge (by linarith)
    have h2 : (1 / 2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ γ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num,
        ← Real.rpow_mul zero_le_two, show (-1 : ℝ) * (α - 1) = γ by dsimp [γ]; ring]
    have h3 : (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ1.le
    rw [Real.rpow_one] at h3
    linarith
  rw [hε_pow] at hlb
  have hrhs_le : L * (α * (1 - ε) ^ (α - 1)) ≤ L * (α * 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mε_pow hα0.le) hL_nn
  have hstep : α * B - α ≤ L * (α * 2) := hlb.trans hrhs_le
  have hB_def : B = 2 * L + 3 := rfl
  nlinarith

/-- For $\alpha > 2$, the power function $x \mapsto x^\alpha$ is not a quadruple transformation. -/
theorem not_isQuadrupleTransformation_rpow_of_two_lt {α : ℝ} (hα : 2 < α) :
    ¬ IsQuadrupleTransformation (fun x : ℝ ↦ x ^ α) := by
  intro hτ
  have hα0 : 0 < α := by linarith
  set L : ℝ := quadrupleConstant (fun x : ℝ ↦ x ^ α)
  have hL_nn : 0 ≤ L := quadrupleConstant_nonneg hτ
  set δ : ℝ := α - 2
  have hδ : 0 < δ := sub_pos.mpr hα
  set M : ℝ := L + 2
  have hM_pos : 0 < M := by dsimp [M]; linarith
  set ε : ℝ := min (1 / 2) (M ^ (-(1 / δ)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_M : ε ≤ M ^ (-(1 / δ)) := min_le_right _ _
  have hv_pos : 0 < 1 - ε := by linarith
  have habs : |1 - (1 - ε)| = ε := by rw [show 1 - (1 - ε) = ε by ring, abs_of_pos hε_pos]
  have hd_abs : deriv (fun x : ℝ ↦ x ^ α) |1 - (1 - ε)| = α * ε ^ (α - 1) := by
    rw [habs, deriv_rpow_of_pos hε_pos]
  have hd_ne : deriv (fun x : ℝ ↦ x ^ α) |1 - (1 - ε)| ≠ 0 := by
    rw [hd_abs]
    exact mul_ne_zero hα0.ne' (Real.rpow_pos_of_pos hε_pos _).ne'
  have hlb := quadrupleConstant_ge_deriv_sub_div_abs hτ zero_lt_one hv_pos (by linarith) hd_ne
  rw [deriv_rpow_of_pos zero_lt_one, Real.one_rpow, mul_one, deriv_rpow_of_pos hv_pos,
    hd_abs] at hlb
  have hden_pos : 0 < α * ε ^ (α - 1) := mul_pos hα0 (Real.rpow_pos_of_pos hε_pos _)
  rw [div_le_iff₀ hden_pos] at hlb
  have hv_pow : (1 - ε) ^ (α - 1) ≤ 1 - ε := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hv_pos (by linarith) (by linarith : (1 : ℝ) ≤ α - 1)
  have hε_split : ε ^ (α - 1) = ε * ε ^ δ := by
    rw [show α - 1 = 1 + δ by dsimp [δ]; ring, Real.rpow_add hε_pos, Real.rpow_one]
  have hε_le : α * ε ≤ L * (α * (ε * ε ^ δ)) := by
    rw [← hε_split]
    nlinarith
  have h1_le : 1 ≤ L * ε ^ δ := by
    have hpos : 0 < α * ε := mul_pos hα0 hε_pos
    nlinarith
  have hεδ_le : ε ^ δ ≤ M⁻¹ := by
    calc ε ^ δ ≤ (M ^ (-(1 / δ))) ^ δ := Real.rpow_le_rpow hε_pos.le hε_M hδ.le
      _ = M ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul hM_pos.le, show -(1 / δ) * δ = -1 by field_simp [hδ.ne']]
      _ = M⁻¹ := Real.rpow_neg_one M
  have hLM : 1 ≤ L * M⁻¹ := h1_le.trans (mul_le_mul_of_nonneg_left hεδ_le hL_nn)
  have hmulM := mul_le_mul_of_nonneg_right hLM hM_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one] at hmulM
  dsimp [M] at hmulM
  linarith

private lemma rpow_quadruple_le_of_dist_le {Q : Type*} [PseudoMetricSpace Q] {α : ℝ}
    (hα : α ∈ Set.Icc 1 2) {y z q p : Q} (hyp_zp : dist y p ≤ dist z p)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    dist y q ^ α - dist y p ^ α - dist z q ^ α + dist z p ^ α ≤
      α * 2 ^ (2 - α) * dist q p * dist y z ^ (α - 1) := by
  obtain ⟨r, hr, hzq_sq⟩ := three_point_parametrization z q p
  obtain ⟨s, hs, hyq_sq⟩ := three_point_parametrization y q p
  set a : ℝ := dist z p
  set c : ℝ := dist y p
  set b : ℝ := dist q p
  have hzq_rpow : dist z q ^ α = (a ^ 2 - 2 * r * a * b + b ^ 2) ^ (α / 2) := by
    rw [← sq_rpow_half (dist_nonneg (x := z) (y := q)), hzq_sq]
    congr 1
    ring
  have hyq_rpow : dist y q ^ α = (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2) := by
    rw [← sq_rpow_half (dist_nonneg (x := y) (y := q)), hyq_sq]
    congr 1
    ring
  have hc : 0 ≤ c := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hparam := rpow_param_le_of_le hα hc hyp_zp hb hr hs
  have hlhs_eq : dist y q ^ α - dist y p ^ α - dist z q ^ α + dist z p ^ α =
      a ^ α - c ^ α - (a ^ 2 - 2 * r * a * b + b ^ 2) ^ (α / 2) +
        (c ^ 2 - 2 * s * c * b + b ^ 2) ^ (α / 2) := by
    rw [hyq_rpow, hzq_rpow]
    dsimp only [a, c]
    ring
  rw [hlhs_eq]
  rcases hb.eq_or_lt with hb0 | hb_pos
  · rw [← hb0] at hparam ⊢
    simp only [mul_zero, zero_mul] at hparam ⊢
    exact hparam
  · have hcosq_param : 2 * b * (r * a - s * c) ≤ 2 * b * dist y z := by
      have hid : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 =
          2 * b * (r * a - s * c) := by
        rw [hyq_sq, hzq_sq]
        dsimp only [a, b, c]
        ring
      linarith
    have hrsc_le : r * a - s * c ≤ dist y z :=
      le_of_mul_le_mul_left hcosq_param (by positivity)
    have hac_le : a - c ≤ dist y z := by
      dsimp only [a, c]
      have htri := dist_triangle z y p
      rw [dist_comm z y] at htri
      linarith
    have hmax_nn : 0 ≤ max (r * a - s * c) (a - c) :=
      (sub_nonneg.mpr hyp_zp).trans (le_max_right _ _)
    have hmax_le : max (r * a - s * c) (a - c) ≤ dist y z := max_le hrsc_le hac_le
    have hrpow_le : (max (r * a - s * c) (a - c)) ^ (α - 1) ≤ dist y z ^ (α - 1) :=
      Real.rpow_le_rpow hmax_nn hmax_le (sub_nonneg.mpr hα.1)
    have hK_nn : 0 ≤ α * 2 ^ (2 - α) * b :=
      mul_nonneg (mul_nonneg (zero_le_one.trans hα.1) (by positivity)) hb_pos.le
    exact hparam.trans (mul_le_mul_of_nonneg_left hrpow_le hK_nn)

/-- Power quadruple inequality: in any pseudometric space, for $\alpha \in [1, 2]$ and any points
$y, z, q, p$ satisfying the four-point cosq condition
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le 2\, d(q, p)\, d(y, z)$,
$d(y, q)^\alpha - d(y, p)^\alpha - d(z, q)^\alpha + d(z, p)^\alpha \le
\alpha 2^{2 - \alpha}\, d(q, p)\, d(y, z)^{\alpha - 1}$. -/
theorem rpow_quadruple_le {Q : Type*} [PseudoMetricSpace Q] {α : ℝ}
    (hα : α ∈ Set.Icc 1 2) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    dist y q ^ α - dist y p ^ α - dist z q ^ α + dist z p ^ α ≤
      α * 2 ^ (2 - α) * dist q p * dist y z ^ (α - 1) := by
  by_cases hyp : dist y p ≤ dist z p
  · exact rpow_quadruple_le_of_dist_le hα hyp hcosq
  · by_cases hzq : dist z q ≤ dist y q
    · have hcosq_swap : dist z p ^ 2 - dist z q ^ 2 - dist y p ^ 2 + dist y q ^ 2 ≤
          2 * dist p q * dist z y := by
        rw [dist_comm p q, dist_comm z y]
        linarith
      have hswap := rpow_quadruple_le_of_dist_le hα hzq hcosq_swap
      rw [dist_comm p q, dist_comm z y] at hswap
      linarith
    · push Not at hyp hzq
      have hα0 : 0 ≤ α := zero_le_one.trans hα.1
      have h1 : dist z p ^ α ≤ dist y p ^ α := Real.rpow_le_rpow dist_nonneg hyp.le hα0
      have h2 : dist y q ^ α ≤ dist z q ^ α := Real.rpow_le_rpow dist_nonneg hzq.le hα0
      have hrhs : 0 ≤ α * 2 ^ (2 - α) * dist q p * dist y z ^ (α - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hα0 (by positivity)) dist_nonneg)
          (Real.rpow_nonneg dist_nonneg _)
      linarith

/-- Dot-notation power quadruple inequality on any quadruple satisfying
`IsCosqQuadruple y z q p`. -/
theorem IsCosqQuadruple.rpow_quadruple_le {Q : Type*} [PseudoMetricSpace Q]
    {y z q p : Q} (hcosq : IsCosqQuadruple y z q p) {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    dist y q ^ α - dist y p ^ α - dist z q ^ α + dist z p ^ α ≤
      α * 2 ^ (2 - α) * dist q p * dist y z ^ (α - 1) :=
  Papers.arxiv_2307_01361.rpow_quadruple_le hα y z q p (isCosqQuadruple_iff.mp hcosq)

/-- For every $\alpha \in [1, 2]$, the power function $x \mapsto x^\alpha$ is a quadruple
transformation with constant $2^{2 - \alpha}$. -/
theorem isQuadrupleTransformationWith_rpow {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    IsQuadrupleTransformationWith (fun x : ℝ ↦ x ^ α) (2 ^ (2 - α)) := by
  rw [isQuadrupleTransformationWith_iff]
  refine ⟨fun x (hx : 0 < x) ↦
    (Real.differentiableAt_rpow_const_of_ne α hx.ne').differentiableWithinAt,
    by positivity, fun Q _ y z q p hinj hcosq ↦ ?_⟩
  have hyz : y ≠ z := fun h ↦
    absurd (hinj (a₁ := (0 : Fin 4)) (a₂ := (1 : Fin 4)) (by simp [h])) (by decide)
  rw [deriv_rpow_of_pos (dist_pos.mpr hyz),
    show (2 : ℝ) ^ (2 - α) * dist q p * (α * dist y z ^ (α - 1)) =
      α * 2 ^ (2 - α) * dist q p * dist y z ^ (α - 1) by ring]
  exact rpow_quadruple_le hα y z q p hcosq

/-- For every $\alpha \in [1, 2]$, the power function $x \mapsto x^\alpha$ is a quadruple
transformation. -/
theorem isQuadrupleTransformation_rpow_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    IsQuadrupleTransformation (fun x : ℝ ↦ x ^ α) :=
  ⟨2 ^ (2 - α), isQuadrupleTransformationWith_rpow hα⟩

/-- Characterization of power quadruple transformations: for $\alpha > 0$,
$(x \mapsto x^\alpha) \in \mathcal{T}$ if and only if $\alpha \in [1, 2]$. -/
theorem isQuadrupleTransformation_rpow_iff {α : ℝ} (hα : 0 < α) :
    IsQuadrupleTransformation (fun x : ℝ ↦ x ^ α) ↔ α ∈ Set.Icc 1 2 := by
  refine ⟨fun hτ ↦ ⟨?_, ?_⟩, isQuadrupleTransformation_rpow_of_mem_Icc⟩
  · by_contra hlt
    exact not_isQuadrupleTransformation_rpow_of_lt_one hα (lt_of_not_ge hlt) hτ
  · by_contra hgt
    exact not_isQuadrupleTransformation_rpow_of_two_lt (lt_of_not_ge hgt) hτ

/-- For every $\alpha \in [1, 2]$, the exact quadruple constant of $x \mapsto x^\alpha$ is
$2^{2 - \alpha}$. -/
theorem quadrupleConstant_rpow {α : ℝ} (hα : α ∈ Set.Icc 1 2) :
    quadrupleConstant (fun x : ℝ ↦ x ^ α) = 2 ^ (2 - α) := by
  refine le_antisymm (quadrupleConstant_le (isQuadrupleTransformationWith_rpow hα)) ?_
  have hα_pos : 0 < α := zero_lt_one.trans_le hα.1
  have hd2 : deriv (fun x : ℝ ↦ x ^ α) ((1 : ℝ) + 1) = α * (2 : ℝ) ^ (α - 1) := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, deriv_rpow_of_pos two_pos]
  have hd2_ne : deriv (fun x : ℝ ↦ x ^ α) ((1 : ℝ) + 1) ≠ 0 := by
    rw [hd2]
    exact mul_ne_zero hα_pos.ne' (Real.rpow_pos_of_pos two_pos _).ne'
  have hlb := quadrupleConstant_ge_deriv_add_div (isQuadrupleTransformation_rpow_of_mem_Icc hα)
    zero_lt_one zero_lt_one hd2_ne
  rw [deriv_rpow_of_pos zero_lt_one, Real.one_rpow, mul_one, hd2] at hlb
  have hquot : (α + α) / (α * (2 : ℝ) ^ (α - 1)) = (2 : ℝ) ^ (2 - α) := by
    rw [← two_div_rpow_sub_one α]
    field_simp [hα_pos.ne', (Real.rpow_pos_of_pos two_pos (α - 1)).ne']
    ring
  rwa [hquot] at hlb

end Papers.arxiv_2307_01361
