module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Partha Pratim Roy, "The
   third Hankel determinant for inverse coefficients of starlike functions of order 1/2",
   arXiv:2307.02746 (v1), https://arxiv.org/abs/2307.02746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import Papers.arxiv_2307_02746.StarlikeHalfCoeffs
public import Papers.arxiv_2307_02746.CuboidOptimization

import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.MarxStrohhacker
import PaperLib.Analysis.UnivalentFunctions.Starlike

/-!
# Theorem 2.1, Extremal Function, Invariance on $\mathcal{S}^*(1/2)$, and Counterexamples

This module proves the main theorem and answers Questions 1.1 and 1.2 (with Remarks (i)–(ii))
of Molla Basir Ahamed and Partha Pratim Roy, *The third Hankel determinant for inverse coefficients
of starlike functions of order 1/2* (`arXiv:2307.02746v1`), strictly inside
`namespace Papers.arxiv_2307_02746`:

1. **Extremal function**: `extremalCubeRoot z := z * (1 - z ^ 3) ^ (-(1/3 : ℂ))`
   belongs to `Complex.IsStarlikeOfOrder (1 / 2)`, has Taylor coefficients `a₂ = a₃ = a₅ = 0`,
   `a₄ = 1 / 3`, inverse Taylor coefficients `A₂ = A₃ = A₅ = 0`, `A₄ = -1 / 3`, and satisfies
   `taylorHankelDet (localInvZero extremalCubeRoot) 3 1 = -(1 / 9 : ℂ)` and
   `taylorHankelDet extremalCubeRoot 3 1 = -(1 / 9 : ℂ)`.
2. **Theorem 2.1 and Problem 1.1**: every
   `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` satisfies
   `‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 9` (and the same bound for the global inverse
   `Function.invFunOn f (Metric.ball 0 1)`), with sharpness `1 / 9` attained at `extremalCubeRoot`,
   yielding `IsGreatest` and `sSup` equal to `1 / 9`.
3. **Direct third Hankel bound and invariance (`\label{q-1.2}`, Remark (ii))**: every
   `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` also satisfies `‖taylorHankelDet f 3 1‖ ≤ 1 / 9`
   (Rath–Kumar–Krishna–Lecko / Lecko–Sim–Śmiarowska), sharp at `extremalCubeRoot`, establishing
   exact invariance `sSup {‖H₃(1)(f⁻¹)‖} = sSup {‖H₃(1)(f)‖} = 1 / 9` on `IsStarlikeOfOrder (1/2)`
   together with the Marx–Strohhäcker corollary for `Complex.IsConvexAnalytic`.
4. **Source formula comparison counterexamples**: compiling witnesses documenting the source
   discrepancies in `main.tex` (documented in
   `Papers/arxiv_2307_02746/README.md` under `## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2307_02746.extremalCubeRoot`,
  `Papers.arxiv_2307_02746.isStarlikeOfOrder_half_extremalCubeRoot`
- `Papers.arxiv_2307_02746.taylorHankelDet_localInvZero_extremalCubeRoot_three_one`,
  `Papers.arxiv_2307_02746.norm_taylorHankelDet_localInvZero_extremalCubeRoot`
- `Papers.arxiv_2307_02746.theorem_2_1_bound`,
  `Papers.arxiv_2307_02746.theorem_2_1_invFunOn_bound`,
  `Papers.arxiv_2307_02746.theorem_2_1_sharp`,
  `Papers.arxiv_2307_02746.isGreatest_norm_hankelInv_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.sSup_norm_hankelInv_isStarlikeOfOrder_half`
- `Papers.arxiv_2307_02746.norm_taylorHankelDet_three_one_le_one_ninth_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.sSup_norm_hankelInv_eq_sSup_norm_hankel`,
  `Papers.arxiv_2307_02746.norm_taylorHankelDet_localInvZero_le_one_ninth_of_isConvexAnalytic`
- `Papers.arxiv_2307_02746.erratum_eq15_a3_sq_vs_cube_counterexample`,
  `Papers.arxiv_2307_02746.erratum_eq215_g1_misplaced_term_counterexample`,
  `Papers.arxiv_2307_02746.erratum_h1_missing_abs_counterexample`,
  `Papers.arxiv_2307_02746.erratum_case21_coeff_counterexample`,
  `Papers.arxiv_2307_02746.erratum_case32_missing_x_counterexample`,
  `Papers.arxiv_2307_02746.erratum_extremal_A4_sign_counterexample`

## Source correspondence

In `main.tex` (`arXiv:2307.02746v1`):

- `\label{EE-2.1}`: `Papers.arxiv_2307_02746.extremalCubeRoot`,
  `Papers.arxiv_2307_02746.isStarlikeOfOrder_half_extremalCubeRoot`,
  `Papers.arxiv_2307_02746.taylorHankelDet_localInvZero_extremalCubeRoot_three_one`.
- `\label{Th-2.1}`, `\label{q-1.1}`:
  `Papers.arxiv_2307_02746.theorem_2_1_bound`,
  `Papers.arxiv_2307_02746.theorem_2_1_invFunOn_bound`,
  `Papers.arxiv_2307_02746.theorem_2_1_sharp`,
  `Papers.arxiv_2307_02746.isGreatest_norm_hankelInv_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.sSup_norm_hankelInv_isStarlikeOfOrder_half`.
- `\label{q-1.2}`, Remark (ii):
  `Papers.arxiv_2307_02746.norm_taylorHankelDet_three_one_le_one_ninth_of_isStarlikeOfOrder_half`,
  `Papers.arxiv_2307_02746.sSup_norm_hankelInv_eq_sSup_norm_hankel`,
  `Papers.arxiv_2307_02746.norm_taylorHankelDet_localInvZero_le_one_ninth_of_isConvexAnalytic`.

## Formalization notes

See `Papers/arxiv_2307_02746/README.md` (`## Formalization Notes`) for all formal counterexamples
in this file.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2307_02746

/-! ### Extremal cube-root function `f₀(z) = z / (1 - z³)^(1/3)` -/

section ExtremalFunction

/-- The extremal function `f₀(z) = z * (1 - z ^ 3) ^ (-(1 / 3 : ℂ))`. -/
noncomputable def extremalCubeRoot (z : ℂ) : ℂ :=
  z * (1 - z ^ 3) ^ (-(1 / 3 : ℂ))

/-- Definitional formula for `extremalCubeRoot`. -/
theorem extremalCubeRoot_def :
    extremalCubeRoot = fun z : ℂ ↦ z * (1 - z ^ 3) ^ (-(1 / 3 : ℂ)) := by
  ext z
  rw [extremalCubeRoot]

/-- Pointwise evaluation formula for `extremalCubeRoot`. -/
@[simp, grind =]
theorem extremalCubeRoot_apply (z : ℂ) :
    extremalCubeRoot z = z * (1 - z ^ 3) ^ (-(1 / 3 : ℂ)) := by
  rw [extremalCubeRoot]

/-- Value at `0`: `extremalCubeRoot 0 = 0`. -/
theorem extremalCubeRoot_zero : extremalCubeRoot 0 = 0 := by simp

private lemma cube_mem_ball_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ 3 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

private lemma one_sub_cube_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 3 ∈ slitPlane :=
  one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (cube_mem_ball_of_mem_ball hz))

private lemma hasDerivAt_extremalCubeRoot {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt extremalCubeRoot
      ((1 - z ^ 3) ^ (-(1 / 3 : ℂ)) + z ^ 3 * (1 - z ^ 3) ^ (-(1 / 3 : ℂ) - 1)) z := by
  have hslit := one_sub_cube_mem_slitPlane hz
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3) (-3 * z ^ 2) z := by
    have hp := (hasDerivAt_pow 3 z).const_sub (1 : ℂ)
    exact hp.congr_deriv (by ring)
  have hcp := hsub.cpow_const (c := -(1 / 3 : ℂ)) hslit
  have hmul := (hasDerivAt_id' z).fun_mul hcp
  have hfun : (fun w : ℂ ↦ w * (1 - w ^ 3) ^ (-(1 / 3 : ℂ))) = extremalCubeRoot :=
    funext fun w ↦ (extremalCubeRoot_apply w).symm
  rw [hfun] at hmul
  exact hmul.congr_deriv (by ring)

/-- Membership `extremalCubeRoot ∈ Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isStarlikeOfOrder_half_extremalCubeRoot :
    IsStarlikeOfOrder (1 / 2) extremalCubeRoot := by
  have hnorm : IsNormalizedHolomorphicOn (Metric.ball 0 1) extremalCubeRoot :=
    ⟨fun z hz ↦ (hasDerivAt_extremalCubeRoot hz).differentiableAt.differentiableWithinAt,
      extremalCubeRoot_zero, by
      have hd := (hasDerivAt_extremalCubeRoot (mem_ball_self one_pos)).deriv
      simpa using hd⟩
  have hne_sub : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 3 ≠ 0 := fun z hz ↦
    slitPlane_ne_zero (one_sub_cube_mem_slitPlane hz)
  have hd_eq : Set.EqOn (dslope extremalCubeRoot 0)
      (fun z : ℂ ↦ (1 - z ^ 3) ^ (-(1 / 3 : ℂ))) (Metric.ball 0 1) := by
    intro z _
    by_cases hz0 : z = 0
    · subst hz0
      dsimp only
      rw [dslope_same, hnorm.2.2]
      simp
    · dsimp only
      rw [dslope_of_ne _ hz0, slope_def_field, extremalCubeRoot_zero, sub_zero, sub_zero,
        extremalCubeRoot_apply, mul_div_cancel_left₀ _ hz0]
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope extremalCubeRoot 0 z ≠ 0 := by
    intro z hz h0
    rw [hd_eq hz] at h0
    exact hne_sub z hz ((cpow_eq_zero_iff _ _).mp h0).1
  refine isStarlikeOfOrder_iff.mpr ⟨hnorm, hd_ne, fun z hz ↦ ?_⟩
  have h1z3 : 1 - z ^ 3 ≠ 0 := hne_sub z hz
  have hcp_ne : (1 - z ^ 3) ^ (-(1 / 3 : ℂ)) ≠ 0 := by
    intro h0
    exact h1z3 ((cpow_eq_zero_iff _ _).mp h0).1
  have hderiv : deriv (dslope extremalCubeRoot 0) z =
      z ^ 2 * (1 - z ^ 3) ^ (-(1 / 3 : ℂ) - 1) := by
    have hev : dslope extremalCubeRoot 0 =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - w ^ 3) ^ (-(1 / 3 : ℂ)) :=
      hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 3) (-3 * z ^ 2) z := by
      have hp := (hasDerivAt_pow 3 z).const_sub (1 : ℂ)
      exact hp.congr_deriv (by ring)
    have hcp := hsub.cpow_const (c := -(1 / 3 : ℂ)) (one_sub_cube_mem_slitPlane hz)
    rw [hev.deriv_eq, hcp.deriv]
    ring
  have hlog : logDerivNormalized extremalCubeRoot z = (1 - z ^ 3)⁻¹ := by
    rw [logDerivNormalized_def, hderiv, hd_eq hz,
      show -(1 / 3 : ℂ) - 1 = -(1 / 3 : ℂ) + (-1 : ℂ) by ring,
      cpow_add _ _ h1z3, cpow_neg_one]
    have hmul : z * (z ^ 2 * ((1 - z ^ 3) ^ (-(1 / 3 : ℂ)) * (1 - z ^ 3)⁻¹)) /
        (1 - z ^ 3) ^ (-(1 / 3 : ℂ)) = z ^ 3 * (1 - z ^ 3)⁻¹ := by
      field_simp [hcp_ne, h1z3]
    rw [hmul]
    field_simp [h1z3]
    ring
  rw [hlog]
  exact one_half_lt_re_inv_one_sub (cube_mem_ball_of_mem_ball hz)

/-- Power series expansion of `extremalCubeRoot` on `Metric.ball (0 : ℂ) 1` via
`Complex.hasSum_one_sub_cpow_neg`:
`f₀(z) = ∑' n, (ascPochhammer ℝ n).eval (1/3) / n! * z^(3n+1)`. -/
theorem hasSum_extremalCubeRoot {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (((ascPochhammer ℝ n).eval (1 / 3) / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ (3 * n + 1))
      (extremalCubeRoot z) := by
  have h1 := hasSum_one_sub_cpow_neg (1 / 3) (cube_mem_ball_of_mem_ball hz)
  have h2 := h1.mul_left z
  have hex : z * (1 - z ^ 3) ^ (-((1 / 3 : ℝ) : ℂ)) = extremalCubeRoot z := by
    rw [extremalCubeRoot_apply]
    push_cast
    rfl
  rw [hex] at h2
  refine h2.congr_fun fun n ↦ ?_
  push_cast
  rw [← pow_mul, mul_comm 3 n, pow_succ]
  ring

private lemma taylorCoeffZero_extremalCubeRoot_one_to_five :
    taylorCoeffZero extremalCubeRoot 2 = 0 ∧
      taylorCoeffZero extremalCubeRoot 3 = 0 ∧
      taylorCoeffZero extremalCubeRoot 4 = (1 / 3 : ℂ) ∧
      taylorCoeffZero extremalCubeRoot 5 = 0 := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 0
    | 4 => (1 / 3 : ℂ)
    | 5 => 0
    | m + 6 =>
      if m % 3 = 1 then
        (((ascPochhammer ℝ ((m + 6) / 3)).eval (1 / 3) /
          (((m + 6) / 3).factorial : ℝ) : ℝ) : ℂ)
      else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (extremalCubeRoot z) := by
    intro z hz
    have hs := hasSum_extremalCubeRoot hz
    let e : ℕ → ℕ := fun n ↦ 3 * n + 1
    have he_inj : Function.Injective e := fun n₁ n₂ h ↦ by dsimp [e] at h; omega
    have hcomp : HasSum ((fun k : ℕ ↦ a k * z ^ k) ∘ e) (extremalCubeRoot z) := by
      refine hs.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_apply, e]
      rcases n with _ | _ | n
      · simp [a]
      · simp [a]
      · have hmod : (3 * (n + 2) + 1 - 6) % 3 = 1 := by omega
        have hdiv : (3 * (n + 2) + 1) / 3 = n + 2 := by omega
        have heq : 3 * (n + 2) + 1 = (3 * (n + 2) + 1 - 6) + 6 := by omega
        rw [heq]
        dsimp only [a]
        simp only [hmod, ↓reduceIte]
        rw [← heq, hdiv]
    rw [← Function.Injective.hasSum_iff he_inj]
    · exact hcomp
    · intro k hk
      have hnot : ¬ ∃ n : ℕ, 3 * n + 1 = k := fun ⟨n, hn⟩ ↦ hk ⟨n, hn⟩
      rcases k with _ | _ | _ | _ | _ | _ | m
      · simp [a]
      · exact absurd ⟨0, rfl⟩ hnot
      · simp [a]
      · simp [a]
      · exact absurd ⟨1, rfl⟩ hnot
      · simp [a]
      · have hmod : m % 3 ≠ 1 := fun hm ↦
          hnot ⟨m / 3 + 2, by omega⟩
        dsimp only [a]
        simp only [hmod, ↓reduceIte, zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  · simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 3
  · simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 4
  · simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 5

/-- Exact Taylor coefficients `a₂ = a₃ = a₅ = 0`, `a₄ = 1 / 3` of `extremalCubeRoot`. -/
theorem taylorCoeffZero_extremalCubeRoot_two_to_five :
    taylorCoeffZero extremalCubeRoot 2 = 0 ∧
      taylorCoeffZero extremalCubeRoot 3 = 0 ∧
      taylorCoeffZero extremalCubeRoot 4 = (1 / 3 : ℂ) ∧
      taylorCoeffZero extremalCubeRoot 5 = 0 :=
  taylorCoeffZero_extremalCubeRoot_one_to_five

/-- Exact inverse Taylor coefficients `A₂ = A₃ = A₅ = 0`, `A₄ = -1 / 3` of `extremalCubeRoot`. -/
theorem invTaylorCoeff_extremalCubeRoot_two_to_five :
    invTaylorCoeff extremalCubeRoot 2 = 0 ∧
      invTaylorCoeff extremalCubeRoot 3 = 0 ∧
      invTaylorCoeff extremalCubeRoot 4 = -(1 / 3 : ℂ) ∧
      invTaylorCoeff extremalCubeRoot 5 = 0 := by
  have hA := isNormalizedHolomorphicOn_ball_iff.mp isStarlikeOfOrder_half_extremalCubeRoot.1
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_extremalCubeRoot_one_to_five
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA.invTaylorCoeff_two, ha2, neg_zero]
  · rw [hA.invTaylorCoeff_three, ha2, ha3]; norm_num
  · rw [hA.invTaylorCoeff_four, ha2, ha3, ha4]; norm_num
  · rw [hA.invTaylorCoeff_five, ha2, ha3, ha4, ha5]; norm_num

/-- Exact value of the third inverse Hankel determinant at `extremalCubeRoot`:
`taylorHankelDet (localInvZero extremalCubeRoot) 3 1 = -(1 / 9 : ℂ)`. -/
theorem taylorHankelDet_localInvZero_extremalCubeRoot_three_one :
    taylorHankelDet (localInvZero extremalCubeRoot) 3 1 = -(1 / 9 : ℂ) := by
  have hA := isNormalizedHolomorphicOn_ball_iff.mp isStarlikeOfOrder_half_extremalCubeRoot.1
  obtain ⟨hA2, hA3, hA4, hA5⟩ := invTaylorCoeff_extremalCubeRoot_two_to_five
  rw [hA.taylorHankelDet_localInvZero_three_one, hA2, hA3, hA4, hA5]
  norm_num

/-- Sharpness modulus for the inverse determinant at `extremalCubeRoot`:
`‖taylorHankelDet (localInvZero extremalCubeRoot) 3 1‖ = 1 / 9`. -/
theorem norm_taylorHankelDet_localInvZero_extremalCubeRoot :
    ‖taylorHankelDet (localInvZero extremalCubeRoot) 3 1‖ = 1 / 9 := by
  rw [taylorHankelDet_localInvZero_extremalCubeRoot_three_one, norm_neg,
    show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

/-- Exact value of the direct third Hankel determinant at `extremalCubeRoot`:
`taylorHankelDet extremalCubeRoot 3 1 = -(1 / 9 : ℂ)`. -/
theorem taylorHankelDet_extremalCubeRoot_three_one :
    taylorHankelDet extremalCubeRoot 3 1 = -(1 / 9 : ℂ) := by
  have hA := isNormalizedHolomorphicOn_ball_iff.mp isStarlikeOfOrder_half_extremalCubeRoot.1
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_extremalCubeRoot_one_to_five
  rw [taylorHankelDet_three_one_of_normalized hA.deriv_zero, ha2, ha3, ha4, ha5]
  norm_num

/-- Sharpness modulus for the direct determinant at `extremalCubeRoot`:
`‖taylorHankelDet extremalCubeRoot 3 1‖ = 1 / 9`. -/
theorem norm_taylorHankelDet_extremalCubeRoot :
    ‖taylorHankelDet extremalCubeRoot 3 1‖ = 1 / 9 := by
  rw [taylorHankelDet_extremalCubeRoot_three_one, norm_neg,
    show (1 / 9 : ℂ) = ((1 / 9 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

end ExtremalFunction

/-! ### Theorem 2.1 and Problem 1.1 -/

section MainTheorem

/-- **Theorem 2.1, upper bound:** for every
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, the third Hankel determinant of its local inverse at `0`
satisfies `‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 9`. -/
theorem theorem_2_1_bound {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    ‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 9 := by
  obtain ⟨u, c, _, hc_mem, hfu, hnorm_inv, _, hc1_eq⟩ :=
    exists_conj_unit_isStarlikeOfOrder_half_coeff_one_nonneg hf
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  let pu : ℂ → ℂ := starlikeHalfCaratheodory fu
  have hpu : IsNormalizedCaratheodory pu := isNormalizedCaratheodory_starlikeHalfCaratheodory hfu
  obtain ⟨_, δ, hδ, η, hη, ρ, hρ, hc2, hc3, hc4⟩ :=
    hpu.exists_coeff_one_to_four_real_nonneg_repr hc_mem.1 hc1_eq
  have hpoly : 9216 * taylorHankelDet (localInvZero fu) 3 1 =
      hankelInvPoly (c : ℂ) (taylorCoeffZero pu 2) (taylorCoeffZero pu 3)
        (taylorCoeffZero pu 4) := by
    rw [taylorHankelDet_localInvZero_three_one_eq_caratheodory_poly hfu]
    rw [← hc1_eq, hankelInvPoly_def]
  have hbound_poly := (norm_hankelInvPoly_le_cuboidMajorant hc_mem.1
    (mem_closedBall_zero_iff.mp hδ) (mem_closedBall_zero_iff.mp hη)
    (mem_closedBall_zero_iff.mp hρ) hc2 hc3 hc4).2
  have hcub := cuboidMajorant_le_1024 hc_mem
    ⟨norm_nonneg δ, mem_closedBall_zero_iff.mp hδ⟩
    ⟨norm_nonneg η, mem_closedBall_zero_iff.mp hη⟩
  have hscaled : 9216 * ‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1024 := by
    calc 9216 * ‖taylorHankelDet (localInvZero f) 3 1‖
        = 9216 * ‖taylorHankelDet (localInvZero fu) 3 1‖ := by rw [← hnorm_inv]
      _ = ‖(9216 : ℂ) * taylorHankelDet (localInvZero fu) 3 1‖ := by
          rw [norm_mul, Complex.norm_ofNat]
      _ = ‖hankelInvPoly (c : ℂ) (taylorCoeffZero pu 2) (taylorCoeffZero pu 3)
            (taylorCoeffZero pu 4)‖ := by rw [hpoly]
      _ ≤ cuboidMajorant c ‖δ‖ ‖η‖ := hbound_poly
      _ ≤ 1024 := hcub
  linarith

/-- Global-inverse formulation of **Theorem 2.1**: for every
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)`, `f` is schlicht on `Metric.ball (0 : ℂ) 1` and its global
inverse `Function.invFunOn f (Metric.ball 0 1)` satisfies
`‖taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 1 / 9`. -/
theorem theorem_2_1_invFunOn_bound {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    ‖taylorHankelDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 1 / 9 := by
  have hs : IsSchlicht f := IsStarlikeOfOrder.isSchlicht (by norm_num) hf
  rw [hs.taylorHankelDet_invFunOn_three_one]
  exact theorem_2_1_bound hf

/-- **Theorem 2.1, sharpness:** there exists
`f ∈ Complex.IsStarlikeOfOrder (1 / 2)` (explicitly `extremalCubeRoot`) attaining
`‖taylorHankelDet (localInvZero f) 3 1‖ = 1 / 9`. -/
theorem theorem_2_1_sharp :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧
      ‖taylorHankelDet (localInvZero f) 3 1‖ = 1 / 9 :=
  ⟨extremalCubeRoot, isStarlikeOfOrder_half_extremalCubeRoot,
    norm_taylorHankelDet_localInvZero_extremalCubeRoot⟩

/-- Maximum characterization answering **Problem 1.1 and Remark (i)**:
`1 / 9` is the greatest value of `‖taylorHankelDet (localInvZero f) 3 1‖` over
`Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isGreatest_norm_hankelInv_isStarlikeOfOrder_half :
    IsGreatest
      ((fun f ↦ ‖taylorHankelDet (localInvZero f) 3 1‖) '' {f | IsStarlikeOfOrder (1 / 2) f})
      (1 / 9) := by
  refine ⟨⟨extremalCubeRoot, isStarlikeOfOrder_half_extremalCubeRoot,
    norm_taylorHankelDet_localInvZero_extremalCubeRoot⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact theorem_2_1_bound hf

/-- Exact supremum value `sSup` of `‖taylorHankelDet (localInvZero f) 3 1‖` over
`Complex.IsStarlikeOfOrder (1 / 2)` is `1 / 9`. -/
theorem sSup_norm_hankelInv_isStarlikeOfOrder_half :
    sSup
      ((fun f ↦ ‖taylorHankelDet (localInvZero f) 3 1‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) =
      1 / 9 :=
  isGreatest_norm_hankelInv_isStarlikeOfOrder_half.csSup_eq

end MainTheorem

/-! ### Direct bound, invariance (`\label{q-1.2}`, Remark (ii)), and Marx–Strohhäcker corollary -/

section InvarianceAndConvexCorollary

/-- Direct third Hankel bound on `Complex.IsStarlikeOfOrder (1 / 2)` (Lecko–Sim–Śmiarowska 2019;
Rath–Kumar–Krishna–Lecko 2022): every `f ∈ Complex.IsStarlikeOfOrder (1 / 2)` satisfies
`‖taylorHankelDet f 3 1‖ ≤ 1 / 9`. -/
theorem norm_taylorHankelDet_three_one_le_one_ninth_of_isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) :
    ‖taylorHankelDet f 3 1‖ ≤ 1 / 9 := by
  obtain ⟨u, c, _, hc_mem, hfu, _, hnorm_dir, hc1_eq⟩ :=
    exists_conj_unit_isStarlikeOfOrder_half_coeff_one_nonneg hf
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  let pu : ℂ → ℂ := starlikeHalfCaratheodory fu
  have hpu : IsNormalizedCaratheodory pu := isNormalizedCaratheodory_starlikeHalfCaratheodory hfu
  obtain ⟨_, δ, hδ, η, hη, ρ, hρ, hc2, hc3, hc4⟩ :=
    hpu.exists_coeff_one_to_four_real_nonneg_repr hc_mem.1 hc1_eq
  have hpoly : 9216 * taylorHankelDet fu 3 1 =
      hankelDirPoly (c : ℂ) (taylorCoeffZero pu 2) (taylorCoeffZero pu 3)
        (taylorCoeffZero pu 4) := by
    rw [taylorHankelDet_three_one_eq_caratheodory_poly hfu]
    rw [← hc1_eq, hankelDirPoly_def]
  have hbound_poly := norm_hankelDirPoly_le_cuboidMajorant hc_mem.1 hc_mem.2
    (mem_closedBall_zero_iff.mp hδ) (mem_closedBall_zero_iff.mp hη)
    (mem_closedBall_zero_iff.mp hρ) hc2 hc3 hc4
  have hcub := cuboidMajorant_le_1024 hc_mem
    ⟨norm_nonneg δ, mem_closedBall_zero_iff.mp hδ⟩
    ⟨norm_nonneg η, mem_closedBall_zero_iff.mp hη⟩
  have hscaled : 9216 * ‖taylorHankelDet f 3 1‖ ≤ 1024 := by
    calc 9216 * ‖taylorHankelDet f 3 1‖
        = 9216 * ‖taylorHankelDet fu 3 1‖ := by rw [← hnorm_dir]
      _ = ‖(9216 : ℂ) * taylorHankelDet fu 3 1‖ := by
          rw [norm_mul, Complex.norm_ofNat]
      _ = ‖hankelDirPoly (c : ℂ) (taylorCoeffZero pu 2) (taylorCoeffZero pu 3)
            (taylorCoeffZero pu 4)‖ := by rw [hpoly]
      _ ≤ cuboidMajorant c ‖δ‖ ‖η‖ := hbound_poly
      _ ≤ 1024 := hcub
  linarith

/-- Maximum characterization of the direct third Hankel determinant on
`Complex.IsStarlikeOfOrder (1 / 2)`: `sSup {‖H₃(1)(f)‖ | f ∈ S*(1/2)} = 1 / 9`. -/
theorem isGreatest_norm_hankel_isStarlikeOfOrder_half :
    IsGreatest
      ((fun f ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsStarlikeOfOrder (1 / 2) f})
      (1 / 9) := by
  refine ⟨⟨extremalCubeRoot, isStarlikeOfOrder_half_extremalCubeRoot,
    norm_taylorHankelDet_extremalCubeRoot⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_three_one_le_one_ninth_of_isStarlikeOfOrder_half hf

/-- Exact invariance answering **Problem 1.2 and Remark (ii)**: the sharp upper
bounds of `|H₃(1)(f⁻¹)|` and `|H₃(1)(f)|` on `Complex.IsStarlikeOfOrder (1 / 2)` are identical and
both equal `1 / 9` (attained simultaneously at `extremalCubeRoot`). -/
theorem sSup_norm_hankelInv_eq_sSup_norm_hankel :
    sSup
      ((fun f ↦ ‖taylorHankelDet (localInvZero f) 3 1‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) =
      sSup ((fun f ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) ∧
      sSup
        ((fun f ↦ ‖taylorHankelDet (localInvZero f) 3 1‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) =
        1 / 9 := by
  rw [sSup_norm_hankelInv_isStarlikeOfOrder_half,
    isGreatest_norm_hankel_isStarlikeOfOrder_half.csSup_eq]
  exact ⟨rfl, rfl⟩

/-- Corollary of Marx–Strohhäcker and Theorem 2.1: every
convex analytic function `f ∈ Complex.IsConvexAnalytic` satisfies
`‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 9`. -/
theorem norm_taylorHankelDet_localInvZero_le_one_ninth_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) :
    ‖taylorHankelDet (localInvZero f) 3 1‖ ≤ 1 / 9 :=
  theorem_2_1_bound hf.isStarlikeOfOrder_half

end InvarianceAndConvexCorollary

/-! ### Source formula counterexamples (`main.tex` lines 279, 369, 383, 401, 449, 511) -/

section ErrataCounterexamples

/-- Source formula counterexample for `main.tex:279`: the printed formula
`2 a₂ a₃ a₄ - a₃² - a₄² + a₃ a₅ - a₂² a₅` disagrees with the true determinant
`taylorHankelDet f 3 1` when `a₃³ ≠ a₃²` (explicitly on `f(z) = z / (1 - z / 2) ∈ S*(1/2)`,
where `a₂ = 1/2`, `a₃ = 1/4`, `a₄ = 1/8`, `a₅ = 1/16` gives
`taylorHankelDet f 3 1 = 0 ≠ -3 / 64`). -/
theorem erratum_eq15_a3_sq_vs_cube_counterexample :
    let f : ℂ → ℂ := fun z ↦ z / (1 - z / 2)
    IsStarlikeOfOrder (1 / 2) f ∧
      taylorHankelDet f 3 1 ≠
        2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 * taylorCoeffZero f 4 -
          taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 4 ^ 2 +
          taylorCoeffZero f 3 * taylorCoeffZero f 5 -
          taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 5 := by
  intro f
  have hhalf_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, z / 2 ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp hz]
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z / 2 ≠ 0 := fun z hz ↦
    slitPlane_ne_zero (one_sub_mem_slitPlane_iff.mpr
      (ball_zero_one_subset_slitPlaneOne (hhalf_mem z hz)))
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f ((1 - z / 2)⁻¹ + z * (1 / 2) * ((1 - z / 2) ^ 2)⁻¹) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w / 2) (-(1 / 2 : ℂ)) z :=
      (((hasDerivAt_id' z).div_const 2).const_sub 1).congr_deriv (by ring)
    have hinv : HasDerivAt (fun w : ℂ ↦ (1 - w / 2)⁻¹)
        (-(-(1 / 2 : ℂ)) / (1 - z / 2) ^ 2) z := hsub.inv (h1z_ne z hz)
    have hmul := (hasDerivAt_id' z).fun_mul hinv
    have hfun : (fun w : ℂ ↦ w * (1 - w / 2)⁻¹) = f := funext fun w ↦ (div_eq_mul_inv w _).symm
    change HasDerivAt (fun w : ℂ ↦ w * (1 - w / 2)⁻¹) _ z at hmul
    rw [hfun] at hmul
    exact hmul.congr_deriv (by ring)
  have hf_st : IsStarlikeOfOrder (1 / 2) f := by
    have hnorm : IsNormalizedHolomorphicOn (Metric.ball 0 1) f :=
      ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt,
        by simp [f], by simpa using (hf_deriv 0 (mem_ball_self one_pos)).deriv⟩
    have hd_eq : Set.EqOn (dslope f 0) (fun z : ℂ ↦ (1 - z / 2)⁻¹) (Metric.ball 0 1) := by
      intro z _
      by_cases hz0 : z = 0
      · subst hz0; simp [dslope_same, hnorm.2.2]
      · rw [dslope_of_ne _ hz0, slope_def_field]
        dsimp only [f]
        rw [zero_div, sub_zero, sub_zero, div_right_comm, div_self hz0, one_div]
    have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz h0 ↦ by
      rw [hd_eq hz] at h0
      exact inv_ne_zero (h1z_ne z hz) h0
    refine isStarlikeOfOrder_iff.mpr ⟨hnorm, hd_ne, fun z hz ↦ ?_⟩
    have hderiv : deriv (dslope f 0) z = (1 / 2 : ℂ) * ((1 - z / 2) ^ 2)⁻¹ := by
      have hev : dslope f 0 =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - w / 2)⁻¹ :=
        hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w / 2) (-(1 / 2 : ℂ)) z :=
        (((hasDerivAt_id' z).div_const 2).const_sub 1).congr_deriv (by ring)
      have hinv : HasDerivAt (fun w : ℂ ↦ (1 - w / 2)⁻¹)
          (-(-(1 / 2 : ℂ)) / (1 - z / 2) ^ 2) z := hsub.inv (h1z_ne z hz)
      rw [hev.deriv_eq, hinv.deriv]
      ring
    have hlog : logDerivNormalized f z = (1 - z / 2)⁻¹ := by
      rw [logDerivNormalized_def, hderiv, hd_eq hz]
      have h2z : (2 : ℂ) - z ≠ 0 := by
        intro h0
        apply h1z_ne z hz
        linear_combination h0 / 2
      field_simp [h1z_ne z hz, h2z]
      ring
    rw [hlog]
    exact one_half_lt_re_inv_one_sub (hhalf_mem z hz)
  refine ⟨hf_st, ?_⟩
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (1 / 2 : ℂ) ^ (n - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    intro z hz
    have hg := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp (hhalf_mem z hz))).mul_left z
    have hcomp : HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (f z) := by
      refine hg.congr_fun fun n ↦ ?_
      simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simp only [div_pow, one_div, inv_pow, pow_succ]
      ring
    rw [show f z = z * (1 - z / 2)⁻¹ from div_eq_mul_inv z _] at hcomp ⊢
    exact (hasSum_nat_add_iff' (f := fun n ↦ a n * z ^ n) 1).mp (by simpa [a] using hcomp)
  have ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 2]; dsimp only [a]; norm_num
  have ha3 : taylorCoeffZero f 3 = (1 / 4 : ℂ) := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 3]; dsimp only [a]; norm_num
  have ha4 : taylorCoeffZero f 4 = (1 / 8 : ℂ) := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 4]; dsimp only [a]; norm_num
  have ha5 : taylorCoeffZero f 5 = (1 / 16 : ℂ) := by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum 5]; dsimp only [a]; norm_num
  have hf_norm := isNormalizedHolomorphicOn_ball_iff.mp hf_st.1
  rw [taylorHankelDet_three_one_of_normalized hf_norm.deriv_zero, ha2, ha3, ha4, ha5]
  norm_num

/-- Source formula counterexample for `main.tex:369`: the printed definition
`g₁(c, δ) := δ² (4 - c²)² (2 c² - (36 - 13 c²) δ) + 2 c² δ²` places `2 c² δ²` outside `(4 - c²)²`
rather than inside as `2 c² δ⁴ (4 - c²)²`, failing for `(c, δ, η, ρ) = (1, 1, 0, 0)` (where
`hankelInvPoly 1 2 1 2 = -171` while the printed expression gives `-187`). -/
theorem erratum_eq215_g1_misplaced_term_counterexample :
    let c : ℝ := 1
    let δ : ℂ := 1
    let η : ℂ := 0
    let ρ : ℂ := 0
    let c₂ : ℂ := ((c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ)) / 2
    let c₃ : ℂ := ((c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
      ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2) / 4
    let c₄ : ℂ := ((c : ℂ) ^ 4 +
      ((4 - c ^ 2 : ℝ) : ℂ) * δ * ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ)) / 8
    c ∈ Set.Icc (0 : ℝ) 2 ∧ ‖δ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ ‖ρ‖ ≤ 1 ∧
      hankelInvPoly (c : ℂ) c₂ c₃ c₄ ≠
        δ ^ 2 * ((4 - c ^ 2 : ℝ) : ℂ) ^ 2 * (2 * (c : ℂ) ^ 2 - ((36 - 13 * c ^ 2 : ℝ) : ℂ) * δ) +
          2 * (c : ℂ) ^ 2 * δ ^ 2 + g₂Param c δ * η + g₃Param c δ * η ^ 2 +
          vParam c δ η * ρ := by
  intro c δ η ρ c₂ c₃ c₄
  refine ⟨by norm_num [c], by norm_num [δ], by norm_num [η], by norm_num [ρ], ?_⟩
  rw [hankelInvPoly_def, g₂Param_def, g₃Param_def, vParam_def]
  norm_num [c, δ, η, ρ, c₂, c₃, c₄]

/-- Source formula counterexample for `main.tex:383,468,483`: omitting absolute values around
`36 - 13 c²` in `h₁(c, x)` (and `M(c, x, 0)`, `M(c, x, 1)`) violates the triangle-inequality
bound against `‖g₁Inv c δ‖` whenever `c > 6 / √13`, explicitly at `c = 9 / 5 ∈ [0, 2]` and
`δ = 1` (`x = 1`), both with `2 c² x²` inside `(4 - c²)²` (lines 468, 483) and outside (line 383).
-/
theorem erratum_h1_missing_abs_counterexample :
    let c : ℝ := 9 / 5
    let δ : ℂ := 1
    c ∈ Set.Icc (0 : ℝ) 2 ∧ ‖δ‖ ≤ 1 ∧
      ‖δ‖ ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + (36 - 13 * c ^ 2) * ‖δ‖ + 2 * c ^ 2 * ‖δ‖ ^ 2) <
        ‖g₁Inv c δ‖ ∧
      ‖δ‖ ^ 2 * (4 - c ^ 2) ^ 2 * (2 * c ^ 2 + (36 - 13 * c ^ 2) * ‖δ‖) + 2 * c ^ 2 * ‖δ‖ ^ 2 <
        ‖g₁Inv c δ‖ := by
  intro c δ
  refine ⟨by norm_num [c], by norm_num [δ], ?_, ?_⟩
  · rw [g₁Inv_def]
    norm_num [c, δ]
  · rw [g₁Inv_def]
    norm_num [c, δ]

/-- Source formula counterexample for `main.tex:401,464` (Cases 2.1 and 3.4): on `x = 1`,
substituting `x = 1` into `cuboidBoundInv` yields `(4 - c²)² (4 c² + |36 - 13 c²|)` (and
`(4 - c²)² (36 - 9 c²)` without absolute values), differing from both `(4 - c²)² (36 - 13 c²)`
(line 401) and `(4 - c²)² (36 - c²)` (line 464) at `c = 1 ∈ (0, 2)` and `y = 1 / 2 ∈ (0, 1)`. -/
theorem erratum_case21_coeff_counterexample :
    let c : ℝ := 1
    let y : ℝ := 1 / 2
    c ∈ Set.Ioo (0 : ℝ) 2 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧
      cuboidBoundInv c 1 0 ≠ (4 - c ^ 2) ^ 2 * (36 - 13 * c ^ 2) ∧
      cuboidBoundInv c 1 y ≠ (4 - c ^ 2) ^ 2 * (36 - c ^ 2) := by
  intro c y
  refine ⟨by norm_num [c], by norm_num [y], ?_, ?_⟩
  · rw [cuboidBoundInv_def]
    norm_num [c]
  · rw [cuboidBoundInv_def]
    norm_num [c, y]

/-- Source formula counterexample for `main.tex:449` (Case 3.2): on the open face `c = 0` with
`(x, y) ∈ (0, 1) × (0, 1)`, omitting the leading factor of `x` in `1152 x - 576 x³` and
`576 x (2 - x²)` yields `1170 > 1024` (first line) and `1098 > 1024` (second line) at
`(x, y) = (1 / 2, 1 / 2)`, whereas `cuboidBoundInv 0 (1 / 2) (1 / 2) = 594`. -/
theorem erratum_case32_missing_x_counterexample :
    let x : ℝ := 1 / 2
    let y : ℝ := 1 / 2
    x ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ Set.Ioo (0 : ℝ) 1 ∧
      1024 < 1152 - 576 * x ^ 3 +
        (1024 - 1152 * x - 896 * x ^ 2 + 1152 * x ^ 3 - 128 * x ^ 4) * y ^ 2 ∧
      cuboidBoundInv 0 x y ≠
        1152 - 576 * x ^ 3 +
          (1024 - 1152 * x - 896 * x ^ 2 + 1152 * x ^ 3 - 128 * x ^ 4) * y ^ 2 ∧
      1024 < 576 * (2 - x ^ 2) + 128 * (8 - x) * (1 - x) ^ 2 * (1 + x) * y ^ 2 ∧
      cuboidBoundInv 0 x y ≠
        576 * (2 - x ^ 2) + 128 * (8 - x) * (1 - x) ^ 2 * (1 + x) * y ^ 2 := by
  intro x y
  refine ⟨by norm_num [x], by norm_num [y], by norm_num [x, y], ?_, by norm_num [x, y], ?_⟩
  · rw [cuboidBoundInv_def]
    norm_num [x, y]
  · rw [cuboidBoundInv_def]
    norm_num [x, y]

/-- Source formula counterexample for `main.tex:511`: for the extremal function `extremalCubeRoot`
(`f₀(z) = z / (1 - z³)^(1/3)`), `a₄ = 1 / 3` gives `A₄ = -a₄ = -1 / 3 ≠ 1 / 3` (though
`H₃(1)(f₀⁻¹) = -A₄² = -1 / 9` still has modulus `1 / 9`). -/
theorem erratum_extremal_A4_sign_counterexample :
    invTaylorCoeff extremalCubeRoot 4 = -(1 / 3 : ℂ) ∧
      invTaylorCoeff extremalCubeRoot 4 ≠ (1 / 3 : ℂ) := by
  have h := invTaylorCoeff_extremalCubeRoot_two_to_five.2.2.1
  refine ⟨h, ?_⟩
  rw [h]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2307_02746
