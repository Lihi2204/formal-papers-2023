module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08458.Defs

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Operator Properties, Unique Solvability, and Asymptotic Penalty Convergence

Properties of the nonlinear `(p, q)`-Laplacian operator `A`, subcritical reaction operator `B`,
and Carathéodory Robin boundary operator `L`, together with general-source unique solvability of
the Dirichlet–Neumann problem (Problem 1) and penalized Robin–Neumann problem (Problem 2) and
strong `V`-convergence as the Robin penalty parameter tends to infinity, for `arXiv:2309.08458v1`
(*A class of elliptic mixed boundary value problems with $(p,q)$-Laplacian: existence, comparison
and optimal control*, Sections 2–3).

## Main declarations

* **Properties of the `(p, q)`-Laplacian operator `pqLaplaceOp`** (`\label{proA}`,
  `\label{eqnss3.3}`): `pqLaplaceOp_self_eq`, `gradNormV_rpow_le_pqLaplaceOp_self`,
  `norm_pqLaplaceOp_le`, `isBoundedDualOp_pqLaplaceOp`, `continuous_pqLaplaceOp`,
  `isMonotoneDualOp_pqLaplaceOp`, `isMaximalMonotoneDualOp_pqLaplaceOp`,
  `isPseudomonotoneOp_pqLaplaceOp`, `isStrictlyMonotoneDualOp_pqLaplaceOp`,
  `isTypeSPlusOp_pqLaplaceOp`, `proposition6_pqLaplaceOp`.
* **Properties of `reactionOp` and `robinBoundaryOp`, and coercivity** (`\label{eqnss3.4}`,
  `\label{eqns3.9}`): `norm_reactionOp_le`, `isBoundedDualOp_reactionOp`, `continuous_reactionOp`,
  `tendsto_reactionOp_of_tendsto_toWeakSpace`, `isMonotoneDualOp_reactionOp`,
  `isPseudomonotoneOp_reactionOp`, `reactionOp_self_eq`, `reactionOp_self_nonneg`,
  `exists_norm_robinBoundaryOp_le`, `isBoundedDualOp_robinBoundaryOp`,
  `continuous_robinBoundaryOp`, `tendsto_robinBoundaryOp_of_tendsto_toWeakSpace`,
  `isMonotoneDualOp_robinBoundaryOp`, `isPseudomonotoneOp_robinBoundaryOp`,
  `robinBoundaryOp_sub_nonneg_of_mem_dirichletSetK`,
  `mem_dirichletSetK_of_robinBoundaryOp_sub_le_zero`, `exists_robinBoundaryOp_self_ge`,
  `exists_robin_coercive_lower_bound`, `isCoerciveDualOp_pqLaplace_add_reaction_add_robin`,
  `exists_pqLaplace_add_reaction_shifted_lower_bound`.
* **General-source unique solvability and penalty convergence** (`\label{theorem1}` parts (i),
  (ii), (vii)): `existsUnique_weakSolutionProblem2_V`, `existsUnique_weakSolutionProblem2`,
  `existsUnique_weakSolutionProblem1_V_of_nonempty`, `existsUnique_weakSolutionProblem1_V`,
  `existsUnique_weakSolutionProblem1_of_nonempty`, `existsUnique_weakSolutionProblem1`,
  `tendsto_weakSolutionProblem2_atTop_of_nonempty`, `tendsto_weakSolutionProblem2_atTop`,
  `tendsto_weakSolutionProblem2_w1p_atTop`.

## Source correspondence

* `main.tex`, `\label{proA}` (lines 470–474):
  `proposition6_pqLaplaceOp`.
* `main.tex`, `\label{eqnss3.3}`, `\label{eqnss3.4}`, `\label{eqns3.9}` (lines 626–751):
  `norm_pqLaplaceOp_le`, `norm_reactionOp_le`, `exists_norm_robinBoundaryOp_le`,
  `exists_robinBoundaryOp_self_ge`, `exists_robin_coercive_lower_bound`,
  `isCoerciveDualOp_pqLaplace_add_reaction_add_robin`, `existsUnique_weakSolutionProblem2_V`,
  `existsUnique_weakSolutionProblem2`.
* `main.tex`, `\label{theorem1}`(i) (lines 600–601, 621–622):
  `existsUnique_weakSolutionProblem1_V_of_nonempty`, `existsUnique_weakSolutionProblem1_V`,
  `existsUnique_weakSolutionProblem1_of_nonempty`, `existsUnique_weakSolutionProblem1`.
* `main.tex`, `\label{theorem1}`(vii) (lines 614–616, 921–1040):
  `tendsto_weakSolutionProblem2_atTop_of_nonempty`, `tendsto_weakSolutionProblem2_atTop`,
  `tendsto_weakSolutionProblem2_w1p_atTop`.

-/

public section

noncomputable section

namespace Papers.arxiv_2309_08458

open Bornology Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Private analytic, pairing, and abstract Banach-space operator helpers -/

section PrivateHelpers

private lemma rpow_sub_one_mul_self {r a : ℝ} (hr : 1 < r) (ha : 0 ≤ a) :
    a ^ (r - 1) * a = a ^ r := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (zero_lt_one.trans hr).ne']
  · rw [← Real.rpow_add_one hpos.ne' (r - 1), sub_add_cancel]

private lemma mul_rpow_le_mul_rpow_add {p s a B : ℝ}
    (hs0 : 0 ≤ s) (hsp : s < p) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B * t ^ s ≤ a * t ^ p + C := by
  have hps : 0 < p - s := sub_pos.mpr hsp
  let R : ℝ := max 1 ((B / a) ^ (1 / (p - s)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B * R ^ s, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t R with htR | hRt
  · linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htR hs0) hB,
      mul_nonneg ha.le (Real.rpow_nonneg ht p)]
  · have ht_pos : 0 < t := hR_pos.trans hRt
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hB ha.le) _)
      ((le_max_right _ _).trans hRt.le) hps.le
    rw [← Real.rpow_mul (div_nonneg hB ha.le), one_div_mul_cancel hps.ne', Real.rpow_one] at hrpow
    have hBa : B ≤ a * t ^ (p - s) := by linarith [(div_le_iff₀ ha).mp hrpow]
    have hmul : B * t ^ s ≤ a * t ^ p := by
      calc B * t ^ s ≤ (a * t ^ (p - s)) * t ^ s :=
              mul_le_mul_of_nonneg_right hBa (Real.rpow_nonneg ht _)
        _ = a * (t ^ (p - s) * t ^ s) := by ring
        _ = a * t ^ ((p - s) + s) := by rw [← Real.rpow_add ht_pos]
        _ = a * t ^ p := by rw [sub_add_cancel]
    have hC : 0 ≤ B * R ^ s := by positivity
    linarith

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have htri : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases max_cases a b with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · linarith [Real.rpow_nonneg hb p]
    · linarith [Real.rpow_nonneg ha p]
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) htri hp
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma mul_rpow_le_of_le_mul {s c t x y : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ t * x) : c * y ^ s ≤ c * t ^ s * x ^ s := by
  have hpow : y ^ s ≤ t ^ s * x ^ s := by
    rw [← Real.mul_rpow ht hx]; exact Real.rpow_le_rpow hy0 hy hs
  calc c * y ^ s ≤ c * (t ^ s * x ^ s) := mul_le_mul_of_nonneg_left hpow hc
    _ = c * t ^ s * x ^ s := by ring

private lemma abs_mul_rpow_sub_one_mul_le {r c t x y : ℝ} (hr : 1 < r) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ t * x) :
    |c| * (y ^ (r - 1) * t) ≤ |c| * t ^ r * x ^ (r - 1) := by
  have hpow : y ^ (r - 1) ≤ t ^ (r - 1) * x ^ (r - 1) := by
    rw [← Real.mul_rpow ht hx]; exact Real.rpow_le_rpow hy0 hy (sub_pos.mpr hr).le
  calc |c| * (y ^ (r - 1) * t)
      ≤ |c| * ((t ^ (r - 1) * x ^ (r - 1)) * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ht) (abs_nonneg c)
    _ = |c| * (t ^ (r - 1) * t) * x ^ (r - 1) := by ring
    _ = |c| * t ^ r * x ^ (r - 1) := by rw [rpow_sub_one_mul_self hr ht]

private lemma add_mul_rpow_sub_one_mul_le {r c₀ c₁ t x y : ℝ} (hr : 1 < r)
    (hc₁ : 0 ≤ c₁) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy : y ≤ t * x) :
    (c₀ + c₁ * y ^ (r - 1)) * t ≤ c₀ * t + c₁ * t ^ r * x ^ (r - 1) := by
  have hpow : y ^ (r - 1) ≤ t ^ (r - 1) * x ^ (r - 1) := by
    rw [← Real.mul_rpow ht hx]; exact Real.rpow_le_rpow hy0 hy (sub_pos.mpr hr).le
  calc (c₀ + c₁ * y ^ (r - 1)) * t
      ≤ (c₀ + c₁ * (t ^ (r - 1) * x ^ (r - 1))) * t :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hc₁)) ht
    _ = c₀ * t + c₁ * (t ^ (r - 1) * t) * x ^ (r - 1) := by ring
    _ = c₀ * t + c₁ * t ^ r * x ^ (r - 1) := by rw [rpow_sub_one_mul_self hr ht]

private lemma add_smul_strongDual_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ ψ : StrongDual ℝ Y) (c : ℝ) (y : Y) : (φ + c • ψ) y = φ y + c * ψ y := rfl

private lemma sub_add_smul_strongDual_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ₁ φ₂ ψ₁ ψ₂ : StrongDual ℝ Y) (c : ℝ) (y : Y) :
    ((φ₁ + c • ψ₁) - (φ₂ + c • ψ₂)) y = (φ₁ - φ₂) y + c * (ψ₁ - ψ₂) y := by
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma norm_add_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (c : ℝ) : ‖x + c • y‖ ≤ ‖x‖ + |c| * ‖y‖ := by
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le x (c • y)

private lemma isCoerciveDualOp_of_rpow_lower_bound {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : Y → StrongDual ℝ Y} {p c₀ C₀ : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀)
    (hC₀ : 0 ≤ C₀) (hbound : ∀ y : Y, c₀ * ‖y‖ ^ p - C₀ ≤ F y y) : IsCoerciveDualOp F := by
  rw [isCoerciveDualOp_iff]; intro M
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let R : ℝ := max 1 (((max M 0 + C₀) / c₀) ^ (1 / (p - 1)))
  have hR1 : 1 ≤ R := le_max_left _ _
  refine ⟨R, lt_of_lt_of_le zero_lt_one hR1, fun y hy ↦ ?_⟩
  have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
    ((le_max_right _ _).trans hy) hp1.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one] at hrpow
  have h1 : max M 0 + C₀ ≤ c₀ * ‖y‖ ^ (p - 1) := by linarith [(div_le_iff₀ hc₀).mp hrpow]
  have h2 : (max M 0 + C₀) * ‖y‖ ≤ c₀ * ‖y‖ ^ p := by
    calc (max M 0 + C₀) * ‖y‖ ≤ (c₀ * ‖y‖ ^ (p - 1)) * ‖y‖ := mul_le_mul_of_nonneg_right h1 hy_nn
      _ = c₀ * (‖y‖ ^ (p - 1) * ‖y‖) := by ring
      _ = c₀ * ‖y‖ ^ p := by rw [rpow_sub_one_mul_self hp hy_nn]
  linarith [hbound y, le_mul_of_one_le_right hC₀ (hR1.trans hy),
    mul_le_mul_of_nonneg_right (le_max_left M 0) hy_nn]

private lemma isCoerciveDualOp_add_add_smul_of_rpow_lower_bound {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A B L : Y → StrongDual ℝ Y}
    {p α c₀ C₀ : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ y : Y, c₀ * ‖y‖ ^ p - C₀ ≤ A y y + B y y + α * L y y) :
    IsCoerciveDualOp fun y : Y ↦ A y + B y + α • L y :=
  isCoerciveDualOp_of_rpow_lower_bound hp hc₀ hC₀ fun y ↦ by
    simpa only [add_apply, smul_apply, smul_eq_mul] using hbound y

private lemma robin_coercive_op_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B L : Y → StrongDual ℝ Y} {p cP C₁ C₂ α : ℝ} (hp : 1 < p) (hcP : 0 < cP) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hα : 0 ≤ α) (hA : ∀ u : Y, cP ^ p * ‖u‖ ^ p ≤ A u u)
    (hB : ∀ u : Y, 0 ≤ B u u) (hL : ∀ u : Y, -(C₁ + C₂ * ‖u‖ ^ (p - 1)) ≤ L u u) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ u : Y, c₀ * ‖u‖ ^ p - C₀ ≤ A u u + B u u + α * L u u := by
  have ha_pos : 0 < cP ^ p / 2 := by positivity
  obtain ⟨C', hC'_nn, hC'⟩ := mul_rpow_le_mul_rpow_add (p := p) (s := p - 1)
    (sub_pos.mpr hp).le (by linarith) ha_pos (mul_nonneg hα hC₂)
  refine ⟨cP ^ p / 2, α * C₁ + C', ha_pos, by positivity, fun u ↦ ?_⟩
  have hαL : -(α * C₁ + (α * C₂) * ‖u‖ ^ (p - 1)) ≤ α * L u u := by
    linarith [mul_le_mul_of_nonneg_left (hL u) hα]
  linarith [hA u, hB u, hC' ‖u‖ (norm_nonneg u)]

private lemma shifted_coercive_op_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B : Y → StrongDual ℝ Y} {p q cP Kq : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    (hcP : 0 < cP) (hKq : 0 ≤ Kq) (hBm : IsMonotoneDualOp B) (u₀ : Y)
    (hA_self : ∀ u : Y, cP ^ p * ‖u‖ ^ p ≤ A u u)
    (hA_norm : ∀ u : Y, ‖A u‖ ≤ ‖u‖ ^ (p - 1) + Kq * ‖u‖ ^ (q - 1)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ u : Y,
      c₀ * ‖u‖ ^ p - C₀ ≤ A u (u - u₀) + B u (u - u₀) := by
  have ha_pos : 0 < cP ^ p / 4 := by positivity
  obtain ⟨C₁, hC₁, hY₁⟩ := mul_rpow_le_mul_rpow_add (p := p) (s := p - 1)
    (sub_pos.mpr hp).le (by linarith) ha_pos (norm_nonneg u₀)
  obtain ⟨C₂, hC₂, hY₂⟩ := mul_rpow_le_mul_rpow_add (p := p) (s := q - 1)
    (sub_pos.mpr hq).le (by linarith) ha_pos (mul_nonneg hKq (norm_nonneg u₀))
  obtain ⟨C₃, hC₃, hY₃⟩ := mul_rpow_le_mul_rpow_add (p := p) (s := 1)
    zero_le_one hp ha_pos (norm_nonneg (B u₀))
  refine ⟨cP ^ p / 4, C₁ + C₂ + C₃ + ‖B u₀‖ * ‖u₀‖, ha_pos, by positivity, fun u ↦ ?_⟩
  have hA_u₀ : A u u₀ ≤ ‖u₀‖ * ‖u‖ ^ (p - 1) + (Kq * ‖u₀‖) * ‖u‖ ^ (q - 1) := by
    calc A u u₀ ≤ ‖A u‖ * ‖u₀‖ := (le_abs_self _).trans ((A u).le_opNorm u₀)
      _ ≤ (‖u‖ ^ (p - 1) + Kq * ‖u‖ ^ (q - 1)) * ‖u₀‖ :=
            mul_le_mul_of_nonneg_right (hA_norm u) (norm_nonneg u₀)
      _ = ‖u₀‖ * ‖u‖ ^ (p - 1) + (Kq * ‖u₀‖) * ‖u‖ ^ (q - 1) := by ring
  have hB_shift : -(‖B u₀‖ * ‖u‖ + ‖B u₀‖ * ‖u₀‖) ≤ B u (u - u₀) := by
    have hmono := isMonotoneDualOp_iff.mp hBm u u₀
    have hBu₀ : -(‖B u₀‖ * (‖u‖ + ‖u₀‖)) ≤ B u₀ (u - u₀) :=
      neg_le_of_abs_le (((B u₀).le_opNorm (u - u₀)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le u u₀) (norm_nonneg (B u₀))))
    simp only [sub_apply] at hmono; linarith
  have h3 := hY₃ ‖u‖ (norm_nonneg u); rw [Real.rpow_one] at h3
  linarith [hA_self u, (A u).map_sub u u₀, hY₁ ‖u‖ (norm_nonneg u), hY₂ ‖u‖ (norm_nonneg u)]

private lemma lpInnerPairingPullbackL_sub_apply {Y α E : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))] (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν)
    (F₁ F₂ : Lp E (ENNReal.ofReal (Real.conjExponent r)) ν) (y₁ y₂ : Y) :
    (lpInnerPairingPullbackL hr T F₁ - lpInnerPairingPullbackL hr T F₂) (y₁ - y₂) =
      ∫ x, ⟪F₁ x - F₂ x, T y₁ x - T y₂ x⟫_ℝ ∂ν := by
  rw [← (lpInnerPairingPullbackL hr T).map_sub F₁ F₂, lpInnerPairingPullbackL_apply, T.map_sub]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F₁ F₂, Lp.coeFn_sub (T y₁) (T y₂)] with x hF hT
  rw [hF, hT, Pi.sub_apply, Pi.sub_apply]

private lemma lpPairingPullbackL_sub_apply {Y α : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))] (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν)
    (w₁ w₂ : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) (y₁ y₂ : Y) :
    (lpPairingPullbackL hr T w₁ - lpPairingPullbackL hr T w₂) (y₁ - y₂) =
      ∫ x, (w₁ x - w₂ x) * (T y₁ x - T y₂ x) ∂ν := by
  rw [← (lpPairingPullbackL hr T).map_sub w₁ w₂, lpPairingPullbackL_apply, T.map_sub]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub w₁ w₂, Lp.coeFn_sub (T y₁) (T y₂)] with x hw hT
  rw [hw, hT, Pi.sub_apply, Pi.sub_apply]

private lemma smul_lpPairingPullbackL_sub_apply {Y α : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν) (c : ℝ)
    (w₁ w₂ : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) (y₁ y₂ : Y) :
    (c • lpPairingPullbackL hr T w₁ - c • lpPairingPullbackL hr T w₂) (y₁ - y₂) =
      c * ∫ x, (w₁ x - w₂ x) * (T y₁ x - T y₂ x) ∂ν := by
  rw [← smul_sub, smul_apply, smul_eq_mul, lpPairingPullbackL_sub_apply]

private lemma norm_smul_lpPairingPullbackL_le {Y α : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν) (c : ℝ)
    (w : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν) :
    ‖c • lpPairingPullbackL hr T w‖ ≤ |c| * (‖w‖ * ‖T‖) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_lpPairingPullbackL_le hr T w) (abs_nonneg c)

private lemma tendsto_lpPairingPullbackL_comp_of_isCompactOperator {Y α : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α} {r : ℝ}
    (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    {T : Y →L[ℝ] Lp ℝ (ENNReal.ofReal r) ν} (hT : IsCompactOperator T)
    {N : Lp ℝ (ENNReal.ofReal r) ν → Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) ν}
    (hN : Continuous N) {u : ℕ → Y} {u₀ : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y u₀))) :
    Tendsto (fun n ↦ lpPairingPullbackL hr T (N (T (u n)))) atTop
      (𝓝 (lpPairingPullbackL hr T (N (T u₀)))) :=
  (((lpPairingPullbackL hr T).continuous.comp hN).tendsto (T u₀)).comp
    (tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hT hweak)

private lemma tendsto_eval_sub_of_tendsto_norm_of_tendsto_weak {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : ℕ → StrongDual ℝ Y} {φ₀ : StrongDual ℝ Y}
    {u : ℕ → Y} {u₀ : Y} (w : Y) (hφ : Tendsto φ atTop (𝓝 φ₀))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (u n)) atTop (𝓝 (toWeakSpace ℝ Y u₀))) :
    Tendsto (fun n ↦ φ n (u n - w)) atTop (𝓝 (φ₀ (u₀ - w))) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have h1 : Tendsto (fun n ↦ (φ n - φ₀) (u n - w)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ ‖φ n - φ₀‖ * (max R 0 + ‖w‖)) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hφ).mul_const (max R 0 + ‖w‖)
    refine squeeze_zero_norm (fun n ↦ ?_) hmul
    have huR : ‖u n‖ ≤ max R 0 := (hR (u n) (mem_range_self n)).trans (le_max_left R 0)
    calc ‖(φ n - φ₀) (u n - w)‖ ≤ ‖φ n - φ₀‖ * ‖u n - w‖ := (φ n - φ₀).le_opNorm _
      _ ≤ ‖φ n - φ₀‖ * (‖u n‖ + ‖w‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖φ n - φ₀‖ * (max R 0 + ‖w‖) :=
            mul_le_mul_of_nonneg_left (add_le_add huR le_rfl) (norm_nonneg _)
  simpa only [zero_add, sub_apply, sub_add_cancel] using
    h1.add (tendsto_apply_sub_of_tendsto_toWeakSpace w hweak φ₀)

private lemma isPseudomonotoneOp_of_bounded_of_tendsto_weak {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : Y → StrongDual ℝ Y} (hbdd : IsBoundedDualOp F)
    (hcc : ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Tendsto (fun n ↦ F (y n)) atTop (𝓝 (F y₀))) : IsPseudomonotoneOp F := by
  refine isPseudomonotoneOp_iff_tendsto_and_eval.mpr ⟨hbdd, fun y y₀ hweak _ ↦ ?_⟩
  have hF := hcc y y₀ hweak
  exact ⟨by simpa using tendsto_eval_sub_of_tendsto_norm_of_tendsto_weak y₀ hF hweak,
    fun z ↦ (((ContinuousLinearMap.apply ℝ ℝ z).continuous).tendsto (F y₀)).comp hF⟩

private lemma existsUnique_add_add_smul_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {A B L : Y → StrongDual ℝ Y} {α : ℝ} (hα : 0 ≤ α)
    (hAp : IsPseudomonotoneOp A) (hAs : IsStrictlyMonotoneDualOp A)
    (hBp : IsPseudomonotoneOp B) (hBm : IsMonotoneDualOp B)
    (hLb : IsBoundedDualOp L) (hLc : Continuous L) (hLm : IsMonotoneDualOp L)
    (hcoerc : IsCoerciveDualOp fun y : Y ↦ A y + B y + α • L y) (f : StrongDual ℝ Y) :
    ∃! u : Y, A u + B u + α • L u = f := by
  have hαL : IsPseudomonotoneOp fun y : Y ↦ α • L y := by
    refine isPseudomonotoneOp_of_bounded_hemicontinuous_monotone ?_
      (isHemicontinuousOp_of_continuous (hLc.const_smul α)) ?_
    · rw [isBoundedDualOp_iff_forall_norm_le]; intro R hR
      obtain ⟨M, hM0, hM⟩ := isBoundedDualOp_iff_forall_norm_le.mp hLb R hR
      refine ⟨α * M, mul_nonneg hα hM0, fun y hy ↦ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg hα]; exact mul_le_mul_of_nonneg_left (hM y hy) hα
    · rw [isMonotoneDualOp_iff]; intro y₁ y₂; rw [← smul_sub, smul_apply, smul_eq_mul]
      exact mul_nonneg hα (isMonotoneDualOp_iff.mp hLm y₁ y₂)
  obtain ⟨u, hu⟩ := surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp hY
    ((hAp.add hBp).add hαL) hcoerc f
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  by_contra hne
  have hu' : A u + B u + α • L u = f := hu
  have hv' : A v + B v + α • L v = f := hv
  have h0 : ((A v + B v + α • L v) - (A u + B u + α • L u)) (v - u) = 0 := by
    rw [hv', hu', sub_self, zero_apply]
  have h1 := isStrictlyMonotoneDualOp_iff.mp hAs v u hne
  have h2 := isMonotoneDualOp_iff.mp hBm v u
  have h3 := mul_nonneg hα (isMonotoneDualOp_iff.mp hLm v u)
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul] at h0 h1 h2 h3; linarith

private lemma existsUnique_constrained_variational_eq {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {K : Set Y} {K₀ : Submodule ℝ Y}
    (hK₀_ref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ K₀))
    (u₀ : Y) (hadd : ∀ w : Y, w + u₀ ∈ K ↔ w ∈ K₀)
    (hsub : ∀ u v : Y, u ∈ K → v ∈ K → u - v ∈ K₀)
    {A B : Y → StrongDual ℝ Y} {p c₀ C₀ : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hAb : IsBoundedDualOp A) (hAc : Continuous A) (hAs : IsStrictlyMonotoneDualOp A)
    (hBb : IsBoundedDualOp B) (hBc : Continuous B) (hBm : IsMonotoneDualOp B)
    (hshift : ∀ u : Y, c₀ * ‖u‖ ^ p - C₀ ≤ A u (u - u₀) + B u (u - u₀)) (f : StrongDual ℝ Y) :
    ∃! u : Y, u ∈ K ∧ ∀ v ∈ K₀, A u v + B u v = f v := by
  let ι : K₀ →L[ℝ] Y := K₀.subtypeL
  let F₀ : K₀ → StrongDual ℝ K₀ := fun w ↦ (A (w.1 + u₀) + B (w.1 + u₀)).comp ι
  have hF₀_bdd : IsBoundedDualOp F₀ := by
    rw [isBoundedDualOp_iff_forall_norm_le]; intro R hR
    obtain ⟨M, hM0, hM⟩ := isBoundedDualOp_iff_forall_norm_le.mp (hAb.add hBb)
      (R + ‖u₀‖) (add_nonneg hR (norm_nonneg u₀))
    refine ⟨M * ‖ι‖, mul_nonneg hM0 (norm_nonneg ι), fun w hw ↦ ?_⟩
    have hle : ‖w.1 + u₀‖ ≤ R + ‖u₀‖ :=
      (norm_add_le w.1 u₀).trans (add_le_add ((Submodule.norm_coe w).symm ▸ hw) le_rfl)
    exact ((A (w.1 + u₀) + B (w.1 + u₀)).opNorm_comp_le ι).trans
      (mul_le_mul_of_nonneg_right (hM (w.1 + u₀) hle) (norm_nonneg ι))
  have hF₀_cont : Continuous F₀ := by
    let P : StrongDual ℝ Y →L[ℝ] StrongDual ℝ K₀ := LinearMap.mkContinuous
      { toFun := fun φ ↦ φ.comp ι, map_add' := fun _ _ ↦ by ext x; simp
        map_smul' := fun _ _ ↦ by ext x; simp }
      ‖ι‖ fun φ ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm]; exact φ.opNorm_comp_le ι
    exact P.continuous.comp ((hAc.add hBc).comp (ι.continuous.add continuous_const))
  have hF₀_mono : IsMonotoneDualOp F₀ := by
    rw [isMonotoneDualOp_iff]; intro w₁ w₂
    have hdiff : (w₁ - w₂ : K₀).1 = (w₁.1 + u₀) - (w₂.1 + u₀) := by rw [Submodule.coe_sub]; abel
    have h1 := isMonotoneDualOp_iff.mp hAs.isMonotoneDualOp (w₁.1 + u₀) (w₂.1 + u₀)
    have h2 := isMonotoneDualOp_iff.mp hBm (w₁.1 + u₀) (w₂.1 + u₀)
    simp only [F₀, sub_apply, ContinuousLinearMap.comp_apply, add_apply, ι,
      Submodule.subtypeL_apply, hdiff] at h1 h2 ⊢; linarith
  have hF₀_coerc : IsCoerciveDualOp F₀ := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hc₁ : 0 < c₀ / (2 : ℝ) ^ p := by positivity
    refine isCoerciveDualOp_of_rpow_lower_bound hp hc₁ (by positivity : 0 ≤ c₀ * ‖u₀‖ ^ p + C₀)
      fun w ↦ ?_
    have htri : ‖w‖ ≤ ‖w.1 + u₀‖ + ‖u₀‖ := by
      calc ‖w‖ = ‖w.1‖ := (Submodule.norm_coe w).symm
        _ = ‖(w.1 + u₀) - u₀‖ := congrArg norm (add_sub_cancel_right w.1 u₀).symm
        _ ≤ ‖w.1 + u₀‖ + ‖u₀‖ := norm_sub_le _ _
    have hpow : ‖w‖ ^ p ≤ (2 : ℝ) ^ p * (‖w.1 + u₀‖ ^ p + ‖u₀‖ ^ p) :=
      (Real.rpow_le_rpow (norm_nonneg w) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul hp0.le (norm_nonneg _) (norm_nonneg _))
    have hdiv : c₀ / (2 : ℝ) ^ p * ‖w‖ ^ p ≤ c₀ * ‖w.1 + u₀‖ ^ p + c₀ * ‖u₀‖ ^ p := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      calc c₀ / (2 : ℝ) ^ p * ‖w‖ ^ p
          ≤ c₀ / (2 : ℝ) ^ p * ((2 : ℝ) ^ p * (‖w.1 + u₀‖ ^ p + ‖u₀‖ ^ p)) :=
              mul_le_mul_of_nonneg_left hpow hc₁.le
        _ = c₀ * ‖w.1 + u₀‖ ^ p + c₀ * ‖u₀‖ ^ p := by field_simp [h2p.ne']
    have hF_eval : F₀ w w = A (w.1 + u₀) ((w.1 + u₀) - u₀) + B (w.1 + u₀) ((w.1 + u₀) - u₀) := by
      simp [F₀, ι]
    rw [hF_eval]; linarith [hshift (w.1 + u₀)]
  obtain ⟨w, hw⟩ := surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp hK₀_ref
    (isPseudomonotoneOp_of_bounded_hemicontinuous_monotone hF₀_bdd
      (isHemicontinuousOp_of_continuous hF₀_cont) hF₀_mono) hF₀_coerc (f.comp ι)
  refine ⟨w.1 + u₀, ⟨(hadd w.1).mpr w.2, fun v hv ↦ by
    simpa [F₀, ι] using congrArg (fun φ : StrongDual ℝ K₀ ↦ φ ⟨v, hv⟩) hw⟩, ?_⟩
  rintro v ⟨hvK, hv_var⟩; by_contra hne
  have hdiff_mem : v - (w.1 + u₀) ∈ K₀ := hsub v (w.1 + u₀) hvK ((hadd w.1).mpr w.2)
  have h1 := hv_var (v - (w.1 + u₀)) hdiff_mem
  have h2 : A (w.1 + u₀) (v - (w.1 + u₀)) + B (w.1 + u₀) (v - (w.1 + u₀)) = f (v - (w.1 + u₀)) := by
    simpa [F₀, ι] using congrArg (fun φ : StrongDual ℝ K₀ ↦ φ ⟨v - (w.1 + u₀), hdiff_mem⟩) hw
  have hA := isStrictlyMonotoneDualOp_iff.mp hAs v (w.1 + u₀) hne
  have hB := isMonotoneDualOp_iff.mp hBm v (w.1 + u₀)
  simp only [sub_apply] at hA hB; linarith

private lemma tendsto_penalty_atTop {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {K : Set Y} {K₀ : Submodule ℝ Y}
    (hadd : ∀ u ∈ K, ∀ z ∈ K₀, z + u ∈ K) (hsub : ∀ u v : Y, u ∈ K → v ∈ K → u - v ∈ K₀)
    {A B L : Y → StrongDual ℝ Y} {p c₀ C₀ : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀)
    (hAb : IsBoundedDualOp A) (hAc : Continuous A) (hAs : IsStrictlyMonotoneDualOp A)
    (hAsplus : IsTypeSPlusOp A)
    (hBb : IsBoundedDualOp B) (hBc : Continuous B) (hBm : IsMonotoneDualOp B)
    (hLcc : ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Tendsto (fun n ↦ L (y n)) atTop (𝓝 (L y₀)))
    (hL_nn : ∀ (u w : Y), w ∈ K → 0 ≤ L u (u - w))
    (hL_mem : ∀ (u w : Y), w ∈ K → L u (u - w) ≤ 0 → u ∈ K)
    {f : StrongDual ℝ Y} {u_inf : Y} (hu_inf_K : u_inf ∈ K)
    (hu_inf_var : ∀ v ∈ K₀, A u_inf v + B u_inf v = f v)
    (hshift : ∀ u : Y, c₀ * ‖u‖ ^ p - C₀ ≤ A u (u - u_inf) + B u (u - u_inf))
    {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n) (hα_top : Tendsto α_seq atTop atTop)
    {u_seq : ℕ → Y} (hu_eq : ∀ (n : ℕ) (v : Y), A (u_seq n) v + B (u_seq n) v +
      α_seq n * L (u_seq n) v = f v) : Tendsto u_seq atTop (𝓝 u_inf) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ‖u_seq n‖ ≤ R := by
    obtain ⟨C₁, hC₁, hY_ineq⟩ := mul_rpow_le_mul_rpow_add (p := p) (s := 1)
      zero_le_one hp (half_pos hc₀) (norm_nonneg f)
    have hp0 : 0 < p := zero_lt_one.trans hp
    let M : ℝ := (C₀ + C₁ + ‖f‖ * ‖u_inf‖) / (c₀ / 2)
    refine ⟨M ^ (1 / p), Real.rpow_nonneg (by positivity) _, fun n ↦ ?_⟩
    have hL_n : 0 ≤ α_seq n * L (u_seq n) (u_seq n - u_inf) :=
      mul_nonneg (hα_pos n).le (hL_nn (u_seq n) u_inf hu_inf_K)
    have hf_le : f (u_seq n - u_inf) ≤ ‖f‖ * ‖u_seq n‖ + ‖f‖ * ‖u_inf‖ := by
      calc f (u_seq n - u_inf) ≤ ‖f‖ * ‖u_seq n - u_inf‖ := (le_abs_self _).trans (f.le_opNorm _)
        _ ≤ ‖f‖ * (‖u_seq n‖ + ‖u_inf‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg f)
        _ = ‖f‖ * ‖u_seq n‖ + ‖f‖ * ‖u_inf‖ := by ring
    have hY_n := hY_ineq ‖u_seq n‖ (norm_nonneg _); rw [Real.rpow_one] at hY_n
    have hpow : ‖u_seq n‖ ^ p ≤ M := by
      rw [le_div_iff₀ (half_pos hc₀)]; linarith [hshift (u_seq n), hu_eq n (u_seq n - u_inf)]
    have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow
      (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hinv
  have hweak_all : Tendsto (fun n ↦ toWeakSpace ℝ Y (u_seq n)) atTop (𝓝 (toWeakSpace ℝ Y u_inf)) :=
    by
    have hBw_seq : IsSeqCompact (toWeakSpace ℝ Y '' closedBall 0 R) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hY 0 R)
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨_, ⟨u, -, rfl⟩, ms, hms, hweak_sub⟩ := hBw_seq fun k ↦
      mem_image_of_mem (toWeakSpace ℝ Y)
        (by simpa [mem_closedBall, dist_zero_right] using hR (ns k))
    let v_seq : ℕ → Y := fun k ↦ u_seq (ns (ms k))
    let a_seq : ℕ → ℝ := fun k ↦ α_seq (ns (ms k))
    have hweak_v : Tendsto (fun k ↦ toWeakSpace ℝ Y (v_seq k)) atTop (𝓝 (toWeakSpace ℝ Y u)) :=
      hweak_sub
    have ha_top : Tendsto a_seq atTop atTop := hα_top.comp (hns.comp hms.tendsto_atTop)
    have hu_K : u ∈ K := by
      obtain ⟨MA, hMA0, hMA⟩ := isBoundedDualOp_iff_forall_norm_le.mp hAb R hR0
      obtain ⟨MB, hMB0, hMB⟩ := isBoundedDualOp_iff_forall_norm_le.mp hBb R hR0
      let C_pen : ℝ := (‖f‖ + MA + MB) * (R + ‖u_inf‖)
      have hL_le (k : ℕ) : L (v_seq k) (v_seq k - u_inf) ≤ C_pen / a_seq k := by
        rw [le_div_iff₀ (hα_pos (ns (ms k))), mul_comm]
        have hstep := hu_eq (ns (ms k)) (v_seq k - u_inf)
        have hnorm_v : ‖v_seq k‖ ≤ R := hR (ns (ms k))
        have hnorm_diff : ‖v_seq k - u_inf‖ ≤ R + ‖u_inf‖ :=
          (norm_sub_le _ _).trans (add_le_add hnorm_v le_rfl)
        have h1 : f (v_seq k - u_inf) ≤ ‖f‖ * (R + ‖u_inf‖) :=
          ((le_abs_self _).trans (f.le_opNorm _)).trans
            (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg f))
        have h2 : -A (v_seq k) (v_seq k - u_inf) ≤ MA * (R + ‖u_inf‖) :=
          ((neg_le_abs _).trans ((A (v_seq k)).le_opNorm _)).trans
            (mul_le_mul (hMA _ hnorm_v) hnorm_diff (norm_nonneg _) hMA0)
        have h3 : -B (v_seq k) (v_seq k - u_inf) ≤ MB * (R + ‖u_inf‖) :=
          ((neg_le_abs _).trans ((B (v_seq k)).le_opNorm _)).trans
            (mul_le_mul (hMB _ hnorm_v) hnorm_diff (norm_nonneg _) hMB0)
        dsimp only [C_pen, v_seq, a_seq] at *; linarith
      have hL_lim : Tendsto (fun k ↦ L (v_seq k) (v_seq k - u_inf)) atTop (𝓝 (L u (u - u_inf))) :=
        tendsto_eval_sub_of_tendsto_norm_of_tendsto_weak u_inf (hLcc v_seq u hweak_v) hweak_v
      exact hL_mem u u_inf hu_inf_K <| le_of_tendsto_of_tendsto hL_lim
        (tendsto_const_nhds.div_atTop ha_top) (Eventually.of_forall hL_le)
    have hminty (w : Y) (hw : w ∈ K) : f (w - u) ≤ (A w + B w) (w - u) := by
      have hstep (k : ℕ) : f (w - v_seq k) ≤ (A w + B w) (w - v_seq k) := by
        have hL_k : 0 ≤ a_seq k * L (v_seq k) (v_seq k - w) :=
          mul_nonneg (hα_pos (ns (ms k))).le (hL_nn (v_seq k) w hw)
        have heq_k := hu_eq (ns (ms k)) (v_seq k - w)
        have hmonoA := isMonotoneDualOp_iff.mp hAs.isMonotoneDualOp w (v_seq k)
        have hmonoB := isMonotoneDualOp_iff.mp hBm w (v_seq k)
        have hneg (φ : StrongDual ℝ Y) : φ (v_seq k - w) = -φ (w - v_seq k) := by
          rw [← map_neg, neg_sub]
        simp only [sub_apply, add_apply] at hmonoA hmonoB ⊢
        rw [hneg (A (v_seq k)), hneg (B (v_seq k)), hneg f] at heq_k
        dsimp only [v_seq, a_seq] at hL_k heq_k hmonoA hmonoB ⊢; linarith
      have hlim_l : Tendsto (fun k ↦ f (w - v_seq k)) atTop (𝓝 (f (w - u))) := by
        simpa only [← map_neg, neg_sub] using
          (tendsto_apply_sub_of_tendsto_toWeakSpace w hweak_v f).neg
      have hlim_r :
          Tendsto (fun k ↦ (A w + B w) (w - v_seq k)) atTop (𝓝 ((A w + B w) (w - u))) := by
        simpa only [← map_neg, neg_sub] using
          (tendsto_apply_sub_of_tendsto_toWeakSpace w hweak_v (A w + B w)).neg
      exact le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall hstep)
    have hu_var (v : Y) (hv : v ∈ K₀) : A u v + B u v = f v := by
      have hge (z : Y) (hz : z ∈ K₀) : f z ≤ A u z + B u z := by
        let tSeq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
        have ht_pos (m : ℕ) : 0 < tSeq m := by dsimp only [tSeq]; positivity
        have hge_m (m : ℕ) : f z ≤ (A (tSeq m • z + u) + B (tSeq m • z + u)) z := by
          have h := hminty (tSeq m • z + u) (hadd u hu_K (tSeq m • z) (K₀.smul_mem (tSeq m) hz))
          rw [add_sub_cancel_right, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
          exact le_of_mul_le_mul_left h (ht_pos m)
        have hAB_cont : Continuous fun x : Y ↦ (A x + B x) z :=
          ((ContinuousLinearMap.apply ℝ ℝ z).continuous).comp (hAc.add hBc)
        have ht_lim : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hx_lim : Tendsto (fun m ↦ tSeq m • z + u) atTop (𝓝 u) := by
          simpa using (ht_lim.smul_const z).add tendsto_const_nhds
        exact ge_of_tendsto ((hAB_cont.tendsto u).comp hx_lim) (Eventually.of_forall hge_m)
      have h2 := hge (-v) (K₀.neg_mem hv); simp only [map_neg] at h2; linarith [hge v hv]
    have hu_eq_inf : u = u_inf := by
      by_contra hne
      have hd_mem : u - u_inf ∈ K₀ := hsub u u_inf hu_K hu_inf_K
      have hA := isStrictlyMonotoneDualOp_iff.mp hAs u u_inf hne
      have hB := isMonotoneDualOp_iff.mp hBm u u_inf
      simp only [sub_apply] at hA hB
      linarith [hu_var (u - u_inf) hd_mem, hu_inf_var (u - u_inf) hd_mem]
    exact ⟨ms, hu_eq_inf ▸ hweak_v⟩
  have hlimsup :
      Filter.limsup (fun n ↦ ((A (u_seq n) (u_seq n - u_inf) : ℝ) : EReal)) atTop ≤ 0 := by
    rw [← EReal.coe_zero, limsup_coe_le_coe_iff]; simp only [zero_add]; intro ε hε
    have hupper (n : ℕ) : A (u_seq n) (u_seq n - u_inf) ≤ (f - B u_inf) (u_seq n - u_inf) := by
      have hL_n : 0 ≤ α_seq n * L (u_seq n) (u_seq n - u_inf) :=
        mul_nonneg (hα_pos n).le (hL_nn (u_seq n) u_inf hu_inf_K)
      have hB_n := isMonotoneDualOp_iff.mp hBm (u_seq n) u_inf
      simp only [sub_apply] at hB_n ⊢; linarith [hu_eq n (u_seq n - u_inf)]
    have hzero : Tendsto (fun n ↦ (f - B u_inf) (u_seq n - u_inf)) atTop (𝓝 0) := by
      simpa using tendsto_apply_sub_of_tendsto_toWeakSpace u_inf hweak_all (f - B u_inf)
    filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hn; linarith [hupper n]
  exact isTypeSPlusOp_iff.mp hAsplus u_seq u_inf hweak_all hlimsup

private lemma norm_gradientOnVL_le_one {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) :
    ‖gradientOnVL hd hΩ p Γ₁‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, ← gradNormV_eq_norm_gradientOnVL]; exact gradNormV_le_norm hd v

end PrivateHelpers

/-! ### 1. Operator Properties of `pqLaplaceOp` (`\label{proA}`, `\label{eqnss3.3}`) -/

section PQLaplaceProperties

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Diagonal energy identity for `pqLaplaceOp`:
`⟨A u, u⟩ = gradNormV u ^ p + μ_param * ‖gradientLqOnVL u‖ ^ q`. -/
theorem pqLaplaceOp_self_eq {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u u =
      gradNormV u ^ p + μ_param * ‖gradientLqOnVL hd hΩ hqp Γ₁ u‖ ^ q := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hq).symm.lt.le
  have h1 := congrArg (fun φ : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) ↦ φ u)
    (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param u)
  have h2 : lpInnerPairingPullbackL hp (gradientOnVL hd hΩ p Γ₁)
      (pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u)) u = gradNormV u ^ p :=
    (lpInnerPairingPullbackL_apply hp _ _ u).trans <|
      (integral_inner_pLaplaceFluxLp_self hp _).trans <|
        congrArg (· ^ p) (gradNormV_eq_norm_gradientOnVL u).symm
  have h3 : lpInnerPairingPullbackL hq (gradientLqOnVL hd hΩ hqp Γ₁)
      (pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u)) u =
      ‖gradientLqOnVL hd hΩ hqp Γ₁ u‖ ^ q :=
    (lpInnerPairingPullbackL_apply hq _ _ u).trans (integral_inner_pLaplaceFluxLp_self hq _)
  exact h1.trans ((add_smul_strongDual_apply _ _ μ_param u).trans
    (congrArg₂ (· + μ_param * ·) h2 h3))

/-- Lower energy bound `gradNormV u ^ p ≤ ⟨A u, u⟩` when `0 ≤ μ_param`. -/
theorem gradNormV_rpow_le_pqLaplaceOp_self {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {μ_param : ℝ}
    (hμ : 0 ≤ μ_param) (u : mixedSpaceV hd hΩ p Γ₁) :
    gradNormV u ^ p ≤ pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u u := by
  have := fact_one_le_ofReal hq.le
  linarith [pqLaplaceOp_self_eq hd hΩ hp hq hqp Γ₁ μ_param u,
    mul_nonneg hμ (Real.rpow_nonneg (norm_nonneg (gradientLqOnVL hd hΩ hqp Γ₁ u)) q)]

/-- Dual operator-norm estimate for `pqLaplaceOp`:
`‖A u‖ ≤ gradNormV u ^ (p - 1) + |μ_param| * ‖gradientLqOnVL u‖ ^ (q - 1) * ‖gradientLqOnVL‖`. -/
theorem norm_pqLaplaceOp_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    ‖pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u‖ ≤ gradNormV u ^ (p - 1) +
      |μ_param| * ‖gradientLqOnVL hd hΩ hqp Γ₁ u‖ ^ (q - 1) * ‖gradientLqOnVL hd hΩ hqp Γ₁‖ := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hq).symm.lt.le
  have h0 : ‖pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u‖ ≤
      ‖lpInnerPairingPullbackL hp (gradientOnVL hd hΩ p Γ₁)
          (pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u))‖ +
        |μ_param| * ‖lpInnerPairingPullbackL hq (gradientLqOnVL hd hΩ hqp Γ₁)
          (pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u))‖ :=
    (congrArg norm (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param u)).trans_le
      (norm_add_smul_le _ _ μ_param)
  have h1 : ‖lpInnerPairingPullbackL hp (gradientOnVL hd hΩ p Γ₁)
      (pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u))‖ ≤ gradNormV u ^ (p - 1) :=
    ((norm_lpInnerPairingPullbackL_le hp _ _).trans
      (mul_le_mul_of_nonneg_left (norm_gradientOnVL_le_one hd hΩ p Γ₁) (norm_nonneg _))).trans_eq
      ((mul_one _).trans <| (norm_pLaplaceFluxLp hp _).trans <|
        congrArg (· ^ (p - 1)) (gradNormV_eq_norm_gradientOnVL u).symm)
  have h2 : |μ_param| * ‖lpInnerPairingPullbackL hq (gradientLqOnVL hd hΩ hqp Γ₁)
      (pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u))‖ ≤
      |μ_param| * ‖gradientLqOnVL hd hΩ hqp Γ₁ u‖ ^ (q - 1) * ‖gradientLqOnVL hd hΩ hqp Γ₁‖ :=
    (mul_le_mul_of_nonneg_left
      ((norm_lpInnerPairingPullbackL_le hq (gradientLqOnVL hd hΩ hqp Γ₁)
        (pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u))).trans_eq
        (congrArg (· * _) (norm_pLaplaceFluxLp hq _)))
      (abs_nonneg μ_param)).trans_eq (mul_assoc _ _ _).symm
  exact h0.trans (add_le_add h1 h2)

/-- `pqLaplaceOp` is a bounded dual-valued operator on `mixedSpaceV`. -/
theorem isBoundedDualOp_pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) :
    IsBoundedDualOp (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) := by
  have := fact_one_le_ofReal hq.le
  rw [isBoundedDualOp_iff_forall_norm_le]; intro R hR
  let Gq := gradientLqOnVL hd hΩ hqp Γ₁
  refine ⟨R ^ (p - 1) + |μ_param| * (‖Gq‖ * R) ^ (q - 1) * ‖Gq‖, by positivity, fun u hu ↦ ?_⟩
  have h1 : gradNormV u ^ (p - 1) ≤ R ^ (p - 1) :=
    Real.rpow_le_rpow (gradNormV_nonneg u) ((gradNormV_le_norm hd u).trans hu) (sub_pos.mpr hp).le
  have h2 : ‖Gq u‖ ^ (q - 1) ≤ (‖Gq‖ * R) ^ (q - 1) :=
    Real.rpow_le_rpow (norm_nonneg _)
      ((Gq.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg Gq))) (sub_pos.mpr hq).le
  exact (norm_pqLaplaceOp_le hd hΩ hp hq hqp Γ₁ μ_param u).trans <| add_le_add h1
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (abs_nonneg μ_param))
      (norm_nonneg Gq))

/-- `pqLaplaceOp` is norm-to-norm continuous from `mixedSpaceV` to `StrongDual ℝ mixedSpaceV`. -/
theorem continuous_pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) :
    Continuous (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) := by
  have := fact_one_le_ofReal hq.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hq).symm.lt.le
  rw [funext (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param)]
  exact ((lpInnerPairingPullbackL hp (gradientOnVL hd hΩ p Γ₁)).continuous.comp
    ((continuous_pLaplaceFluxLp hp).comp (gradientOnVL hd hΩ p Γ₁).continuous)).add
    (((lpInnerPairingPullbackL hq (gradientLqOnVL hd hΩ hqp Γ₁)).continuous.comp
      ((continuous_pLaplaceFluxLp hq).comp (gradientLqOnVL hd hΩ hqp Γ₁).continuous)).const_smul
      μ_param)

private lemma pqLaplaceOp_sub_apply {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (μ_param : ℝ) (u v : mixedSpaceV hd hΩ p Γ₁) :
    (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u - pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param v)
        (u - v) =
      (∫ x, ⟪pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u) x -
          pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ v) x,
        gradientOnVL hd hΩ p Γ₁ u x - gradientOnVL hd hΩ p Γ₁ v x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) +
      μ_param * (∫ x, ⟪pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u) x -
          pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ v) x,
        gradientLqOnVL hd hΩ hqp Γ₁ u x - gradientLqOnVL hd hΩ hqp Γ₁ v x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hq).symm.lt.le
  have hsub := congrArg (fun φ : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) ↦ φ (u - v))
    (congrArg₂ (· - ·) (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param u)
      (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param v))
  exact hsub.trans <| (sub_add_smul_strongDual_apply _ _ _ _ μ_param (u - v)).trans <|
    congrArg₂ (· + μ_param * ·)
      (lpInnerPairingPullbackL_sub_apply hp (gradientOnVL hd hΩ p Γ₁) _ _ u v)
      (lpInnerPairingPullbackL_sub_apply hq (gradientLqOnVL hd hΩ hqp Γ₁) _ _ u v)

/-- `pqLaplaceOp` is monotone on `mixedSpaceV` whenever `0 ≤ μ_param`. -/
theorem isMonotoneDualOp_pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {μ_param : ℝ}
    (hμ : 0 ≤ μ_param) : IsMonotoneDualOp (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) := by
  have := fact_one_le_ofReal hq.le
  rw [isMonotoneDualOp_iff]; intro u v
  exact (pqLaplaceOp_sub_apply hd hΩ hp hq hqp Γ₁ μ_param u v).symm ▸
    add_nonneg (integral_inner_pLaplaceFluxLp_sub_nonneg hp _ _)
      (mul_nonneg hμ (integral_inner_pLaplaceFluxLp_sub_nonneg hq _ _))

/-- `pqLaplaceOp` is maximal monotone on `mixedSpaceV` whenever `0 ≤ μ_param`. -/
theorem isMaximalMonotoneDualOp_pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {μ_param : ℝ}
    (hμ : 0 ≤ μ_param) : IsMaximalMonotoneDualOp (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) :=
  isMaximalMonotoneDualOp_of_monotone_hemicontinuous
    (isMonotoneDualOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ hμ)
    (isHemicontinuousOp_of_continuous (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param))

/-- `pqLaplaceOp` is pseudomonotone on `mixedSpaceV` whenever `0 ≤ μ_param`. -/
theorem isPseudomonotoneOp_pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {μ_param : ℝ}
    (hμ : 0 ≤ μ_param) : IsPseudomonotoneOp (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) :=
  isPseudomonotoneOp_of_bounded_hemicontinuous_monotone
    (isBoundedDualOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (isHemicontinuousOp_of_continuous (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param))
    (isMonotoneDualOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ hμ)

/-- `pqLaplaceOp` is strictly monotone on `mixedSpaceV` when `Ω` is preconnected,
`0 < euclideanSurfaceMeasure Ω Γ₁`, and `0 ≤ μ_param`. -/
theorem isStrictlyMonotoneDualOp_pqLaplaceOp
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {μ_param : ℝ}
    (hμ : 0 ≤ μ_param) : IsStrictlyMonotoneDualOp (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) := by
  have := fact_one_le_ofReal hq.le
  obtain ⟨C, hCpos, hC⟩ := exists_poincare_mixedSpaceV hd hΩ hconn p hΓ₁
  rw [isStrictlyMonotoneDualOp_iff]; intro u v hne
  have hgrad_ne : gradientOnVL hd hΩ p Γ₁ u ≠ gradientOnVL hd hΩ p Γ₁ v := fun heq ↦ by
    have h0 : gradNormV (u - v) = 0 := (gradNormV_eq_norm_gradientOnVL (u - v)).trans <|
      (congrArg norm (((gradientOnVL hd hΩ p Γ₁).map_sub u v).trans
        ((congrArg (· - _) heq).trans (sub_self _)))).trans norm_zero
    linarith [h0 ▸ hC (u - v), mul_pos hCpos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
  exact (pqLaplaceOp_sub_apply hd hΩ hp hq hqp Γ₁ μ_param u v).symm ▸
    add_pos_of_pos_of_nonneg (integral_inner_pLaplaceFluxLp_sub_pos_of_ne hp hgrad_ne)
      (mul_nonneg hμ (integral_inner_pLaplaceFluxLp_sub_nonneg hq _ _))

/-- `pqLaplaceOp` satisfies the `(S)_+` property on `mixedSpaceV` when `Ω` is preconnected,
`0 < euclideanSurfaceMeasure Ω Γ₁`, and `0 ≤ μ_param`. -/
theorem isTypeSPlusOp_pqLaplaceOp
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {μ_param : ℝ}
    (hμ : 0 ≤ μ_param) : IsTypeSPlusOp (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param) := by
  have := fact_one_le_ofReal hq.le
  obtain ⟨C, hCpos, hC⟩ := exists_poincare_mixedSpaceV hd hΩ hconn p hΓ₁
  let A := pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param
  let Gp := gradientOnVL hd hΩ p Γ₁
  change IsTypeSPlusOp A
  rw [isTypeSPlusOp_iff_eventually]; intro u u₀ hweak hlimsup
  let D : ℕ → ℝ := fun n ↦ ∫ x, ⟪pLaplaceFluxLp hp (Gp (u n)) x - pLaplaceFluxLp hp (Gp u₀) x,
    Gp (u n) x - Gp u₀ x⟫_ℝ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hD_nn (n : ℕ) : 0 ≤ D n := integral_inner_pLaplaceFluxLp_sub_nonneg hp _ _
  have hD_le (n : ℕ) : D n ≤ A (u n) (u n - u₀) - A u₀ (u n - u₀) := by
    have hsplit := pqLaplaceOp_sub_apply hd hΩ hp hq hqp Γ₁ μ_param (u n) u₀
    have hq_nn : 0 ≤ μ_param * ∫ x, ⟪pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ (u n)) x -
        pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u₀) x,
        gradientLqOnVL hd hΩ hqp Γ₁ (u n) x - gradientLqOnVL hd hΩ hqp Γ₁ u₀ x⟫_ℝ
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      mul_nonneg hμ (integral_inner_pLaplaceFluxLp_sub_nonneg hq _ _)
    have hsub : (A (u n) - A u₀) (u n - u₀) = A (u n) (u n - u₀) - A u₀ (u n - u₀) := rfl
    linarith [hsplit]
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 := hlimsup (ε / 2) (half_pos hε)
    have h2 : Tendsto (fun n ↦ A u₀ (u n - u₀)) atTop (𝓝 0) := by
      simpa using tendsto_apply_sub_of_tendsto_toWeakSpace u₀ hweak (A u₀)
    filter_upwards [h1, (Metric.tendsto_nhds.mp h2) (ε / 2) (half_pos hε)] with n hn1 hn2
    rw [Real.dist_eq, sub_zero, abs_lt] at hn2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nn n)]; linarith [hD_le n]
  have hbdd_G : IsBounded (range fun n ↦ Gp (u n)) :=
    range_comp Gp u ▸ Gp.lipschitzWith.isBounded_image hweak.isBounded_range_of_toWeakSpace
  have hG_lim := tendsto_lp_of_tendsto_integral_inner_pLaplaceFluxLp_sub hp hbdd_G hD_lim
  have hnorm_G : Tendsto (fun n ↦ C⁻¹ * gradNormV (u n - u₀)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ C⁻¹ * ‖Gp (u n) - Gp u₀‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hG_lim).const_mul C⁻¹
    exact hlim.congr fun n ↦ congrArg (C⁻¹ * ·) (((congrArg norm (Gp.map_sub (u n) u₀)).symm).trans
      (gradNormV_eq_norm_gradientOnVL (u n - u₀)).symm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_G
  calc ‖u n - u₀‖ = C⁻¹ * (C * ‖u n - u₀‖) := by rw [inv_mul_cancel_left₀ hCpos.ne']
    _ ≤ C⁻¹ * gradNormV (u n - u₀) :=
          mul_le_mul_of_nonneg_left (hC (u n - u₀)) (inv_nonneg.mpr hCpos.le)

/-- Combined properties of the `(p, q)`-Laplacian operator `pqLaplaceOp` for `0 < μ_param` and
`1 < q < p`: boundedness, norm continuity, strict monotonicity, maximal monotonicity, and the
`(S)_+` property on `mixedSpaceV`. -/
theorem proposition6_pqLaplaceOp
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hq : 1 < q)
    (hqlt : q < p) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {μ_param : ℝ}
    (hμ : 0 < μ_param) :
    IsBoundedDualOp (pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param) ∧
      Continuous (pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param) ∧
      IsStrictlyMonotoneDualOp (pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param) ∧
      IsMaximalMonotoneDualOp (pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param) ∧
      IsTypeSPlusOp (pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param) :=
  ⟨isBoundedDualOp_pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param,
    continuous_pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ μ_param,
    isStrictlyMonotoneDualOp_pqLaplaceOp hd hΩ hconn (hq.trans hqlt) hq hqlt.le Γ₁ hΓ₁ hμ.le,
    isMaximalMonotoneDualOp_pqLaplaceOp hd hΩ (hq.trans hqlt) hq hqlt.le Γ₁ hμ.le,
    isTypeSPlusOp_pqLaplaceOp hd hΩ hconn (hq.trans hqlt) hq hqlt.le Γ₁ hΓ₁ hμ.le⟩

end PQLaplaceProperties

/-! ### 2. Operator Properties of `reactionOp` and `robinBoundaryOp`, and Coercivity -/

section ReactionAndRobinProperties

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Dual operator-norm estimate for `reactionOp`:
`‖B u‖ ≤ |β| * ‖sobolevEmbedThetaL‖ ^ θ * ‖u‖ ^ (θ - 1)`. -/
theorem norm_reactionOp_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    ‖reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u‖ ≤
      |β| * ‖sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub‖ ^ θ * ‖u‖ ^ (θ - 1) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hθ1).symm.lt.le
  let T := sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub
  exact (((congrArg norm
      (reactionOp_eq_comp_sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub β u)).trans_le
    (norm_smul_lpPairingPullbackL_le hθ1 T β (signedPowerLp hθ1 (T u)))).trans_eq
    (congrArg (|β| * ·) (congrArg (· * ‖T‖) (norm_signedPowerLp hθ1 (T u))))).trans
    (abs_mul_rpow_sub_one_mul_le hθ1 (norm_nonneg T) (norm_nonneg u) (norm_nonneg (T u))
      (T.le_opNorm u))

/-- `reactionOp` is a bounded dual-valued operator on `mixedSpaceV`. -/
theorem isBoundedDualOp_reactionOp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) :
    IsBoundedDualOp (reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β) := by
  rw [isBoundedDualOp_iff_forall_norm_le]; intro R hR
  let T := sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub
  refine ⟨|β| * ‖T‖ ^ θ * R ^ (θ - 1), by positivity, fun u hu ↦
    (norm_reactionOp_le hd hΩ hp Γ₁ hθ1 hθ_sub β u).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg u) hu (sub_pos.mpr hθ1).le) (by positivity)⟩

/-- `reactionOp` is norm-to-norm continuous on `mixedSpaceV`. -/
theorem continuous_reactionOp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) :
    Continuous (reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hθ1).symm.lt.le
  rw [funext (reactionOp_eq_comp_sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub β)]
  exact ((lpPairingPullbackL hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub)).continuous.comp
    ((continuous_signedPowerLp hθ1).comp
      (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub).continuous)).const_smul β

/-- Complete continuity of `reactionOp`: weak convergence `u_n ⇀ u₀` in `mixedSpaceV` implies
norm convergence `B (u_n) → B u₀` in `StrongDual ℝ mixedSpaceV`. -/
theorem tendsto_reactionOp_of_tendsto_toWeakSpace {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ)
    {u : ℕ → mixedSpaceV hd hΩ p Γ₁} {u₀ : mixedSpaceV hd hΩ p Γ₁}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (mixedSpaceV hd hΩ p Γ₁) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (mixedSpaceV hd hΩ p Γ₁) u₀))) :
    Tendsto (fun n ↦ reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β (u n)) atTop
      (𝓝 (reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₀)) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hθ1).symm.lt.le
  simp_rw [reactionOp_eq_comp_sobolevEmbedThetaL]
  exact (tendsto_lpPairingPullbackL_comp_of_isCompactOperator hθ1
    (isCompactOperator_sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub)
    (continuous_signedPowerLp hθ1) hweak).const_smul β

/-- `reactionOp` is monotone on `mixedSpaceV` whenever `0 ≤ β`. -/
theorem isMonotoneDualOp_reactionOp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {β : ℝ} (hβ : 0 ≤ β) :
    IsMonotoneDualOp (reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hθ1).symm.lt.le
  rw [isMonotoneDualOp_iff]; intro u v
  have hsub := (congrArg (fun φ : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) ↦ φ (u - v))
    (congrArg₂ (· - ·) (reactionOp_eq_comp_sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub β u)
      (reactionOp_eq_comp_sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub β v))).trans
    (smul_lpPairingPullbackL_sub_apply hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub) β _ _ u v)
  exact hsub.symm ▸ mul_nonneg hβ (integral_signedPowerLp_sub_mul_nonneg hθ1 _ _)

/-- `reactionOp` is pseudomonotone on `mixedSpaceV` by boundedness and complete continuity. -/
theorem isPseudomonotoneOp_reactionOp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) :
    IsPseudomonotoneOp (reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β) :=
  isPseudomonotoneOp_of_bounded_of_tendsto_weak
    (isBoundedDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    fun _ _ hweak ↦ tendsto_reactionOp_of_tendsto_toWeakSpace hd hΩ hp Γ₁ hθ1 hθ_sub β hweak

/-- Diagonal pairing identity `⟨B u, u⟩ = β * ‖sobolevEmbedThetaL u‖ ^ θ`. -/
theorem reactionOp_self_eq {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) (β : ℝ) (u : mixedSpaceV hd hΩ p Γ₁) :
    reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u u =
      β * ‖sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u‖ ^ θ := by
  rw [reactionOp_apply_signedPowerLp, integral_signedPowerLp_mul_self hθ1]

/-- Nonnegativity `0 ≤ ⟨B u, u⟩` when `0 ≤ β`. -/
theorem reactionOp_self_nonneg {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {β : ℝ} (hβ : 0 ≤ β)
    (u : mixedSpaceV hd hΩ p Γ₁) : 0 ≤ reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u u := by
  rw [reactionOp_self_eq]; exact mul_nonneg hβ (Real.rpow_nonneg (norm_nonneg _) _)

/-- Polynomial dual-norm growth bound for `robinBoundaryOp`:
`∃ C₀ C₁ ≥ 0, ∀ u, ‖L u‖ ≤ C₀ + C₁ * ‖u‖ ^ (p - 1)`. -/
theorem exists_norm_robinBoundaryOp_le {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ u : mixedSpaceV hd hΩ p Γ₁,
      ‖robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u‖ ≤ C₀ + C₁ * ‖u‖ ^ (p - 1) := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨c₀, c₁, hc₀, hc₁, hc⟩ := exists_norm_robinNemytskiiLp_le hp hl
  let T := traceOnVL hd hΩ p Γ₁ Γ₃
  refine ⟨c₀ * ‖T‖, c₁ * ‖T‖ ^ p, by positivity, by positivity, fun u ↦ ?_⟩
  exact (((congrArg norm (robinBoundaryOp_eq_comp_traceOnVL hd hΩ hp Γ₁ Γ₃ hl u)).trans_le
    (norm_lpPairingPullbackL_le hp T (robinNemytskiiLp hp hl (T u)))).trans
    (mul_le_mul_of_nonneg_right (hc (T u)) (norm_nonneg T))).trans
    (add_mul_rpow_sub_one_mul_le hp hc₁ (norm_nonneg T) (norm_nonneg u) (norm_nonneg (T u))
      (T.le_opNorm u))

/-- `robinBoundaryOp` is a bounded dual-valued operator on `mixedSpaceV`. -/
theorem isBoundedDualOp_robinBoundaryOp {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    IsBoundedDualOp (robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hC⟩ := exists_norm_robinBoundaryOp_le hd hΩ hp Γ₁ Γ₃ hl
  rw [isBoundedDualOp_iff_forall_norm_le]; intro R hR
  exact ⟨C₀ + C₁ * R ^ (p - 1), by positivity, fun u hu ↦ (hC u).trans <| add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg u) hu (sub_pos.mpr hp).le) hC₁)⟩

/-- `robinBoundaryOp` is norm-to-norm continuous on `mixedSpaceV`. -/
theorem continuous_robinBoundaryOp {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    Continuous (robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  rw [funext (robinBoundaryOp_eq_comp_traceOnVL hd hΩ hp Γ₁ Γ₃ hl)]
  exact (lpPairingPullbackL hp (traceOnVL hd hΩ p Γ₁ Γ₃)).continuous.comp
    ((continuous_robinNemytskiiLp hp hl).comp (traceOnVL hd hΩ p Γ₁ Γ₃).continuous)

/-- Complete continuity of `robinBoundaryOp`: weak convergence `u_n ⇀ u₀` in `mixedSpaceV` implies
norm convergence `L (u_n) → L u₀` in `StrongDual ℝ mixedSpaceV`. -/
theorem tendsto_robinBoundaryOp_of_tendsto_toWeakSpace {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {u : ℕ → mixedSpaceV hd hΩ p Γ₁} {u₀ : mixedSpaceV hd hΩ p Γ₁}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (mixedSpaceV hd hΩ p Γ₁) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (mixedSpaceV hd hΩ p Γ₁) u₀))) :
    Tendsto (fun n ↦ robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl (u n)) atTop
      (𝓝 (robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₀)) := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  simp_rw [robinBoundaryOp_eq_comp_traceOnVL]
  exact tendsto_lpPairingPullbackL_comp_of_isCompactOperator hp
    (isCompactOperator_traceOnVL hd hΩ hp Γ₁ Γ₃) (continuous_robinNemytskiiLp hp hl) hweak

/-- `robinBoundaryOp` is monotone on `mixedSpaceV`. -/
theorem isMonotoneDualOp_robinBoundaryOp {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    IsMonotoneDualOp (robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  rw [isMonotoneDualOp_iff]
  intro u v
  have hsub := (congrArg (fun φ : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) ↦ φ (u - v))
    (congrArg₂ (· - ·) (robinBoundaryOp_eq_comp_traceOnVL hd hΩ hp Γ₁ Γ₃ hl u)
      (robinBoundaryOp_eq_comp_traceOnVL hd hΩ hp Γ₁ Γ₃ hl v))).trans
    (lpPairingPullbackL_sub_apply hp (traceOnVL hd hΩ p Γ₁ Γ₃) _ _ u v)
  exact hsub.symm ▸ integral_robinNemytskiiLp_sub_mul_nonneg hp hl _ _

/-- `robinBoundaryOp` is pseudomonotone on `mixedSpaceV`. -/
theorem isPseudomonotoneOp_robinBoundaryOp {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    IsPseudomonotoneOp (robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) :=
  isPseudomonotoneOp_of_bounded_of_tendsto_weak
    (isBoundedDualOp_robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl)
    fun _ _ hweak ↦ tendsto_robinBoundaryOp_of_tendsto_toWeakSpace hd hΩ hp Γ₁ Γ₃ hl hweak

private lemma traceOnVL_sub_ae_eq_of_mem_dirichletSetK {p b : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) (u : mixedSpaceV hd hΩ p Γ₁)
    {w : mixedSpaceV hd hΩ p Γ₁} (hw : w ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) :
    traceOnVL hd hΩ p Γ₁ Γ₃ (u - w) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃]
      fun x ↦ traceOnVL hd hΩ p Γ₁ Γ₃ u x - b := by
  have hmap := congrArg (fun F : Lp ℝ (ENNReal.ofReal p) _ ↦ (F : _ → _))
    ((traceOnVL hd hΩ p Γ₁ Γ₃).map_sub u w)
  filter_upwards [Lp.coeFn_sub (traceOnVL hd hΩ p Γ₁ Γ₃ u) (traceOnVL hd hΩ p Γ₁ Γ₃ w),
    (mem_dirichletSetK_iff hd hΩ p Γ₁ Γ₃ b w).mp hw] with x h1 h2
  exact (congrFun hmap x).trans (h1.trans (congrArg (traceOnVL hd hΩ p Γ₁ Γ₃ u x - ·) h2))

private lemma robinNemytskiiLp_mul_sub_ae_eq_zero {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ} (hp : 1 < p)
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    {w diff : Lp ℝ (ENNReal.ofReal p) ν} (hdiff : diff =ᵐ[ν] fun x ↦ w x - b)
    (h0 : ∫ x, robinNemytskiiLp hp hl w x * diff x ∂ν = 0) :
    w =ᵐ[ν] fun _ ↦ b := by
  have hzero_iff := (isRobinBoundaryKernel_iff.mp hl).2.2.2.2
  have hnn : 0 ≤ᵐ[ν] fun x ↦ robinNemytskiiLp hp hl w x * diff x := by
    filter_upwards [robinNemytskiiLp_ae_eq hp hl w, hdiff, robinBoundaryKernel_sub_mul_nonneg hl,
      robinBoundaryKernel_apply_eq_zero hl] with x hN hx hmono hzero
    have hge := hmono (w x) b
    rw [hzero, sub_zero] at hge
    exact (congrArg₂ (· * ·) hN hx).symm ▸ hge
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_robinNemytskiiLp_mul hp hl w diff)).mp h0
  filter_upwards [hae0, robinNemytskiiLp_ae_eq hp hl w, hdiff, hzero_iff] with
    x hzero hN hx hiff
  have hprod : l x (w x) * (w x - b) = 0 := (congrArg₂ (· * ·) hN hx).symm.trans hzero
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact (hiff (w x)).mp h1
  · exact sub_eq_zero.mp h2

/-- Nonnegativity of `⟨L u, u - w⟩` for every `u ∈ V` and `w ∈ K` (`γ_{Γ₃} w = b` a.e.). -/
theorem robinBoundaryOp_sub_nonneg_of_mem_dirichletSetK {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (u : mixedSpaceV hd hΩ p Γ₁) {w : mixedSpaceV hd hΩ p Γ₁}
    (hw : w ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) :
    0 ≤ robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u (u - w) := by
  rw [robinBoundaryOp_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [traceOnVL_sub_ae_eq_of_mem_dirichletSetK hd hΩ Γ₁ Γ₃ u hw,
    robinBoundaryKernel_sub_mul_nonneg hl, robinBoundaryKernel_apply_eq_zero hl] with
    x hx hmono hzero
  have hge := hmono (traceOnVL hd hΩ p Γ₁ Γ₃ u x) b
  rw [hzero, sub_zero] at hge
  exact (congrArg (l x (traceOnVL hd hΩ p Γ₁ Γ₃ u x) * ·) hx).symm ▸ hge

/-- Membership in `dirichletSetK` from `⟨L u, u - w⟩ ≤ 0` for any reference `w ∈ K`. -/
theorem mem_dirichletSetK_of_robinBoundaryOp_sub_le_zero {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {u w : mixedSpaceV hd hΩ p Γ₁} (hw : w ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b)
    (hle : robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u (u - w) ≤ 0) :
    u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have h0 : ∫ x, robinNemytskiiLp hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u) x *
        traceOnVL hd hΩ p Γ₁ Γ₃ (u - w) x
      ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃ = 0 :=
    (robinBoundaryOp_apply_robinNemytskiiLp hd hΩ hp Γ₁ Γ₃ hl u (u - w)).symm.trans
      (le_antisymm hle (robinBoundaryOp_sub_nonneg_of_mem_dirichletSetK hd hΩ hp Γ₁ Γ₃ hl u hw))
  exact (mem_dirichletSetK_iff hd hΩ p Γ₁ Γ₃ b u).mpr
    (robinNemytskiiLp_mul_sub_ae_eq_zero hp hl
      (traceOnVL_sub_ae_eq_of_mem_dirichletSetK hd hΩ Γ₁ Γ₃ u hw) h0)

private lemma exists_robinNemytskiiLp_self_ge {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ w : Lp ℝ (ENNReal.ofReal p) ν,
      -(C₁ + C₂ * ‖w‖ ^ (p - 1)) ≤ ∫ x, robinNemytskiiLp hp hl w x * w x ∂ν := by
  let bLp : Lp ℝ (ENNReal.ofReal p) ν := (memLp_const b).toLp (fun _ ↦ b)
  obtain ⟨c₀, c₁, hc₀, hc₁, hc⟩ := exists_norm_robinNemytskiiLp_le hp hl
  refine ⟨c₀ * ‖bLp‖, c₁ * ‖bLp‖, by positivity, by positivity, fun w ↦ ?_⟩
  have hsplit : (∫ x, robinNemytskiiLp hp hl w x * w x ∂ν) =
      (∫ x, robinNemytskiiLp hp hl w x * (w - bLp) x ∂ν) +
        (∫ x, robinNemytskiiLp hp hl w x * bLp x ∂ν) := by
    rw [← integral_add (integrable_robinNemytskiiLp_mul hp hl w (w - bLp))
      (integrable_robinNemytskiiLp_mul hp hl w bLp)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub w bLp] with x hx
    rw [hx, Pi.sub_apply]; ring
  have hfirst : 0 ≤ ∫ x, robinNemytskiiLp hp hl w x * (w - bLp) x ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [robinNemytskiiLp_ae_eq hp hl w, Lp.coeFn_sub w bLp,
      (memLp_const b).coeFn_toLp, robinBoundaryKernel_sub_mul_nonneg hl,
      robinBoundaryKernel_apply_eq_zero hl] with x hN hsub hb hmono hzero
    have hge := hmono (w x) b
    rw [hzero, sub_zero] at hge
    exact (congrArg₂ (· * ·) hN (hsub.trans (congrArg (w x - ·) hb))).symm ▸ hge
  have hsecond : |∫ x, robinNemytskiiLp hp hl w x * bLp x ∂ν| ≤
      c₀ * ‖bLp‖ + c₁ * ‖bLp‖ * ‖w‖ ^ (p - 1) := by
    calc |∫ x, robinNemytskiiLp hp hl w x * bLp x ∂ν|
        ≤ ‖robinNemytskiiLp hp hl w‖ * ‖bLp‖ :=
            abs_integral_robinNemytskiiLp_mul_le hp hl w bLp
      _ ≤ (c₀ + c₁ * ‖w‖ ^ (p - 1)) * ‖bLp‖ :=
            mul_le_mul_of_nonneg_right (hc w) (norm_nonneg bLp)
      _ = c₀ * ‖bLp‖ + c₁ * ‖bLp‖ * ‖w‖ ^ (p - 1) := by ring
  linarith [neg_le_of_abs_le hsecond]

/-- Lower bound on the diagonal Robin boundary pairing `⟨L u, u⟩`:
`∃ C₁ C₂ ≥ 0, ∀ u, -(C₁ + C₂ * ‖u‖ ^ (p - 1)) ≤ ⟨L u, u⟩`. -/
theorem exists_robinBoundaryOp_self_ge {p b : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ u : mixedSpaceV hd hΩ p Γ₁,
      -(C₁ + C₂ * ‖u‖ ^ (p - 1)) ≤ robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u u := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := exists_robinNemytskiiLp_self_ge hp hl
  let T := traceOnVL hd hΩ p Γ₁ Γ₃
  refine ⟨c₁, c₂ * ‖T‖ ^ (p - 1), hc₁, mul_nonneg hc₂ (Real.rpow_nonneg (norm_nonneg T) _),
    fun u ↦ ?_⟩
  exact (neg_le_neg (add_le_add le_rfl (mul_rpow_le_of_le_mul (sub_pos.mpr hp).le hc₂
    (norm_nonneg T) (norm_nonneg u) (norm_nonneg (T u)) (T.le_opNorm u)))).trans
    ((hc (T u)).trans_eq (robinBoundaryOp_apply_robinNemytskiiLp hd hΩ hp Γ₁ Γ₃ hl u u).symm)

/-- Quantitative coercive energy lower bound for `A + B + α • L` on `mixedSpaceV`:
`∃ c₀ > 0, C₀ ≥ 0, ∀ u, c₀ * ‖u‖ ^ p - C₀ ≤ ⟨A u, u⟩ + ⟨B u, u⟩ + α * ⟨L u, u⟩`. -/
theorem exists_robin_coercive_lower_bound
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q b : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ u : mixedSpaceV hd hΩ p Γ₁,
      c₀ * ‖u‖ ^ p - C₀ ≤
        pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u u +
          reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u u +
          α * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u u := by
  have h1 := exists_poincare_mixedSpaceV hd hΩ hconn p hΓ₁
  have h2 := exists_robinBoundaryOp_self_ge (b := b) hd hΩ hp Γ₁ Γ₃ hl
  rcases h1 with ⟨cP, hcP_pos, hcP⟩
  rcases h2 with ⟨C₁, C₂, hC₁, hC₂, hL⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  exact robin_coercive_op_bound
    (A := pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (B := reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (L := robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) hp hcP_pos hC₁ hC₂ hα
    (fun u ↦ ((Real.mul_rpow hcP_pos.le (norm_nonneg u)).symm.trans_le
      (Real.rpow_le_rpow (mul_nonneg hcP_pos.le (norm_nonneg u)) (hcP u) hp0.le)).trans
      (gradNormV_rpow_le_pqLaplaceOp_self hd hΩ hp hq hqp Γ₁ hμ u))
    (reactionOp_self_nonneg hd hΩ hp Γ₁ hθ1 hθ_sub hβ) hL

/-- Coercivity of `A + B + α • L` on `mixedSpaceV` when `Ω` is preconnected,
`0 < euclideanSurfaceMeasure Ω Γ₁`, `0 ≤ μ_param`, `0 ≤ β`, and `0 ≤ α`. -/
theorem isCoerciveDualOp_pqLaplace_add_reaction_add_robin
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q b : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l) :
    IsCoerciveDualOp fun u : mixedSpaceV hd hΩ p Γ₁ ↦
      pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u +
        reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u +
        α • robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u := by
  have hex := exists_robin_coercive_lower_bound (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₃ hΓ₁ hθ1
    hθ_sub hμ hβ hα hl
  rcases hex with ⟨c₀, C₀, hc₀, hC₀, hbound⟩
  exact isCoerciveDualOp_add_add_smul_of_rpow_lower_bound
    (A := pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (B := reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (L := robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl) hp hc₀ hC₀ hbound

/-- Shifted coercive lower bound for `A + B` relative to any fixed reference element `u₀ ∈ V`,
valid for all subcritical exponents `1 < θ < p*` (including `θ > p`):
`∃ c₀ > 0, C₀ ≥ 0, ∀ u, c₀ * ‖u‖ ^ p - C₀ ≤ ⟨A u, u - u₀⟩ + ⟨B u, u - u₀⟩`. -/
theorem exists_pqLaplace_add_reaction_shifted_lower_bound
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β)
    (u₀ : mixedSpaceV hd hΩ p Γ₁) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ u : mixedSpaceV hd hΩ p Γ₁,
      c₀ * ‖u‖ ^ p - C₀ ≤
        pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u (u - u₀) +
          reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u (u - u₀) := by
  have := fact_one_le_ofReal hq.le
  have h1 := exists_poincare_mixedSpaceV hd hΩ hconn p hΓ₁
  rcases h1 with ⟨cP, hcP_pos, hcP⟩
  let Gq := gradientLqOnVL hd hΩ hqp Γ₁
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine shifted_coercive_op_bound hp hq hqp hcP_pos
    (mul_nonneg (abs_nonneg μ_param) (Real.rpow_nonneg (norm_nonneg Gq) q))
    (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ) u₀
    (fun u ↦ ((Real.mul_rpow hcP_pos.le (norm_nonneg u)).symm.trans_le
      (Real.rpow_le_rpow (mul_nonneg hcP_pos.le (norm_nonneg u)) (hcP u) hp0.le)).trans
      (gradNormV_rpow_le_pqLaplaceOp_self hd hΩ hp hq hqp Γ₁ hμ u))
    (fun u ↦ (norm_pqLaplaceOp_le hd hΩ hp hq hqp Γ₁ μ_param u).trans <| add_le_add
      (Real.rpow_le_rpow (gradNormV_nonneg u) (gradNormV_le_norm hd u) (sub_pos.mpr hp).le)
      ((mul_assoc |μ_param| (‖Gq u‖ ^ (q - 1)) ‖Gq‖).trans_le <|
        abs_mul_rpow_sub_one_mul_le hq (norm_nonneg Gq) (norm_nonneg u)
          (norm_nonneg (Gq u)) (Gq.le_opNorm u)))

end ReactionAndRobinProperties

/-! ### 3. Unique Solvability of Problems 2 and 1, and Penalty Convergence `α_n → ∞` -/

section SolvabilityAndPenaltyConvergence

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Unique solvability of Problem 2 in `mixedSpaceV` for arbitrary `g ∈ L^{p'}(Ω)`,
`r ∈ L^{p'}(Γ₂)`, and nonnegative parameters `μ_param, β, α ≥ 0`. -/
theorem existsUnique_weakSolutionProblem2_V
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ∃! u : mixedSpaceV hd hΩ p Γ₁, IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
      (u : W1p volume Ω (ENNReal.ofReal p)) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨u, hu, huniq⟩ := existsUnique_add_add_smul_eq
    (surjective_inclusionInDoubleDual_mixedSpaceV hd hΩ hp Γ₁) hα
    (isPseudomonotoneOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ hμ)
    (isStrictlyMonotoneDualOp_pqLaplaceOp hd hΩ hconn hp hq hqp Γ₁ hΓ₁ hμ)
    (isPseudomonotoneOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ)
    (isBoundedDualOp_robinBoundaryOp (b := b) hd hΩ hp Γ₁ Γ₃ hl)
    (continuous_robinBoundaryOp (b := b) hd hΩ hp Γ₁ Γ₃ hl)
    (isMonotoneDualOp_robinBoundaryOp (b := b) hd hΩ hp Γ₁ Γ₃ hl)
    (isCoerciveDualOp_pqLaplace_add_reaction_add_robin (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₃ hΓ₁
      hθ1 hθ_sub hμ hβ hα hl) (sourceFunctional hd hΩ hp Γ₁ Γ₂ g r)
  exact ⟨u, (isWeakSolutionProblem2_iff_operator_eq (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
    μ_param β α hl g r u).mpr hu, fun v hv ↦ huniq v
      ((isWeakSolutionProblem2_iff_operator_eq (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
        μ_param β α hl g r v).mp hv)⟩

/-- Unique solvability of Problem 2 in `W^{1,p}(Ω)` for arbitrary `g ∈ L^{p'}(Ω)`,
`r ∈ L^{p'}(Γ₂)`, and nonnegative parameters `μ_param, β, α ≥ 0`. -/
theorem existsUnique_weakSolutionProblem2
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 ≤ α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ∃! u : W1p volume Ω (ENNReal.ofReal p),
      IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_weakSolutionProblem2_V (b := b) hd hΩ hconn hp hq hqp
    Γ₁ Γ₂ Γ₃ hΓ₁ hθ1 hθ_sub hμ hβ hα hl g r
  exact ⟨u.1, hu, fun v hv ↦ congrArg Subtype.val
    (huniq ⟨v, (mem_mixedSpaceV_iff hd hΩ p Γ₁ v).mpr (isWeakSolutionProblem2_iff.mp hv).1⟩ hv)⟩

/-- Unique solvability of Problem 1 in `mixedSpaceV` under nonemptiness of `dirichletSetK`,
for arbitrary `g ∈ L^{p'}(Ω)`, `r ∈ L^{p'}(Γ₂)`, and `μ_param, β ≥ 0`. -/
theorem existsUnique_weakSolutionProblem1_V_of_nonempty
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hK : (dirichletSetK hd hΩ p Γ₁ Γ₃ b).Nonempty)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ∃! u : mixedSpaceV hd hΩ p Γ₁, IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
      (u : W1p volume Ω (ENNReal.ofReal p)) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨u₀, hu₀⟩ := hK
  have hsh := exists_pqLaplace_add_reaction_shifted_lower_bound hd hΩ hconn hp hq hqp Γ₁ hΓ₁
    hθ1 hθ_sub hμ hβ u₀
  rcases hsh with ⟨c₀, C₀, hc₀, hC₀, hshift⟩
  obtain ⟨u, hu, huniq⟩ := existsUnique_constrained_variational_eq
    (K := dirichletSetK hd hΩ p Γ₁ Γ₃ b) (K₀ := dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃)
    (surjective_inclusionInDoubleDual_dirichletSubmoduleK0 hd hΩ hp Γ₁ Γ₃) u₀
    (fun w ↦ add_mem_dirichletSetK_iff hd hu₀)
    (fun u₁ u₂ hu₁ hu₂ ↦ sub_mem_dirichletSubmoduleK0_of_mem_dirichletSetK hd hu₁ hu₂)
    hp hc₀ hC₀
    (isBoundedDualOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (isStrictlyMonotoneDualOp_pqLaplaceOp hd hΩ hconn hp hq hqp Γ₁ hΓ₁ hμ)
    (isBoundedDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (continuous_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ)
    hshift (sourceFunctional hd hΩ hp Γ₁ Γ₂ g r)
  exact ⟨u, (isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
    μ_param β b g r u).mpr hu, fun v hv ↦ huniq v
      ((isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
        μ_param β b g r v).mp hv)⟩

/-- Unique solvability of Problem 1 in `mixedSpaceV` when `closure Γ₁` and `closure Γ₃` are
disjoint, for arbitrary `g ∈ L^{p'}(Ω)`, `r ∈ L^{p'}(Γ₂)`, and `μ_param, β ≥ 0`. -/
theorem existsUnique_weakSolutionProblem1_V
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))} (Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {μ_param β : ℝ} (hμ : 0 ≤ μ_param)
    (hβ : 0 ≤ β) (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ∃! u : mixedSpaceV hd hΩ p Γ₁, IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
      (u : W1p volume Ω (ENNReal.ofReal p)) :=
  existsUnique_weakSolutionProblem1_V_of_nonempty hd hΩ hconn hp hq hqp Γ₁ Γ₂ Γ₃ hΓ₁
    hθ1 hθ_sub hμ hβ (nonempty_dirichletSetK_of_disjoint_closure hd hΩ p hsep b) g r

/-- Unique solvability of Problem 1 in `W^{1,p}(Ω)` under nonemptiness of `dirichletSetK`,
for arbitrary `g ∈ L^{p'}(Ω)`, `r ∈ L^{p'}(Γ₂)`, and `μ_param, β ≥ 0`. -/
theorem existsUnique_weakSolutionProblem1_of_nonempty
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hK : (dirichletSetK hd hΩ p Γ₁ Γ₃ b).Nonempty)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ∃! u : W1p volume Ω (ENNReal.ofReal p),
      IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r u := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_weakSolutionProblem1_V_of_nonempty hd hΩ hconn hp hq hqp
    Γ₁ Γ₂ Γ₃ hΓ₁ hθ1 hθ_sub hμ hβ hK g r
  exact ⟨u.1, hu, fun v hv ↦ congrArg Subtype.val
    (huniq ⟨v, (mem_mixedSpaceV_iff hd hΩ p Γ₁ v).mpr (isWeakSolutionProblem1_iff.mp hv).1⟩ hv)⟩

/-- Unique solvability of Problem 1 in `W^{1,p}(Ω)` when `closure Γ₁` and `closure Γ₃` are
disjoint, for arbitrary `g ∈ L^{p'}(Ω)`, `r ∈ L^{p'}(Γ₂)`, and `μ_param, β ≥ 0`. -/
theorem existsUnique_weakSolutionProblem1
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N))} (Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    (hsep : Disjoint (closure Γ₁) (closure Γ₃)) {θ : ℝ} (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)]
    (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p) {μ_param β : ℝ} (hμ : 0 ≤ μ_param)
    (hβ : 0 ≤ β) (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)) :
    ∃! u : W1p volume Ω (ENNReal.ofReal p),
      IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r u :=
  existsUnique_weakSolutionProblem1_of_nonempty hd hΩ hconn hp hq hqp Γ₁ Γ₂ Γ₃ hΓ₁
    hθ1 hθ_sub hμ hβ (nonempty_dirichletSetK_of_disjoint_closure hd hΩ p hsep b) g r

/-- Strong convergence in `mixedSpaceV` of weak solutions of Problem 2 to a weak solution `u_inf`
of Problem 1 as the Robin penalty parameter `α_seq n → +∞`, for arbitrary `g ∈ L^{p'}(Ω)` and
`r ∈ L^{p'}(Γ₂)`. -/
theorem tendsto_weakSolutionProblem2_atTop_of_nonempty
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    {u_inf : mixedSpaceV hd hΩ p Γ₁}
    (hu_inf : IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
      (u_inf : W1p volume Ω (ENNReal.ofReal p)))
    {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n) (hα_top : Tendsto α_seq atTop atTop)
    {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁}
    (hu_seq : ∀ n : ℕ, IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ (α_seq n) l g r
      (u_seq n : W1p volume Ω (ENNReal.ofReal p))) :
    Tendsto u_seq atTop (𝓝 u_inf) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  obtain ⟨hu_inf_K, hu_inf_var⟩ := (isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp
    Γ₁ Γ₂ Γ₃ hθ1 hθ_sub μ_param β b g r u_inf).mp hu_inf
  have hsh := exists_pqLaplace_add_reaction_shifted_lower_bound hd hΩ hconn hp hq hqp Γ₁ hΓ₁
    hθ1 hθ_sub hμ hβ u_inf
  rcases hsh with ⟨c₀, C₀, hc₀, hC₀, hshift⟩
  exact tendsto_penalty_atTop
    (surjective_inclusionInDoubleDual_mixedSpaceV hd hΩ hp Γ₁)
    (K := dirichletSetK hd hΩ p Γ₁ Γ₃ b) (K₀ := dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃)
    (fun u hu z hz ↦ (add_mem_dirichletSetK_iff hd hu).mpr hz)
    (fun u₁ u₂ hu₁ hu₂ ↦ sub_mem_dirichletSubmoduleK0_of_mem_dirichletSetK hd hu₁ hu₂)
    hp hc₀ hC₀
    (isBoundedDualOp_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (continuous_pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param)
    (isStrictlyMonotoneDualOp_pqLaplaceOp hd hΩ hconn hp hq hqp Γ₁ hΓ₁ hμ)
    (isTypeSPlusOp_pqLaplaceOp hd hΩ hconn hp hq hqp Γ₁ hΓ₁ hμ)
    (isBoundedDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (continuous_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β)
    (isMonotoneDualOp_reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub hβ)
    (fun _ _ hweak ↦
      tendsto_robinBoundaryOp_of_tendsto_toWeakSpace (b := b) hd hΩ hp Γ₁ Γ₃ hl hweak)
    (fun u w hw ↦
      robinBoundaryOp_sub_nonneg_of_mem_dirichletSetK (b := b) hd hΩ hp Γ₁ Γ₃ hl u hw)
    (fun u w hw hle ↦
      mem_dirichletSetK_of_robinBoundaryOp_sub_le_zero (b := b) hd hΩ hp Γ₁ Γ₃ hl hw hle)
    hu_inf_K hu_inf_var hshift hα_pos hα_top fun n v ↦
      (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
        μ_param β (α_seq n) hl g r (u_seq n)).mp (hu_seq n) v

/-- Strong convergence in `mixedSpaceV` of weak solutions of Problem 2 to the weak solution of
Problem 1 as the Robin penalty parameter `α_seq n → +∞`, for arbitrary `g ∈ L^{p'}(Ω)` and
`r ∈ L^{p'}(Γ₂)`. -/
theorem tendsto_weakSolutionProblem2_atTop
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    {u_inf : mixedSpaceV hd hΩ p Γ₁}
    (hu_inf : IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
      (u_inf : W1p volume Ω (ENNReal.ofReal p)))
    {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n) (hα_top : Tendsto α_seq atTop atTop)
    {u_seq : ℕ → mixedSpaceV hd hΩ p Γ₁}
    (hu_seq : ∀ n : ℕ, IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ (α_seq n) l g r
      (u_seq n : W1p volume Ω (ENNReal.ofReal p))) :
    Tendsto u_seq atTop (𝓝 u_inf) :=
  tendsto_weakSolutionProblem2_atTop_of_nonempty (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₂ Γ₃ hΓ₁
    hθ1 hθ_sub hμ hβ hl g r hu_inf hα_pos hα_top hu_seq

/-- Strong convergence in `W^{1,p}(Ω)` of weak solutions of Problem 2 to the weak solution of
Problem 1 as the Robin penalty parameter `α_seq n → +∞`, for arbitrary `g ∈ L^{p'}(Ω)` and
`r ∈ L^{p'}(Γ₂)`. -/
theorem tendsto_weakSolutionProblem2_w1p_atTop
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂))
    {u_inf : W1p volume Ω (ENNReal.ofReal p)}
    (hu_inf : IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r u_inf)
    {α_seq : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α_seq n) (hα_top : Tendsto α_seq atTop atTop)
    {u_seq : ℕ → W1p volume Ω (ENNReal.ofReal p)}
    (hu_seq : ∀ n : ℕ,
      IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ (α_seq n) l g r (u_seq n)) :
    Tendsto u_seq atTop (𝓝 u_inf) := by
  let u_infV : mixedSpaceV hd hΩ p Γ₁ :=
    ⟨u_inf, (mem_mixedSpaceV_iff hd hΩ p Γ₁ u_inf).mpr (isWeakSolutionProblem1_iff.mp hu_inf).1⟩
  let u_seqV : ℕ → mixedSpaceV hd hΩ p Γ₁ := fun n ↦
    ⟨u_seq n,
      (mem_mixedSpaceV_iff hd hΩ p Γ₁ (u_seq n)).mpr (isWeakSolutionProblem2_iff.mp (hu_seq n)).1⟩
  have hV := tendsto_weakSolutionProblem2_atTop_of_nonempty (b := b) hd hΩ hconn hp hq hqp Γ₁ Γ₂
    Γ₃ hΓ₁ hθ1 hθ_sub hμ hβ hl g r (u_inf := u_infV) hu_inf hα_pos hα_top (u_seq := u_seqV) hu_seq
  exact (((mixedSpaceV hd hΩ p Γ₁).subtypeL.continuous).tendsto u_infV).comp hV

end SolvabilityAndPenaltyConvergence

end Papers.arxiv_2309_08458

end
