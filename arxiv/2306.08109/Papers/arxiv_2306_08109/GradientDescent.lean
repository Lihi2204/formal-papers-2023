module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08109.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Gradient Descent Convergence, Moving Slice Minimizers, and Gradient Dominance

Warmup linear convergence of constant-stepsize gradient descent, second-block perturbation bounds,
Lipschitz continuity of slice minimizers, and gradient dominance under partial strong convexity for
`arXiv:2306.08109v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08109.pl_condition`: Polyak–Łojasiewicz inequality
  `2 * μ * (f (x, u) - fStar) ≤ ‖grad₁ f x u‖ ^ 2 ≤ ‖jointGrad f x u‖ ^ 2` on `paramBall u₀ Ru`.
* `Papers.arxiv_2306_08109.sub_second_le_of_lipschitz`: second-argument objective variation bound
  under `L₂`-smooth loss matching and `G₁`-Lipschitz model perturbations.
* `Papers.arxiv_2306_08109.gd_linear_convergence`: ball invariance and linear convergence rate
  `1 - c / (4 * κ)` of partitioned gradient descent `gdIter`.
* `Papers.arxiv_2306_08109.norm_partialMinimizer_sub_le`,
  `Papers.arxiv_2306_08109.norm_partialMinimizer_sub_le_top`: `(G₂ / μ)`-Lipschitz dependence of
  the slice minimizer `partialMinimizer f u` on `u`.
* `Papers.arxiv_2306_08109.norm_grad₂_sq_le_grad₁_sq`: gradient dominance inequality
  `‖grad₂ f x u‖ ^ 2 ≤ (G₁ ^ 2 * L₂ / μ) * ‖grad₁ f x u‖ ^ 2`.
* `Papers.arxiv_2306_08109.errata_gd_conv_zero_radius_counterexample`,
  `Papers.arxiv_2306_08109.errata_minimum_moving_outside_Rx_counterexample`,
  `Papers.arxiv_2306_08109.errata_grad_dominance_zero_radius_counterexample`: concrete
  counterexamples documenting boundary-radius and local-ball conditions.

## Source correspondence

Read against `main.tex` (`arXiv:2306.08109v1`):

* Lemma `\label{lem:PL_condition}`:
  `pl_condition`.
* Lemma `\label{lem:df_du}`:
  `sub_second_le_of_lipschitz`.
* Theorem `\label{theo:gd_conv}`:
  `gd_linear_convergence`.
* Lemma `\label{lem:minimum_moving}`:
  `norm_partialMinimizer_sub_le`, `norm_partialMinimizer_sub_le_top`.
* Lemma `\label{lem:grad_dominance}`:
  `norm_grad₂_sq_le_grad₁_sq`.

## Formalization Notes

1. In `\label{theo:gd_conv}` (`main.tex` line 383) and `\label{lem:grad_dominance}` (`main.tex`
   line 424), when `d₂ ≥ 1`, `Ru = 0`, and `G₁ = 0`, the singleton ball `paramBall u₀ 0 = {u₀}`
   satisfies `IsSecondLipschitz` and `Ru ≥ 0` trivially while leaving ambient `grad₂ f x₀ u₀`
   unconstrained (`errata_gd_conv_zero_radius_counterexample`,
   `errata_grad_dominance_zero_radius_counterexample`); both statements include `0 < Ru ∨ d₂ = 0`.
2. In `\label{lem:minimum_moving}` (`main.tex` line 410), `IsFirstGradSecondLipschitz` bounds
   `‖grad₁ f x u - grad₁ f x v‖` only for `x ∈ paramBall x₀ Rx`, whereas `partialMinimizer f u`
   can lie outside `paramBall x₀ Rx` when `Rx < ⊤`
   (`errata_minimum_moving_outside_Rx_counterexample`); `norm_partialMinimizer_sub_le` makes
   `partialMinimizer f u₁ ∈ paramBall x₀ Rx ∨ partialMinimizer f u₂ ∈ paramBall x₀ Rx` explicit,
   and `norm_partialMinimizer_sub_le_top` specializes to `Rx = ⊤`.
-/

@[expose] public section

namespace Papers.arxiv_2306_08109

open Filter Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc" d:max => EuclideanSpace ℝ (Fin d)

/-! ### Polyak–Łojasiewicz condition and second-block variation bound -/

/-- Under partial `μ`-strong convexity and universal partial optimality, `f` satisfies the
Polyak–Łojasiewicz inequality `2 * μ * (f (x, u) - fStar) ≤ ‖grad₁ f x u‖ ^ 2` and
`‖grad₁ f x u‖ ^ 2 ≤ ‖jointGrad f x u‖ ^ 2` for every `x` and every `u ∈ paramBall u₀ Ru`. -/
theorem pl_condition {d₁ d₂ : ℕ} {f : Euc d₁ × Euc d₂ → ℝ} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
    {μ fStar : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (x : Euc d₁) {u : Euc d₂}
    (hu : u ∈ paramBall u₀ Ru) :
    2 * μ * (f (x, u) - fStar) ≤ ‖grad₁ f x u‖ ^ 2 ∧
      ‖grad₁ f x u‖ ^ 2 ≤ ‖jointGrad f x u‖ ^ 2 := by
  obtain ⟨hμ, hStrong_ineq⟩ := isPartialStronglyConvex_iff.mp hStrong
  refine ⟨?_, le_norm_jointGrad_sq_left f x u⟩
  set xStar : Euc d₁ := partialMinimizer f u
  set g₁ : Euc d₁ := grad₁ f x u
  set yStar : Euc d₁ := x - μ⁻¹ • g₁
  have hfxStar : f (xStar, u) = fStar := hUniv.apply_partialMinimizer_eq hStrong hu
  have hlow_xStar := hStrong_ineq u hu x xStar
  have hy_quad : ∀ y : Euc d₁,
      f (x, u) + ⟪g₁, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 =
        f (x, u) - ‖g₁‖ ^ 2 / (2 * μ) + μ / 2 * ‖y - yStar‖ ^ 2 := fun y ↦ by
    have hy_decomp : y - x = (y - yStar) - μ⁻¹ • g₁ := by dsimp only [yStar]; abel
    rw [hy_decomp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (y - yStar) g₁, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), mul_pow]
    have hμ0 : μ ≠ 0 := hμ.ne'; field_simp; ring
  have hyStar_min : ∀ y : Euc d₁,
      f (x, u) + ⟪g₁, yStar - x⟫_ℝ + μ / 2 * ‖yStar - x‖ ^ 2 ≤
        f (x, u) + ⟪g₁, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 := fun y ↦ by
    rw [hy_quad yStar, hy_quad y, sub_self, norm_zero]
    have hnn : 0 ≤ μ / 2 * ‖y - yStar‖ ^ 2 := by positivity
    linarith
  have hyStar_val : f (x, u) + ⟪g₁, yStar - x⟫_ℝ + μ / 2 * ‖yStar - x‖ ^ 2 =
      f (x, u) - ‖g₁‖ ^ 2 / (2 * μ) := by
    rw [hy_quad yStar, sub_self, norm_zero]; ring
  have hdiv : f (x, u) - fStar ≤ ‖g₁‖ ^ 2 / (2 * μ) := by
    linarith [hyStar_min xStar, hyStar_val, hlow_xStar, hfxStar]
  linarith [(le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hdiv]

/-- Second-block perturbation bound: under `IsLossSmoothMatch` and `IsSecondLipschitz`, for every
`QHat > 0`, `x ∈ paramBall x₀ Rx`, and `u, v ∈ paramBall u₀ Ru`,
`f (x, u) - f (x, v) ≤ QHat⁻¹ * L₂ * (f (x, v) - fStar) + G₁ ^ 2 / 2 * (L₂ + QHat) * ‖u - v‖ ^ 2`.
-/
theorem sub_second_le_of_lipschitz {d₁ d₂ dHat : ℕ} {f : Euc d₁ × Euc d₂ → ℝ}
    {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {L₂ G₁ fStar QHat : ℝ}
    (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁) (hQ : 0 < QHat)
    {x : Euc d₁} (hx : x ∈ paramBall x₀ Rx)
    {u v : Euc d₂} (hu : u ∈ paramBall u₀ Ru) (hv : v ∈ paramBall u₀ Ru) :
    f (x, u) - f (x, v) ≤
      QHat⁻¹ * L₂ * (f (x, v) - fStar) + G₁ ^ 2 / 2 * (L₂ + QHat) * ‖u - v‖ ^ 2 := by
  obtain ⟨hf_eq, hg_smooth, _, _⟩ := isLossSmoothMatch_iff.mp hLoss
  obtain ⟨_, hLip_ineq⟩ := isSecondLipschitz_iff.mp hLip
  have hL₂_nn : 0 ≤ L₂ := hg_smooth.nonneg
  have hdesc := hg_smooth.apply_le_add_inner_add_div_norm_sq (h (x, v)) (h (x, u))
  rw [← hf_eq x u, ← hf_eq x v] at hdesc
  have hhlip : ‖h (x, u) - h (x, v)‖ ≤ G₁ * ‖u - v‖ := hLip_ineq x hx u hu v hv
  have hcs : ⟪gradient g (h (x, v)), h (x, u) - h (x, v)⟫_ℝ ≤
      ‖gradient g (h (x, v))‖ * (G₁ * ‖u - v‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hhlip (norm_nonneg _))
  have hsq_lip : L₂ / 2 * ‖h (x, u) - h (x, v)‖ ^ 2 ≤ L₂ / 2 * (G₁ ^ 2 * ‖u - v‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhlip 2)
      (by positivity)).trans_eq (by ring)
  set a : ℝ := ‖gradient g (h (x, v))‖
  set b : ℝ := G₁ * ‖u - v‖
  have hamgm : a * b ≤ (2 * QHat)⁻¹ * a ^ 2 + QHat / 2 * b ^ 2 := by
    have h2Q : 0 < 2 * QHat := by positivity
    rw [show (2 * QHat)⁻¹ * a ^ 2 + QHat / 2 * b ^ 2 = (a ^ 2 + QHat ^ 2 * b ^ 2) / (2 * QHat) by
      have hQ0 : QHat ≠ 0 := hQ.ne'; field_simp]
    exact (le_div_iff₀ h2Q).mpr (by nlinarith [sq_nonneg (a - QHat * b)])
  have hgrad_loss : a ^ 2 ≤ 2 * L₂ * (f (x, v) - fStar) := by
    have hgl := norm_grad_loss_sq_le hLoss (h (x, v)); rwa [← hf_eq x v] at hgl
  have hterm1 : (2 * QHat)⁻¹ * a ^ 2 ≤ QHat⁻¹ * L₂ * (f (x, v) - fStar) := by
    refine (mul_le_mul_of_nonneg_left hgrad_loss
      (inv_nonneg.mpr (by positivity : 0 ≤ 2 * QHat))).trans_eq ?_
    have hQ0 : QHat ≠ 0 := hQ.ne'; field_simp
  have hquad_sum : QHat / 2 * b ^ 2 + L₂ / 2 * (G₁ ^ 2 * ‖u - v‖ ^ 2) =
      G₁ ^ 2 / 2 * (L₂ + QHat) * ‖u - v‖ ^ 2 := by dsimp only [b]; ring
  linarith

/-! ### Linear convergence of gradient descent -/

private lemma norm_sub_init_le_of_geom_step {E : Type*} [SeminormedAddCommGroup E] (z : ℕ → E)
    {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ}
    (hstep : ∀ t ≤ k, ‖z (t + 1) - z t‖ ≤ C * q ^ t) :
    ‖z (k + 1) - z 0‖ ≤ C * (1 - q)⁻¹ := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq1
  have hsum_q : ∑ t ∈ Finset.range (k + 1), q ^ t ≤ (1 - q)⁻¹ := by
    have hid : (1 - q) * ∑ t ∈ Finset.range (k + 1), q ^ t = 1 - q ^ (k + 1) := by
      induction k + 1 with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [← inv_mul_cancel_left₀ hpos.ne' (∑ t ∈ Finset.range (k + 1), q ^ t), hid]
    exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hq0 _))
      (inv_nonneg.mpr hpos.le)).trans_eq (mul_one _)
  rw [← Finset.sum_range_sub z (k + 1)]
  calc ‖∑ t ∈ Finset.range (k + 1), (z (t + 1) - z t)‖
      ≤ ∑ t ∈ Finset.range (k + 1), ‖z (t + 1) - z t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range (k + 1), C * q ^ t :=
        Finset.sum_le_sum fun t ht ↦ hstep t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = C * ∑ t ∈ Finset.range (k + 1), q ^ t := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hsum_q hC

private lemma sqrt_pow_eq {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    Real.sqrt (r ^ t) = (Real.sqrt r) ^ t := by
  induction t with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hr m), ih, pow_succ]

private lemma sqrt_one_sub_le_half {r : ℝ} (hr1 : r ≤ 1) :
    Real.sqrt (1 - r) ≤ 1 - r / 2 := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - r / 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])

private lemma eight_mul_sqrt_two_le_sixteen : (8 : ℝ) * Real.sqrt 2 ≤ 16 := by
  rw [show (8 : ℝ) * Real.sqrt 2 = Real.sqrt (8 ^ 2 * 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)],
    show (16 : ℝ) = Real.sqrt (16 ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma gd_step_contraction {d₁ d₂ dHat : ℕ} (hd₁ : 0 < d₁)
    {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat}
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₁ L₂ G₁ fStar : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ) (hSmooth : IsPartialSmooth f u₀ Ru L₁)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar) (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar) (hRu : 0 < Ru ∨ d₂ = 0)
    (hG₁_pow : G₁ ^ 4 ≤ μ ^ 2 / (8 * L₂ ^ 2)) (k : ℕ)
    (hxk : (gdIter f (1 / L₁) x₀ u₀ k).1 ∈ paramBall x₀ Rx)
    (huk : (gdIter f (1 / L₁) x₀ u₀ k).2 ∈ paramBall u₀ Ru)
    (hx_next : (gdIter f (1 / L₁) x₀ u₀ (k + 1)).1 ∈ paramBall x₀ Rx)
    (hu_next : (gdIter f (1 / L₁) x₀ u₀ (k + 1)).2 ∈ paramBall u₀ Ru) :
    f (gdIter f (1 / L₁) x₀ u₀ (k + 1)) - fStar ≤
      (1 - 1 / (4 * conditionNumber L₁ μ)) * (f (gdIter f (1 / L₁) x₀ u₀ k) - fStar) := by
  obtain ⟨hμ, _⟩ := isPartialStronglyConvex_iff.mp hStrong
  obtain ⟨_, hSmooth_ineq⟩ := isPartialSmooth_iff.mp hSmooth
  obtain ⟨_, hL₁_pos, hκ_ge_one⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
  have hL₂_pos : 0 < L₂ := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
  set η : ℝ := 1 / L₁
  set κ : ℝ := conditionNumber L₁ μ
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge_one
  have hη_pos : 0 < η := one_div_pos.mpr hL₁_pos
  set xk : Euc d₁ := (gdIter f η x₀ u₀ k).1
  set uk : Euc d₂ := (gdIter f η x₀ u₀ k).2
  set xNext : Euc d₁ := (gdIter f η x₀ u₀ (k + 1)).1
  set uNext : Euc d₂ := (gdIter f η x₀ u₀ (k + 1)).2
  have hxNext_sub : xNext - xk = -(η • grad₁ f xk uk) := by
    dsimp only [xNext, xk, uk]; rw [gdIter_succ_fst]; abel
  have huNext_sub : uNext - uk = -(η • grad₂ f xk uk) := by
    dsimp only [uNext, xk, uk]; rw [gdIter_succ_snd]; abel
  have hdesc₁ : f (xNext, uk) ≤ f (xk, uk) - 1 / (2 * L₁) * ‖grad₁ f xk uk‖ ^ 2 := by
    have hsm := hSmooth_ineq uk huk xk xNext
    rw [hxNext_sub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow] at hsm
    have halg : -(η * ‖grad₁ f xk uk‖ ^ 2) + L₁ / 2 * (η ^ 2 * ‖grad₁ f xk uk‖ ^ 2) =
        -(1 / (2 * L₁) * ‖grad₁ f xk uk‖ ^ 2) := by
      dsimp only [η]; have hL₁0 : L₁ ≠ 0 := hL₁_pos.ne'; field_simp; ring
    linarith
  have hpl := (pl_condition hStrong hUniv xk huk).1
  have hmid : f (xNext, uk) - fStar ≤ (1 - 1 / κ) * (f (xk, uk) - fStar) := by
    have hmul := mul_le_mul_of_nonneg_left hpl (show 0 ≤ 1 / (2 * L₁) by positivity)
    have hκ_eq : 1 / (2 * L₁) * (2 * μ * (f (xk, uk) - fStar)) =
        (1 / κ) * (f (xk, uk) - fStar) := by
      dsimp only [κ]; rw [conditionNumber_def]
      have hL₁0 : L₁ ≠ 0 := hL₁_pos.ne'; have hμ0 : μ ≠ 0 := hμ.ne'; field_simp
    linarith
  have hu_diff_sq : ‖uNext - uk‖ ^ 2 ≤ η ^ 2 * (2 * G₁ ^ 2 * L₂) * (f (xk, uk) - fStar) := by
    rw [huNext_sub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
    nlinarith [norm_grad₂_sq_le hLoss hLip hRu hxk huk, sq_nonneg η]
  set QHat : ℝ := 2 * κ * L₂
  have hstep₂ := sub_second_le_of_lipschitz hLoss hLip (by positivity : 0 < QHat) hx_next
    hu_next huk
  have hQ_inv : QHat⁻¹ * L₂ = 1 / (2 * κ) := by
    dsimp only [QHat]; have hκ0 : κ ≠ 0 := hκ_pos.ne'; have hL₂0 : L₂ ≠ 0 := hL₂_pos.ne'
    field_simp
  rw [hQ_inv] at hstep₂
  have herr_le : G₁ ^ 2 / 2 * (L₂ + QHat) * ‖uNext - uk‖ ^ 2 ≤
      (1 + 2 * κ) / (8 * κ ^ 2) * (f (xk, uk) - fStar) := by
    have h1 := mul_le_mul_of_nonneg_left hu_diff_sq
      (show 0 ≤ G₁ ^ 2 / 2 * (L₂ + QHat) by positivity)
    have hrew : G₁ ^ 2 / 2 * (L₂ + QHat) * (η ^ 2 * (2 * G₁ ^ 2 * L₂) * (f (xk, uk) - fStar)) =
        G₁ ^ 4 * L₂ ^ 2 / L₁ ^ 2 * ((1 + 2 * κ) * (f (xk, uk) - fStar)) := by
      dsimp only [QHat, η]; have hL₁0 : L₁ ≠ 0 := hL₁_pos.ne'; field_simp
    have hG₁_bound : G₁ ^ 4 * L₂ ^ 2 / L₁ ^ 2 ≤ 1 / (8 * κ ^ 2) := by
      have hmul : G₁ ^ 4 * L₂ ^ 2 ≤ μ ^ 2 / 8 := by
        have hm := (le_div_iff₀ (by positivity : 0 < 8 * L₂ ^ 2)).mp hG₁_pow
        linarith
      refine (div_le_div_of_nonneg_right hmul (sq_nonneg L₁)).trans_eq ?_
      dsimp only [κ]; rw [conditionNumber_def]
      have hL₁0 : L₁ ≠ 0 := hL₁_pos.ne'; have hμ0 : μ ≠ 0 := hμ.ne'; field_simp
    have hgap_nn : 0 ≤ (1 + 2 * κ) * (f (xk, uk) - fStar) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hUniv.fStar_le xk uk))
    calc G₁ ^ 2 / 2 * (L₂ + QHat) * ‖uNext - uk‖ ^ 2
        ≤ G₁ ^ 4 * L₂ ^ 2 / L₁ ^ 2 * ((1 + 2 * κ) * (f (xk, uk) - fStar)) := h1.trans_eq hrew
      _ ≤ 1 / (8 * κ ^ 2) * ((1 + 2 * κ) * (f (xk, uk) - fStar)) :=
          mul_le_mul_of_nonneg_right hG₁_bound hgap_nn
      _ = (1 + 2 * κ) / (8 * κ ^ 2) * (f (xk, uk) - fStar) := by ring
  have hcomb2 := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 1 + 1 / (2 * κ) by positivity)
  have hrate : (1 + 1 / (2 * κ)) * (1 - 1 / κ) + (1 + 2 * κ) / (8 * κ ^ 2) ≤ 1 - 1 / (4 * κ) := by
    have hid : (1 - 1 / (4 * κ)) -
        ((1 + 1 / (2 * κ)) * (1 - 1 / κ) + (1 + 2 * κ) / (8 * κ ^ 2)) = 3 / (8 * κ ^ 2) := by
      have hκ0 : κ ≠ 0 := hκ_pos.ne'; field_simp; ring
    have hpos_rem : 0 ≤ 3 / (8 * κ ^ 2) := by positivity
    linarith
  have hrate_mul := mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr (hUniv.fStar_le xk uk))
  rw [show gdIter f η x₀ u₀ (k + 1) = (xNext, uNext) from Prod.ext rfl rfl,
    show gdIter f η x₀ u₀ k = (xk, uk) from Prod.ext rfl rfl]
  linarith

/-- Linear convergence and ball invariance of constant-stepsize gradient descent: there exists an
absolute constant `c > 0` such that under `IsPartialStronglyConvex`, `IsPartialSmooth`,
`IsLossSmoothMatch`, `IsSecondLipschitz`, `HasUniversalPartialMin`, `0 < Ru ∨ d₂ = 0`,
`G₁ ^ 4 ≤ μ ^ 2 / (8 * L₂ ^ 2)`, and the ball-radius bounds on `Rx` and `Ru`, gradient descent
with stepsize `η = c / L₁` remains in `paramBall x₀ Rx × paramBall u₀ Ru` and satisfies
`f (gdIter f η x₀ u₀ k) - fStar ≤ (1 - c / (4 * κ)) ^ k * (f (x₀, u₀) - fStar)` for all `k`. -/
theorem gd_linear_convergence :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d₁ d₂ dHat : ℕ} {f : Euc d₁ × Euc d₂ → ℝ} {g : Euc dHat → ℝ}
        {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞}
        {μ L₁ L₂ G₁ fStar : ℝ},
        IsPartialStronglyConvex f u₀ Ru μ →
        IsPartialSmooth f u₀ Ru L₁ →
        IsLossSmoothMatch f g h L₂ fStar →
        IsSecondLipschitz h x₀ Rx u₀ Ru G₁ →
        HasUniversalPartialMin f u₀ Ru fStar →
        (0 < Ru ∨ d₂ = 0) →
        G₁ ^ 4 ≤ μ ^ 2 / (8 * L₂ ^ 2) →
        let η := c / L₁
        let κ := conditionNumber L₁ μ
        ENNReal.ofReal (16 * η * κ * Real.sqrt L₁ * Real.sqrt (f (x₀, u₀) - fStar)) ≤ Rx →
        ENNReal.ofReal (16 * η * κ * G₁ * Real.sqrt L₂ * Real.sqrt (f (x₀, u₀) - fStar)) ≤ Ru →
        ∀ k : ℕ,
          (gdIter f η x₀ u₀ k).1 ∈ paramBall x₀ Rx ∧
          (gdIter f η x₀ u₀ k).2 ∈ paramBall u₀ Ru ∧
          f (gdIter f η x₀ u₀ k) - fStar ≤
            (1 - c / (4 * κ)) ^ k * (f (x₀, u₀) - fStar) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro d₁ d₂ dHat f g h x₀ Rx u₀ Ru μ L₁ L₂ G₁ fStar
    hStrong hSmooth hLoss hLip hUniv hRu hG₁_pow η κ hRx hRu_bound
  rcases Nat.eq_zero_or_pos d₁ with rfl | hd₁
  · have hf0 : f (x₀, u₀) = fStar := by
      have hglb := (hasUniversalPartialMin_iff.mp hUniv).2 u₀ (center_mem_paramBall u₀ Ru)
      exact le_antisymm (hglb.2 fun _ ⟨x, hx⟩ ↦ hx ▸ (Subsingleton.elim x x₀ ▸ le_rfl))
        (hglb.1 ⟨x₀, rfl⟩)
    have hg1_0 : grad₁ f x₀ u₀ = 0 := Subsingleton.elim _ _
    have hg2_0 : grad₂ f x₀ u₀ = 0 := by
      have hsq := norm_grad₂_sq_le hLoss hLip hRu
        (center_mem_paramBall x₀ Rx) (center_mem_paramBall u₀ Ru)
      rw [hf0, sub_self, mul_zero] at hsq
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hiter_const : ∀ k : ℕ, gdIter f η x₀ u₀ k = (x₀, u₀) := fun k ↦ by
      induction k with
      | zero => exact gdIter_zero f η x₀ u₀
      | succ _ ihm => simp [gdIter_succ, ihm, hg1_0, hg2_0]
    intro k
    rw [hiter_const k, hf0, sub_self, mul_zero]
    exact ⟨center_mem_paramBall x₀ Rx, center_mem_paramBall u₀ Ru, le_rfl⟩
  · obtain ⟨_, hL₁_pos, hκ_ge_one⟩ := hStrong.mu_le_and_one_le_conditionNumber hd₁ hSmooth
    have hL₂_pos : 0 < L₂ := hLoss.L₂_pos_of_partialStronglyConvex hd₁ hStrong
    have hG₁_nn : 0 ≤ G₁ := (isSecondLipschitz_iff.mp hLip).1
    have hη_pos : 0 < η := div_pos zero_lt_one hL₁_pos
    have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge_one
    set r : ℝ := 1 - 1 / (4 * κ)
    set q : ℝ := 1 - 1 / (8 * κ)
    have hr_nn : 0 ≤ r := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    have hq_nn : 0 ≤ q := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    have hq_lt_one : q < 1 := by
      dsimp only [q]; linarith [show 0 < 1 / (8 * κ) by positivity]
    have hq_inv : (1 - q)⁻¹ = 8 * κ := by
      dsimp only [q]; have hκ0 : κ ≠ 0 := hκ_pos.ne'; field_simp; ring
    have hsqrt_rq : Real.sqrt r ≤ q := by
      dsimp only [r, q]
      exact (sqrt_one_sub_le_half (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq
        (by ring)
    set Δ₀ : ℝ := f (x₀, u₀) - fStar
    suffices hall : ∀ k : ℕ, ∀ t ≤ k,
        (gdIter f η x₀ u₀ t).1 ∈ paramBall x₀ Rx ∧
        (gdIter f η x₀ u₀ t).2 ∈ paramBall u₀ Ru ∧
        f (gdIter f η x₀ u₀ t) - fStar ≤ r ^ t * Δ₀ from fun k ↦ hall k k le_rfl
    intro k
    induction k with
    | zero =>
      intro t ht
      obtain rfl : t = 0 := Nat.le_zero.mp ht
      simp only [gdIter_zero, pow_zero, one_mul]
      exact ⟨center_mem_paramBall x₀ Rx, center_mem_paramBall u₀ Ru, le_rfl⟩
    | succ k ih =>
      have hgap_sqrt : ∀ t ≤ k,
          Real.sqrt (f (gdIter f η x₀ u₀ t) - fStar) ≤ Real.sqrt Δ₀ * q ^ t := fun t ht ↦ by
        calc Real.sqrt (f (gdIter f η x₀ u₀ t) - fStar)
            ≤ Real.sqrt (r ^ t * Δ₀) := Real.sqrt_le_sqrt (ih t ht).2.2
          _ = (Real.sqrt r) ^ t * Real.sqrt Δ₀ := by
              rw [Real.sqrt_mul (pow_nonneg hr_nn t), sqrt_pow_eq hr_nn]
          _ ≤ q ^ t * Real.sqrt Δ₀ :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Real.sqrt_nonneg r) hsqrt_rq t) (Real.sqrt_nonneg Δ₀)
          _ = Real.sqrt Δ₀ * q ^ t := mul_comm _ _
      have hx_next_norm : ‖(gdIter f η x₀ u₀ (k + 1)).1 - x₀‖ ≤
          16 * η * κ * Real.sqrt L₁ * Real.sqrt Δ₀ := by
        have hstep := norm_sub_init_le_of_geom_step (fun t ↦ (gdIter f η x₀ u₀ t).1)
          (C := η * Real.sqrt 2 * Real.sqrt L₁ * Real.sqrt Δ₀) (by positivity) hq_nn hq_lt_one
          (k := k) fun t ht ↦ by
            have hsub : (gdIter f η x₀ u₀ (t + 1)).1 - (gdIter f η x₀ u₀ t).1 =
                -(η • grad₁ f (gdIter f η x₀ u₀ t).1 (gdIter f η x₀ u₀ t).2) := by
              rw [gdIter_succ_fst]; abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
            have hg₁ := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
              (Real.sqrt_le_sqrt
                (norm_grad₁_sq_le hSmooth hUniv.fStar_le (gdIter f η x₀ u₀ t).1 (ih t ht).2.1))
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hg₁
            exact (mul_le_mul_of_nonneg_left (hg₁.trans
              (mul_le_mul_of_nonneg_left (hgap_sqrt t ht) (by positivity))) hη_pos.le).trans_eq
              (by ring)
        rw [gdIter_zero, hq_inv] at hstep
        exact hstep.trans ((by ring_nf : _ = (8 * Real.sqrt 2) *
          (η * κ * Real.sqrt L₁ * Real.sqrt Δ₀)).trans_le
          (mul_le_mul_of_nonneg_right eight_mul_sqrt_two_le_sixteen (by positivity)) |>.trans_eq
          (by ring))
      have hu_next_norm : ‖(gdIter f η x₀ u₀ (k + 1)).2 - u₀‖ ≤
          16 * η * κ * G₁ * Real.sqrt L₂ * Real.sqrt Δ₀ := by
        have hstep := norm_sub_init_le_of_geom_step (fun t ↦ (gdIter f η x₀ u₀ t).2)
          (C := η * Real.sqrt 2 * G₁ * Real.sqrt L₂ * Real.sqrt Δ₀) (by positivity) hq_nn hq_lt_one
          (k := k) fun t ht ↦ by
            have hsub : (gdIter f η x₀ u₀ (t + 1)).2 - (gdIter f η x₀ u₀ t).2 =
                -(η • grad₂ f (gdIter f η x₀ u₀ t).1 (gdIter f η x₀ u₀ t).2) := by
              rw [gdIter_succ_snd]; abel
            rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
            have hg₂ := (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
              (Real.sqrt_le_sqrt
                (norm_grad₂_sq_le hLoss hLip hRu (ih t ht).1 (ih t ht).2.1))
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_sq hG₁_nn] at hg₂
            exact (mul_le_mul_of_nonneg_left (hg₂.trans
              (mul_le_mul_of_nonneg_left (hgap_sqrt t ht) (by positivity))) hη_pos.le).trans_eq
              (by ring)
        rw [gdIter_zero, hq_inv] at hstep
        exact hstep.trans ((by ring_nf : _ = (8 * Real.sqrt 2) *
          (η * κ * G₁ * Real.sqrt L₂ * Real.sqrt Δ₀)).trans_le
          (mul_le_mul_of_nonneg_right eight_mul_sqrt_two_le_sixteen (by positivity)) |>.trans_eq
          (by ring))
      have hx_next_mem : (gdIter f η x₀ u₀ (k + 1)).1 ∈ paramBall x₀ Rx :=
        mem_paramBall_iff.mpr ((ENNReal.ofReal_le_ofReal hx_next_norm).trans hRx)
      have hu_next_mem : (gdIter f η x₀ u₀ (k + 1)).2 ∈ paramBall u₀ Ru :=
        mem_paramBall_iff.mpr ((ENNReal.ofReal_le_ofReal hu_next_norm).trans hRu_bound)
      have hconv_next : f (gdIter f η x₀ u₀ (k + 1)) - fStar ≤ r ^ (k + 1) * Δ₀ := by
        calc f (gdIter f η x₀ u₀ (k + 1)) - fStar
            ≤ r * (f (gdIter f η x₀ u₀ k) - fStar) :=
              gd_step_contraction hd₁ hStrong hSmooth hLoss hLip hUniv hRu hG₁_pow k
                (ih k le_rfl).1 (ih k le_rfl).2.1 hx_next_mem hu_next_mem
          _ ≤ r * (r ^ k * Δ₀) := mul_le_mul_of_nonneg_left (ih k le_rfl).2.2 hr_nn
          _ = r ^ (k + 1) * Δ₀ := by rw [← mul_assoc, ← pow_succ']
      intro t ht
      rcases Nat.of_le_succ ht with ht_le | rfl
      · exact ih t ht_le
      · exact ⟨hx_next_mem, hu_next_mem, hconv_next⟩

/-! ### Moving slice minimizers and gradient dominance -/

private lemma mul_norm_sub_le_norm_grad₁_sub {d₁ d₂ : ℕ} {f : Euc d₁ × Euc d₂ → ℝ}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ : ℝ} (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) (x y : Euc d₁) :
    μ * ‖y - x‖ ≤ ‖grad₁ f y u - grad₁ f x u‖ := by
  obtain ⟨_, hStrong_ineq⟩ := isPartialStronglyConvex_iff.mp hStrong
  by_cases hxy : ‖y - x‖ = 0
  · rw [hxy, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have h1 := hStrong_ineq u hu x y
    have h2 := hStrong_ineq u hu y x
    rw [norm_sub_rev x y] at h2
    have hin : ⟪grad₁ f y u - grad₁ f x u, y - x⟫_ℝ =
        -⟪grad₁ f x u, y - x⟫_ℝ - ⟪grad₁ f y u, x - y⟫_ℝ := by
      rw [inner_sub_left, show x - y = -(y - x) by abel, inner_neg_right]; ring
    have hcs : μ * ‖y - x‖ ^ 2 ≤ ‖grad₁ f y u - grad₁ f x u‖ * ‖y - x‖ :=
      (by linarith : μ * ‖y - x‖ ^ 2 ≤ ⟪grad₁ f y u - grad₁ f x u, y - x⟫_ℝ).trans
        (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos

/-- Lipschitz dependence of `partialMinimizer f u` on `u`: under `IsPartialStronglyConvex` and
`IsFirstGradSecondLipschitz`, if `u₁, u₂ ∈ paramBall u₀ Ru` and at least one of
`partialMinimizer f u₁` or `partialMinimizer f u₂` lies in `paramBall x₀ Rx`, then
`‖partialMinimizer f u₁ - partialMinimizer f u₂‖ ≤ (G₂ / μ) * ‖u₁ - u₂‖`. -/
theorem norm_partialMinimizer_sub_le {d₁ d₂ : ℕ} {f : Euc d₁ × Euc d₂ → ℝ}
    {x₀ : Euc d₁} {Rx : ℝ≥0∞} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ G₂ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ Rx u₀ Ru G₂)
    {u₁ u₂ : Euc d₂} (hu₁ : u₁ ∈ paramBall u₀ Ru) (hu₂ : u₂ ∈ paramBall u₀ Ru)
    (hxStar : partialMinimizer f u₁ ∈ paramBall x₀ Rx ∨
      partialMinimizer f u₂ ∈ paramBall x₀ Rx) :
    ‖partialMinimizer f u₁ - partialMinimizer f u₂‖ ≤ G₂ / μ * ‖u₁ - u₂‖ := by
  obtain ⟨hμ, _⟩ := isPartialStronglyConvex_iff.mp hStrong
  obtain ⟨_, hGradLip_ineq⟩ := isFirstGradSecondLipschitz_iff.mp hGradLip
  have haux : ∀ {v₁ v₂ : Euc d₂}, v₁ ∈ paramBall u₀ Ru → v₂ ∈ paramBall u₀ Ru →
      partialMinimizer f v₂ ∈ paramBall x₀ Rx →
      ‖partialMinimizer f v₁ - partialMinimizer f v₂‖ ≤ G₂ / μ * ‖v₁ - v₂‖ := by
    intro v₁ v₂ hv₁ hv₂ hx₂
    have hmono := mul_norm_sub_le_norm_grad₁_sub hStrong hv₁
      (partialMinimizer f v₂) (partialMinimizer f v₁)
    rw [grad₁_partialMinimizer hStrong hv₁, zero_sub, norm_neg,
      ← sub_zero (grad₁ f (partialMinimizer f v₂) v₁),
      ← grad₁_partialMinimizer hStrong hv₂] at hmono
    have hcomb := hmono.trans (hGradLip_ineq (partialMinimizer f v₂) hx₂ v₁ hv₁ v₂ hv₂)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hμ).mpr (by linarith)
  rcases hxStar with hx₁ | hx₂
  · rw [norm_sub_rev (partialMinimizer f u₁) (partialMinimizer f u₂), norm_sub_rev u₁ u₂]
    exact haux hu₂ hu₁ hx₁
  · exact haux hu₁ hu₂ hx₂

/-- Unconditional global-ball specialization of `norm_partialMinimizer_sub_le` when `Rx = ⊤`. -/
theorem norm_partialMinimizer_sub_le_top {d₁ d₂ : ℕ} {f : Euc d₁ × Euc d₂ → ℝ}
    {x₀ : Euc d₁} {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ G₂ : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hGradLip : IsFirstGradSecondLipschitz f x₀ ⊤ u₀ Ru G₂)
    {u₁ u₂ : Euc d₂} (hu₁ : u₁ ∈ paramBall u₀ Ru) (hu₂ : u₂ ∈ paramBall u₀ Ru) :
    ‖partialMinimizer f u₁ - partialMinimizer f u₂‖ ≤ G₂ / μ * ‖u₁ - u₂‖ :=
  norm_partialMinimizer_sub_le hStrong hGradLip hu₁ hu₂
    (Or.inl (by rw [paramBall_top]; exact mem_univ _))

/-- Gradient dominance between parameter blocks: under `IsPartialStronglyConvex`,
`IsLossSmoothMatch`, `IsSecondLipschitz`, `HasUniversalPartialMin`, and `0 < Ru ∨ d₂ = 0`,
`‖grad₂ f x u‖ ^ 2 ≤ (G₁ ^ 2 * L₂ / μ) * ‖grad₁ f x u‖ ^ 2` for every `x ∈ paramBall x₀ Rx` and
`u ∈ paramBall u₀ Ru`. -/
theorem norm_grad₂_sq_le_grad₁_sq {d₁ d₂ dHat : ℕ} {f : Euc d₁ × Euc d₂ → ℝ}
    {g : Euc dHat → ℝ} {h : Euc d₁ × Euc d₂ → Euc dHat} {x₀ : Euc d₁} {Rx : ℝ≥0∞}
    {u₀ : Euc d₂} {Ru : ℝ≥0∞} {μ L₂ G₁ fStar : ℝ}
    (hStrong : IsPartialStronglyConvex f u₀ Ru μ)
    (hLoss : IsLossSmoothMatch f g h L₂ fStar)
    (hLip : IsSecondLipschitz h x₀ Rx u₀ Ru G₁)
    (hUniv : HasUniversalPartialMin f u₀ Ru fStar)
    (hRu : 0 < Ru ∨ d₂ = 0)
    {x : Euc d₁} (hx : x ∈ paramBall x₀ Rx) {u : Euc d₂} (hu : u ∈ paramBall u₀ Ru) :
    ‖grad₂ f x u‖ ^ 2 ≤ G₁ ^ 2 * L₂ / μ * ‖grad₁ f x u‖ ^ 2 := by
  obtain ⟨hμ, _⟩ := isPartialStronglyConvex_iff.mp hStrong
  have hL₂_nn : 0 ≤ L₂ := (isLossSmoothMatch_iff.mp hLoss).2.1.nonneg
  have hpl := (pl_condition hStrong hUniv x hu).1
  have hg₂ := norm_grad₂_sq_le hLoss hLip hRu hx hu
  have hmul := mul_le_mul_of_nonneg_left hpl (show 0 ≤ G₁ ^ 2 * L₂ / μ by positivity)
  have hident : G₁ ^ 2 * L₂ / μ * (2 * μ * (f (x, u) - fStar)) =
      2 * G₁ ^ 2 * L₂ * (f (x, u) - fStar) := by
    have hμ0 : μ ≠ 0 := hμ.ne'; field_simp
  linarith

/-! ### Source discrepancy counterexamples -/

private lemma shifted_mse_errata_setup (M : ℝ) :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + M • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    (∀ x u, grad₁ f x u = x + M • u) ∧ (∀ x u, grad₂ f x u = M • (x + M • u)) ∧
      IsPartialStronglyConvex f 0 0 1 ∧ IsPartialSmooth f 0 0 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ HasUniversalPartialMin f 0 0 0 := by
  intro g h f
  have hsm := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)
  have hgrad_g : gradient g = id := funext fun s ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((hsm.hasFDerivAt s).congr_fderiv (by ext v; rfl))).gradient
  have hg₁ : ∀ x u, grad₁ f x u = x + M • u := fun x u ↦ by
    have haff : HasFDerivAt (fun x' : Euc 1 ↦ x' + M • u) (ContinuousLinearMap.id ℝ (Euc 1)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).add_const (M • u)
    have hcomp := (hsm.hasFDerivAt (x + M • u)).comp x haff
    exact grad₁_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hg₂ : ∀ x u, grad₂ f x u = M • (x + M • u) := fun x u ↦ by
    have haff : HasFDerivAt (fun u' : Euc 1 ↦ x + M • u')
        (M • ContinuousLinearMap.id ℝ (Euc 1)) u :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul M).const_add x
    have hcomp := (hsm.hasFDerivAt (x + M • u)).comp u haff
    exact grad₂_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hquad : ∀ x y u,
      f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + (1 : ℝ) / 2 * ‖y - x‖ ^ 2 := fun x y u ↦ by
    rw [hg₁ x u]; dsimp only [f, g, h]
    rw [show y + M • u = (x + M • u) + (y - x) by abel, norm_add_sq_real]; ring
  refine ⟨hg₁, hg₂, isPartialStronglyConvex_iff.mpr ⟨zero_lt_one, fun u _ x y ↦ (hquad x y u).ge⟩,
    isPartialSmooth_iff.mpr ⟨zero_le_one, fun u _ x y ↦ (hquad x y u).le⟩,
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ rfl, hgrad_g ▸ hsm,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [f, g]; positivity,
        fun b hb ↦ by simpa [f, g, h] using hb ⟨(0, 0), rfl⟩⟩⟩,
    hasUniversalPartialMin_of_eq_fStar (fun _ _ ↦ by dsimp [f, g]; positivity)
      (fun u _ ↦ ⟨-(M • u), by simp [f, g, h]⟩)⟩

/-- Zero-radius (`Ru = 0`) counterexample for gradient descent: for every `c > 0`, setting
`M = 2 / Real.sqrt c + 1` in `f(x, u) = ‖x + M • u‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 1)`
satisfies all hypotheses of `gd_linear_convergence` except `0 < Ru ∨ d₂ = 0` (with `Rx = ⊤`,
`Ru = 0`, `μ = L₁ = L₂ = 1`, `G₁ = 0`, `fStar = 0`), yet at `k = 1` the iterate leaves
`paramBall 0 0` and strictly increases the objective (`f (gdIter f η x₀ 0 1) > f (x₀, 0)`). -/
theorem errata_gd_conv_zero_radius_counterexample {c : ℝ} (hc : 0 < c) :
    let M : ℝ := 2 / Real.sqrt c + 1
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + M • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    let η : ℝ := c / 1
    let κ : ℝ := conditionNumber 1 1
    IsPartialStronglyConvex f 0 0 1 ∧ IsPartialSmooth f 0 0 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ 0 0 0 ∧
      HasUniversalPartialMin f 0 0 0 ∧ (0 : ℝ) ^ 4 ≤ 1 ^ 2 / (8 * 1 ^ 2) ∧
      ENNReal.ofReal (16 * η * κ * Real.sqrt 1 * Real.sqrt (f (x₀, 0) - 0)) ≤ ⊤ ∧
      ENNReal.ofReal (16 * η * κ * 0 * Real.sqrt 1 * Real.sqrt (f (x₀, 0) - 0)) ≤ 0 ∧
      (gdIter f η x₀ 0 1).2 ∉ paramBall (0 : Euc 1) 0 ∧
      f (x₀, 0) < f (gdIter f η x₀ 0 1) ∧
      ¬ (f (gdIter f η x₀ 0 1) - 0 ≤ (1 - c / (4 * κ)) ^ 1 * (f (x₀, 0) - 0)) := by
  intro M g h f x₀ η κ
  obtain ⟨hg₁, hg₂, hS, hSm, hL, hU⟩ := shifted_mse_errata_setup M
  have hLip : IsSecondLipschitz h x₀ ⊤ 0 0 0 :=
    isSecondLipschitz_iff.mpr ⟨le_rfl, fun _ _ u hu v hv ↦ by
      rw [paramBall_zero] at hu hv; rw [hu, hv, sub_self, norm_zero, zero_mul]⟩
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hu1_eq : (gdIter f η x₀ 0 1).2 = -(c * M) • x₀ := by
    rw [gdIter_succ_snd, gdIter_zero, hg₂ x₀ 0, smul_zero, add_zero]
    dsimp only [η]; rw [div_one, zero_sub, smul_smul, ← neg_smul]
  have hx1_eq : (gdIter f η x₀ 0 1).1 = (1 - c) • x₀ := by
    rw [gdIter_succ_fst, gdIter_zero, hg₁ x₀ 0, smul_zero, add_zero]
    dsimp only [η]; rw [div_one, sub_smul, one_smul]
  have hu1_not_mem : (gdIter f η x₀ 0 1).2 ∉ paramBall (0 : Euc 1) 0 := by
    rw [paramBall_zero, mem_singleton_iff, hu1_eq]
    intro heq
    have hn := congrArg norm heq
    rw [norm_zero, norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one, abs_neg,
      abs_of_pos (mul_pos hc hM_pos)] at hn
    linarith [mul_pos hc hM_pos]
  have hcM2 : 4 < c * M ^ 2 := by
    have hprod : Real.sqrt c * M = 2 + Real.sqrt c := by
      dsimp only [M]; have hsc0 : Real.sqrt c ≠ 0 := hsc_pos.ne'; field_simp
    have hsq : (Real.sqrt c * M) ^ 2 = c * M ^ 2 := by rw [mul_pow, Real.sq_sqrt hc.le]
    nlinarith [hsc_pos]
  have hf0_val : f (x₀, 0) = 1 / 2 := by
    dsimp only [f, g, h]; rw [smul_zero, add_zero, hx₀_norm]; norm_num
  have hf1_val : f (gdIter f η x₀ 0 1) = (1 - c * (1 + M ^ 2)) ^ 2 / 2 := by
    rw [show gdIter f η x₀ 0 1 = ((gdIter f η x₀ 0 1).1, (gdIter f η x₀ 0 1).2) from
      Prod.ext rfl rfl, hx1_eq, hu1_eq]
    dsimp only [f, g, h]
    have hcomb : (1 - c) • x₀ + M • (-(c * M) • x₀) = (1 - c * (1 + M ^ 2)) • x₀ := by
      rw [smul_smul, ← add_smul]; congr 1; ring
    rw [hcomb, norm_smul, Real.norm_eq_abs, hx₀_norm, mul_one, sq_abs]
  have hf_inc : f (x₀, 0) < f (gdIter f η x₀ 0 1) := by
    rw [hf0_val, hf1_val]; nlinarith [show 1 - c * (1 + M ^ 2) < -3 by nlinarith]
  have hnot_conv : ¬ (f (gdIter f η x₀ 0 1) - 0 ≤ (1 - c / (4 * κ)) ^ 1 * (f (x₀, 0) - 0)) := by
    have hκ1 : κ = 1 := by dsimp only [κ]; rw [conditionNumber_def]; norm_num
    rw [hκ1, pow_one, sub_zero, sub_zero, hf0_val]; linarith
  refine ⟨hS, hSm, hL, hLip, hU, by norm_num, le_top, by simp, hu1_not_mem, hf_inc, hnot_conv⟩

/-- Zero-radius (`Ru = 0`) counterexample for gradient dominance: on `EuclideanSpace ℝ (Fin 1)`
with `Rx = ⊤`, `Ru = 0`, `μ = L₁ = L₂ = 1`, `G₁ = G₂ = 0`, and `fStar = 0`, all six standing
assumptions hold for `f(x, u) = ‖x + 2 • u‖ ^ 2 / 2`, while at `x₀ = single 0 1`,
`‖grad₂ f x₀ 0‖ ^ 2 = 4 > 0 = (G₁ ^ 2 * L₂ / μ) * ‖grad₁ f x₀ 0‖ ^ 2`. -/
theorem errata_grad_dominance_zero_radius_counterexample :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + (2 : ℝ) • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    (IsPartialStronglyConvex f 0 0 1 ∧ IsPartialSmooth f 0 0 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ 0 0 0 ∧
      IsFirstGradSecondLipschitz f x₀ ⊤ 0 0 0 ∧ HasUniversalPartialMin f 0 0 0) ∧
      x₀ ∈ paramBall x₀ ⊤ ∧ (0 : Euc 1) ∈ paramBall 0 0 ∧
      ¬ (‖grad₂ f x₀ 0‖ ^ 2 ≤ (0 : ℝ) ^ 2 * 1 / 1 * ‖grad₁ f x₀ 0‖ ^ 2) := by
  intro g h f x₀
  obtain ⟨_, hg₂, hS, hSm, hL, hU⟩ := shifted_mse_errata_setup 2
  refine ⟨⟨hS, hSm, hL,
    isSecondLipschitz_iff.mpr ⟨le_rfl, fun _ _ u hu v hv ↦ by
      rw [paramBall_zero] at hu hv; rw [hu, hv, sub_self, norm_zero, zero_mul]⟩,
    isFirstGradSecondLipschitz_iff.mpr ⟨le_rfl, fun _ _ u hu v hv ↦ by
      rw [paramBall_zero] at hu hv; rw [hu, hv, sub_self, norm_zero, zero_mul]⟩, hU⟩,
    center_mem_paramBall x₀ ⊤, center_mem_paramBall 0 0, ?_⟩
  have hx₀ : ‖x₀‖ = 1 := by simp [x₀]
  rw [hg₂ x₀ 0, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, hx₀]; norm_num

/-! #### Smooth ramp counterexample for slice minimizers outside `paramBall x₀ Rx` -/

private def smoothRampPoly (s : ℝ) : ℝ := s ^ 3 * (6 * s ^ 2 - 15 * s + 10)
private def smoothRampDeriv (s : ℝ) : ℝ := 30 * s ^ 2 * (s - 1) ^ 2
private def smoothRampDeriv2 (s : ℝ) : ℝ := 60 * s * (s - 1) * (2 * s - 1)

private noncomputable def bumpRamp (t : ℝ) : ℝ :=
  if t ≤ 2 then 0 else if t ≤ 3 then smoothRampPoly (t - 2) else 1

private noncomputable def bumpRamp' (t : ℝ) : ℝ :=
  if t ≤ 2 then 0 else if t ≤ 3 then smoothRampDeriv (t - 2) else 0

private noncomputable def bumpRamp'' (t : ℝ) : ℝ :=
  if t ≤ 2 then 0 else if t ≤ 3 then smoothRampDeriv2 (t - 2) else 0

private lemma hasDerivAt_ite_le {a : ℝ} {l r l' r' : ℝ → ℝ}
    (hl_eq : l a = r a) (hl'_eq : l' a = r' a)
    (hl : ∀ t, HasDerivAt l (l' t) t) (hr : ∀ t, HasDerivAt r (r' t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ a then l s else r s) (if t ≤ a then l' t else r' t) t := by
  rcases lt_trichotomy t a with hlt | h_eq | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact (hl t).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s (hs : s < a) ↦ by simp [hs.le])
  · subst h_eq
    simp only [le_rfl, ↓reduceIte]
    have h1 : HasDerivWithinAt (fun s ↦ if s ≤ t then l s else r s) (l' t) (Iic t) t :=
      (hl t).hasDerivWithinAt.congr (fun s (hs : s ≤ t) ↦ by simp [hs]) (by simp)
    have h2 : HasDerivWithinAt (fun s ↦ if s ≤ t then l s else r s) (l' t) (Ici t) t := by
      rw [hl'_eq]
      refine (hr t).hasDerivWithinAt.congr (fun s (hs : t ≤ s) ↦ ?_) (by simp [hl_eq])
      rcases hs.eq_or_lt with rfl | hs_lt
      · simp [hl_eq]
      · simp [hs_lt.not_ge]
    exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using h1.union h2)
  · simp only [hgt.not_ge, ↓reduceIte]
    exact (hr t).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s (hs : a < s) ↦ by simp [hs.not_ge])

private lemma hasDerivAt_smoothRampPoly (s : ℝ) :
    HasDerivAt smoothRampPoly (smoothRampDeriv s) s := by
  rw [show smoothRampPoly = fun z : ℝ ↦ 6 * z ^ 5 - 15 * z ^ 4 + 10 * z ^ 3 by
    ext z; dsimp [smoothRampPoly]; ring]
  exact ((((hasDerivAt_pow 5 s).const_mul 6).sub ((hasDerivAt_pow 4 s).const_mul 15)).add
    ((hasDerivAt_pow 3 s).const_mul 10)).congr_deriv (by dsimp [smoothRampDeriv]; ring)

private lemma hasDerivAt_smoothRampDeriv (s : ℝ) :
    HasDerivAt smoothRampDeriv (smoothRampDeriv2 s) s := by
  rw [show smoothRampDeriv = fun z : ℝ ↦ 30 * z ^ 4 - 60 * z ^ 3 + 30 * z ^ 2 by
    ext z; dsimp [smoothRampDeriv]; ring]
  exact ((((hasDerivAt_pow 4 s).const_mul 30).sub ((hasDerivAt_pow 3 s).const_mul 60)).add
    ((hasDerivAt_pow 2 s).const_mul 30)).congr_deriv (by dsimp [smoothRampDeriv2]; ring)

private lemma hasDerivAt_bumpRamp (t : ℝ) : HasDerivAt bumpRamp (bumpRamp' t) t := by
  have hsub : ∀ z : ℝ,
      HasDerivAt (fun u : ℝ ↦ smoothRampPoly (u - 2)) (smoothRampDeriv (z - 2)) z :=
    fun z ↦ by
      have hc := (hasDerivAt_smoothRampPoly (z - 2)).comp z ((hasDerivAt_id z).sub_const 2)
      exact hc.congr_deriv (mul_one _)
  have hr3 : ∀ z, HasDerivAt (fun u ↦ if u ≤ 3 then smoothRampPoly (u - 2) else 1)
      (if z ≤ 3 then smoothRampDeriv (z - 2) else 0) z :=
    hasDerivAt_ite_le (a := 3) (by norm_num [smoothRampPoly]) (by norm_num [smoothRampDeriv])
      hsub (fun z ↦ hasDerivAt_const z 1)
  exact hasDerivAt_ite_le (a := 2) (by norm_num [smoothRampPoly]) (by norm_num [smoothRampDeriv])
    (fun z ↦ hasDerivAt_const z 0) hr3 t

private lemma hasDerivAt_bumpRamp' (t : ℝ) : HasDerivAt bumpRamp' (bumpRamp'' t) t := by
  have hsub : ∀ z : ℝ,
      HasDerivAt (fun u : ℝ ↦ smoothRampDeriv (u - 2)) (smoothRampDeriv2 (z - 2)) z :=
    fun z ↦ by
      have hc := (hasDerivAt_smoothRampDeriv (z - 2)).comp z ((hasDerivAt_id z).sub_const 2)
      exact hc.congr_deriv (mul_one _)
  have hr3 : ∀ z, HasDerivAt (fun u ↦ if u ≤ 3 then smoothRampDeriv (u - 2) else 0)
      (if z ≤ 3 then smoothRampDeriv2 (z - 2) else 0) z :=
    hasDerivAt_ite_le (a := 3) (by norm_num [smoothRampDeriv]) (by norm_num [smoothRampDeriv2])
      hsub (fun z ↦ hasDerivAt_const z 0)
  exact hasDerivAt_ite_le (a := 2) (by norm_num [smoothRampDeriv]) (by norm_num [smoothRampDeriv2])
    (fun z ↦ hasDerivAt_const z 0) hr3 t

private lemma bumpRamp_bounds (t : ℝ) :
    (0 ≤ bumpRamp t ∧ bumpRamp t ≤ 1) ∧
      (0 ≤ bumpRamp' t ∧ bumpRamp' t ≤ 2) ∧ |bumpRamp'' t| ≤ 60 := by
  dsimp only [bumpRamp, bumpRamp', bumpRamp'']
  split_ifs with ht2 ht3
  · norm_num
  · set s : ℝ := t - 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hp0 : 0 ≤ smoothRampPoly s := by
      rw [show smoothRampPoly s = s ^ 3 * (6 * (s - 5 / 4) ^ 2 + 5 / 8) by
        dsimp [smoothRampPoly]; ring]; positivity
    have hp1 : smoothRampPoly s ≤ 1 := by
      have hid : 1 - smoothRampPoly s = (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) := by
        dsimp [smoothRampPoly]; ring
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
      have hnn : 0 ≤ (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) := by positivity
      linarith
    have hd2 : smoothRampDeriv s ≤ 2 := by
      have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hsq := pow_le_pow_left₀ (mul_nonneg hs0 (sub_nonneg.mpr hs1)) hprod 2
      rw [show smoothRampDeriv s = 30 * (s * (1 - s)) ^ 2 by dsimp [smoothRampDeriv]; ring]
      linarith
    refine ⟨⟨hp0, hp1⟩, ⟨by dsimp [smoothRampDeriv]; positivity, hd2⟩, abs_le.mpr ?_⟩
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    constructor <;> (dsimp [smoothRampDeriv2]; nlinarith)
  · norm_num

private lemma quad_lower_of_deriv2_ge {F F' F'' : ℝ → ℝ} {μ : ℝ}
    (hd1 : ∀ t, HasDerivAt F (F' t) t) (hd2 : ∀ t, HasDerivAt F' (F'' t) t)
    (hlow : ∀ t, μ ≤ F'' t) (x y : ℝ) :
    F x + F' x * (y - x) + μ / 2 * (y - x) ^ 2 ≤ F y := by
  have hmono : Monotone (fun t ↦ F' t - μ * t) := by
    have hd : ∀ t, HasDerivAt (fun s ↦ F' s - μ * s) (F'' t - μ * 1) t :=
      fun t ↦ (hd2 t).sub ((hasDerivAt_id t).const_mul μ)
    refine monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_
    rw [(hd t).deriv]; linarith [hlow t]
  set G : ℝ → ℝ := fun t ↦ F t - F x - F' x * (t - x) - μ / 2 * (t - x) ^ 2
  set G' : ℝ → ℝ := fun t ↦ F' t - F' x - μ * (t - x)
  have hG : ∀ t, HasDerivAt G (G' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun s ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
    exact ((((hd1 t).sub_const (F x)).sub (hsub.const_mul (F' x))).sub
      ((hsub.pow 2).const_mul (μ / 2))).congr_deriv (by dsimp [G']; ring)
  have hGx : G x = 0 := by dsimp [G]; ring
  suffices hGy : 0 ≤ G y by dsimp [G] at hGy; linarith
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G G' hlt
      (fun t _ ↦ (hG t).continuousAt.continuousWithinAt) (fun t _ ↦ hG t)
    have hc_ge : 0 ≤ (G y - G x) / (y - x) := by
      rw [← hslope]; have hm := hmono hc.1.le; dsimp [G']; linarith
    have hnn := (div_nonneg_iff.mp hc_ge).resolve_right fun h ↦ by linarith [h.2, sub_pos.mpr hlt]
    linarith
  · rw [hGx]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G G' hgt
      (fun t _ ↦ (hG t).continuousAt.continuousWithinAt) (fun t _ ↦ hG t)
    have hc_le : (G x - G y) / (x - y) ≤ 0 := by
      rw [← hslope]; have hm := hmono hc.2.le; dsimp [G']; linarith
    have hnp := (div_nonpos_iff.mp hc_le).resolve_left fun h ↦ by linarith [h.2, sub_pos.mpr hgt]
    linarith

/-- Smooth (`C^2`) counterexample on `EuclideanSpace ℝ (Fin 1)` with finite positive radii
`Rx = 1`, `Ru = 1` centered at `x₀ = 0`, `u₀ = 0`: there exists a model map `h` such that
`f(x, u) = g(h(x, u))` with `g(s) = ‖s‖ ^ 2 / 2` satisfies all six standing assumptions with
`μ = 1 / 2`, `L₁ = 2`, `L₂ = 1`, `G₁ = 0`, `G₂ = 0`, and `fStar = 0`, yet for `u₁ = 0` and
`u₂ = single 0 1` in `paramBall 0 1` (whose slice minimizers lie outside `paramBall 0 1`),
`‖partialMinimizer f u₁ - partialMinimizer f u₂‖ > (G₂ / μ) * ‖u₁ - u₂‖`. -/
theorem errata_minimum_moving_outside_Rx_counterexample :
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let u₁ : Euc 1 := 0
    let u₂ : Euc 1 := EuclideanSpace.single 0 1
    ∃ h : Euc 1 × Euc 1 → Euc 1,
      let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
      (IsPartialStronglyConvex f 0 1 (1 / 2) ∧
        IsPartialSmooth f 0 1 2 ∧
        IsLossSmoothMatch f g h 1 0 ∧
        IsSecondLipschitz h 0 1 0 1 0 ∧
        IsFirstGradSecondLipschitz f 0 1 0 1 0 ∧
        HasUniversalPartialMin f 0 1 0) ∧
        u₁ ∈ paramBall (0 : Euc 1) 1 ∧ u₂ ∈ paramBall (0 : Euc 1) 1 ∧
        ¬ (‖partialMinimizer f u₁ - partialMinimizer f u₂‖ ≤ (0 : ℝ) / (1 / 2) * ‖u₁ - u₂‖) := by
  intro g u₁ u₂
  let h : Euc 1 × Euc 1 → Euc 1 :=
    fun p ↦ EuclideanSpace.single 0 (p.1 0 - 10 + (1 / 2000 : ℝ) * p.2 0 * bumpRamp (p.1 0))
  refine ⟨h, ?_⟩
  set f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
  have hnorm_euc1 : ∀ v : Euc 1, ‖v‖ ^ 2 = (v 0) ^ 2 := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  have hin_single : ∀ (c : ℝ) (v : Euc 1), ⟪EuclideanSpace.single 0 c, v⟫_ℝ = c * v 0 :=
    fun c v ↦ by rw [EuclideanSpace.inner_single_left]; simp
  have habs_le_of_mem : ∀ v : Euc 1, v ∈ paramBall (0 : Euc 1) 1 → |v 0| ≤ 1 := fun v hv ↦ by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, mem_paramBall_ofReal_iff zero_le_one,
      sub_zero] at hv
    refine (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp ?_
    rw [sq_abs, ← hnorm_euc1 v]
    exact pow_le_pow_left₀ (norm_nonneg v) hv 2
  set ψ : ℝ → ℝ → ℝ := fun α t ↦ t - 10 + (1 / 2000 : ℝ) * α * bumpRamp t
  set ψ' : ℝ → ℝ → ℝ := fun α t ↦ 1 + (1 / 2000 : ℝ) * α * bumpRamp' t
  set ψ'' : ℝ → ℝ → ℝ := fun α t ↦ (1 / 2000 : ℝ) * α * bumpRamp'' t
  set F : ℝ → ℝ → ℝ := fun α t ↦ (ψ α t) ^ 2 / 2
  set F' : ℝ → ℝ → ℝ := fun α t ↦ ψ α t * ψ' α t
  set F'' : ℝ → ℝ → ℝ := fun α t ↦ (ψ' α t) ^ 2 + ψ α t * ψ'' α t
  have hf_eq_F : ∀ x u : Euc 1, f (x, u) = F (u 0) (x 0) := fun x u ↦ by
    dsimp only [f, g, h, F, ψ]; rw [hnorm_euc1]; simp
  have hd_ψ : ∀ α t, HasDerivAt (ψ α) (ψ' α t) t := fun α t ↦
    (((hasDerivAt_id t).sub_const 10).add
      ((hasDerivAt_bumpRamp t).const_mul ((1 / 2000 : ℝ) * α))).congr_deriv rfl
  have hd_ψ' : ∀ α t, HasDerivAt (ψ' α) (ψ'' α t) t := fun α t ↦ by
    simpa [ψ', ψ''] using
      ((hasDerivAt_bumpRamp' t).const_mul ((1 / 2000 : ℝ) * α)).const_add 1
  have hd_F : ∀ α t, HasDerivAt (F α) (F' α t) t := fun α t ↦
    (((hd_ψ α t).pow 2).div_const 2).congr_deriv (by dsimp [F']; ring)
  have hd_F' : ∀ α t, HasDerivAt (F' α) (F'' α t) t := fun α t ↦
    ((hd_ψ α t).mul (hd_ψ' α t)).congr_deriv (by dsimp [F'']; ring)
  let L₀ : Euc 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) 1)
  have hgrad₁_eq : ∀ x u : Euc 1, grad₁ f x u = EuclideanSpace.single 0 (F' (u 0) (x 0)) :=
    fun x u ↦ by
      have hcomp := (hd_F (u 0) (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
      have hL₀ : ∀ v : Euc 1, L₀ v = v 0 := fun v ↦ by simp [L₀, hin_single]
      have hfeq : (fun x' : Euc 1 ↦ f (x', u)) = fun x' : Euc 1 ↦ F (u 0) (L₀ x') :=
        funext fun x' ↦ by rw [hf_eq_F x' u, hL₀]
      refine grad₁_eq_of_hasFDerivAt (hfeq ▸ hcomp.congr_fderiv ?_)
      ext v; simp [L₀, hL₀ x, hin_single]
  have hF''_bounds : ∀ α : ℝ, |α| ≤ 1 → ∀ t : ℝ, 1 / 2 ≤ F'' α t ∧ F'' α t ≤ 2 := by
    intro α hα t
    obtain ⟨⟨hb0, hb1⟩, ⟨hb'0, hb'2⟩, hb''60⟩ := bumpRamp_bounds t
    have hα_lu := abs_le.mp hα
    dsimp only [F'', ψ, ψ', ψ'']
    by_cases ht2 : t ≤ 2
    · simp only [bumpRamp, bumpRamp', bumpRamp'', ht2, ↓reduceIte]; constructor <;> norm_num
    · by_cases ht3 : t ≤ 3
      · have hψ'_lu := abs_le.mp (show |(1 / 2000 : ℝ) * α * bumpRamp' t| ≤ 1 / 1000 by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hb'0]; nlinarith)
        have hψ_abs : |t - 10 + (1 / 2000 : ℝ) * α * bumpRamp t| ≤ 9 :=
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hψ''_abs : |(1 / 2000 : ℝ) * α * bumpRamp'' t| ≤ 3 / 100 := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity)]; nlinarith [abs_nonneg (bumpRamp'' t)]
        have hprod_lu := abs_le.mp (show
            |(t - 10 + (1 / 2000 : ℝ) * α * bumpRamp t) *
              ((1 / 2000 : ℝ) * α * bumpRamp'' t)| ≤ 27 / 100 by
          rw [abs_mul]
          nlinarith [abs_nonneg (t - 10 + (1 / 2000 : ℝ) * α * bumpRamp t),
            abs_nonneg ((1 / 2000 : ℝ) * α * bumpRamp'' t)])
        constructor <;> nlinarith
      · simp only [bumpRamp', bumpRamp'', ht2, ht3, ↓reduceIte]; constructor <;> norm_num
  have hStrong : IsPartialStronglyConvex f 0 1 (1 / 2) := by
    refine isPartialStronglyConvex_iff.mpr ⟨by positivity, fun u hu x y ↦ ?_⟩
    have hlow := quad_lower_of_deriv2_ge (hd_F (u 0)) (hd_F' (u 0))
      (fun t ↦ (hF''_bounds (u 0) (habs_le_of_mem u hu) t).1) (x 0) (y 0)
    rw [hf_eq_F x u, hf_eq_F y u, hgrad₁_eq x u, hin_single, hnorm_euc1 (y - x)]
    simpa using hlow
  have hSmooth : IsPartialSmooth f 0 1 2 := by
    refine isPartialSmooth_iff.mpr ⟨by positivity, fun u hu x y ↦ ?_⟩
    have hupp := quad_lower_of_deriv2_ge
      (fun t ↦ (hd_F (u 0) t).neg) (fun t ↦ (hd_F' (u 0) t).neg)
      (fun t ↦ neg_le_neg (hF''_bounds (u 0) (habs_le_of_mem u hu) t).2) (x 0) (y 0)
    rw [hf_eq_F x u, hf_eq_F y u, hgrad₁_eq x u, hin_single, hnorm_euc1 (y - x)]
    simp only [Pi.neg_apply, PiLp.sub_apply] at hupp ⊢
    linarith
  have hsm_g := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)
  have hgrad_g : gradient g = id := funext fun s ↦
    (hasGradientAt_iff_hasFDerivAt.mpr
      ((hsm_g.hasFDerivAt s).congr_fderiv (by ext v; rfl))).gradient
  have hmin_att : ∀ u ∈ paramBall (0 : Euc 1) 1,
      let xStar : Euc 1 := EuclideanSpace.single 0 (10 - (1 / 2000 : ℝ) * u 0)
      f (xStar, u) = 0 ∧ partialMinimizer f u = xStar := by
    intro u hu xStar
    have hα := abs_le.mp (habs_le_of_mem u hu)
    have hx0 : xStar 0 = 10 - (1 / 2000 : ℝ) * u 0 := by simp [xStar]
    have hb1 : bumpRamp (xStar 0) = 1 := by
      simp [bumpRamp, show ¬ xStar 0 ≤ 2 by rw [hx0]; linarith,
        show ¬ xStar 0 ≤ 3 by rw [hx0]; linarith]
    have hf0 : f (xStar, u) = 0 := by
      rw [hf_eq_F xStar u]; dsimp only [F, ψ]; rw [hb1, hx0]; ring
    have hmin : IsMinOn (fun x ↦ f (x, u)) univ xStar := fun x _ ↦ by
      change f (xStar, u) ≤ f (x, u); rw [hf0]; dsimp [f, g]; positivity
    exact ⟨hf0, (eq_partialMinimizer_of_isMinOn hStrong hu hmin).symm⟩
  have hLoss : IsLossSmoothMatch f g h 1 0 :=
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ rfl, hgrad_g ▸ hsm_g,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [f, g]; positivity, fun b hb ↦
        (hmin_att 0 (center_mem_paramBall 0 1)).1 ▸ hb ⟨(_, 0), rfl⟩⟩⟩
  have hUniv : HasUniversalPartialMin f 0 1 0 :=
    hasUniversalPartialMin_of_eq_fStar (fun _ _ ↦ by dsimp [f, g]; positivity)
      (fun u hu ↦ ⟨_, (hmin_att u hu).1⟩)
  have hLip : IsSecondLipschitz h 0 1 0 1 0 :=
    isSecondLipschitz_iff.mpr ⟨le_rfl, fun x hx u _ v _ ↦ by
      have hx2 : x 0 ≤ 2 := by linarith [(abs_le.mp (habs_le_of_mem x hx)).2]
      have heq : h (x, u) = h (x, v) := by simp [h, bumpRamp, hx2]
      rw [heq, sub_self, norm_zero, zero_mul]⟩
  have hGradLip : IsFirstGradSecondLipschitz f 0 1 0 1 0 :=
    isFirstGradSecondLipschitz_iff.mpr ⟨le_rfl, fun x hx u _ v _ ↦ by
      have hx2 : x 0 ≤ 2 := by linarith [(abs_le.mp (habs_le_of_mem x hx)).2]
      have heq : grad₁ f x u = grad₁ f x v := by
        rw [hgrad₁_eq x u, hgrad₁_eq x v]; simp [F', ψ, ψ', bumpRamp, bumpRamp', hx2]
      rw [heq, sub_self, norm_zero, zero_mul]⟩
  have hu₁_mem : u₁ ∈ paramBall (0 : Euc 1) 1 := center_mem_paramBall 0 1
  have hu₂_mem : u₂ ∈ paramBall (0 : Euc 1) 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, mem_paramBall_ofReal_iff zero_le_one]
    simp [u₂]
  refine ⟨⟨hStrong, hSmooth, hLoss, hLip, hGradLip, hUniv⟩, hu₁_mem, hu₂_mem, ?_⟩
  rw [(hmin_att u₁ hu₁_mem).2, (hmin_att u₂ hu₂_mem).2]
  have hdiff_zero :
      (EuclideanSpace.single 0 (10 - (1 / 2000 : ℝ) * u₁ 0) -
        EuclideanSpace.single 0 (10 - (1 / 2000 : ℝ) * u₂ 0) : Euc 1) 0 = 1 / 2000 := by
    simp [u₁, u₂]
  have hpos_norm : 0 < ‖(EuclideanSpace.single 0 (10 - (1 / 2000 : ℝ) * u₁ 0) : Euc 1) -
      EuclideanSpace.single 0 (10 - (1 / 2000 : ℝ) * u₂ 0)‖ := by
    refine norm_pos_iff.mpr fun heq ↦ ?_
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) heq
    rw [hdiff_zero] at h0
    norm_num at h0
  have hrhs0 : (0 : ℝ) / (1 / 2) * ‖u₁ - u₂‖ = 0 := by ring
  linarith

/-- Non-degenerate joint-hypothesis witness (`G₁ > 0`, `x₀ ≠ 0`, `0 < f(x₀, u₀) - fStar`) verifying
that all standing and coupling hypotheses of `gd_linear_convergence` are simultaneously
satisfiable. -/
theorem exists_gd_linear_convergence_witness :
    let G₁ : ℝ := 1 / 2
    let g : Euc 1 → ℝ := fun s ↦ ‖s‖ ^ 2 / 2
    let h : Euc 1 × Euc 1 → Euc 1 := fun p ↦ p.1 + G₁ • p.2
    let f : Euc 1 × Euc 1 → ℝ := fun p ↦ g (h p)
    let x₀ : Euc 1 := EuclideanSpace.single 0 1
    let u₀ : Euc 1 := 0
    0 < G₁ ∧ x₀ ≠ 0 ∧ 0 < f (x₀, u₀) - 0 ∧
      IsPartialStronglyConvex f u₀ ⊤ 1 ∧ IsPartialSmooth f u₀ ⊤ 1 ∧
      IsLossSmoothMatch f g h 1 0 ∧ IsSecondLipschitz h x₀ ⊤ u₀ ⊤ G₁ ∧
      HasUniversalPartialMin f u₀ ⊤ 0 ∧ G₁ ^ 4 ≤ (1 : ℝ) ^ 2 / (8 * 1 ^ 2) := by
  intro G₁ g h f x₀ u₀
  have hsm := TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)
  have hgrad_g : gradient g = id := funext fun s ↦ HasGradientAt.gradient <|
    hasGradientAt_iff_hasFDerivAt.mpr <| (hsm.hasFDerivAt s).congr_fderiv
      (by ext v; rfl : innerSL ℝ s = InnerProductSpace.toDual ℝ (Euc 1) s)
  have hg₁ : ∀ x u, grad₁ f x u = x + G₁ • u := fun x u ↦ by
    have hcomp := (hsm.hasFDerivAt (x + G₁ • u)).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (G₁ • u))
    exact grad₁_eq_of_hasFDerivAt (hcomp.congr_fderiv (by ext v; simp))
  have hquad : ∀ x y u, f (y, u) = f (x, u) + ⟪grad₁ f x u, y - x⟫_ℝ + 1 / 2 * ‖y - x‖ ^ 2 :=
    fun x y u ↦ by
      rw [hg₁ x u]; dsimp only [f, g, h]
      rw [show y + G₁ • u = (x + G₁ • u) + (y - x) by abel, norm_add_sq_real]; ring
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : Euc 1 ↦ v.ofLp 0) h0
    simp [x₀] at this
  have hf₀_pos : 0 < f (x₀, u₀) - 0 := by
    dsimp only [f, g, h, u₀]
    rw [smul_zero, add_zero, sub_zero, show ‖x₀‖ = 1 by simp [x₀]]
    norm_num
  refine ⟨by norm_num [G₁], hx₀_ne, hf₀_pos,
    isPartialStronglyConvex_iff.mpr ⟨zero_lt_one, fun u _ x y ↦ (hquad x y u).ge⟩,
    isPartialSmooth_iff.mpr ⟨zero_le_one, fun u _ x y ↦ (hquad x y u).le⟩,
    isLossSmoothMatch_iff.mpr ⟨fun _ _ ↦ rfl, hgrad_g ▸ hsm,
      ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ by dsimp [g]; positivity, fun b hb ↦ by simpa [g] using hb ⟨0, rfl⟩⟩,
      ⟨fun _ ⟨p, hp⟩ ↦ hp ▸ by dsimp [f, g]; positivity,
        fun b hb ↦ by simpa [f, g, h] using hb ⟨(0, 0), rfl⟩⟩⟩,
    isSecondLipschitz_iff.mpr ⟨by norm_num [G₁], fun x _ u _ v _ ↦ by
      rw [show h (x, u) - h (x, v) = G₁ • (u - v) by dsimp [h]; rw [smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [G₁])]⟩,
    hasUniversalPartialMin_of_eq_fStar (fun _ _ ↦ by dsimp [f, g]; positivity)
      (fun u _ ↦ ⟨-(G₁ • u), by simp [f, g, h]⟩),
    by norm_num [G₁]⟩

end Papers.arxiv_2306_08109
