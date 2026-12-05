module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexamples to Literal Source Discrepancies

This module constructs genuine-carrier counterexamples demonstrating each source discrepancy
identified during formalization and contrasts them with the corrected formulations used in the
main modules.

## Main declarations

- `prop_aux_literal_false`, `prop_aux_literal_not_forall`: Proposition 1 (`\label{prop:aux}`)
  cannot hold without the data scale $C_g$ in $C(C_g + |g^-| + |g^+|)$, since homogeneous
  Dirichlet data with $g \equiv 1$ gives a nonzero solution $w(x) = x(1-x)/2$.
- `prop_MXO_literal_false`: Proposition 2 (`\label{prop:MXO}`) fails literally with $2^l$ and
  $\gamma = 2\max\{1, C_1^2\}$ at $C_1 = 1$, $\tilde{\rho} = 1$, $l = 2$ ($81 > 68$).
- `eq_Utj_trunc_literal_false`: the truncated Cauchy-product upper indices $A_j, B_j$ in eq.
  (`\ref{eq:Utj}`) omit nonzero terms at $j = 3$ for $\alpha(x) = 1 + x^2$.
- `rawRightTaylor_sign_false`: the literal right Taylor coefficients in eq. (`\ref{eq:Utj}`)
  omit the alternating sign $(-1)^k$ required by $x = 1 - \varepsilon \hat{x}$.
- `bc_right_sign_literal_false`, `bc_right_sign_literal_witness`: the literal matching sign
  $\hat{U}_{j+1}'(0) = -U_j'(1)$ in eq. (`\ref{bc_ij}`) prevents $O(1)$ boundary derivative
  cancellation at $x = 1$.
- `rawLayerExpansion_deriv_zero_mismatch`, `leftLayerExpansion_deriv_zero_cancel`: summing
  $\tilde{u}_M^{BL}$ only up to $M$ as printed in eq. (`\ref{utM}`) fails to cancel the
  leading boundary derivative at $x = 0$, whereas summing to $M + 1$ restores cancellation.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff Topology
open Filter Set

public section

/-! ### Private analytic and derivative helpers -/

private lemma iteratedDerivWithin_Icc_eq {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n f (Icc (0 : ℝ) 1) x = iteratedDeriv n f x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (zero_lt_one' ℝ))
    (hf.contDiffAt.of_le (by simp)) hx

private lemma isAnalyticBoundOnI_const (c : ℝ) {C γ : ℝ} (hC : |c| ≤ C) (hγ : 0 ≤ γ) :
    IsAnalyticBoundOnI (fun _ : ℝ ↦ c) C γ := by
  rw [isAnalyticBoundOnI_def]
  have hC0 : 0 ≤ C := (abs_nonneg c).trans hC
  refine ⟨contDiffOn_const, fun n ↦ supNormI_le (by positivity) fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_Icc_eq contDiff_const n hx, iteratedDeriv_const]
  rcases n with _ | n
  · simpa using hC
  · simp only [Nat.succ_ne_zero, ↓reduceIte, abs_zero]; positivity

private lemma modelBVPData_const_unit :
    IsModelBVPData (fun _ : ℝ ↦ 1) (fun _ : ℝ ↦ 0) (fun _ : ℝ ↦ 1) 1 1 1 1 1 1 := by
  rw [isModelBVPData_iff]
  exact ⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
    isAnalyticBoundOnI_const 1 (by norm_num) (by norm_num),
    isAnalyticBoundOnI_const 0 (by norm_num) (by norm_num),
    isAnalyticBoundOnI_const 1 (by norm_num) (by norm_num),
    ⟨1, one_pos, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl⟩

private lemma contDiff_one_add : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + x) :=
  contDiff_const.add contDiff_id

private lemma iteratedDeriv_one_add (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 + t) x =
      if n = 0 then 1 + x else if n = 1 then 1 else 0 := by
  have hd1 : deriv (fun t : ℝ ↦ 1 + t) = fun _ : ℝ ↦ (1 : ℝ) := funext fun t ↦ by simp
  rcases n with _ | _ | n
  · simp
  · simp [iteratedDeriv_one, hd1]
  · rw [iteratedDeriv_succ', hd1, iteratedDeriv_const]; simp

private lemma isAnalyticBoundOnI_one_add : IsAnalyticBoundOnI (fun x : ℝ ↦ 1 + x) 2 1 := by
  rw [isAnalyticBoundOnI_def]
  refine ⟨contDiff_one_add.contDiffOn, fun n ↦ supNormI_le (by positivity) fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_Icc_eq contDiff_one_add n hx, iteratedDeriv_one_add]
  rcases n with _ | _ | n
  · simp only [↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), abs_zero]; positivity

private lemma contDiff_one_add_sq : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 + x ^ 2) :=
  contDiff_const.add (contDiff_id.pow 2)

private lemma iteratedDeriv_one_add_sq (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 + t ^ 2) x =
      if n = 0 then 1 + x ^ 2 else if n = 1 then 2 * x else if n = 2 then 2 else 0 := by
  have hd1 : deriv (fun t : ℝ ↦ 1 + t ^ 2) = fun t : ℝ ↦ 2 * t := funext fun t ↦ by
    simp [((hasDerivAt_pow 2 t).const_add (1 : ℝ)).deriv]
  have hd2 : deriv (fun t : ℝ ↦ 2 * t) = fun _ : ℝ ↦ (2 : ℝ) := funext fun t ↦ by simp
  rcases n with _ | _ | _ | n
  · simp
  · simp [iteratedDeriv_one]
  · simp [iteratedDeriv_succ', hd1, hd2]
  · rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_const]; simp

private lemma isAnalyticBoundOnI_one_add_sq :
    IsAnalyticBoundOnI (fun x : ℝ ↦ 1 + x ^ 2) 2 1 := by
  rw [isAnalyticBoundOnI_def]
  refine ⟨contDiff_one_add_sq.contDiffOn, fun n ↦ supNormI_le (by positivity) fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_Icc_eq contDiff_one_add_sq n hx, iteratedDeriv_one_add_sq]
  rcases n with _ | _ | _ | n
  · simp only [↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    rw [abs_of_nonneg (by positivity)]; linarith
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      abs_of_nonneg (by linarith [hx.1])]
    norm_num; linarith [hx.2]
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
    norm_num
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), abs_zero]
    positivity

private lemma contDiff_quadHalf : ContDiff ℝ ⊤ (fun x : ℝ ↦ x * (1 - x) / 2) :=
  (contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const 2

private lemma hasDerivAt_quadHalf (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 - t) / 2) ((1 - 2 * x) / 2) x := by
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - x) + x * (-1)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub (1 : ℝ))
  convert hmul.div_const 2 using 1
  ring

private lemma sturmLiouville_quadHalf (x : ℝ) :
    SturmLiouvilleOp (fun _ ↦ 1) (fun _ ↦ 0) (fun t ↦ t * (1 - t) / 2) x = 1 := by
  rw [sturmLiouvilleOp_def]
  have hd_eq : (fun t : ℝ ↦ (1 : ℝ) * deriv (fun s : ℝ ↦ s * (1 - s) / 2) t) =
      fun t : ℝ ↦ (1 - 2 * t) / 2 := funext fun t ↦ by
    rw [one_mul, (hasDerivAt_quadHalf t).deriv]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) / 2) (-1) x := by
    have h : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) / 2) (-(2 * 1) / 2) x :=
      (((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)).div_const 2
    convert h using 1; norm_num
  rw [hd_eq, hd2.deriv]; ring

private lemma derivWithin_quadHalf_zero :
    derivWithin (fun x : ℝ ↦ x * (1 - x) / 2) (Icc (0 : ℝ) 1) 0 = 1 / 2 := by
  have hs := (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 0 (left_mem_Icc.mpr zero_le_one)
  simpa using (hasDerivAt_quadHalf 0).hasDerivWithinAt.derivWithin hs

private lemma derivWithin_quadHalf_one :
    derivWithin (fun x : ℝ ↦ x * (1 - x) / 2) (Icc (0 : ℝ) 1) 1 = -1 / 2 := by
  have hs := (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 1 (right_mem_Icc.mpr zero_le_one)
  have hd := (hasDerivAt_quadHalf 1).hasDerivWithinAt.derivWithin hs
  linarith

private lemma hasDerivAt_const_mul_exp_neg (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c * Complex.exp (-w)) (-c * Complex.exp (-z)) z := by
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (Complex.exp (-z) * -1) z :=
    (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
  convert h2.const_mul c using 1; ring

private lemma iteratedDeriv_const_mul_exp_neg (c : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ c * Complex.exp (-w)) z =
      (-1 : ℂ) ^ n * c * Complex.exp (-z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun w : ℂ ↦ c * Complex.exp (-w)) =
        fun w : ℂ ↦ (-1 : ℂ) ^ n * c * Complex.exp (-w) from funext ih,
      (hasDerivAt_const_mul_exp_neg ((-1 : ℂ) ^ n * c) z).deriv, pow_succ']
    ring

private lemma tendsto_const_mul_exp_neg_real (c : ℂ) :
    Tendsto (fun x : ℝ ↦ c * Complex.exp (-(x : ℂ))) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have heq : (fun x : ℝ ↦ ‖c * Complex.exp (-(x : ℂ))‖) = fun x : ℝ ↦ ‖c‖ * Real.exp (-x) := by
    ext x; rw [norm_mul, Complex.norm_exp]; simp
  rw [heq]
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ‖c‖

private lemma hasDerivAt_exp_neg_re_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (c * Complex.exp (-(t : ℂ))).re)
      ((-c * Complex.exp (-(x : ℂ))).re) x := by
  have hd := (hasDerivAt_const_mul_exp_neg c (x : ℂ)).comp_ofReal
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd

/-! ### Counterexamples 1–6 -/

/-- **Counterexample 1**: On genuine analytic Sturm-Liouville BVP data $\alpha \equiv 1$,
$\beta \equiv 0$, $g \equiv 1$ with homogeneous Dirichlet boundary values $w(0) = w(1) = 0$ and
exact solution $w(x) = x(1-x)/2$, we have $\|w\|_{\infty, I} \ge 1/8 > 0$, so the literal
Proposition 1 (`\label{prop:aux}`) bound $\|w^{(n)}\|_{\infty, I} \le C(|w(0)| + |w(1)|)\gamma^n
n!$ (omitting $C_g$) fails for all $C, \gamma > 0$. -/
theorem prop_aux_literal_false :
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := fun x ↦ x * (1 - x) / 2
    IsModelBVPData α β g 1 1 1 1 1 1 ∧
      IsAnalyticBoundOnI α 1 1 ∧ IsAnalyticBoundOnI β 1 1 ∧ IsAnalyticBoundOnI g 1 1 ∧
      ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) ∧
      w 0 = 0 ∧ w 1 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ α x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ β x) ∧
      1 / 8 ≤ supNormI w ∧
      ¬ (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
        ∀ n : ℕ, supNormI (iteratedDeriv n w) ≤
          C * (|w 0| + |w 1|) * γ ^ n * (n.factorial : ℝ)) := by
  intro α β g w
  have hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) := contDiff_quadHalf.contDiffOn
  have hw0 : w 0 = 0 := by norm_num [w]
  have hw1 : w 1 = 0 := by norm_num [w]
  have hsup : 1 / 8 ≤ supNormI w := by
    have hge := abs_le_supNormI hw.continuousOn ⟨by norm_num, by norm_num⟩ (x := (1 / 2 : ℝ))
    norm_num [w] at hge; exact hge
  have hnot : ¬ (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ n : ℕ, supNormI (iteratedDeriv n w) ≤ C * (|w 0| + |w 1|) * γ ^ n * (n.factorial : ℝ)) := by
    rintro ⟨C, γ, _, _, hbound⟩
    have h0 := hbound 0
    simp only [iteratedDeriv_zero, hw0, hw1, abs_zero, add_zero, mul_zero, zero_mul] at h0
    linarith
  exact ⟨modelBVPData_const_unit, isAnalyticBoundOnI_const 1 (by norm_num) (by norm_num),
    isAnalyticBoundOnI_const 0 (by norm_num) (by norm_num),
    isAnalyticBoundOnI_const 1 (by norm_num) (by norm_num),
    hw, fun x _ ↦ sturmLiouville_quadHalf x, hw0, hw1,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, hsup, hnot⟩

/-- Negation of the universal literal statement of Proposition 1 (`\label{prop:aux}`). -/
theorem prop_aux_literal_not_forall :
    ¬ (∀ (α β g w : ℝ → ℝ) (Cα γα Cβ γβ Cg γg αmin : ℝ),
      0 < Cα → 0 < γα → 0 < Cβ → 0 < γβ → 0 < Cg → 0 < γg → 0 < αmin →
      IsAnalyticBoundOnI α Cα γα → IsAnalyticBoundOnI β Cβ γβ →
      IsAnalyticBoundOnI g Cg γg →
      (∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x) → (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) →
      ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
      ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
        ∀ n : ℕ, supNormI (iteratedDeriv n w) ≤
          C * (|w 0| + |w 1|) * γ ^ n * (n.factorial : ℝ)) := by
  intro h
  obtain ⟨_, hα, hβ, hg, hw, hode, _, _, hα_lb, hβ_lb, _, hnot⟩ := prop_aux_literal_false
  exact hnot (h (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun x ↦ x * (1 - x) / 2)
    1 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos one_pos
    hα hβ hg hα_lb hβ_lb hw hode)

/-- **Counterexample 2**: The literal inequalities of Proposition 2 (`\label{prop:MXO}`) with
factor $2^l$ and $\gamma = 2 \max\{1, C_1^2\}$ fail at $C_1 = 1$, $\tilde{\rho} = 1$, $l = 2$,
where $(C_1 l + \tilde{\rho})^{2l} = 81 > 68 = 2^l(C_1 l)^{2l} + 2^l\tilde{\rho}^{2l} =
\gamma^l(l^{2l} + \tilde{\rho}^{2l})$. -/
theorem prop_MXO_literal_false :
    let C₁ : ℝ := 1
    let ρtilde : ℝ := 1
    let l : ℕ := 2
    let γ : ℝ := 2 * max 1 (C₁ ^ 2)
    0 < C₁ ∧ 0 ≤ ρtilde ∧ γ = 2 ∧
      (C₁ * (l : ℝ) + ρtilde) ^ (2 * l) = 81 ∧
      (2 : ℝ) ^ l * (C₁ * (l : ℝ)) ^ (2 * l) + (2 : ℝ) ^ l * ρtilde ^ (2 * l) = 68 ∧
      γ ^ l * ((l : ℝ) ^ (2 * l) + ρtilde ^ (2 * l)) = 68 ∧
      ¬ ((C₁ * (l : ℝ) + ρtilde) ^ (2 * l) ≤
        (2 : ℝ) ^ l * (C₁ * (l : ℝ)) ^ (2 * l) + (2 : ℝ) ^ l * ρtilde ^ (2 * l)) ∧
      ¬ ((C₁ * (l : ℝ) + ρtilde) ^ (2 * l) ≤
        γ ^ l * ((l : ℝ) ^ (2 * l) + ρtilde ^ (2 * l))) := by
  intro C₁ ρtilde l γ
  have hγ : γ = 2 := by dsimp [γ, C₁]; norm_num
  refine ⟨by norm_num, by norm_num, hγ, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ((try rw [hγ]); dsimp [C₁, ρtilde, l]; norm_num)

/-- **Counterexample 3**: On genuine analytic BVP data $\alpha(x) = 1 + x^2$, $\beta(x) = 0$,
$f(x) = 1$, for any $\tilde{U}$ with $\tilde{U}_0 = 0$ and $\tilde{U}_1(z) = c e^{-z}$ ($c \neq 0$),
at $j = 3$ and $z = 1$ the truncated formula `paperTruncLeftRHS` (`\label{eq:Utj}`, $A_3 = 1$)
evaluates to $0$ while the full Cauchy product `leftLayerRHS` equals $-c e^{-1} \neq 0$. -/
theorem eq_Utj_trunc_literal_false {c : ℂ} (hc : c ≠ 0) {Utilde : ℕ → ℂ → ℂ}
    (hU0 : Utilde 0 = 0) (hU1 : ∀ z : ℂ, Utilde 1 z = c * Complex.exp (-z)) :
    let α : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let β : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    IsModelBVPData α β f 2 1 1 1 1 1 ∧
      Differentiable ℂ (Utilde 0) ∧ Differentiable ℂ (Utilde 1) ∧
      (∀ z : ℂ, iteratedDeriv 4 (Utilde 0) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde 0) z = 0) ∧
      Utilde 0 0 = 0 ∧ deriv (Utilde 0) 0 = 0 ∧
      Tendsto (fun x : ℝ ↦ Utilde 0 x) atTop (nhds 0) ∧
      (∀ z : ℂ, iteratedDeriv 4 (Utilde 1) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde 1) z = 0) ∧
      Tendsto (fun x : ℝ ↦ Utilde 1 x) atTop (nhds 0) ∧
      paperTruncA 3 = 1 ∧
      paperTruncLeftRHS α β Utilde 3 1 = 0 ∧
      leftLayerRHS α β Utilde 3 1 = -c * Complex.exp (-1) ∧
      paperTruncLeftRHS α β Utilde 3 1 ≠ leftLayerRHS α β Utilde 3 1 := by
  intro α β f
  have hdata : IsModelBVPData α β f 2 1 1 1 1 1 := by
    rw [isModelBVPData_iff]
    exact ⟨by norm_num, one_pos, one_pos, one_pos, one_pos, one_pos,
      isAnalyticBoundOnI_one_add_sq, isAnalyticBoundOnI_const 0 (by norm_num) (by norm_num),
      isAnalyticBoundOnI_const 1 (by norm_num) (by norm_num),
      ⟨1, one_pos, fun x _ ↦ by dsimp [α]; linarith [sq_nonneg x]⟩, fun _ _ ↦ le_rfl⟩
  have hU1_eq : Utilde 1 = fun z ↦ c * Complex.exp (-z) := funext hU1
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hlta1 : leftTaylorAlpha α 1 = 0 := funext fun z ↦ by
    rw [leftTaylorAlpha_def, iteratedDerivWithin_Icc_eq contDiff_one_add_sq 1 hmem0,
      iteratedDeriv_one_add_sq]; simp
  have hlta2 : leftTaylorAlpha α 2 = fun z : ℂ ↦ z ^ 2 := funext fun z ↦ by
    rw [leftTaylorAlpha_def, iteratedDerivWithin_Icc_eq contDiff_one_add_sq 2 hmem0,
      iteratedDeriv_one_add_sq]; norm_num
  have hltb : ∀ k : ℕ, ∀ z : ℂ, leftTaylorBeta β k z = 0 := fun k z ↦ by
    rw [leftTaylorBeta_def, iteratedDerivWithin_Icc_eq contDiff_const k hmem0, iteratedDeriv_const]
    simp
  have hA3 : paperTruncA 3 = 1 := by rw [paperTruncA_def]
  have htrunc : paperTruncLeftRHS α β Utilde 3 1 = 0 := by
    rw [paperTruncLeftRHS_def, hA3, paperTruncB_def]; simp [hlta1, hltb]
  have hfull : leftLayerRHS α β Utilde 3 1 = -c * Complex.exp (-1) := by
    rw [leftLayerRHS_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
      show Finset.Icc 0 (3 - 2) = {0, 1} from by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, zero_ne_one, hltb,
      zero_mul, add_zero, sub_zero]
    rw [hlta1]
    have hU0_id : iteratedDeriv 2 (Utilde 0) 1 = 0 := by
      rw [hU0, show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl, iteratedDeriv_const]; simp
    have hd_U0 : deriv (Utilde 0) 1 = 0 := by rw [hU0]; simp
    simp only [Pi.zero_apply, zero_mul, deriv_zero, zero_add, Nat.reduceSub, hU0_id, hd_U0,
      mul_zero, add_zero]
    have hdlta2 : deriv (leftTaylorAlpha α 2) 1 = 2 := by
      rw [hlta2]; simp [(hasDerivAt_pow 2 (1 : ℂ)).deriv]
    rw [hdlta2, hlta2, hU1_eq, iteratedDeriv_const_mul_exp_neg,
      (hasDerivAt_const_mul_exp_neg c 1).deriv]
    ring
  have hne : paperTruncLeftRHS α β Utilde 3 1 ≠ leftLayerRHS α β Utilde 3 1 := by
    rw [htrunc, hfull]
    intro h
    rcases mul_eq_zero.mp (by linear_combination h : c * Complex.exp (-1) = 0) with hc0 | hexp
    · exact hc hc0
    · exact Complex.exp_ne_zero (-1) hexp
  refine ⟨hdata, by rw [hU0]; exact differentiable_const _, fun z ↦ by
      rw [hU1_eq]; exact (hasDerivAt_const_mul_exp_neg c z).differentiableAt,
    fun z ↦ by rw [hU0]; simp, by simp [hU0], by simp [hU0],
    by rw [hU0]; exact tendsto_const_nhds,
    fun z ↦ by
      rw [hU1_eq, iteratedDeriv_const_mul_exp_neg, iteratedDeriv_const_mul_exp_neg]
      dsimp [α]; norm_num,
    by simpa [hU1_eq] using tendsto_const_mul_exp_neg_real c, hA3, htrunc, hfull, hne⟩

/-- **Counterexample 4**: For $\alpha(x) = 1 + x$, the corrected right Taylor monomial
`rightTaylorAlpha α 1 1` equals $-1$ whereas the literal formula `rawRightTaylorAlpha α 1 1` in eq.
(`\ref{eq:Utj}`) equals $1$; furthermore `rightTaylorAlpha` matches the linear Taylor expansion of
$\alpha(1 - \varepsilon\hat{x})$ around $x = 1$. -/
theorem rawRightTaylor_sign_false :
    let α : ℝ → ℝ := fun x ↦ 1 + x
    IsAnalyticBoundOnI α 2 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ α x) ∧
      rightTaylorAlpha α 1 1 = -1 ∧
      rawRightTaylorAlpha α 1 1 = 1 ∧
      rightTaylorAlpha α 1 1 ≠ rawRightTaylorAlpha α 1 1 ∧
      (∀ ε xhat : ℝ,
        ((α (1 - ε * xhat) : ℝ) : ℂ) =
          rightTaylorAlpha α 0 (xhat : ℂ) + (ε : ℂ) * rightTaylorAlpha α 1 (xhat : ℂ)) ∧
      ((α (1 - 1 * 1) : ℝ) : ℂ) ≠
        rawRightTaylorAlpha α 0 1 + 1 * rawRightTaylorAlpha α 1 1 := by
  intro α
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hr0 : ∀ z : ℂ, rightTaylorAlpha α 0 z = 2 := fun z ↦ by
    rw [rightTaylorAlpha_def, iteratedDerivWithin_Icc_eq contDiff_one_add 0 hmem1,
      iteratedDeriv_one_add]; norm_num [α]
  have hr1 : ∀ z : ℂ, rightTaylorAlpha α 1 z = -z := fun z ↦ by
    rw [rightTaylorAlpha_def, iteratedDerivWithin_Icc_eq contDiff_one_add 1 hmem1,
      iteratedDeriv_one_add]; norm_num
  have hraw0 : ∀ z : ℂ, rawRightTaylorAlpha α 0 z = 2 := fun z ↦ by
    rw [rawRightTaylorAlpha_def, iteratedDerivWithin_Icc_eq contDiff_one_add 0 hmem1,
      iteratedDeriv_one_add]; norm_num [α]
  have hraw1 : ∀ z : ℂ, rawRightTaylorAlpha α 1 z = z := fun z ↦ by
    rw [rawRightTaylorAlpha_def, iteratedDerivWithin_Icc_eq contDiff_one_add 1 hmem1,
      iteratedDeriv_one_add]; norm_num
  refine ⟨isAnalyticBoundOnI_one_add, fun x hx ↦ by dsimp [α]; linarith [hx.1],
    hr1 1, hraw1 1, ?_, ?_, ?_⟩
  · rw [hr1 1, hraw1 1]; norm_num
  · intro ε xhat; rw [hr0, hr1]; dsimp [α]; push_cast; ring
  · rw [hraw0, hraw1]; dsimp [α]; norm_num

/-- **Counterexample 5**: For $\alpha \equiv 1$, $\beta \equiv 0$, $f \equiv 1$ with leading outer
solution $U_0(x) = x(1-x)/2$, imposing the literal boundary condition $\hat{U}_1'(0) = -U_0'(1)
= 1/2$ printed in eq. (`\ref{bc_ij}`) gives $U_0'(1) - \mathrm{Re}\,\hat{U}_1'(0) = -1 \neq 0$,
preventing $O(1)$ boundary derivative cancellation at $x = 1$. -/
theorem bc_right_sign_literal_false {Uhat : ℕ → ℂ → ℂ} (hU0 : Uhat 0 = 0)
    (hderiv1 :
      let U₀ : ℝ → ℝ := fun x ↦ x * (1 - x) / 2
      deriv (Uhat 1) 0 = -((derivWithin U₀ (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ)) :
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let U₀ : ℝ → ℝ := fun x ↦ x * (1 - x) / 2
    IsModelBVPData α β f 1 1 1 1 1 1 ∧
      ContDiffOn ℝ ⊤ U₀ (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β U₀ x = f x) ∧
      U₀ 0 = 0 ∧ U₀ 1 = 0 ∧ derivWithin U₀ (Icc (0 : ℝ) 1) 1 = -1 / 2 ∧
      Uhat 0 0 = 0 ∧ deriv (Uhat 1) 0 = 1 / 2 ∧
      derivWithin U₀ (Icc (0 : ℝ) 1) 1 - (deriv (Uhat 1) 0).re = -1 ∧
      derivWithin U₀ (Icc (0 : ℝ) 1) 1 - (deriv (Uhat 1) 0).re ≠ 0 := by
  intro α β f U₀
  have hd1_U0 : derivWithin U₀ (Icc (0 : ℝ) 1) 1 = -1 / 2 := derivWithin_quadHalf_one
  have hd1_Uhat : deriv (Uhat 1) 0 = 1 / 2 := by
    have h1 := hderiv1; dsimp only at h1; rw [h1, hd1_U0]; push_cast; ring
  have hdiff : derivWithin U₀ (Icc (0 : ℝ) 1) 1 - (deriv (Uhat 1) 0).re = -1 := by
    rw [hd1_U0, hd1_Uhat]; norm_num
  exact ⟨modelBVPData_const_unit, contDiff_quadHalf.contDiffOn,
    fun x _ ↦ sturmLiouville_quadHalf x, by norm_num [U₀], by norm_num [U₀], hd1_U0,
    by simp [hU0], hd1_Uhat, hdiff, by rw [hdiff]; norm_num⟩

/-- Concrete right-layer witness for Counterexample 5: taking $\hat{U}_0 = 0$ and
$\hat{U}_1(z) = -\frac{1}{2} e^{-z}$ solves the $j = 1$ right-layer ODE, decays at $\infty$, and
satisfies the literal condition $\hat{U}_1'(0) = -U_0'(1)$, yielding boundary derivative $-1 \neq 0$
for $u_0^S + \hat{u}_0^{BL}$ at $x = 1$ for every $\varepsilon \neq 0$. -/
theorem bc_right_sign_literal_witness (U : ℕ → ℝ → ℝ) (hU0 : U 0 = fun x ↦ x * (1 - x) / 2)
    {ε : ℝ} (hε : ε ≠ 0) :
    let α : ℝ → ℝ := fun _ ↦ 1
    let Uhat : ℕ → ℂ → ℂ := fun j z ↦ if j = 1 then -(1 / 2 : ℂ) * Complex.exp (-z) else 0
    Uhat 0 = 0 ∧
      (∀ z : ℂ, iteratedDeriv 4 (Uhat 1) z - (α 1 : ℂ) * iteratedDeriv 2 (Uhat 1) z = 0) ∧
      Tendsto (fun x : ℝ ↦ Uhat 1 x) atTop (nhds 0) ∧
      deriv (Uhat 1) 0 = -((derivWithin (U 0) (Icc (0 : ℝ) 1) 1 : ℝ) : ℂ) ∧
      derivWithin (fun x ↦ smoothExpansion U 0 ε x + rightLayerExpansion Uhat 0 ε x)
        (Icc (0 : ℝ) 1) 1 = -1 ∧
      derivWithin (fun x ↦ smoothExpansion U 0 ε x + rightLayerExpansion Uhat 0 ε x)
        (Icc (0 : ℝ) 1) 1 ≠ 0 := by
  intro α Uhat
  have hUh0 : Uhat 0 = 0 := funext fun z ↦ by simp [Uhat]
  have hUh1 : Uhat 1 = fun z : ℂ ↦ -(1 / 2 : ℂ) * Complex.exp (-z) := funext fun z ↦ by
    simp [Uhat]
  have hs := (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 1 (right_mem_Icc.mpr zero_le_one)
  have hsum_eq : (fun x : ℝ ↦ smoothExpansion U 0 ε x + rightLayerExpansion Uhat 0 ε x) =
      fun x : ℝ ↦ U 0 x + ε * ((-(1 / 2 : ℂ)) * Complex.exp (-(((1 - x) / ε : ℝ) : ℂ))).re := by
    ext x
    rw [smoothExpansion_def, rightLayerExpansion_def, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hUh0, hUh1]
  have hd_layer : HasDerivAt
      (fun x : ℝ ↦ ε * ((-(1 / 2 : ℂ)) * Complex.exp (-(((1 - x) / ε : ℝ) : ℂ))).re)
      (-1 / 2) 1 := by
    have hcomp := (hasDerivAt_exp_neg_re_ofReal (-(1 / 2 : ℂ)) ((1 - 1) / ε)).comp 1
      (((hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)).div_const ε)
    have hmul : HasDerivAt
        (fun x : ℝ ↦ ε * ((-(1 / 2 : ℂ)) * Complex.exp (-(((1 - x) / ε : ℝ) : ℂ))).re)
        (ε * ((-(-(1 / 2 : ℂ)) * Complex.exp (-(((1 - (1 : ℝ)) / ε : ℝ) : ℂ))).re * (-1 / ε)))
        1 := by
      simpa [Function.comp_def] using hcomp.const_mul ε
    convert hmul using 1
    simp only [sub_self, zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
      neg_neg, Complex.div_ofNat_re, Complex.one_re]
    field_simp [hε]
  have hd_tot : derivWithin (fun x ↦ smoothExpansion U 0 ε x + rightLayerExpansion Uhat 0 ε x)
      (Icc (0 : ℝ) 1) 1 = -1 := by
    rw [hsum_eq]
    have hU0_d : HasDerivAt (U 0) (-1 / 2) 1 := by
      rw [hU0]; convert hasDerivAt_quadHalf 1 using 1; norm_num
    have hadd := (hU0_d.fun_add hd_layer).hasDerivWithinAt.derivWithin hs
    linarith
  refine ⟨hUh0, fun z ↦ by
      rw [hUh1, iteratedDeriv_const_mul_exp_neg, iteratedDeriv_const_mul_exp_neg]
      dsimp [α]; norm_num,
    by simpa [hUh1] using tendsto_const_mul_exp_neg_real (-(1 / 2 : ℂ)),
    by rw [hUh1, (hasDerivAt_const_mul_exp_neg (-(1 / 2 : ℂ)) 0).deriv, hU0,
      derivWithin_quadHalf_one]; norm_num,
    hd_tot, by rw [hd_tot]; norm_num⟩

/-- **Counterexample 6**: For $\alpha \equiv 1$, $\beta \equiv 0$, $f \equiv 1$ with leading outer
solution $U_0(x) = x(1-x)/2$ and $\tilde{U}_0 = 0$, the literal truncated left expansion
`rawLeftLayerExpansion` in eq. (`\ref{utM}`) at $M = 0$ leaves `derivWithin = 1/2 ≠ 0` at $x = 0$,
contradicting the cancellation assumed in the remainder derivative calculation. -/
theorem rawLayerExpansion_deriv_zero_mismatch (U : ℕ → ℝ → ℝ) (Utilde : ℕ → ℂ → ℂ)
    (hU0 : U 0 = fun x ↦ x * (1 - x) / 2) (hUt0 : Utilde 0 = 0) (ε : ℝ) :
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    IsModelBVPData α β f 1 1 1 1 1 1 ∧
      ContDiffOn ℝ ⊤ (U 0) (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β (U 0) x = f x) ∧
      U 0 0 = 0 ∧ U 0 1 = 0 ∧
      Differentiable ℂ (Utilde 0) ∧
      (∀ z : ℂ, iteratedDeriv 4 (Utilde 0) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde 0) z = 0) ∧
      Utilde 0 0 = 0 ∧ deriv (Utilde 0) 0 = 0 ∧
      Tendsto (fun x : ℝ ↦ Utilde 0 x) atTop (nhds 0) ∧
      derivWithin (fun x ↦ smoothExpansion U 0 ε x + rawLeftLayerExpansion Utilde 0 ε x)
        (Icc (0 : ℝ) 1) 0 = 1 / 2 ∧
      derivWithin (fun x ↦ smoothExpansion U 0 ε x + rawLeftLayerExpansion Utilde 0 ε x)
        (Icc (0 : ℝ) 1) 0 ≠ 0 := by
  intro α β f
  have hd_eq : (fun x ↦ smoothExpansion U 0 ε x + rawLeftLayerExpansion Utilde 0 ε x) =
      fun x ↦ x * (1 - x) / 2 := by
    ext x
    rw [smoothExpansion_def, rawLeftLayerExpansion_def, Finset.sum_range_one, Finset.sum_range_one,
      hU0, hUt0]
    simp
  have hderiv0 : derivWithin (fun x ↦ smoothExpansion U 0 ε x + rawLeftLayerExpansion Utilde 0 ε x)
      (Icc (0 : ℝ) 1) 0 = 1 / 2 := by
    rw [hd_eq]; exact derivWithin_quadHalf_zero
  refine ⟨modelBVPData_const_unit, by rw [hU0]; exact contDiff_quadHalf.contDiffOn,
    fun x _ ↦ by rw [hU0]; exact sturmLiouville_quadHalf x,
    by rw [hU0]; norm_num, by rw [hU0]; norm_num,
    by rw [hUt0]; exact differentiable_const _, fun z ↦ by rw [hUt0]; simp,
    by simp [hUt0], by simp [hUt0], by rw [hUt0]; exact tendsto_const_nhds,
    hderiv0, by rw [hderiv0]; norm_num⟩

/-- Positive companion to Counterexample 6: summing `leftLayerExpansion` up to $M + 1 = 1$ with
$\tilde{U}_0 = 0$ and $\tilde{U}_1(z) = \frac{1}{2} e^{-z}$ (satisfying $\tilde{U}_1'(0) =
-U_0'(0) = -1/2$) gives exact boundary derivative cancellation at $x = 0$ for every
$\varepsilon \neq 0$. -/
theorem leftLayerExpansion_deriv_zero_cancel (U : ℕ → ℝ → ℝ) (hU0 : U 0 = fun x ↦ x * (1 - x) / 2)
    {ε : ℝ} (hε : ε ≠ 0) :
    let α : ℝ → ℝ := fun _ ↦ 1
    let Utilde : ℕ → ℂ → ℂ := fun j z ↦ if j = 1 then (1 / 2 : ℂ) * Complex.exp (-z) else 0
    Utilde 0 = 0 ∧
      (∀ z : ℂ, iteratedDeriv 4 (Utilde 1) z - (α 0 : ℂ) * iteratedDeriv 2 (Utilde 1) z = 0) ∧
      Tendsto (fun x : ℝ ↦ Utilde 1 x) atTop (nhds 0) ∧
      deriv (Utilde 1) 0 = -((derivWithin (U 0) (Icc (0 : ℝ) 1) 0 : ℝ) : ℂ) ∧
      derivWithin (fun x ↦ smoothExpansion U 0 ε x + leftLayerExpansion Utilde 0 ε x)
        (Icc (0 : ℝ) 1) 0 = 0 := by
  intro α Utilde
  have hUt0 : Utilde 0 = 0 := funext fun z ↦ by simp [Utilde]
  have hUt1 : Utilde 1 = fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.exp (-z) := funext fun z ↦ by
    simp [Utilde]
  have hs := (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 0 (left_mem_Icc.mpr zero_le_one)
  have hsum_eq : (fun x : ℝ ↦ smoothExpansion U 0 ε x + leftLayerExpansion Utilde 0 ε x) =
      fun x : ℝ ↦ U 0 x + ε * ((1 / 2 : ℂ) * Complex.exp (-((x / ε : ℝ) : ℂ))).re := by
    ext x
    rw [smoothExpansion_def, leftLayerExpansion_def, Finset.sum_range_one,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hUt0, hUt1]
  have hd_layer : HasDerivAt
      (fun x : ℝ ↦ ε * ((1 / 2 : ℂ) * Complex.exp (-((x / ε : ℝ) : ℂ))).re) (-1 / 2) 0 := by
    have hcomp := (hasDerivAt_exp_neg_re_ofReal (1 / 2 : ℂ) (0 / ε)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const ε)
    have hmul : HasDerivAt
        (fun x : ℝ ↦ ε * ((1 / 2 : ℂ) * Complex.exp (-((x / ε : ℝ) : ℂ))).re)
        (ε * ((-(1 / 2 : ℂ) * Complex.exp (-(((0 : ℝ) / ε : ℝ) : ℂ))).re * (1 / ε))) 0 := by
      simpa [Function.comp_def] using hcomp.const_mul ε
    convert hmul using 1
    simp only [zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
      Complex.neg_re, Complex.div_ofNat_re, Complex.one_re]
    field_simp [hε]
  have hd_tot : derivWithin (fun x ↦ smoothExpansion U 0 ε x + leftLayerExpansion Utilde 0 ε x)
      (Icc (0 : ℝ) 1) 0 = 0 := by
    rw [hsum_eq]
    have hU0_d : HasDerivAt (U 0) (1 / 2) 0 := by
      rw [hU0]; convert hasDerivAt_quadHalf 0 using 1; norm_num
    have hadd := (hU0_d.fun_add hd_layer).hasDerivWithinAt.derivWithin hs
    linarith
  refine ⟨hUt0, fun z ↦ by
      rw [hUt1, iteratedDeriv_const_mul_exp_neg, iteratedDeriv_const_mul_exp_neg]
      dsimp [α]; norm_num,
    by simpa [hUt1] using tendsto_const_mul_exp_neg_real (1 / 2 : ℂ),
    by rw [hUt1, (hasDerivAt_const_mul_exp_neg (1 / 2 : ℂ) 0).deriv, hU0,
      derivWithin_quadHalf_zero]; norm_num,
    hd_tot⟩

end

end Papers.arxiv_2311_06849
