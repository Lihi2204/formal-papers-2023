module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.LinearSpecializations
public import Papers.arxiv_2307_15600.MainResult

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Multi-Iteration FRGR Schedule, Optimality, and 2-Iteration FRSR

Formalizes Section 8.1 (*Generalised multiple iterations*) of Mike Day, *Generalising the Fast
Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`): the multi-iteration FRGR recurrence
$y_m$ and auxiliary sequence $z_i = x^a y_i^b$, range propagation to
$[(1 - \epsilon)^b, (1 + \epsilon)^b]$, scale invariance and ratio monotonicity of relative minimax
error, the greedy minimax schedule and its inductive optimality over all stagewise schedules, and
the closed-form error and rigorous numerical bounds for 2-iteration linear FRSR.

## Main declarations

- `Papers.arxiv_2307_15600.iterApprox`, `Papers.arxiv_2307_15600.iterAuxZ`,
  `Papers.arxiv_2307_15600.iterRelError`: multi-iteration FRGR recurrence $y_m$, auxiliary
  sequence $z_i = x^a y_i^b$, relative error, product formula, and range propagation to
  $[(1 - \epsilon)^b, (1 + \epsilon)^b]$.
- `Papers.arxiv_2307_15600.iterRho`, `Papers.arxiv_2307_15600.strictMonoOn_iterRho`,
  `Papers.arxiv_2307_15600.weightedBestUniformError_invRootMap_scale`,
  `Papers.arxiv_2307_15600.weightedBestUniformError_invRootMap_mono_ratio`: stagewise interval
  ratio $((1 + \epsilon)/(1 - \epsilon))^b$, scale invariance, and ratio monotonicity of the
  relative minimax error for $z^{-1/b}$.
- `Papers.arxiv_2307_15600.greedyIterZMin`, `Papers.arxiv_2307_15600.greedyIterZMax`,
  `Papers.arxiv_2307_15600.greedyIterEps`, `Papers.arxiv_2307_15600.greedyIterPoly`,
  `Papers.arxiv_2307_15600.frgrGreedyPoly`, `Papers.arxiv_2307_15600.frgrGreedyEps`,
  `Papers.arxiv_2307_15600.greedyIterEps_le_of_stagewise_bound`: greedy multi-iteration minimax
  schedule, uniform error guarantees, and inductive optimality over all stagewise schedules.
- `Papers.arxiv_2307_15600.frgrGreedyEps_frsr_zero`,
  `Papers.arxiv_2307_15600.frgrGreedyEps_frsr_one`,
  `Papers.arxiv_2307_15600.frgrGreedyEps_frsr_one_bounds`: 2-iteration linear FRSR specialization
  and rigorous numerical bounds $3.169 \times 10^{-7} < \epsilon_1 < 3.17 \times 10^{-7}$.

## Source correspondence

- Section 8.1 (`multiple_iterations.tex`,
  `\eqref{eq:iterations}`, `\eqref{eq:iter-z-range}`, lines 8–43): `iterApprox`, `iterAuxZ`,
  `iterRelError`, `iterApprox_eq_coarseApprox_mul_prod`, `iterAuxZ_succ`,
  `iterRelError_succ_eq_one_sub`, `iterAuxZ_succ_mem_Icc`, `iterRho`, `strictMonoOn_iterRho`,
  `greedyIterZMin`, `greedyIterZMax`, `greedyIterEps`, `greedyIterPoly`, `frgrGreedyPoly`,
  `frgrGreedyEps`, `frgrGreedy_abs_iterRelError_le`, `greedyIterEps_le_of_stagewise_bound`,
  `frgrGreedyEps_frsr_zero`, `frgrGreedyEps_frsr_one`, `frgrGreedyEps_frsr_one_bounds`.

## Formalization Notes

None.
-/

open scoped Polynomial

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Multi-Iteration Recurrence and Range Propagation -/

/-- The `m`-step iteratively refined FRGR approximation $y_m(x)$ defined recursively from
$y_0(x)$ and $p : \mathbb{N} \to \mathbb{R}[X]$ via $y_{i+1} = y_i p_i(x^a y_i^b)$. -/
noncomputable def iterApprox (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) : ℕ → ℝ → ℝ
  | 0, x => coarseApprox a b c x
  | i + 1, x => iterApprox a b c p i x * (p i).eval (x ^ a * (iterApprox a b c p i x) ^ b)

/-- The stage-`i` auxiliary variable $z_i(x) = x^a y_i(x)^b$. -/
noncomputable def iterAuxZ (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) : ℝ :=
  x ^ a * (iterApprox a b c p i x) ^ b

/-- The relative error $(f(x) - y_i(x)) / f(x)$ of the `i`-th FRGR iterate. -/
noncomputable def iterRelError (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) : ℝ :=
  (targetPower a b x - iterApprox a b c p i x) / targetPower a b x

/-- Base step of `iterApprox`. -/
@[simp, grind =]
theorem iterApprox_zero (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (x : ℝ) :
    iterApprox a b c p 0 x = coarseApprox a b c x := rfl

/-- Definitional unfolding of `iterAuxZ`. -/
theorem iterAuxZ_def (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) :
    iterAuxZ a b c p i x = x ^ a * (iterApprox a b c p i x) ^ b := rfl

/-- Definitional unfolding of `iterRelError`. -/
theorem iterRelError_def (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) :
    iterRelError a b c p i x = (targetPower a b x - iterApprox a b c p i x) / targetPower a b x :=
  rfl

/-- Recursive step of `iterApprox` expressed using `iterAuxZ`. -/
@[simp, grind =]
theorem iterApprox_succ (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) :
    iterApprox a b c p (i + 1) x = iterApprox a b c p i x * (p i).eval (iterAuxZ a b c p i x) := rfl

/-- At stage $0$, `iterAuxZ` reduces to `auxZ`. -/
@[simp, grind =]
theorem iterAuxZ_zero (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (x : ℝ) :
    iterAuxZ a b c p 0 x = auxZ a b c x := by
  rw [iterAuxZ_def, iterApprox_zero, auxZ_def]

/-- After one refinement step, `iterApprox` coincides with `refinedApprox`. -/
@[grind =]
theorem iterApprox_one_eq_refinedApprox (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (x : ℝ) :
    iterApprox a b c p 1 x = refinedApprox a b c (p 0) x := by
  rw [iterApprox_succ, iterApprox_zero, iterAuxZ_zero, refinedApprox_def]

/-- After one refinement step, `iterRelError` coincides with `relError`. -/
@[simp, grind =]
theorem iterRelError_one_eq_relError (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (x : ℝ) :
    iterRelError a b c p 1 x = relError a b c (p 0) x := by
  rw [iterRelError_def, iterApprox_one_eq_refinedApprox, relError_def]

/-- Product representation $y_m(x) = y_0(x) \prod_{i=0}^{m-1} p_i(z_i(x))$. -/
theorem iterApprox_eq_coarseApprox_mul_prod (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (m : ℕ) (x : ℝ) :
    iterApprox a b c p m x =
      coarseApprox a b c x * ∏ i ∈ Finset.range m, (p i).eval (iterAuxZ a b c p i x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterApprox_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- Stage-to-stage recurrence $z_{i+1} = z_i p_i(z_i)^b$ for the auxiliary variable. -/
theorem iterAuxZ_succ (a b : ℕ) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) :
    iterAuxZ a b c p (i + 1) x =
      iterAuxZ a b c p i x * ((p i).eval (iterAuxZ a b c p i x)) ^ b := by
  rw [iterAuxZ_def, iterApprox_succ, mul_pow, iterAuxZ_def]; ring

private lemma rpow_inv_nat_pow_eq {b : ℕ} (hb : 0 < b) {z : ℝ} (hz : 0 ≤ z) :
    (z ^ (1 / (b : ℝ))) ^ b = z := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, one_div_mul_cancel hb_ne, Real.rpow_one]

/-- When $x > 0$ and $y_i(x) > 0$, the ratio $y_i(x) / f(x)$ equals $z_i(x)^{1/b}$. -/
theorem iterApprox_div_targetPower {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ)
    {x : ℝ} (hx : 0 < x) (hy : 0 < iterApprox a b c p i x) :
    iterApprox a b c p i x / targetPower a b x = (iterAuxZ a b c p i x) ^ (1 / (b : ℝ)) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [targetPower_def, iterAuxZ_def,
    Real.mul_rpow (pow_nonneg hx.le a) (pow_nonneg hy.le b),
    ← Real.rpow_natCast x a, ← Real.rpow_natCast (iterApprox a b c p i x) b,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
  have ha_eq : (a : ℝ) * (1 / (b : ℝ)) = (a : ℝ) / (b : ℝ) := by ring
  have hb_eq : (b : ℝ) * (1 / (b : ℝ)) = 1 := mul_one_div_cancel hb_ne
  rw [ha_eq, hb_eq, Real.rpow_one, Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm]

/-- For $b > 0$, $x > 0$, and $y_i(x) > 0$, $e_{i+1}(x) = 1 - z_i(x)^{1/b} p_i(z_i(x))$. -/
theorem iterRelError_succ_eq_one_sub {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ)
    {x : ℝ} (hx : 0 < x) (hy : 0 < iterApprox a b c p i x) :
    iterRelError a b c p (i + 1) x =
      1 - (iterAuxZ a b c p i x) ^ (1 / (b : ℝ)) * (p i).eval (iterAuxZ a b c p i x) := by
  have hf_pos : 0 < targetPower a b x := Real.rpow_pos_of_pos hx _
  rw [iterRelError_def, iterApprox_succ, sub_div, div_self hf_pos.ne', mul_div_right_comm,
    iterApprox_div_targetPower hb c p i hx hy]

/-- Range propagation: if $z_i > 0$, $\epsilon \le 1$, and $|1 - z_i^{1/b} p_i(z_i)| \le \epsilon$,
then $z_{i+1} \in [(1 - \epsilon)^b, (1 + \epsilon)^b]$. -/
theorem iterAuxZ_succ_mem_Icc {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ)
    {x ε : ℝ} (hε1 : ε ≤ 1) (hz : 0 < iterAuxZ a b c p i x)
    (herr :
      |1 - (iterAuxZ a b c p i x) ^ (1 / (b : ℝ)) * (p i).eval (iterAuxZ a b c p i x)| ≤ ε) :
    iterAuxZ a b c p (i + 1) x ∈ Set.Icc ((1 - ε) ^ b) ((1 + ε) ^ b) := by
  set u := (iterAuxZ a b c p i x) ^ (1 / (b : ℝ)) * (p i).eval (iterAuxZ a b c p i x)
  have hu_lo : 1 - ε ≤ u := by linarith [(abs_le.mp herr).2]
  have hu_hi : u ≤ 1 + ε := by linarith [(abs_le.mp herr).1]
  have hu_pow : u ^ b = iterAuxZ a b c p (i + 1) x := by
    rw [iterAuxZ_succ]; dsimp only [u]; rw [mul_pow, rpow_inv_nat_pow_eq hb hz.le]
  rw [← hu_pow]
  exact ⟨pow_le_pow_left₀ (by linarith) hu_lo b, pow_le_pow_left₀ (by linarith) hu_hi b⟩

/-- Positivity propagation for `iterApprox` and `iterAuxZ`. -/
theorem iterApprox_succ_pos_and_iterAuxZ_pos {a b : ℕ} (c : ℝ) (p : ℕ → ℝ[X]) (i : ℕ)
    {x ε : ℝ} (hε1 : ε < 1) (hx : 0 < x) (hy : 0 < iterApprox a b c p i x)
    (herr :
      |1 - (iterAuxZ a b c p i x) ^ (1 / (b : ℝ)) * (p i).eval (iterAuxZ a b c p i x)| ≤ ε) :
    0 < iterApprox a b c p (i + 1) x ∧ 0 < iterAuxZ a b c p (i + 1) x := by
  have hz_pos : 0 < iterAuxZ a b c p i x := by
    rw [iterAuxZ_def]; exact mul_pos (pow_pos hx a) (pow_pos hy b)
  have hprod_pos :
      0 < (iterAuxZ a b c p i x) ^ (1 / (b : ℝ)) * (p i).eval (iterAuxZ a b c p i x) := by
    linarith [(abs_le.mp herr).2]
  have hp_pos : 0 < (p i).eval (iterAuxZ a b c p i x) :=
    pos_of_mul_pos_right hprod_pos (Real.rpow_pos_of_pos hz_pos _).le
  have hy_succ : 0 < iterApprox a b c p (i + 1) x := by
    rw [iterApprox_succ]; exact mul_pos hy hp_pos
  exact ⟨hy_succ, by rw [iterAuxZ_def]; exact mul_pos (pow_pos hx a) (pow_pos hy_succ b)⟩

/-! ### Stagewise Endpoint Ratio, Scale Invariance, and Ratio Monotonicity -/

/-- The propagated auxiliary-interval endpoint ratio $((1 + \epsilon)/(1 - \epsilon))^b$. -/
noncomputable def iterRho (b : ℕ) (ε : ℝ) : ℝ :=
  ((1 + ε) / (1 - ε)) ^ b

/-- Definitional unfolding of `iterRho`. -/
theorem iterRho_def (b : ℕ) (ε : ℝ) : iterRho b ε = ((1 + ε) / (1 - ε)) ^ b := rfl

/-- Ratio identity $(1 + \epsilon)^b / (1 - \epsilon)^b = \rho_{i+1}(\epsilon)$. -/
theorem iterRho_eq_div (b : ℕ) (ε : ℝ) : (1 + ε) ^ b / (1 - ε) ^ b = iterRho b ε := by
  rw [iterRho_def, div_pow]

/-- For $b > 0$, $\epsilon \mapsto ((1 + \epsilon)/(1 - \epsilon))^b$ is strictly increasing on
$[0, 1)$. -/
theorem strictMonoOn_iterRho {b : ℕ} (hb : 0 < b) : StrictMonoOn (iterRho b) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have hd1 : 0 < 1 - ε₁ := by linarith [hε₁.2]
  have hd2 : 0 < 1 - ε₂ := by linarith [hε₂.2]
  have hfrac_lt : (1 + ε₁) / (1 - ε₁) < (1 + ε₂) / (1 - ε₂) := by
    rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
  rw [iterRho_def, iterRho_def]
  exact pow_lt_pow_left₀ hfrac_lt (div_nonneg (by linarith [hε₁.1]) hd1.le) hb.ne'

private lemma coeff_comp_C_mul_X (p : ℝ[X]) (a : ℝ) (r : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff r = p.coeff r * a ^ r := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

private lemma comp_C_mul_X_mem_degreeLE {n : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n)
    (a : ℝ) : p.comp (Polynomial.C a * Polynomial.X) ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  intro r hr
  rw [coeff_comp_C_mul_X,
    Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.mem_degreeLE.mp hp).trans_lt hr), zero_mul]

private lemma weightedBestUniformError_invRootMap_congr (b : ℕ) {z₁ z₂ w₁ w₂ : ℝ}
    (hz₁ : 0 < z₁) (hw₁ : 0 < w₁) (h1 : z₁ = w₁) (h2 : z₂ = w₂) (n : ℕ) :
    Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) =
      Polynomial.weightedBestUniformError w₁ w₂ n (posRootWeight b hw₁) (invRootMap b hw₁) := by
  subst h1; subst h2; rfl

private lemma weightedBestUniformError_invRootMap_scale_le (b : ℕ) {z₁ z₂ s : ℝ} (hz₁ : 0 < z₁)
    (hs : 0 < s) (n : ℕ) :
    Polynomial.weightedBestUniformError (s * z₁) (s * z₂) n (posRootWeight b (mul_pos hs hz₁))
        (invRootMap b (mul_pos hs hz₁)) ≤
      Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) := by
  obtain ⟨p, hp_deg, hp_norm⟩ := Polynomial.exists_weightedBestUniformApproximant z₁ z₂ n
    (posRootWeight b hz₁) (invRootMap b hz₁)
  let q : ℝ[X] := s ^ (-(1 / (b : ℝ))) • p.comp (Polynomial.C s⁻¹ * Polynomial.X)
  have hq_deg : q ∈ Polynomial.degreeLE ℝ n :=
    Submodule.smul_mem _ _ (comp_C_mul_X_mem_degreeLE hp_deg s⁻¹)
  refine (Polynomial.weightedBestUniformError_le_of_mem_degreeLE (posRootWeight b (mul_pos hs hz₁))
    (invRootMap b (mul_pos hs hz₁)) hq_deg).trans ?_
  rw [← hp_norm]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun w ↦ ?_
  have hz_mem : s⁻¹ * w.1 ∈ Set.Icc z₁ z₂ :=
    ⟨by have h := mul_le_mul_of_nonneg_left w.2.1 (inv_pos.mpr hs).le
        rwa [inv_mul_cancel_left₀ hs.ne'] at h,
     by have h := mul_le_mul_of_nonneg_left w.2.2 (inv_pos.mpr hs).le
        rwa [inv_mul_cancel_left₀ hs.ne'] at h⟩
  have hz_pos : 0 < s⁻¹ * w.1 := mul_pos (inv_pos.mpr hs) (lt_of_lt_of_le (mul_pos hs hz₁) w.2.1)
  have heval : q.eval w.1 = s ^ (-(1 / (b : ℝ))) * p.eval (s⁻¹ * w.1) := by
    dsimp only [q]
    rw [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, smul_eq_mul]
  have hres :
      ((posRootWeight b (mul_pos hs hz₁) *
          (invRootMap b (mul_pos hs hz₁) - q.toContinuousMapOn (Set.Icc (s * z₁) (s * z₂))) :
          C(Set.Icc (s * z₁) (s * z₂), ℝ)) w) =
        ((posRootWeight b hz₁ *
          (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)) :
          C(Set.Icc z₁ z₂, ℝ)) ⟨s⁻¹ * w.1, hz_mem⟩) := by
    rw [posRootWeight_mul_sub_apply, posRootWeight_mul_sub_apply, heval]
    have hw_eq : w.1 = s * (s⁻¹ * w.1) := (mul_inv_cancel_left₀ hs.ne' w.1).symm
    have hrpow : w.1 ^ (1 / (b : ℝ)) * s ^ (-(1 / (b : ℝ))) = (s⁻¹ * w.1) ^ (1 / (b : ℝ)) := by
      conv_lhs => rw [hw_eq]
      rw [Real.mul_rpow hs.le hz_pos.le, mul_right_comm, ← Real.rpow_add hs, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [← mul_assoc, hrpow]
  rw [hres]
  exact ContinuousMap.norm_coe_le_norm
    (posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)))
    ⟨s⁻¹ * w.1, hz_mem⟩

/-- **Scale invariance of relative minimax error for $z^{-1/b}$**: scaling $[z_1, z_2]$ by $s > 0$
leaves the degree-$n$ best relative uniform error unchanged. -/
theorem weightedBestUniformError_invRootMap_scale (b : ℕ) {z₁ z₂ s : ℝ} (hz₁ : 0 < z₁)
    (hs : 0 < s) (n : ℕ) :
    Polynomial.weightedBestUniformError (s * z₁) (s * z₂) n (posRootWeight b (mul_pos hs hz₁))
        (invRootMap b (mul_pos hs hz₁)) =
      Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) := by
  refine le_antisymm (weightedBestUniformError_invRootMap_scale_le b hz₁ hs n) ?_
  have h := weightedBestUniformError_invRootMap_scale_le b (z₁ := s * z₁) (z₂ := s * z₂)
    (mul_pos hs hz₁) (inv_pos.mpr hs) n
  have heq := weightedBestUniformError_invRootMap_congr b
    (mul_pos (inv_pos.mpr hs) (mul_pos hs hz₁)) hz₁
    (inv_mul_cancel_left₀ hs.ne' z₁) (inv_mul_cancel_left₀ hs.ne' z₂) n
  rwa [heq] at h

/-- Increasing the upper endpoint of $[z_1, z_2]$ does not decrease the degree-$n$ best relative
uniform error of $z^{-1/b}$. -/
theorem weightedBestUniformError_invRootMap_mono_right (b : ℕ) {z₁ z₂ z₃ : ℝ} (hz₁ : 0 < z₁)
    (h23 : z₂ ≤ z₃) (n : ℕ) :
    Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) ≤
      Polynomial.weightedBestUniformError z₁ z₃ n (posRootWeight b hz₁) (invRootMap b hz₁) := by
  obtain ⟨p, hp_deg, hp_norm⟩ := Polynomial.exists_weightedBestUniformApproximant z₁ z₃ n
    (posRootWeight b hz₁) (invRootMap b hz₁)
  refine (Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hp_deg).trans ?_
  rw [← hp_norm]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_
  have hz3 : z.1 ∈ Set.Icc z₁ z₃ := ⟨z.2.1, z.2.2.trans h23⟩
  have hres :
      ((posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)) :
          C(Set.Icc z₁ z₂, ℝ)) z) =
        ((posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₃)) :
          C(Set.Icc z₁ z₃, ℝ)) ⟨z.1, hz3⟩) := by
    rw [posRootWeight_mul_sub_apply, posRootWeight_mul_sub_apply]
  rw [hres]
  exact ContinuousMap.norm_coe_le_norm
    (posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₃)))
    ⟨z.1, hz3⟩

/-- **Ratio monotonicity of relative minimax error for $z^{-1/b}$**: if $z_2 / z_1 \le w_2 / w_1$,
then the degree-$n$ best relative error on $[z_1, z_2]$ is at most that on $[w_1, w_2]$. -/
theorem weightedBestUniformError_invRootMap_mono_ratio (b : ℕ) {z₁ z₂ w₁ w₂ : ℝ} (hz₁ : 0 < z₁)
    (hw₁ : 0 < w₁) (hratio : z₂ / z₁ ≤ w₂ / w₁) (n : ℕ) :
    Polynomial.weightedBestUniformError z₁ z₂ n (posRootWeight b hz₁) (invRootMap b hz₁) ≤
      Polynomial.weightedBestUniformError w₁ w₂ n (posRootWeight b hw₁) (invRootMap b hw₁) := by
  have norm_eq : ∀ {u₁ u₂ : ℝ} (hu₁ : 0 < u₁),
      Polynomial.weightedBestUniformError u₁ u₂ n (posRootWeight b hu₁) (invRootMap b hu₁) =
        Polynomial.weightedBestUniformError 1 (u₂ / u₁) n (posRootWeight b zero_lt_one)
          (invRootMap b zero_lt_one) := fun {u₁ u₂} hu₁ ↦ by
    have h := weightedBestUniformError_invRootMap_scale b (z₁ := 1) (z₂ := u₂ / u₁)
      zero_lt_one hu₁ n
    have heq := weightedBestUniformError_invRootMap_congr b (mul_pos hu₁ zero_lt_one) hu₁
      (mul_one u₁) (mul_div_cancel₀ u₂ hu₁.ne') n
    exact heq.symm.trans h
  rw [norm_eq hz₁, norm_eq hw₁]
  exact weightedBestUniformError_invRootMap_mono_right b zero_lt_one hratio n

/-! ### Greedy Multi-Iteration Minimax Schedule and Inductive Optimality -/

/-- Recursive pair `(z_i_min, z_i_max)` together with positivity and endpoint ordering in the
greedy multi-iteration minimax schedule. -/
noncomputable def greedyIterBounds (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) : ℕ → { p : ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ p.2 }
  | 0 => ⟨(z₁, z₂), hz₁, hle⟩
  | i + 1 =>
    let st := greedyIterBounds b hz₁ hle deg i
    let ε := Polynomial.weightedBestUniformError st.1.1 st.1.2 (deg i)
      (posRootWeight b st.2.1) (invRootMap b st.2.1)
    have hε0 : 0 ≤ ε := Polynomial.weightedBestUniformError_nonneg _ _ _ _ _
    have hε1 : ε < 1 := by
      have heq : posRootWeight b (z₂ := st.1.2) st.2.1 =
          Polynomial.invWeight (invRootMap b st.2.1) (invRootMap_pos b st.2.1) :=
        posRootWeight_def b st.2.1
      dsimp only [ε]; rw [heq]
      exact Polynomial.weightedBestUniformError_invWeight_lt_one st.2.2 (deg i)
        (invRootMap b st.2.1) (invRootMap_pos b st.2.1)
    ⟨((1 - ε) ^ b, (1 + ε) ^ b), pow_pos (by linarith) b,
      pow_le_pow_left₀ (by linarith) (by linarith) b⟩

/-- Lower endpoint $z_{i;\min}$ of the stage-`i` greedy auxiliary interval. -/
noncomputable def greedyIterZMin (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) (i : ℕ) : ℝ :=
  (greedyIterBounds b hz₁ hle deg i).1.1

/-- Upper endpoint $z_{i;\max}$ of the stage-`i` greedy auxiliary interval. -/
noncomputable def greedyIterZMax (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) (i : ℕ) : ℝ :=
  (greedyIterBounds b hz₁ hle deg i).1.2

/-- Strict positivity of the stage-`i` greedy interval lower endpoint. -/
theorem greedyIterZMin_pos (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) : 0 < greedyIterZMin b hz₁ hle deg i :=
  (greedyIterBounds b hz₁ hle deg i).2.1

/-- Endpoint ordering $z_{i;\min} \le z_{i;\max}$ at every stage of the greedy schedule. -/
theorem greedyIterZMin_le_zMax (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) : greedyIterZMin b hz₁ hle deg i ≤ greedyIterZMax b hz₁ hle deg i :=
  (greedyIterBounds b hz₁ hle deg i).2.2

/-- Stage-`i` minimax relative error $\epsilon_i$ in the greedy multi-iteration schedule. -/
noncomputable def greedyIterEps (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) (i : ℕ) : ℝ :=
  Polynomial.weightedBestUniformError (greedyIterZMin b hz₁ hle deg i)
    (greedyIterZMax b hz₁ hle deg i) (deg i)
    (posRootWeight b (greedyIterZMin_pos b hz₁ hle deg i))
    (invRootMap b (greedyIterZMin_pos b hz₁ hle deg i))

/-- Stage-`i` minimax refinement polynomial $p_i$ in the greedy multi-iteration schedule. -/
noncomputable def greedyIterPoly (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) (i : ℕ) : ℝ[X] :=
  Polynomial.weightedBestUniformApproximant (greedyIterZMin b hz₁ hle deg i)
    (greedyIterZMax b hz₁ hle deg i) (deg i)
    (posRootWeight b (greedyIterZMin_pos b hz₁ hle deg i))
    (invRootMap b (greedyIterZMin_pos b hz₁ hle deg i))

/-- Initial lower endpoint of the greedy multi-iteration schedule. -/
@[simp, grind =]
theorem greedyIterZMin_zero (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ) :
    greedyIterZMin b hz₁ hle deg 0 = z₁ := rfl

/-- Initial upper endpoint of the greedy multi-iteration schedule. -/
@[simp, grind =]
theorem greedyIterZMax_zero (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ) :
    greedyIterZMax b hz₁ hle deg 0 = z₂ := rfl

/-- Propagated lower endpoint $z_{i+1;\min} = (1 - \epsilon_i)^b$ in the greedy schedule. -/
@[simp, grind =]
theorem greedyIterZMin_succ (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) :
    greedyIterZMin b hz₁ hle deg (i + 1) = (1 - greedyIterEps b hz₁ hle deg i) ^ b := rfl

/-- Propagated upper endpoint $z_{i+1;\max} = (1 + \epsilon_i)^b$ in the greedy schedule. -/
@[simp, grind =]
theorem greedyIterZMax_succ (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) :
    greedyIterZMax b hz₁ hle deg (i + 1) = (1 + greedyIterEps b hz₁ hle deg i) ^ b := rfl

/-- Explicit expression for `greedyIterEps` as `Polynomial.weightedBestUniformError`. -/
theorem greedyIterEps_def (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) :
    greedyIterEps b hz₁ hle deg i =
      Polynomial.weightedBestUniformError (greedyIterZMin b hz₁ hle deg i)
        (greedyIterZMax b hz₁ hle deg i) (deg i)
        (posRootWeight b (greedyIterZMin_pos b hz₁ hle deg i))
        (invRootMap b (greedyIterZMin_pos b hz₁ hle deg i)) := rfl

/-- Initial greedy minimax error on $[z_1, z_2]$. -/
theorem greedyIterEps_zero (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ) :
    greedyIterEps b hz₁ hle deg 0 =
      Polynomial.weightedBestUniformError z₁ z₂ (deg 0) (posRootWeight b hz₁)
        (invRootMap b hz₁) := rfl

/-- Nonnegativity $0 \le \epsilon_i$ of every stagewise greedy minimax error. -/
theorem greedyIterEps_nonneg (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) : 0 ≤ greedyIterEps b hz₁ hle deg i :=
  Polynomial.weightedBestUniformError_nonneg _ _ _ _ _

/-- Strict bound $\epsilon_i < 1$ at every stage of the greedy minimax schedule. -/
theorem greedyIterEps_lt_one (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (deg : ℕ → ℕ)
    (i : ℕ) : greedyIterEps b hz₁ hle deg i < 1 := by
  rw [greedyIterEps_def, posRootWeight_def]
  exact Polynomial.weightedBestUniformError_invWeight_lt_one
    (greedyIterZMin_le_zMax b hz₁ hle deg i) (deg i)
    (invRootMap b (greedyIterZMin_pos b hz₁ hle deg i))
    (invRootMap_pos b (greedyIterZMin_pos b hz₁ hle deg i))

/-- Degree bound `greedyIterPoly ... i ∈ Polynomial.degreeLE ℝ (deg i)`. -/
theorem greedyIterPoly_mem_degreeLE (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) (i : ℕ) :
    greedyIterPoly b hz₁ hle deg i ∈ Polynomial.degreeLE ℝ (deg i) :=
  Polynomial.weightedBestUniformApproximant_mem_degreeLE _ _ _ _ _

/-- Pointwise relative-error bound of `greedyIterPoly ... i` on its stage-`i` auxiliary interval.
-/
theorem abs_one_sub_greedyIterPoly_le (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂)
    (deg : ℕ → ℕ) (i : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (greedyIterZMin b hz₁ hle deg i) (greedyIterZMax b hz₁ hle deg i)) :
    |1 - z ^ (1 / (b : ℝ)) * (greedyIterPoly b hz₁ hle deg i).eval z| ≤
      greedyIterEps b hz₁ hle deg i := by
  have hnorm :
      ‖posRootWeight b (greedyIterZMin_pos b hz₁ hle deg i) *
          (invRootMap b (greedyIterZMin_pos b hz₁ hle deg i) -
            (greedyIterPoly b hz₁ hle deg i).toContinuousMapOn
              (Set.Icc (greedyIterZMin b hz₁ hle deg i) (greedyIterZMax b hz₁ hle deg i)))‖ =
        greedyIterEps b hz₁ hle deg i :=
    Polynomial.weightedBestUniformApproximant_norm_eq _ _ _ _ _
  have hle_pt := ContinuousMap.norm_coe_le_norm
    (posRootWeight b (greedyIterZMin_pos b hz₁ hle deg i) *
      (invRootMap b (greedyIterZMin_pos b hz₁ hle deg i) -
        (greedyIterPoly b hz₁ hle deg i).toContinuousMapOn
          (Set.Icc (greedyIterZMin b hz₁ hle deg i) (greedyIterZMax b hz₁ hle deg i))))
    ⟨z, hz⟩
  rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply, hnorm] at hle_pt
  exact hle_pt

/-- **Inductive optimality of the greedy minimax schedule**: against any competing stagewise
schedule `(q, w₁, w₂, εSeq)` with initial ratio $\ge z_2 / z_1$ and propagated intervals
$[(1 - \epsilon_i)^b, (1 + \epsilon_i)^b]$, the greedy schedule minimizes the interval ratio and
stagewise error at every iteration $i$. -/
theorem greedyIterEps_le_of_stagewise_bound {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hle : z₁ ≤ z₂) (deg : ℕ → ℕ) {w₁ w₂ εSeq : ℕ → ℝ} {q : ℕ → ℝ[X]}
    (hw₁ : ∀ i, 0 < w₁ i) (hinit : z₂ / z₁ ≤ w₂ 0 / w₁ 0)
    (hstep : ∀ i, w₁ (i + 1) = (1 - εSeq i) ^ b ∧ w₂ (i + 1) = (1 + εSeq i) ^ b)
    (hε1 : ∀ i, εSeq i < 1) (hq_deg : ∀ i, q i ∈ Polynomial.degreeLE ℝ (deg i))
    (hq_err : ∀ i,
      ‖posRootWeight b (hw₁ i) *
        (invRootMap b (hw₁ i) - (q i).toContinuousMapOn (Set.Icc (w₁ i) (w₂ i)))‖ ≤ εSeq i) :
    ∀ i,
      greedyIterZMax b hz₁ hle deg i / greedyIterZMin b hz₁ hle deg i ≤ w₂ i / w₁ i ∧
        greedyIterEps b hz₁ hle deg i ≤ εSeq i ∧
        iterRho b (greedyIterEps b hz₁ hle deg i) ≤ iterRho b (εSeq i) := by
  have hstep_eps : ∀ i,
      greedyIterZMax b hz₁ hle deg i / greedyIterZMin b hz₁ hle deg i ≤ w₂ i / w₁ i →
      greedyIterEps b hz₁ hle deg i ≤ εSeq i ∧
        iterRho b (greedyIterEps b hz₁ hle deg i) ≤ iterRho b (εSeq i) := by
    intro i hi
    have hε : greedyIterEps b hz₁ hle deg i ≤ εSeq i := by
      rw [greedyIterEps_def]
      exact (weightedBestUniformError_invRootMap_mono_ratio b
        (greedyIterZMin_pos b hz₁ hle deg i) (hw₁ i) hi (deg i)).trans
        ((Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ (hq_deg i)).trans (hq_err i))
    have hrho := (strictMonoOn_iterRho hb).monotoneOn
      ⟨greedyIterEps_nonneg b hz₁ hle deg i, greedyIterEps_lt_one b hz₁ hle deg i⟩
      ⟨(norm_nonneg _).trans (hq_err i), hε1 i⟩ hε
    exact ⟨hε, hrho⟩
  have hratio : ∀ i,
      greedyIterZMax b hz₁ hle deg i / greedyIterZMin b hz₁ hle deg i ≤ w₂ i / w₁ i := by
    intro i
    induction i with
    | zero => simpa using hinit
    | succ i ih =>
      rw [greedyIterZMax_succ, greedyIterZMin_succ, iterRho_eq_div, (hstep i).1, (hstep i).2,
        iterRho_eq_div]
      exact (hstep_eps i ih).2
  intro i
  exact ⟨hratio i, hstep_eps i (hratio i)⟩

/-- Greedy FRGR minimax polynomial sequence specialized to $[z_{\min}(a,b,c), z_{\max}(a,b,c)]$.
-/
noncomputable def frgrGreedyPoly {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (deg : ℕ → ℕ)
    (i : ℕ) : ℝ[X] :=
  greedyIterPoly b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i

/-- Greedy FRGR minimax error sequence specialized to $[z_{\min}(a,b,c), z_{\max}(a,b,c)]$. -/
noncomputable def frgrGreedyEps {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (deg : ℕ → ℕ)
    (i : ℕ) : ℝ :=
  greedyIterEps b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i

/-- Definitional unfolding of `frgrGreedyPoly`. -/
theorem frgrGreedyPoly_def {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (deg : ℕ → ℕ) (i : ℕ) :
    frgrGreedyPoly ha hb c deg i =
      greedyIterPoly b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i := rfl

/-- Definitional unfolding of `frgrGreedyEps`. -/
theorem frgrGreedyEps_def {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (deg : ℕ → ℕ) (i : ℕ) :
    frgrGreedyEps ha hb c deg i =
      greedyIterEps b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i := rfl

/-- Positivity and interval invariance along the greedy FRGR sequence for all $x > 0$. -/
theorem frgrGreedy_iterApprox_pos_and_iterAuxZ_mem_Icc {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) (deg : ℕ → ℕ) {x : ℝ} (hx : 0 < x) :
    ∀ i, 0 < iterApprox a b c (frgrGreedyPoly ha hb c deg) i x ∧
      iterAuxZ a b c (frgrGreedyPoly ha hb c deg) i x ∈
        Set.Icc (greedyIterZMin b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i)
          (greedyIterZMax b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i) := by
  intro i
  induction i with
  | zero =>
    rw [iterApprox_zero, iterAuxZ_zero, greedyIterZMin_zero, greedyIterZMax_zero]
    exact ⟨coarseApprox_pos a b c x, auxZ_mem_Icc_zMin_zMax ha hb c hx⟩
  | succ i ih =>
    obtain ⟨hy_pos, hz_mem⟩ := ih
    have herr := abs_one_sub_greedyIterPoly_le b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i
      hz_mem
    have hε1 := greedyIterEps_lt_one b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i
    have hz_pos : 0 < iterAuxZ a b c (frgrGreedyPoly ha hb c deg) i x := by
      rw [iterAuxZ_def]; exact mul_pos (pow_pos hx a) (pow_pos hy_pos b)
    refine ⟨(iterApprox_succ_pos_and_iterAuxZ_pos c (frgrGreedyPoly ha hb c deg) i hε1 hx
      hy_pos herr).1, ?_⟩
    rw [greedyIterZMin_succ, greedyIterZMax_succ]
    exact iterAuxZ_succ_mem_Icc hb c (frgrGreedyPoly ha hb c deg) i hε1.le hz_pos herr

/-- **Global multi-iteration error and range guarantee**: for all $x > 0$ and every step $i$, the
greedy FRGR algorithm achieves relative error at most `frgrGreedyEps ha hb c deg i` at step $i + 1$
and maps $z_{i+1}(x)$ into $[(1 - \epsilon_i)^b, (1 + \epsilon_i)^b]$. -/
theorem frgrGreedy_abs_iterRelError_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (deg : ℕ → ℕ)
    (i : ℕ) {x : ℝ} (hx : 0 < x) :
    |iterRelError a b c (frgrGreedyPoly ha hb c deg) (i + 1) x| ≤ frgrGreedyEps ha hb c deg i ∧
      iterAuxZ a b c (frgrGreedyPoly ha hb c deg) (i + 1) x ∈
        Set.Icc ((1 - frgrGreedyEps ha hb c deg i) ^ b)
          ((1 + frgrGreedyEps ha hb c deg i) ^ b) := by
  obtain ⟨hy_pos, hz_mem⟩ := frgrGreedy_iterApprox_pos_and_iterAuxZ_mem_Icc ha hb c deg hx i
  have hmem_succ := (frgrGreedy_iterApprox_pos_and_iterAuxZ_mem_Icc ha hb c deg hx (i + 1)).2
  rw [greedyIterZMin_succ, greedyIterZMax_succ] at hmem_succ
  refine ⟨?_, hmem_succ⟩
  rw [iterRelError_succ_eq_one_sub hb c (frgrGreedyPoly ha hb c deg) i hx hy_pos]
  exact abs_one_sub_greedyIterPoly_le b (zMin_pos a b c) (zMin_lt_zMax ha hb c).le deg i hz_mem

/-! ### 2-Iteration Linear FRSR Specialization and Numerical Error Bound -/

/-- First-iteration minimax error of 2-iteration linear FRSR ($a = 1$, $b = 2$, $c = -1/2$,
degree $1$). -/
theorem frgrGreedyEps_frsr_zero :
    frgrGreedyEps (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2) (fun _ ↦ 1) 0 =
      linearMinimaxEps 2 (3 / 4) (27 / 32) := by
  rw [frgrGreedyEps_def, greedyIterEps_zero]
  have hpos : (0 : ℝ) < 3 / 4 := by norm_num
  have hlt : (3 : ℝ) / 4 < 27 / 32 := by norm_num
  have heq := weightedBestUniformError_invRootMap_congr 2 (zMin_pos 1 2 (-1 / 2)) hpos
    zMin_frsr zMax_frsr 1
  rw [heq, weightedBestUniformError_one_eq_linearMinimaxEps (by norm_num) hpos hlt]

/-- Second-iteration minimax error of 2-iteration linear FRSR in closed form in terms of
$\epsilon_0 = \mathrm{linearMinimaxEps}\ 2\ (3/4)\ (27/32)$. -/
theorem frgrGreedyEps_frsr_one :
    let ε₀ := linearMinimaxEps 2 (3 / 4) (27 / 32)
    frgrGreedyEps (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2) (fun _ ↦ 1) 1 =
      ((1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) - 1 + ε₀ ^ 2) /
        ((1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) + 1 - ε₀ ^ 2) := by
  intro ε₀
  have hε₀_mem := linearMinimaxEps_mem_Ioo (b := 2) (z₁ := 3 / 4) (z₂ := 27 / 32)
    (by norm_num) (by norm_num) (by norm_num)
  have hz₁_eq :
      greedyIterZMin 2 (zMin_pos 1 2 (-1 / 2))
        (zMin_lt_zMax (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2)).le (fun _ ↦ 1) 1 =
        (1 - ε₀) ^ 2 := by
    rw [greedyIterZMin_succ, ← frgrGreedyEps_def (a := 1) (b := 2) zero_lt_one (by norm_num),
      frgrGreedyEps_frsr_zero]
  have hz₂_eq :
      greedyIterZMax 2 (zMin_pos 1 2 (-1 / 2))
        (zMin_lt_zMax (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2)).le (fun _ ↦ 1) 1 =
        (1 + ε₀) ^ 2 := by
    rw [greedyIterZMax_succ, ← frgrGreedyEps_def (a := 1) (b := 2) zero_lt_one (by norm_num),
      frgrGreedyEps_frsr_zero]
  have hlo_pos : 0 < (1 - ε₀) ^ 2 := pow_pos (by linarith [hε₀_mem.2]) 2
  have hlt : (1 - ε₀) ^ 2 < (1 + ε₀) ^ 2 := by nlinarith [hε₀_mem.1]
  rw [frgrGreedyEps_def, greedyIterEps_def]
  have heq := weightedBestUniformError_invRootMap_congr 2
    (greedyIterZMin_pos 2 (zMin_pos 1 2 (-1 / 2))
      (zMin_lt_zMax (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2)).le (fun _ ↦ 1) 1)
    hlo_pos hz₁_eq hz₂_eq 1
  rw [heq, weightedBestUniformError_one_eq_linearMinimaxEps (by norm_num) hlo_pos hlt,
    linearMinimaxEps_two_iter_frsr hε₀_mem]

private lemma linearMinimaxEps_frsr_bounds :
    (65006 : ℝ) / 10 ^ 8 < linearMinimaxEps 2 (3 / 4) (27 / 32) ∧
      linearMinimaxEps 2 (3 / 4) (27 / 32) < (65008 : ℝ) / 10 ^ 8 := by
  rw [linearMinimaxEps_frsr]
  have hsqrt2_lo : (1414213562 : ℝ) / 10 ^ 9 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213562 / 10 ^ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_hi : Real.sqrt 2 < (1414213563 : ℝ) / 10 ^ 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213563 / 10 ^ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6_lo : (2449489742 : ℝ) / 10 ^ 9 < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2449489742 / 10 ^ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6_hi : Real.sqrt 6 < (2449489743 : ℝ) / 10 ^ 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2449489743 / 10 ^ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set A := Real.sqrt (10729 - 7242 * Real.sqrt 2)
  set B := 9 * Real.sqrt 6
  have hA_lo : (220740883 : ℝ) / 10 ^ 7 < A := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 220740883 / 10 ^ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [hsqrt2_hi])
  have hA_hi : A < (220740886 : ℝ) / 10 ^ 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 220740886 / 10 ^ 7)]
    exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg ((220740883 : ℝ) / 10 ^ 7)])
      (by nlinarith [hsqrt2_lo])
  have hB_lo : (22045407678 : ℝ) / 10 ^ 9 < B := by dsimp only [B]; linarith
  have hB_hi : B < (22045407687 : ℝ) / 10 ^ 9 := by dsimp only [B]; linarith
  have hden_pos : 0 < A + B := by linarith
  exact ⟨by rw [lt_div_iff₀ hden_pos]; nlinarith, by rw [div_lt_iff₀ hden_pos]; nlinarith⟩

private lemma one_add_rpow_three_halves_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 + (3 / 2 : ℝ) * t ≤ (1 + t) ^ ((3 : ℝ) / 2) ∧
      (1 + t) ^ ((3 : ℝ) / 2) ≤ 1 + (3 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 := by
  have hsq : ((1 + t) ^ ((3 : ℝ) / 2)) ^ 2 = (1 + t) ^ 3 := by
    rw [← Real.rpow_natCast ((1 + t) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + t)]; norm_num
  have hrpow_nonneg : 0 ≤ (1 + t) ^ ((3 : ℝ) / 2) := by positivity
  exact ⟨(sq_le_sq₀ (by linarith) hrpow_nonneg).mp (by rw [hsq]; nlinarith [sq_nonneg t]),
    (sq_le_sq₀ hrpow_nonneg (by positivity)).mp (by rw [hsq]; nlinarith [sq_nonneg t])⟩

/-- Rigorous numerical error bounds $3.169 \times 10^{-7} < \epsilon_1 < 3.17 \times 10^{-7}$ for
the optimal 2-iteration linear FRSR algorithm ($a = 1$, $b = 2$, $c = -1/2$, degree $1$). -/
theorem frgrGreedyEps_frsr_one_bounds :
    (3169 : ℝ) / 10 ^ 10 <
        frgrGreedyEps (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2) (fun _ ↦ 1) 1 ∧
      frgrGreedyEps (a := 1) (b := 2) zero_lt_one (by norm_num) (-1 / 2) (fun _ ↦ 1) 1 <
        (317 : ℝ) / 10 ^ 9 := by
  rw [frgrGreedyEps_frsr_one]
  set ε₀ := linearMinimaxEps 2 (3 / 4) (27 / 32)
  obtain ⟨hε_lo, hε_hi⟩ := linearMinimaxEps_frsr_bounds
  have hε_pos : 0 < ε₀ := by linarith
  have hsq_lo : ((65006 : ℝ) / 10 ^ 8) ^ 2 < ε₀ ^ 2 :=
    pow_lt_pow_left₀ hε_lo (by norm_num) (by norm_num)
  have hsq_hi : ε₀ ^ 2 < ((65008 : ℝ) / 10 ^ 8) ^ 2 :=
    pow_lt_pow_left₀ hε_hi hε_pos.le (by norm_num)
  have hquad_hi : ε₀ ^ 4 < ((65008 : ℝ) / 10 ^ 8) ^ 4 :=
    pow_lt_pow_left₀ hε_hi hε_pos.le (by norm_num)
  obtain ⟨hr_lo, hr_hi⟩ := one_add_rpow_three_halves_bounds (t := ε₀ ^ 2 / 3) (by positivity)
  set R := (1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2)
  have hR_lo : 1 + ε₀ ^ 2 / 2 ≤ R := by linarith
  have hR_hi : R ≤ 1 + ε₀ ^ 2 / 2 + ε₀ ^ 4 / 24 := by
    have hpow : (3 / 8 : ℝ) * (ε₀ ^ 2 / 3) ^ 2 = ε₀ ^ 4 / 24 := by ring
    linarith
  have hden_pos : 0 < R + 1 - ε₀ ^ 2 := by nlinarith
  exact ⟨by rw [lt_div_iff₀ hden_pos]; nlinarith, by rw [div_lt_iff₀ hden_pos]; nlinarith⟩

end

end Papers.arxiv_2307_15600
