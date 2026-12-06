module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.Potentials
public import Papers.arxiv_2302_04399.Tools

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Deterministic Drift Core for the Hyperbolic Cosine Potential

This module proves the deterministic algebraic drift core underlying Theorem 3.3
(`\label{thm:hyperbolic_cosine_expectation}`, cf. Los and Sauerwald 2022, Theorem 3.1, lines
457–477) of Dimitrios Los and Thomas Sauerwald, *Balanced Allocations in Batches: The Tower of Two
Choices* (`arXiv:2302.04399`), under standard Lean axioms.

Combining convexity, Jensen's inequality, weighted AM-GM, and prefix/suffix majorization under
Condition `C₁`, we show that for every sorted normalized load vector `y` and every probability
allocation vector `p` satisfying `SatisfiesC1 p δ ε`, the combined one-step linear-plus-quadratic
drift coefficients of `Φ(γ)` and `Ψ(γ)` contract `Γ(γ)` at rate `R * γ * ε * δ / (8 * n)` up to an
explicit additive term `R * c(δ) * γ * ε` with `c(δ) = 16 / (1 - δ)`.

## Main declarations

* `Papers.«arxiv-2302.04399».hyperbolic_cosine_drift_const`: the explicit positive drift constant
  `c(δ) = 16 / (1 - δ) > 0` for `δ < 1`.
* `Papers.«arxiv-2302.04399».hyperbolic_cosine_half_deterministic_drift`: sharp deterministic
  potential-drift inequality with additive constant `8 / (1 - δ)` (half of `c(δ)`), used to prove
  the unconditional expectation bound for arbitrary batch factors `R > 0`.
* `Papers.«arxiv-2302.04399».hyperbolic_cosine_deterministic_drift`: deterministic potential-drift
  inequality stated with `hyperbolic_cosine_drift_const δ`.

## Source correspondence

* `main.tex`, Theorem 3.3
  (`\label{thm:hyperbolic_cosine_expectation}`, lines 457–477):
  `hyperbolic_cosine_drift_const`, `hyperbolic_cosine_half_deterministic_drift`,
  `hyperbolic_cosine_deterministic_drift`.
-/

public noncomputable section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2302_04399

/-! ### Convexity, Jensen, and Majorization Helpers for the Deterministic Drift Core -/

/-- The explicit drift constant `c(δ) = 16 / (1 - δ)` in Theorem 3.3
(`\label{thm:hyperbolic_cosine_expectation}`, line 466). -/
@[expose]
def hyperbolic_cosine_drift_const (δ : ℝ) : ℝ := 16 / (1 - δ)

theorem hyperbolic_cosine_drift_const_def :
    hyperbolic_cosine_drift_const = fun δ ↦ 16 / (1 - δ) := rfl

@[simp, grind =]
theorem hyperbolic_cosine_drift_const_apply (δ : ℝ) :
    hyperbolic_cosine_drift_const δ = 16 / (1 - δ) := rfl

theorem hyperbolic_cosine_drift_const_pos {δ : ℝ} (hδ1 : δ < 1) :
    0 < hyperbolic_cosine_drift_const δ := by
  rw [hyperbolic_cosine_drift_const_apply]; exact div_pos (by norm_num) (sub_pos.mpr hδ1)

private lemma exp_mul_le_one_add_div_mul_exp {γ u x : ℝ}
    (hu : 0 < u) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    Real.exp (γ * x) ≤ 1 + (x / u) * Real.exp (γ * u) := by
  set θ : ℝ := x / u
  have hθ0 : 0 ≤ θ := div_nonneg hx0 hu.le
  have hθ1 : θ ≤ 1 := (div_le_one hu).mpr hxu
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (γ * u))
    (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  have harg : (1 - θ) • (0 : ℝ) + θ • (γ * u) = γ * x := by
    simp only [smul_eq_mul, mul_zero, zero_add]; dsimp only [θ]; field_simp [hu.ne']
  rw [harg, Real.exp_zero] at hconv; simp only [smul_eq_mul, mul_one] at hconv; linarith

private lemma card_mul_rpow_exp_le_sum_exp {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {γ u B : ℝ} (hγ : 0 ≤ γ) (_hu : 0 ≤ u) {z : Fin n → ℝ}
    (hsum : B * u ≤ ∑ i ∈ S, z i) :
    (S.card : ℝ) * (Real.exp (γ * u)) ^ (B / (S.card : ℝ)) ≤
      ∑ i ∈ S, Real.exp (γ * z i) := by
  set k : ℝ := (S.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr hS.card_pos
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hjensen := convexOn_exp.map_sum_le (t := S) (w := fun _ ↦ 1 / k)
    (p := fun i ↦ γ * z i) (fun _ _ ↦ by positivity)
    (by rw [sum_const, nsmul_eq_mul]; change k * (1 / k) = 1; exact mul_one_div_cancel hk0)
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at hjensen
  have harg : (γ * u) * (B / k) ≤ (1 / k) * (γ * ∑ i ∈ S, z i) := by
    have h1 : (1 / k) * (γ * ∑ i ∈ S, z i) = (γ / k) * ∑ i ∈ S, z i := by ring
    rw [h1]
    calc
      (γ * u) * (B / k) = (γ / k) * (B * u) := by ring
      _ ≤ (γ / k) * ∑ i ∈ S, z i := mul_le_mul_of_nonneg_left hsum (div_nonneg hγ hk_pos.le)
  have hrpow : (Real.exp (γ * u)) ^ (B / k) = Real.exp ((γ * u) * (B / k)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hexp_le : (Real.exp (γ * u)) ^ (B / k) ≤ (1 / k) * ∑ i ∈ S, Real.exp (γ * z i) := by
    rw [hrpow]; exact (Real.exp_le_exp.mpr harg).trans hjensen
  have hmul := mul_le_mul_of_nonneg_left hexp_le hk_pos.le
  rwa [← mul_assoc, mul_one_div_cancel hk0, one_mul] at hmul

private lemma three_half_mul_sub_half_rpow_le {r t : ℝ} (hr : 2 ≤ r) (ht : 1 ≤ t) :
    (3 / 2) * r * t - (1 / 2) * t ^ r ≤ (9 / 2) * r := by
  have hr_pos : 0 < r := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have ht0 : 0 ≤ t := by linarith
  set w₁ : ℝ := 1 / r
  set w₂ : ℝ := (r - 1) / r
  set p₁ : ℝ := t ^ r
  set p₂ : ℝ := (3 : ℝ) ^ (r / (r - 1))
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hr_pos.ne']; ring
  have hp₁_nn : 0 ≤ p₁ := Real.rpow_nonneg ht0 r
  have hp₂_nn : 0 ≤ p₂ := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (r / (r - 1))
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ w₁ * p₁ + w₂ * p₂ :=
    Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
      (div_nonneg hr1_pos.le hr_pos.le) hp₁_nn hp₂_nn hw
  have hp₁ : p₁ ^ w₁ = t := by
    dsimp only [p₁, w₁]; rw [← Real.rpow_mul ht0, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hp₂ : p₂ ^ w₂ = 3 := by
    dsimp only [p₂, w₂]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      div_mul_div_cancel₀ hr1_pos.ne', div_self hr_pos.ne', Real.rpow_one]
  rw [hp₁, hp₂] at hamgm
  have hexp_le : r / (r - 1) ≤ 2 := by rw [div_le_iff₀ hr1_pos]; linarith
  have hp₂_le9 : p₂ ≤ 9 := by
    dsimp only [p₂]
    calc
      (3 : ℝ) ^ (r / (r - 1)) ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 9 := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ r / 2)
  have h1 : (r / 2) * (w₁ * p₁ + w₂ * p₂) = (1 / 2) * t ^ r + ((r - 1) / 2) * p₂ := by
    dsimp only [w₁, w₂, p₁]; field_simp [hr_pos.ne']
  rw [h1] at hmul
  have h2 : ((r - 1) / 2) * p₂ ≤ ((r - 1) / 2) * 9 :=
    mul_le_mul_of_nonneg_left hp₂_le9 (by linarith)
  have h3 : (r / 2) * (t * 3) = (3 / 2) * r * t := by ring
  linarith

private lemma young_drift_cancel {c₁ c₂ M a r t ρ N : ℝ}
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (ht : 1 ≤ t) (hr : 2 ≤ r) (hM : 0 ≤ M)
    (hc₁ : c₁ ≤ (3 / 2) * ρ) (hc₂ : (1 / 2) * ρ ≤ c₂)
    (hMa : M ≤ r * a) (hρa : ρ * (r * a) ≤ N) :
    c₁ * M * t - c₂ * (a * t ^ r) ≤ (9 / 2) * N := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have htr : 0 ≤ t ^ r := Real.rpow_nonneg ht0 r
  have h1 : c₁ * M * t ≤ (ρ * a) * ((3 / 2) * r * t) := by
    have h1a : c₁ * M ≤ ((3 / 2) * ρ) * (r * a) := mul_le_mul hc₁ hMa hM (by positivity)
    have h1b := mul_le_mul_of_nonneg_right h1a ht0
    linarith only [h1b]
  have h2 : (ρ * a) * ((1 / 2) * t ^ r) ≤ c₂ * (a * t ^ r) := by
    have h2a := mul_le_mul_of_nonneg_right hc₂ (mul_nonneg ha htr)
    linarith only [h2a]
  have h3 := mul_le_mul_of_nonneg_left (three_half_mul_sub_half_rpow_le hr ht)
    (mul_nonneg hρ ha)
  have h4 : (ρ * a) * ((9 / 2) * r) = (9 / 2) * (ρ * (r * a)) := by ring
  linarith only [h1, h2, h3, h4, hρa]

private lemma card_filter_val_lt {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).card = m := by
  have hbij : Finset.map ⟨Fin.val, Fin.val_injective⟩
      (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)) = Finset.range m := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hmn⟩, hx, rfl⟩⟩
  simpa using congrArg Finset.card hbij

private lemma card_filter_val_ge {n m : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))).card = n - m := by
  have hsplit := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ (i : ℕ) < m)
  have hnot : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m)) =
      Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)) := by ext i; simp
  rw [card_filter_val_lt hmn, hnot, Finset.card_univ, Fintype.card_fin] at hsplit; omega

private lemma majorizes_stepVec_of_satisfiesC1 {n m : ℕ} {p : Fin n → ℝ} {δ ε : ℝ}
    (hp : IsProbVec p) (hC1 : SatisfiesC1 p δ ε)
    (hm_def : m = ⌊δ * (n : ℝ)⌋₊) (hm1 : 1 ≤ m) (hmn : m < n) :
    Majorizes
      (fun i : Fin n ↦
        if (i : ℕ) < m then (1 - ε) / (n : ℝ)
        else (1 + ε * ((m : ℝ) / ((n - m : ℕ) : ℝ))) / (n : ℝ))
      p := by
  rcases (satisfiesC1_iff p δ ε).mp hC1 with ⟨hδ0, hδ1, hε0, _hε1, hC1_lo, hC1_hi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set ρ : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
  set q : Fin n → ℝ := fun i ↦
    if (i : ℕ) < m then (1 - ε) / (n : ℝ) else (1 + ε * ρ) / (n : ℝ)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_δn : (m : ℝ) ≤ δ * (n : ℝ) := by rw [hm_def]; exact Nat.floor_le (by positivity)
  have hδn_lt_m1 : δ * (n : ℝ) < (m : ℝ) + 1 := by rw [hm_def]; exact Nat.lt_floor_add_one _
  have hρ_le : ρ ≤ δ / (1 - δ) := by
    dsimp only [ρ]; rw [div_le_div_iff₀ hnm_pos (sub_pos.mpr hδ1), Nat.cast_sub hmn.le]
    nlinarith only [hm_le_δn, hδ0, hδ1]
  have hq_sum : (∑ i : Fin n, q i) = 1 := by
    have hsplit := (sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ (i : ℕ) < m) q).symm
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), q i) =
        (m : ℝ) * ((1 - ε) / (n : ℝ)) := by
      have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
          q i = (1 - ε) / (n : ℝ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [q, hi]
      rw [sum_congr rfl hsub, sum_const, card_filter_val_lt hmn.le, nsmul_eq_mul]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m), q i) =
        ((n - m : ℕ) : ℝ) * ((1 + ε * ρ) / (n : ℝ)) := by
      have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m),
          q i = (1 + ε * ρ) / (n : ℝ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [q, hi]
      have hnot : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m)).card = n - m := by
        convert card_filter_val_ge hmn.le using 2; ext i; simp
      rw [sum_congr rfl hsub, sum_const, hnot, nsmul_eq_mul]
    rw [hsplit, h1, h2]; dsimp only [ρ]
    rw [Nat.cast_sub hmn.le] at hnm_pos ⊢; field_simp [hn0, hnm_pos.ne']; ring
  rw [majorizes_iff]; refine ⟨hq_sum.trans (isProbVec_iff p |>.mp hp).2.symm, fun k ↦ ?_⟩
  rcases lt_or_ge (k : ℕ) m with hkm | hmk
  · set K : ℕ := (k : ℕ) + 1
    have hK_le : (K : ℝ) ≤ δ * (n : ℝ) := (Nat.cast_le.mpr (by omega : K ≤ m)).trans hm_le_δn
    have hfil : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) =
        Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) + 1 ≤ K) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le, K]; omega
    have hq_pre : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), q i) =
        (1 - ε) * ((K : ℝ) / (n : ℝ)) := by
      have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), q i = (1 - ε) / (n : ℝ) :=
        fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le] at hi
          have him : (i : ℕ) < m := lt_of_le_of_lt hi hkm; simp [q, him]
      have hfil_lt : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) =
          Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < K) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le, K]; omega
      rw [sum_congr rfl hsub, hfil_lt, sum_const, card_filter_val_lt (by omega), nsmul_eq_mul]; ring
    rw [hq_pre, hfil]; exact hC1_lo K (by omega) hK_le
  · rcases (Nat.succ_le_of_lt k.isLt).eq_or_lt with hkn | hkn
    · have huniv : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) = Finset.univ := by
        ext i; have hi_lt : (i : ℕ) < n := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Fin.le_def.mpr (by omega)
      rw [huniv, hq_sum, (isProbVec_iff p |>.mp hp).2]
    · set K : ℕ := (k : ℕ) + 2
      have hK_lo : δ * (n : ℝ) + 1 ≤ (K : ℝ) := by
        have hmK : (m : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ K)
        linarith only [hδn_lt_m1, hmK]
      have h_suf_p := hC1_hi K hK_lo (by omega)
      have hfil_suf : Finset.univ.filter (fun i : Fin n ↦ K ≤ (i : ℕ) + 1) =
          Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, K]; omega
      have hq_suf : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), q i) =
          (1 + ε * ρ) * (((n : ℝ) - (K : ℝ) + 1) / (n : ℝ)) := by
        have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k),
            q i = (1 + ε * ρ) / (n : ℝ) := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le] at hi
          have him : ¬ (i : ℕ) < m := by omega
          simp [q, him]
        have hfil_ge : Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k) =
            Finset.univ.filter (fun i : Fin n ↦ (k : ℕ) + 1 ≤ (i : ℕ)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
        rw [sum_congr rfl hsub, hfil_ge, sum_const, card_filter_val_ge (by omega), nsmul_eq_mul]
        have hcast : ((n - ((k : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast [K]; ring
        rw [hcast]; ring
      have h_suf_le : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), q i) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), p i := by
        rw [hq_suf, ← hfil_suf]
        refine (mul_le_mul_of_nonneg_right ?_ ?_).trans h_suf_p
        · nlinarith only [hρ_le, hε0]
        · refine div_nonneg ?_ hn_pos.le
          have : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : K ≤ n)
          linarith only [this]
      have hsplit_p := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ i ≤ k) p
      have hsplit_q := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ i ≤ k) q
      rw [(isProbVec_iff p |>.mp hp).2] at hsplit_p; rw [hq_sum] at hsplit_q
      linarith only [h_suf_le, hsplit_p, hsplit_q]

private lemma majorizes_smallN_of_satisfiesC1 {n : ℕ} {p : Fin n → ℝ} {δ ε : ℝ}
    (hn2 : 2 ≤ n) (hp : IsProbVec p) (hC1 : SatisfiesC1 p δ ε)
    (hδn : δ * (n : ℝ) < 1) :
    Majorizes
      (fun i : Fin n ↦
        if (i : ℕ) < 1 then (1 - ((n - 1 : ℕ) : ℝ) * (ε * (δ / (1 - δ)))) / (n : ℝ)
        else (1 + ε * (δ / (1 - δ))) / (n : ℝ))
      p := by
  rcases (satisfiesC1_iff p δ ε).mp hC1 with ⟨_hδ0, _hδ1, _hε0, _hε1, _hC1_lo, hC1_hi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set η : ℝ := ε * (δ / (1 - δ))
  set q : Fin n → ℝ := fun i ↦
    if (i : ℕ) < 1 then (1 - ((n - 1 : ℕ) : ℝ) * η) / (n : ℝ) else (1 + η) / (n : ℝ)
  have hq_sum : (∑ i : Fin n, q i) = 1 := by
    have hsplit := (sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ (i : ℕ) < 1) q).symm
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 1), q i) =
        (1 - ((n - 1 : ℕ) : ℝ) * η) / (n : ℝ) := by
      have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 1),
          q i = (1 - ((n - 1 : ℕ) : ℝ) * η) / (n : ℝ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [q, hi, ↓reduceIte]
      rw [sum_congr rfl hsub, sum_const, card_filter_val_lt (by omega), nsmul_eq_mul,
        Nat.cast_one, one_mul]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < 1), q i) =
        ((n - 1 : ℕ) : ℝ) * ((1 + η) / (n : ℝ)) := by
      have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < 1),
          q i = (1 + η) / (n : ℝ) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [q, hi, ↓reduceIte]
      have hnot : (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < 1)).card = n - 1 := by
        convert card_filter_val_ge (by omega : 1 ≤ n) using 2; ext i; simp; omega
      rw [sum_congr rfl hsub, sum_const, hnot, nsmul_eq_mul]
    rw [hsplit, h1, h2, Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn0]; ring
  rw [majorizes_iff]; refine ⟨hq_sum.trans (isProbVec_iff p |>.mp hp).2.symm, fun k ↦ ?_⟩
  rcases (Nat.succ_le_of_lt k.isLt).eq_or_lt with hkn | hkn
  · have huniv : Finset.univ.filter (fun i : Fin n ↦ i ≤ k) = Finset.univ := by
      ext i; have hi_lt : (i : ℕ) < n := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.le_def.mpr (by omega)
    rw [huniv, hq_sum, (isProbVec_iff p |>.mp hp).2]
  · set K : ℕ := (k : ℕ) + 2
    have hK_lo : δ * (n : ℝ) + 1 ≤ (K : ℝ) := by
      have h2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 ≤ K)
      linarith only [hδn, h2K]
    have h_suf_p := hC1_hi K hK_lo (by omega)
    have hfil_suf : Finset.univ.filter (fun i : Fin n ↦ K ≤ (i : ℕ) + 1) =
        Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le, K]; omega
    have hq_suf : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), q i) =
        (1 + η) * (((n : ℝ) - (K : ℝ) + 1) / (n : ℝ)) := by
      have hsub : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), q i = (1 + η) / (n : ℝ) :=
        fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le, not_le] at hi
          have him : ¬ (i : ℕ) < 1 := by omega
          simp only [q, him, ↓reduceIte]
      have hfil_ge : Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k) =
          Finset.univ.filter (fun i : Fin n ↦ (k : ℕ) + 1 ≤ (i : ℕ)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Fin.val_fin_le]; omega
      rw [sum_congr rfl hsub, hfil_ge, sum_const, card_filter_val_ge (by omega), nsmul_eq_mul]
      have hcast : ((n - ((k : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast [K]; ring
      rw [hcast]; ring
    have h_suf_le : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), q i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ k), p i := by
      rw [hq_suf, ← hfil_suf]; exact h_suf_p
    have hsplit_p := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i ≤ k) p
    have hsplit_q := sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i ≤ k) q
    rw [(isProbVec_iff p |>.mp hp).2] at hsplit_p; rw [hq_sum] at hsplit_q
    linarith only [h_suf_le, hsplit_p, hsplit_q]

private lemma split_drift_setup {n m : ℕ} {δ : ℝ} (hδ1 : δ < 1) (hm1 : 1 ≤ m) (hmn : m < n) :
    let ρ : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
    0 < 1 - δ ∧ (0 : ℝ) < (n : ℝ) ∧ (0 : ℝ) < ((n - m : ℕ) : ℝ) ∧
      ρ * ((n - m : ℕ) : ℝ) = (m : ℝ) ∧ (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).card : ℝ) = (m : ℝ) ∧
      ((Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))).card : ℝ) = ((n - m : ℕ) : ℝ) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_mul : ((m : ℝ) / ((n - m : ℕ) : ℝ)) * ((n - m : ℕ) : ℝ) = (m : ℝ) :=
    div_mul_cancel₀ _ hnm_pos.ne'
  have hmn_add : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hmn.le]; ring
  have hcard_B₁ : ((Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).card : ℝ) = (m : ℝ) := by
    exact_mod_cast card_filter_val_lt hmn.le
  have hcard_B₂ :
      ((Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))).card : ℝ) = ((n - m : ℕ) : ℝ) := by
    exact_mod_cast card_filter_val_ge hmn.le
  exact ⟨h1δ_pos, hn_pos, hnm_pos, hρ_mul, hmn_add, hcard_B₁, hcard_B₂⟩

private lemma split_drift_bound_neg {n m : ℕ} {δ γ : ℝ} {y : Fin n → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ)
    (hy_sum : (∑ i : Fin n, y i) = 0) (hm1 : 1 ≤ m) (hmn : m < n)
    (hρ_gt : δ / 2 < (m : ℝ) / ((n - m : ℕ) : ℝ))
    (ha_neg : y ⟨m - 1, by omega⟩ < 0)
    (hy_B₁ : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
      y ⟨m - 1, by omega⟩ ≤ y i)
    (hy_B₂ : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      y i ≤ y ⟨m - 1, by omega⟩) :
    let ρ : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
    let B₁ := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
    let B₂ := Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))
    (-(1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) +
      (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) +
      (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) -
      (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i)) ≤ (8 / (1 - δ)) * (n : ℝ) := by
  intro ρ B₁ B₂
  rcases split_drift_setup (n := n) hδ1 hm1 hmn with
    ⟨h1δ_pos, hn_pos, hnm_pos, hρ_mul, hmn_add, hcard_B₁, hcard_B₂⟩
  have h8_gt : 7 * (n : ℝ) ≤ (8 / (1 - δ)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ h1δ_pos).mpr (by linarith only [hδ0, hδ1])) hn_pos.le
  have hAΦ_nn : 0 ≤ ∑ i ∈ B₁, phiBin γ y i := sum_nonneg fun i _ ↦ phiBin_nonneg γ y i
  have hBΨ_nn : 0 ≤ ∑ i ∈ B₂, psiBin γ y i := sum_nonneg fun i _ ↦ psiBin_nonneg γ y i
  let idx_m : Fin n := ⟨m - 1, by omega⟩
  set u : ℝ := -y idx_m
  have hu : 0 < u := neg_pos.mpr ha_neg
  set t : ℝ := Real.exp (γ * u)
  have ht1 : 1 ≤ t := Real.one_le_exp (by positivity)
  have hBΦ_le : (∑ i ∈ B₂, phiBin γ y i) ≤ ((n - m : ℕ) : ℝ) := by
    rw [← hcard_B₂]
    calc
      (∑ i ∈ B₂, phiBin γ y i) ≤ ∑ _i ∈ B₂, (1 : ℝ) := sum_le_sum fun i hi ↦ by
        simp only [phiBin_apply]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le
          ((hy_B₂ i hi).trans ha_neg.le))
      _ = (B₂.card : ℝ) := by simp
  have hBΨ_ge : ((n - m : ℕ) : ℝ) * t ≤ ∑ i ∈ B₂, psiBin γ y i := by
    rw [← hcard_B₂]
    calc
      (B₂.card : ℝ) * t = ∑ _i ∈ B₂, t := by simp
      _ ≤ ∑ i ∈ B₂, psiBin γ y i := sum_le_sum fun i hi ↦ by
        simp only [psiBin_apply, t]; apply Real.exp_le_exp.mpr
        have hneg : u ≤ -y i := by dsimp only [u]; linarith only [hy_B₂ i hi]
        have hmul := mul_le_mul_of_nonneg_left hneg hγ.le
        linarith only [hmul]
  let Qpos := B₁.filter (fun i ↦ 0 ≤ y i)
  let Qneg := B₁.filter (fun i ↦ ¬ 0 ≤ y i)
  have hQ_cards : (Qpos.card : ℝ) + (Qneg.card : ℝ) = (m : ℝ) := by
    have := card_filter_add_card_filter_not (s := B₁) (p := fun i : Fin n ↦ 0 ≤ y i)
    exact_mod_cast this.trans (by exact_mod_cast hcard_B₁)
  have hQpos_ne : Qpos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_neg : ∀ i : Fin n, y i < 0 := fun i ↦ by
      rcases lt_or_ge (i : ℕ) m with him | him
      · have hiB₁ : i ∈ B₁ := by simp [B₁, him]
        by_contra hnn; push Not at hnn
        have : i ∈ Qpos := mem_filter.mpr ⟨hiB₁, hnn⟩
        rw [hemp] at this; exact notMem_empty i this
      · exact (hy_B₂ i (by simp [him])).trans_lt ha_neg
    have hsum_neg := sum_lt_sum_of_nonempty ⟨idx_m, Finset.mem_univ _⟩ fun i _ ↦ hall_neg i
    rw [sum_const_zero] at hsum_neg; linarith only [hy_sum, hsum_neg]
  set k : ℝ := (Qpos.card : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr hQpos_ne.card_pos
  set M₁ : ℝ := (∑ i ∈ Qneg, (-y i)) / u
  have hM₁_nn : 0 ≤ M₁ := div_nonneg (sum_nonneg fun i hi ↦ by
    simp only [Qneg, mem_filter] at hi; linarith only [hi.2]) hu.le
  have hM₁_le : M₁ ≤ (m : ℝ) - k := by
    rw [div_le_iff₀ hu]
    have hle_sum : (∑ i ∈ Qneg, (-y i)) ≤ (Qneg.card : ℝ) * u := by
      calc (∑ i ∈ Qneg, (-y i)) ≤ ∑ _i ∈ Qneg, u := sum_le_sum fun i hi ↦ by
            simp only [Qneg, mem_filter] at hi
            have := hy_B₁ i hi.1; dsimp only [u]; linarith only [this]
        _ = (Qneg.card : ℝ) * u := by simp
    have hQneg_eq : (Qneg.card : ℝ) = (m : ℝ) - k := by linarith only [hQ_cards]
    nlinarith only [hle_sum, hQneg_eq, hu]
  have hAΨ_le : (∑ i ∈ B₁, psiBin γ y i) ≤ (m : ℝ) + M₁ * t := by
    rw [← sum_filter_add_sum_filter_not B₁ (fun i : Fin n ↦ 0 ≤ y i) (psiBin γ y)]
    change (∑ i ∈ Qpos, psiBin γ y i) + (∑ i ∈ Qneg, psiBin γ y i) ≤ (m : ℝ) + M₁ * t
    have hQpos_le : (∑ i ∈ Qpos, psiBin γ y i) ≤ k := by
      calc (∑ i ∈ Qpos, psiBin γ y i) ≤ ∑ _i ∈ Qpos, (1 : ℝ) := sum_le_sum fun i hi ↦ by
            simp only [Qpos, mem_filter] at hi; simp only [psiBin_apply]
            exact Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hi.2)
        _ = k := by simp [k]
    have hQneg_le : (∑ i ∈ Qneg, psiBin γ y i) ≤ (Qneg.card : ℝ) + M₁ * t := by
      calc (∑ i ∈ Qneg, psiBin γ y i) ≤ ∑ i ∈ Qneg, (1 + ((-y i) / u) * t) :=
            sum_le_sum fun i hi ↦ by
              simp only [Qneg, mem_filter] at hi; have h1 := hy_B₁ i hi.1
              simp only [psiBin_apply, show -γ * y i = γ * (-y i) by ring]
              exact exp_mul_le_one_add_div_mul_exp hu (by linarith only [hi.2])
                (by dsimp only [u]; linarith only [h1])
        _ = (Qneg.card : ℝ) + M₁ * t := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul, ← sum_div]
    linarith only [hQpos_le, hQneg_le, hQ_cards]
  have hsum_Qpos : (M₁ + ((n - m : ℕ) : ℝ)) * u ≤ ∑ i ∈ Qpos, y i := by
    have huniv_split : (∑ i : Fin n, y i) = (∑ i ∈ B₁, y i) + ∑ i ∈ B₂, y i := by
      have h := (sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ (i : ℕ) < m) y).symm
      have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m) = B₂ := by ext i; simp [B₂]
      rw [hnot] at h; exact h
    have hB₁_split : (∑ i ∈ B₁, y i) = (∑ i ∈ Qpos, y i) + ∑ i ∈ Qneg, y i :=
      (sum_filter_add_sum_filter_not B₁ (fun i : Fin n ↦ 0 ≤ y i) y).symm
    have hQneg_eq : (∑ i ∈ Qneg, (-y i)) = M₁ * u := (div_mul_cancel₀ _ hu.ne').symm
    have hB₂_ge : ((n - m : ℕ) : ℝ) * u ≤ ∑ i ∈ B₂, (-y i) := by
      rw [← hcard_B₂]
      calc (B₂.card : ℝ) * u = ∑ _i ∈ B₂, u := by simp
        _ ≤ ∑ i ∈ B₂, (-y i) := sum_le_sum fun i hi ↦ by
            have := hy_B₂ i hi; dsimp only [u]; linarith only [this]
    rw [sum_neg_distrib] at hQneg_eq hB₂_ge
    linarith only [hy_sum, huniv_split, hB₁_split, hQneg_eq, hB₂_ge]
  set r : ℝ := (M₁ + ((n - m : ℕ) : ℝ)) / k
  have hAΦ_ge : k * t ^ r ≤ ∑ i ∈ B₁, phiBin γ y i := by
    have hj := card_mul_rpow_exp_le_sum_exp hQpos_ne hγ.le hu.le hsum_Qpos
    refine hj.trans ?_; simp only [phiBin_apply]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ Real.exp_nonneg _
  have hBΦ_term : (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) ≤ (5 / 4) * (n : ℝ) := by
    have h1 : (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) ≤ (ρ + δ / 4) * ((n - m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hBΦ_le (by linarith only [hρ_gt, hδ0])
    have h2 : (ρ + δ / 4) * ((n - m : ℕ) : ℝ) = (m : ℝ) + (δ / 4) * ((n - m : ℕ) : ℝ) := by
      linarith only [hρ_mul]
    have h3 : (δ / 4) * ((n - m : ℕ) : ℝ) ≤ (1 / 4) * (n : ℝ) := by
      have hle : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add]
      nlinarith only [hδ0, hδ1, hnm_pos, hle]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add, hnm_pos]
    linarith only [h1, h2, h3, hm_le]
  rcases le_or_gt ((1 + δ / 4) * M₁) ((ρ - δ / 4) * ((n - m : ℕ) : ℝ)) with hcoeff | hcoeff
  · have ht_term : ((1 + δ / 4) * M₁ - (ρ - δ / 4) * ((n - m : ℕ) : ℝ)) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcoeff]) (by linarith only [ht1])
    have hΨ_part : (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) -
        (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i) ≤ (1 + δ / 4) * (m : ℝ) := by
      have h1 : (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) ≤ (1 + δ / 4) * ((m : ℝ) + M₁ * t) :=
        mul_le_mul_of_nonneg_left hAΨ_le (by linarith only [hδ0])
      have h2 : (ρ - δ / 4) * (((n - m : ℕ) : ℝ) * t) ≤ (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i) :=
        mul_le_mul_of_nonneg_left hBΨ_ge (by linarith only [hρ_gt, hδ0])
      have h3 : (1 + δ / 4) * ((m : ℝ) + M₁ * t) - (ρ - δ / 4) * (((n - m : ℕ) : ℝ) * t) =
          (1 + δ / 4) * (m : ℝ) +
            ((1 + δ / 4) * M₁ - (ρ - δ / 4) * ((n - m : ℕ) : ℝ)) * t := by ring
      linarith only [h1, h2, h3, ht_term]
    have hAΦ_part : 0 ≤ (1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) :=
      mul_nonneg (by linarith only [hδ1]) hAΦ_nn
    have hm_part : (1 + δ / 4) * (m : ℝ) ≤ (5 / 4) * (n : ℝ) := by
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add, hnm_pos]
      nlinarith only [hδ0, hδ1, hm_le_n]
    linarith only [hBΦ_term, hΨ_part, hAΦ_part, hm_part, h8_gt, hn_pos]
  · have hk_lt : k < (n : ℝ) / 5 := by
      have h1 : (ρ - δ / 4) * ((n - m : ℕ) : ℝ) < (1 + δ / 4) * ((m : ℝ) - k) :=
        hcoeff.trans_le (mul_le_mul_of_nonneg_left hM₁_le (by linarith only [hδ0]))
      have h1a : (m : ℝ) - (δ / 4) * ((n - m : ℕ) : ℝ) = (ρ - δ / 4) * ((n - m : ℕ) : ℝ) := by
        rw [sub_mul, hρ_mul]
      have h1b : (1 + δ / 4) * ((m : ℝ) - k) =
          (m : ℝ) + (δ / 4) * (m : ℝ) - (1 + δ / 4) * k := by ring
      have hdist : (δ / 4) * (m : ℝ) + (δ / 4) * ((n - m : ℕ) : ℝ) = (δ / 4) * (n : ℝ) := by
        rw [← mul_add, hmn_add]
      have h2 : (1 + δ / 4) * k < (δ / 4) * (n : ℝ) := by linarith only [h1, h1a, h1b, hdist]
      have h4 : 5 * (δ / 4) * (n : ℝ) < (1 + δ / 4) * (n : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith only [hδ1]) hn_pos
      have h5 : (1 + δ / 4) * (5 * k) < (1 + δ / 4) * (n : ℝ) := by linarith only [h2, h4]
      have h5k : 5 * k < (n : ℝ) := lt_of_mul_lt_mul_left h5 (by linarith only [hδ0])
      linarith only [h5k]
    have hnum_gt : (4 / 5) * (n : ℝ) < M₁ + ((n - m : ℕ) : ℝ) := by
      have h1a : (n : ℝ) = (ρ - δ / 4) * ((n - m : ℕ) : ℝ) +
          (1 + δ / 4) * ((n - m : ℕ) : ℝ) := by
        calc (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := hmn_add.symm
          _ = ρ * ((n - m : ℕ) : ℝ) + ((n - m : ℕ) : ℝ) := by rw [hρ_mul]
          _ = (ρ - δ / 4) * ((n - m : ℕ) : ℝ) + (1 + δ / 4) * ((n - m : ℕ) : ℝ) := by ring
      have h1b : (1 + δ / 4) * (M₁ + ((n - m : ℕ) : ℝ)) =
          (1 + δ / 4) * M₁ + (1 + δ / 4) * ((n - m : ℕ) : ℝ) := by ring
      have h1' : (n : ℝ) < (1 + δ / 4) * (M₁ + ((n - m : ℕ) : ℝ)) := by
        linarith only [hcoeff, h1a, h1b]
      have hsum_nn : 0 ≤ M₁ + ((n - m : ℕ) : ℝ) := by linarith only [hM₁_nn, hnm_pos]
      have h2 : (1 + δ / 4) * (M₁ + ((n - m : ℕ) : ℝ)) ≤
          (5 / 4) * (M₁ + ((n - m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hsum_nn
      linarith only [h1', h2]
    have hr2 : 2 ≤ r := by
      have hr4 : 4 < r := by dsimp only [r]; rw [lt_div_iff₀ hk_pos]; linarith only [hk_lt, hnum_gt]
      linarith only [hr4]
    have hcomb : (1 + δ / 4) * M₁ * t - (1 - δ / 4) * (k * t ^ r) ≤ (9 / 2) * (n : ℝ) := by
      have hrk : r * k = M₁ + ((n - m : ℕ) : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
      exact young_drift_cancel hk_pos.le zero_le_one ht1 hr2 hM₁_nn
        (by linarith only [hδ1]) (by linarith only [hδ1]) (by linarith only [hrk, hnm_pos])
        (by linarith only [hrk, hM₁_le, hmn_add, hk_pos])
    have hAΦ_part : -(1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) ≤ -(1 - δ / 4) * (k * t ^ r) :=
      mul_le_mul_of_nonpos_left hAΦ_ge (by linarith only [hδ1])
    have hAΨ_part : (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) ≤
        (1 + δ / 4) * (m : ℝ) + (1 + δ / 4) * M₁ * t := by
      have := mul_le_mul_of_nonneg_left hAΨ_le (by linarith only [hδ0] : 0 ≤ 1 + δ / 4)
      linarith only [this]
    have hBΨ_part : 0 ≤ (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i) :=
      mul_nonneg (by linarith only [hρ_gt, hδ0]) hBΨ_nn
    have hm_part : (1 + δ / 4) * (m : ℝ) ≤ (5 / 4) * (n : ℝ) := by
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add, hnm_pos]
      have h54 : (1 + δ / 4) * (m : ℝ) ≤ (5 / 4) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ1]) (Nat.cast_nonneg m)
      linarith only [hm_le_n, h54]
    linarith only [hAΦ_part, hAΨ_part, hBΨ_part, hm_part, hBΦ_term, hcomb, h8_gt]

private lemma split_drift_bound_pos {n m : ℕ} {δ γ : ℝ} {y : Fin n → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ)
    (hy_sum : (∑ i : Fin n, y i) = 0) (hm1 : 1 ≤ m) (hmn : m < n)
    (hρ_gt : δ / 2 < (m : ℝ) / ((n - m : ℕ) : ℝ))
    (hρ_le : (m : ℝ) / ((n - m : ℕ) : ℝ) ≤ δ / (1 - δ))
    (ha_pos : 0 < y ⟨m - 1, by omega⟩)
    (hy_B₁ : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
      y ⟨m - 1, by omega⟩ ≤ y i)
    (hy_B₂ : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      y i ≤ y ⟨m - 1, by omega⟩) :
    let ρ : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
    let B₁ := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
    let B₂ := Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))
    (-(1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) +
      (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) +
      (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) -
      (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i)) ≤ (8 / (1 - δ)) * (n : ℝ) := by
  intro ρ B₁ B₂
  let idx_m : Fin n := ⟨m - 1, by omega⟩
  set u : ℝ := y idx_m
  have hu : 0 < u := ha_pos
  rcases split_drift_setup (n := n) hδ1 hm1 hmn with
    ⟨h1δ_pos, hn_pos, hnm_pos, hρ_mul, hmn_add, hcard_B₁, hcard_B₂⟩
  have h8_gt : 7 * (n : ℝ) ≤ (8 / (1 - δ)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ h1δ_pos).mpr (by linarith only [hδ0, hδ1])) hn_pos.le
  have hAΦ_nn : 0 ≤ ∑ i ∈ B₁, phiBin γ y i := sum_nonneg fun i _ ↦ phiBin_nonneg γ y i
  have hBΨ_nn : 0 ≤ ∑ i ∈ B₂, psiBin γ y i := sum_nonneg fun i _ ↦ psiBin_nonneg γ y i
  set t : ℝ := Real.exp (γ * u)
  have ht1 : 1 ≤ t := Real.one_le_exp (by positivity)
  have hAΨ_le : (∑ i ∈ B₁, psiBin γ y i) ≤ (m : ℝ) := by
    rw [← hcard_B₁]
    calc (∑ i ∈ B₁, psiBin γ y i) ≤ ∑ _i ∈ B₁, (1 : ℝ) := sum_le_sum fun i hi ↦ by
          simp only [psiBin_apply]
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (hu.le.trans (hy_B₁ i hi)))
      _ = (B₁.card : ℝ) := by simp
  have hAΦ_ge : (m : ℝ) * t ≤ ∑ i ∈ B₁, phiBin γ y i := by
    rw [← hcard_B₁]
    calc (B₁.card : ℝ) * t = ∑ _i ∈ B₁, t := by simp
      _ ≤ ∑ i ∈ B₁, phiBin γ y i := sum_le_sum fun i hi ↦ by
        simp only [phiBin_apply, t]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hy_B₁ i hi) hγ.le)
  let Rpos := B₂.filter (fun i ↦ 0 ≤ y i)
  let Rneg := B₂.filter (fun i ↦ ¬ 0 ≤ y i)
  have hR_cards : (Rpos.card : ℝ) + (Rneg.card : ℝ) = ((n - m : ℕ) : ℝ) := by
    have := card_filter_add_card_filter_not (s := B₂) (p := fun i : Fin n ↦ 0 ≤ y i)
    exact_mod_cast this.trans (by exact_mod_cast hcard_B₂)
  have hRneg_ne : Rneg.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall_nn : ∀ i : Fin n, 0 ≤ y i := fun i ↦ by
      rcases lt_or_ge (i : ℕ) m with him | him
      · exact hu.le.trans (hy_B₁ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩))
      · have hiB₂ : i ∈ B₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩
        by_contra hneg; have : i ∈ Rneg := mem_filter.mpr ⟨hiB₂, hneg⟩
        rw [hemp] at this; exact notMem_empty i this
    have hsum_pos : 0 < ∑ i : Fin n, y i :=
      sum_pos' (fun i _ ↦ hall_nn i) ⟨idx_m, Finset.mem_univ _, hu⟩
    linarith only [hy_sum, hsum_pos]
  set l : ℝ := (Rneg.card : ℝ)
  have hl_pos : 0 < l := Nat.cast_pos.mpr hRneg_ne.card_pos
  set M₂ : ℝ := (∑ i ∈ Rpos, y i) / u
  have hM₂_nn : 0 ≤ M₂ := div_nonneg (sum_nonneg fun i hi ↦ (mem_filter.mp hi).2) hu.le
  have hM₂_le : M₂ ≤ ((n - m : ℕ) : ℝ) - l := by
    rw [div_le_iff₀ hu]
    have hle_sum : (∑ i ∈ Rpos, y i) ≤ (Rpos.card : ℝ) * u := by
      calc (∑ i ∈ Rpos, y i) ≤ ∑ _i ∈ Rpos, u := sum_le_sum fun i hi ↦ hy_B₂ i (mem_filter.mp hi).1
        _ = (Rpos.card : ℝ) * u := by simp
    have hRpos_eq : (Rpos.card : ℝ) = ((n - m : ℕ) : ℝ) - l := by linarith only [hR_cards]
    nlinarith only [hle_sum, hRpos_eq, hu]
  have hBΦ_le : (∑ i ∈ B₂, phiBin γ y i) ≤ ((n - m : ℕ) : ℝ) + M₂ * t := by
    rw [← sum_filter_add_sum_filter_not B₂ (fun i : Fin n ↦ 0 ≤ y i) (phiBin γ y)]
    change (∑ i ∈ Rpos, phiBin γ y i) + (∑ i ∈ Rneg, phiBin γ y i) ≤
      ((n - m : ℕ) : ℝ) + M₂ * t
    have hRneg_le : (∑ i ∈ Rneg, phiBin γ y i) ≤ l := by
      calc (∑ i ∈ Rneg, phiBin γ y i) ≤ ∑ _i ∈ Rneg, (1 : ℝ) := sum_le_sum fun i hi ↦ by
            simp only [Rneg, mem_filter] at hi; simp only [phiBin_apply]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le (not_le.mp hi.2).le)
        _ = l := by simp [l]
    have hRpos_le : (∑ i ∈ Rpos, phiBin γ y i) ≤ (Rpos.card : ℝ) + M₂ * t := by
      calc (∑ i ∈ Rpos, phiBin γ y i) ≤ ∑ i ∈ Rpos, (1 + (y i / u) * t) :=
            sum_le_sum fun i hi ↦ by
              simp only [Rpos, mem_filter] at hi
              exact exp_mul_le_one_add_div_mul_exp hu hi.2 (hy_B₂ i hi.1)
        _ = (Rpos.card : ℝ) + M₂ * t := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul, ← sum_div]
    linarith only [hRpos_le, hRneg_le, hR_cards]
  have hsum_Rneg : ((m : ℝ) + M₂) * u ≤ ∑ i ∈ Rneg, (-y i) := by
    have huniv_split : (∑ i : Fin n, y i) = (∑ i ∈ B₁, y i) + ∑ i ∈ B₂, y i := by
      have h := (sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ (i : ℕ) < m) y).symm
      have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m) = B₂ := by ext i; simp [B₂]
      rw [hnot] at h; exact h
    have hB₂_split : (∑ i ∈ B₂, y i) = (∑ i ∈ Rpos, y i) + ∑ i ∈ Rneg, y i :=
      (sum_filter_add_sum_filter_not B₂ (fun i : Fin n ↦ 0 ≤ y i) y).symm
    have hRpos_eq : (∑ i ∈ Rpos, y i) = M₂ * u := (div_mul_cancel₀ _ hu.ne').symm
    have hB₁_ge : (m : ℝ) * u ≤ ∑ i ∈ B₁, y i := by
      rw [← hcard_B₁]
      calc (B₁.card : ℝ) * u = ∑ _i ∈ B₁, u := by simp
        _ ≤ ∑ i ∈ B₁, y i := sum_le_sum fun i hi ↦ hy_B₁ i hi
    rw [sum_neg_distrib]; linarith only [hy_sum, huniv_split, hB₂_split, hRpos_eq, hB₁_ge]
  set r : ℝ := ((m : ℝ) + M₂) / l
  have hBΨ_ge : l * t ^ r ≤ ∑ i ∈ B₂, psiBin γ y i := by
    have hj := card_mul_rpow_exp_le_sum_exp hRneg_ne hγ.le hu.le hsum_Rneg
    refine hj.trans ?_
    have hrew : (∑ i ∈ Rneg, Real.exp (γ * -y i)) = ∑ i ∈ Rneg, psiBin γ y i :=
      sum_congr rfl fun i _ ↦ by simp [psiBin_apply, neg_mul]
    rw [hrew]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ psiBin_nonneg γ y i
  have hconst_part : (ρ + δ / 4) * ((n - m : ℕ) : ℝ) + (1 + δ / 4) * (m : ℝ) ≤
      (5 / 2) * (n : ℝ) := by
    have h1 : (ρ + δ / 4) * ((n - m : ℕ) : ℝ) = (m : ℝ) + (δ / 4) * ((n - m : ℕ) : ℝ) := by
      linarith only [hρ_mul]
    have h2 : (m : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add, hnm_pos]
    have h3 : (δ / 4) * ((n - m : ℕ) : ℝ) + (δ / 4) * (m : ℝ) = (δ / 4) * (n : ℝ) := by
      have hmul : (δ / 4) * ((n - m : ℕ) : ℝ) + (δ / 4) * (m : ℝ) =
          (δ / 4) * ((m : ℝ) + ((n - m : ℕ) : ℝ)) := by ring
      rw [hmul, hmn_add]
    have h4 : (δ / 4) * (n : ℝ) ≤ (1 / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ1]) hn_pos.le
    have h5 : (1 + δ / 4) * (m : ℝ) = (m : ℝ) + (δ / 4) * (m : ℝ) := by ring
    linarith only [h1, h2, h3, h4, h5]
  rcases le_or_gt ((ρ + δ / 4) * M₂) ((1 - δ / 4) * (m : ℝ)) with hcoeff | hcoeff
  · have ht_term : ((ρ + δ / 4) * M₂ - (1 - δ / 4) * (m : ℝ)) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcoeff]) (by linarith only [ht1])
    have hAΦ_part : -(1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) ≤ -(1 - δ / 4) * ((m : ℝ) * t) :=
      mul_le_mul_of_nonpos_left hAΦ_ge (by linarith only [hδ1])
    have hBΦ_part : (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) ≤
        (ρ + δ / 4) * ((n - m : ℕ) : ℝ) + (ρ + δ / 4) * M₂ * t := by
      have h1 := mul_le_mul_of_nonneg_left hBΦ_le (by linarith only [hρ_gt, hδ0] : 0 ≤ ρ + δ / 4)
      linarith only [h1]
    have hAΨ_part : (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) ≤ (1 + δ / 4) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hAΨ_le (by linarith only [hδ0])
    have hBΨ_part : 0 ≤ (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i) :=
      mul_nonneg (by linarith only [hρ_gt, hδ0]) hBΨ_nn
    have hmul_t : -(1 - δ / 4) * ((m : ℝ) * t) + (ρ + δ / 4) * M₂ * t =
        ((ρ + δ / 4) * M₂ - (1 - δ / 4) * (m : ℝ)) * t := by ring
    linarith only [hAΦ_part, hBΦ_part, hAΨ_part, hBΨ_part, hconst_part, hmul_t, ht_term, h8_gt,
      hn_pos]
  · have hρ_pos : 0 < ρ := by linarith only [hρ_gt, hδ0]
    have hmM₂_gt : (2 / 3) * (n : ℝ) < (m : ℝ) + M₂ := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : (ρ + 1) * (m : ℝ) < (ρ + δ / 4) * ((m : ℝ) + M₂) := by
        have hm1' : (1 - δ / 4) * (m : ℝ) + (ρ + δ / 4) * (m : ℝ) = (ρ + 1) * (m : ℝ) := by ring
        have hm2' : (ρ + δ / 4) * ((m : ℝ) + M₂) =
            (ρ + δ / 4) * (m : ℝ) + (ρ + δ / 4) * M₂ := by ring
        linarith only [hcoeff, hm1', hm2']
      have h2 : (ρ + 1) * (m : ℝ) = ρ * (n : ℝ) := by
        calc (ρ + 1) * (m : ℝ) = (ρ + 1) * (ρ * ((n - m : ℕ) : ℝ)) := by rw [hρ_mul]
          _ = ρ * (ρ * ((n - m : ℕ) : ℝ) + ((n - m : ℕ) : ℝ)) := by ring
          _ = ρ * (n : ℝ) := by rw [hρ_mul, hmn_add]
      have h3 : (ρ + δ / 4) * ((m : ℝ) + M₂) ≤ ((3 / 2) * ρ) * ((m : ℝ) + M₂) :=
        mul_le_mul_of_nonneg_right (by linarith only [hρ_gt, hδ0])
          (by linarith only [hm_nn, hM₂_nn])
      have h4 : ρ * (n : ℝ) < (3 / 2) * ρ * ((m : ℝ) + M₂) := lt_of_lt_of_le (h2 ▸ h1) h3
      have h5 : ρ * ((2 / 3) * (n : ℝ)) < ρ * ((m : ℝ) + M₂) := by linarith only [h4]
      exact lt_of_mul_lt_mul_left h5 hρ_pos.le
    have hl_lt : l < (1 / 3) * (n : ℝ) := by linarith only [hM₂_le, hmn_add, hmM₂_gt]
    have hr2 : 2 ≤ r := by
      have h2r : 2 < r := by dsimp only [r]; rw [lt_div_iff₀ hl_pos]; linarith only [hmM₂_gt, hl_lt]
      linarith only [h2r]
    have hcomb : (ρ + δ / 4) * M₂ * t - (ρ - δ / 4) * (l * t ^ r) ≤
        (9 / 2) * (δ / (1 - δ)) * (n : ℝ) := by
      have hrl : r * l = (m : ℝ) + M₂ := div_mul_cancel₀ _ hl_pos.ne'
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hrl_n : r * l ≤ (n : ℝ) := by linarith only [hrl, hM₂_le, hmn_add, hl_pos]
      have hρ_rl : ρ * (r * l) ≤ (δ / (1 - δ)) * (n : ℝ) :=
        mul_le_mul hρ_le hrl_n (mul_nonneg (by linarith only [hr2]) hl_pos.le)
          (div_nonneg hδ0.le h1δ_pos.le)
      have h := young_drift_cancel (c₁ := ρ + δ / 4) (c₂ := ρ - δ / 4)
        (N := (δ / (1 - δ)) * (n : ℝ)) hl_pos.le hρ_pos.le ht1 hr2 hM₂_nn
        (by linarith only [hρ_gt, hδ0]) (by linarith only [hρ_gt, hδ0])
        (by linarith only [hrl, hm_nn]) hρ_rl
      linarith only [h]
    have hAΦ_nn' : 0 ≤ (1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) :=
      mul_nonneg (by linarith only [hδ1]) hAΦ_nn
    have hBΦ_part : (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) ≤
        (ρ + δ / 4) * ((n - m : ℕ) : ℝ) + (ρ + δ / 4) * M₂ * t := by
      have h1 := mul_le_mul_of_nonneg_left hBΦ_le (by linarith only [hρ_gt, hδ0] : 0 ≤ ρ + δ / 4)
      linarith only [h1]
    have hAΨ_part : (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) ≤ (1 + δ / 4) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hAΨ_le (by linarith only [hδ0])
    have hBΨ_part : (ρ - δ / 4) * (l * t ^ r) ≤ (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i) :=
      mul_le_mul_of_nonneg_left hBΨ_ge (by linarith only [hρ_gt, hδ0])
    have htot : (5 / 2) * (n : ℝ) + (9 / 2) * (δ / (1 - δ)) * (n : ℝ) ≤
        (8 / (1 - δ)) * (n : ℝ) := by
      have hcoeff_le : 5 / 2 + (9 / 2) * (δ / (1 - δ)) ≤ 8 / (1 - δ) := by
        have hrew : (5 / 2 + (9 / 2) * (δ / (1 - δ))) * (1 - δ) =
            (5 / 2) * (1 - δ) + (9 / 2) * δ := by field_simp [h1δ_pos.ne']
        have hle' : (5 / 2 + (9 / 2) * (δ / (1 - δ))) * (1 - δ) ≤ 8 := by
          linarith only [hrew, hδ0, hδ1]
        exact (le_div_iff₀ h1δ_pos).mpr hle'
      have hmul := mul_le_mul_of_nonneg_right hcoeff_le hn_pos.le
      linarith only [hmul]
    linarith only [hAΦ_nn', hBΦ_part, hAΨ_part, hBΨ_part, hconst_part, hcomb, htot]

private lemma split_drift_bound_of_pos_m {n m : ℕ} {δ γ : ℝ} {y : Fin n → ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ)
    (hy_anti : Antitone y) (hy_sum : (∑ i : Fin n, y i) = 0)
    (hm1 : 1 ≤ m) (hmn : m < n)
    (hρ_gt : δ / 2 < (m : ℝ) / ((n - m : ℕ) : ℝ))
    (hρ_le : (m : ℝ) / ((n - m : ℕ) : ℝ) ≤ δ / (1 - δ)) :
    (-(1 - δ / 4) * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), phiBin γ y i) +
      ((m : ℝ) / ((n - m : ℕ) : ℝ) + δ / 4) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), phiBin γ y i) +
      (1 + δ / 4) * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m), psiBin γ y i) -
      ((m : ℝ) / ((n - m : ℕ) : ℝ) - δ / 4) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)), psiBin γ y i)) ≤
      (8 / (1 - δ)) * (n : ℝ) := by
  let ρ : ℝ := (m : ℝ) / ((n - m : ℕ) : ℝ)
  let B₁ := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
  let B₂ := Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ))
  change (-(1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) + (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) +
    (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) - (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i)) ≤
    (8 / (1 - δ)) * (n : ℝ)
  let idx_m : Fin n := ⟨m - 1, by omega⟩
  have hy_B₁ : ∀ i ∈ B₁, y idx_m ≤ y i := fun i hi ↦ by
    simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hy_anti (Fin.le_iff_val_le_val.mpr (by dsimp [idx_m]; omega))
  have hy_B₂ : ∀ i ∈ B₂, y i ≤ y idx_m := fun i hi ↦ by
    simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hy_anti (Fin.le_iff_val_le_val.mpr (by dsimp [idx_m]; omega))
  rcases lt_trichotomy (y idx_m) 0 with ha_neg | ha_zero | ha_pos
  · exact split_drift_bound_neg hδ0 hδ1 hγ hy_sum hm1 hmn hρ_gt ha_neg hy_B₁ hy_B₂
  · rcases split_drift_setup (n := n) hδ1 hm1 hmn with
      ⟨h1δ_pos, hn_pos, hnm_pos, hρ_mul, hmn_add, hcard_B₁, hcard_B₂⟩
    have hAΨ_le : (∑ i ∈ B₁, psiBin γ y i) ≤ (m : ℝ) := by
      rw [← hcard_B₁]
      calc (∑ i ∈ B₁, psiBin γ y i) ≤ ∑ _i ∈ B₁, (1 : ℝ) := sum_le_sum fun i hi ↦ by
            simp only [psiBin_apply]
            exact Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (ha_zero ▸ hy_B₁ i hi))
        _ = (B₁.card : ℝ) := by simp
    have hBΦ_le : (∑ i ∈ B₂, phiBin γ y i) ≤ ((n - m : ℕ) : ℝ) := by
      rw [← hcard_B₂]
      calc (∑ i ∈ B₂, phiBin γ y i) ≤ ∑ _i ∈ B₂, (1 : ℝ) := sum_le_sum fun i hi ↦ by
            simp only [phiBin_apply]
            exact Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonneg_of_nonpos hγ.le ((hy_B₂ i hi).trans ha_zero.le))
        _ = (B₂.card : ℝ) := by simp
    have h1 : (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) ≤ (5 / 4) * (n : ℝ) := by
      have hle := mul_le_mul_of_nonneg_left hBΦ_le (by linarith only [hρ_gt, hδ0] : 0 ≤ ρ + δ / 4)
      have h2 : (ρ + δ / 4) * ((n - m : ℕ) : ℝ) = (m : ℝ) + (δ / 4) * ((n - m : ℕ) : ℝ) := by
        linarith only [hρ_mul]
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add, hnm_pos]
      have hnm_le : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add]
      have h3 : (δ / 4) * ((n - m : ℕ) : ℝ) ≤ (1 / 4) * (n : ℝ) := by
        nlinarith only [hδ0, hδ1, hnm_pos, hnm_le]
      linarith only [hle, h2, hm_le, h3]
    have h2 : (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) ≤ (5 / 4) * (n : ℝ) := by
      have hle := mul_le_mul_of_nonneg_left hAΨ_le (by linarith only [hδ0] : 0 ≤ 1 + δ / 4)
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by linarith only [hmn_add, hnm_pos]
      nlinarith only [hle, hδ0, hδ1, hm_le]
    have h3 : 0 ≤ (1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) :=
      mul_nonneg (by linarith only [hδ1]) (sum_nonneg fun i _ ↦ phiBin_nonneg γ y i)
    have h4 : 0 ≤ (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i) :=
      mul_nonneg (by linarith only [hρ_gt, hδ0]) (sum_nonneg fun i _ ↦ psiBin_nonneg γ y i)
    have h8_gt : 7 * (n : ℝ) ≤ (8 / (1 - δ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ h1δ_pos).mpr (by linarith only [hδ0, hδ1])) hn_pos.le
    linarith only [h1, h2, h3, h4, h8_gt, hn_pos]
  · exact split_drift_bound_pos hδ0 hδ1 hγ hy_sum hm1 hmn hρ_gt hρ_le ha_pos hy_B₁ hy_B₂

private lemma linear_drift_smallN {n : ℕ} (hn2 : 2 ≤ n) {y p : Fin n → ℝ} {δ ε γ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hγ : 0 < γ)
    (hy_anti : Antitone y) (hy_sum : (∑ i : Fin n, y i) = 0)
    (hp : IsProbVec p) (hC1 : SatisfiesC1 p δ ε) (hδn_lt1 : δ * (n : ℝ) < 1) :
    (∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
      (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) ≤
      -(ε * δ / (4 * (n : ℝ))) * gammaPotential γ y + (8 / (1 - δ)) * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hanti_Φ : Antitone (phiBin γ y) := antitone_phiBin hγ.le hy_anti
  have hanti_neg_Ψ : Antitone (fun i ↦ -psiBin γ y i) := fun i j hij ↦
    neg_le_neg (monotone_psiBin hγ.le hy_anti hij)
  have hmaj := majorizes_smallN_of_satisfiesC1 hn2 hp hC1 hδn_lt1
  set η : ℝ := ε * (δ / (1 - δ))
  set q : Fin n → ℝ := fun i ↦
    if (i : ℕ) < 1 then (1 - ((n - 1 : ℕ) : ℝ) * η) / (n : ℝ) else (1 + η) / (n : ℝ)
  have hΦ_maj := vecInner_le_of_majorizes hmaj hanti_Φ
  have hΨ_maj := vecInner_le_of_majorizes hmaj hanti_neg_Ψ
  simp only [vecInner_apply, mul_neg, sum_neg_distrib, neg_le_neg_iff] at hΦ_maj hΨ_maj
  let B₁ := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 1)
  let B₂ := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ (i : ℕ))
  have hB_not : Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < 1) = B₂ := by
    ext i; simp [B₂]; omega
  have hqΦ_eq : (∑ i : Fin n, (q i - 1 / (n : ℝ)) * phiBin γ y i) =
      (η / (n : ℝ)) * (-((n - 1 : ℕ) : ℝ) * (∑ i ∈ B₁, phiBin γ y i) + ∑ i ∈ B₂, phiBin γ y i) := by
    rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < 1)
      (fun i ↦ (q i - 1 / (n : ℝ)) * phiBin γ y i), hB_not]
    have h1 : (∑ i ∈ B₁, (q i - 1 / (n : ℝ)) * phiBin γ y i) =
        (-(((n - 1 : ℕ) : ℝ) * η / (n : ℝ))) * ∑ i ∈ B₁, phiBin γ y i := by
      rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [q, hi, ↓reduceIte]; ring
    have h2 : (∑ i ∈ B₂, (q i - 1 / (n : ℝ)) * phiBin γ y i) =
        (η / (n : ℝ)) * ∑ i ∈ B₂, phiBin γ y i := by
      rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnot : ¬ (i : ℕ) < 1 := by omega
      simp only [q, hnot, ↓reduceIte]; ring
    change (∑ i ∈ B₁, _) + (∑ i ∈ B₂, _) = _; rw [h1, h2]; ring
  have hqΨ_eq : (∑ i : Fin n, (1 / (n : ℝ) - q i) * psiBin γ y i) =
      (η / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) * (∑ i ∈ B₁, psiBin γ y i) - ∑ i ∈ B₂, psiBin γ y i) := by
    rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < 1)
      (fun i ↦ (1 / (n : ℝ) - q i) * psiBin γ y i), hB_not]
    have h1 : (∑ i ∈ B₁, (1 / (n : ℝ) - q i) * psiBin γ y i) =
        (((n - 1 : ℕ) : ℝ) * η / (n : ℝ)) * ∑ i ∈ B₁, psiBin γ y i := by
      rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [q, hi, ↓reduceIte]; ring
    have h2 : (∑ i ∈ B₂, (1 / (n : ℝ) - q i) * psiBin γ y i) =
        (-(η / (n : ℝ))) * ∑ i ∈ B₂, psiBin γ y i := by
      rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
      simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnot : ¬ (i : ℕ) < 1 := by omega
      simp only [q, hnot, ↓reduceIte]; ring
    change (∑ i ∈ B₁, _) + (∑ i ∈ B₂, _) = _; rw [h1, h2]; ring
  have hB₁_eq : B₁ = {⟨0, by omega⟩} := by
    ext i; simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  have hcard_B₂ : (B₂.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    dsimp only [B₂]; exact_mod_cast card_filter_val_ge (by omega : 1 ≤ n)
  have hXΦ_nonpos :
      -((n - 1 : ℕ) : ℝ) * (∑ i ∈ B₁, phiBin γ y i) + ∑ i ∈ B₂, phiBin γ y i ≤ 0 := by
    rw [hB₁_eq, sum_singleton, ← hcard_B₂]
    have hle : (∑ i ∈ B₂, phiBin γ y i) ≤ (B₂.card : ℝ) * phiBin γ y ⟨0, by omega⟩ := by
      calc (∑ i ∈ B₂, phiBin γ y i) ≤ ∑ _i ∈ B₂, phiBin γ y ⟨0, by omega⟩ :=
            sum_le_sum fun i _ ↦ hanti_Φ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
        _ = (B₂.card : ℝ) * phiBin γ y ⟨0, by omega⟩ := by simp
    linarith only [hle]
  have hXΨ_nonpos :
      ((n - 1 : ℕ) : ℝ) * (∑ i ∈ B₁, psiBin γ y i) - ∑ i ∈ B₂, psiBin γ y i ≤ 0 := by
    rw [hB₁_eq, sum_singleton, ← hcard_B₂]
    have hge : (B₂.card : ℝ) * psiBin γ y ⟨0, by omega⟩ ≤ ∑ i ∈ B₂, psiBin γ y i := by
      calc (B₂.card : ℝ) * psiBin γ y ⟨0, by omega⟩ = ∑ _i ∈ B₂, psiBin γ y ⟨0, by omega⟩ := by simp
        _ ≤ ∑ i ∈ B₂, psiBin γ y i := sum_le_sum fun i _ ↦
          monotone_psiBin hγ.le hy_anti (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    linarith only [hge]
  have hη_ge : ε * δ ≤ η := by
    dsimp only [η]
    have hdiv : δ ≤ δ / (1 - δ) := (le_div_iff₀ h1δ_pos).mpr (by nlinarith only [hδ0, hδ1])
    exact mul_le_mul_of_nonneg_left hdiv hε0.le
  have hp_to_q :
      (∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
        (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) ≤
        (∑ i : Fin n, (q i - 1 / (n : ℝ)) * phiBin γ y i) +
          (∑ i : Fin n, (1 / (n : ℝ) - q i) * psiBin γ y i) := by
    simp only [sub_mul, sum_sub_distrib] at hΦ_maj hΨ_maj ⊢
    linarith only [hΦ_maj, hΨ_maj]
  have hΓ_split : gammaPotential γ y =
      phiBin γ y ⟨0, by omega⟩ + (∑ i ∈ B₂, phiBin γ y i) +
        psiBin γ y ⟨0, by omega⟩ + ∑ i ∈ B₂, psiBin γ y i := by
    rw [gammaPotential_eq_add, phiPotential_eq_sum_phiBin, psiPotential_eq_sum_psiBin,
      ← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < 1) (phiBin γ y),
      ← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < 1) (psiBin γ y),
      hB_not]
    change ((∑ i ∈ B₁, phiBin γ y i) + ∑ i ∈ B₂, phiBin γ y i) +
      ((∑ i ∈ B₁, psiBin γ y i) + ∑ i ∈ B₂, psiBin γ y i) = _
    rw [hB₁_eq, sum_singleton, sum_singleton]; ring
  have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  let i₀ : Fin n := ⟨0, by omega⟩
  have hy0_nn : 0 ≤ y i₀ := by
    by_contra hneg; push Not at hneg
    have hall_neg : ∀ i : Fin n, y i < 0 := fun i ↦
      (hy_anti (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).trans_lt hneg
    have hsum_neg := sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ _⟩ fun i _ ↦ hall_neg i
    rw [sum_const_zero] at hsum_neg; linarith only [hy_sum, hsum_neg]
  have hΨ0_le1 : psiBin γ y i₀ ≤ 1 := by
    simp only [psiBin_apply]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hy0_nn)
  have hsmall_bound :
      (-((n - 1 : ℕ) : ℝ) * phiBin γ y i₀ + ∑ i ∈ B₂, phiBin γ y i +
        (((n - 1 : ℕ) : ℝ) * psiBin γ y i₀ - ∑ i ∈ B₂, psiBin γ y i)) +
        (1 / 4) * gammaPotential γ y ≤ 7 * (n : ℝ) := by
    rw [hΓ_split, hn1_eq]
    change (-((n : ℝ) - 1) * phiBin γ y i₀ + ∑ i ∈ B₂, phiBin γ y i +
      (((n : ℝ) - 1) * psiBin γ y i₀ - ∑ i ∈ B₂, psiBin γ y i)) +
      (1 / 4) * (phiBin γ y i₀ + (∑ i ∈ B₂, phiBin γ y i) +
        psiBin γ y i₀ + ∑ i ∈ B₂, psiBin γ y i) ≤ 7 * (n : ℝ)
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hΨ0_part : ((n : ℝ) - 3 / 4) * psiBin γ y i₀ ≤ (n : ℝ) - 3 / 4 :=
      mul_le_of_le_one_right (by linarith only [hn2_real]) hΨ0_le1
    rcases hy0_nn.eq_or_lt with hu0 | hu_pos
    · have hBΦ_le : (∑ i ∈ B₂, phiBin γ y i) ≤ (n : ℝ) - 1 := by
        rw [← hn1_eq, ← hcard_B₂]
        calc
          (∑ i ∈ B₂, phiBin γ y i) ≤ ∑ _i ∈ B₂, (1 : ℝ) := sum_le_sum fun i _ ↦ by
            have hi_le : y i ≤ 0 :=
              (hy_anti (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).trans hu0.symm.le
            simp only [phiBin_apply]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hγ.le hi_le)
          _ = (B₂.card : ℝ) := by simp
      have hBΨ_nn : 0 ≤ ∑ i ∈ B₂, psiBin γ y i := sum_nonneg fun i _ ↦ psiBin_nonneg γ y i
      have hΦ0_part : 0 ≤ ((n : ℝ) - 5 / 4) * phiBin γ y i₀ :=
        mul_nonneg (by linarith only [hn2_real]) (phiBin_nonneg γ y i₀)
      linarith only [hΨ0_part, hBΦ_le, hBΨ_nn, hΦ0_part, hn2_real]
    · set u : ℝ := y i₀
      set t : ℝ := Real.exp (γ * u)
      have ht1 : 1 ≤ t := Real.one_le_exp (by positivity)
      have hΦ0_eq : phiBin γ y i₀ = t := rfl
      let Rpos := B₂.filter (fun i ↦ 0 ≤ y i)
      let Rneg := B₂.filter (fun i ↦ ¬ 0 ≤ y i)
      have hR_cards : (Rpos.card : ℝ) + (Rneg.card : ℝ) = (n : ℝ) - 1 := by
        have := card_filter_add_card_filter_not (s := B₂) (p := fun i : Fin n ↦ 0 ≤ y i)
        have hcast : (Rpos.card : ℝ) + (Rneg.card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast this.trans (by exact_mod_cast hcard_B₂)
        linarith only [hcast, hn1_eq]
      have hRneg_ne : Rneg.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall_nn : ∀ i : Fin n, 0 ≤ y i := fun i ↦ by
          rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
          · have : i = i₀ := Fin.ext hi0; rw [this]; exact hu_pos.le
          · have hiB₂ : i ∈ B₂ := by
              simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            by_contra hneg
            have : i ∈ Rneg := mem_filter.mpr ⟨hiB₂, hneg⟩
            rw [hemp] at this; exact notMem_empty i this
        have hsum_pos := sum_pos' (fun i _ ↦ hall_nn i) ⟨i₀, Finset.mem_univ _, hu_pos⟩
        linarith only [hy_sum, hsum_pos]
      set l : ℝ := (Rneg.card : ℝ)
      have hl_pos : 0 < l := Nat.cast_pos.mpr hRneg_ne.card_pos
      set M₂ : ℝ := (∑ i ∈ Rpos, y i) / u
      have hM₂_nn : 0 ≤ M₂ := div_nonneg (sum_nonneg fun i hi ↦ (mem_filter.mp hi).2) hu_pos.le
      have hM₂_le : M₂ ≤ (n : ℝ) - 1 - l := by
        rw [div_le_iff₀ hu_pos]
        have hle_sum : (∑ i ∈ Rpos, y i) ≤ (Rpos.card : ℝ) * u := by
          calc
            (∑ i ∈ Rpos, y i) ≤ ∑ _i ∈ Rpos, u := sum_le_sum fun i _ ↦
              hy_anti (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
            _ = (Rpos.card : ℝ) * u := by simp
        have hRpos_eq : (Rpos.card : ℝ) = (n : ℝ) - 1 - l := by linarith only [hR_cards]
        nlinarith only [hle_sum, hRpos_eq, hu_pos]
      have hBΦ_le : (∑ i ∈ B₂, phiBin γ y i) ≤ ((n : ℝ) - 1) + M₂ * t := by
        rw [← sum_filter_add_sum_filter_not B₂ (fun i : Fin n ↦ 0 ≤ y i) (phiBin γ y)]
        change (∑ i ∈ Rpos, phiBin γ y i) + (∑ i ∈ Rneg, phiBin γ y i) ≤ ((n : ℝ) - 1) + M₂ * t
        have hRneg_le : (∑ i ∈ Rneg, phiBin γ y i) ≤ l := by
          calc
            (∑ i ∈ Rneg, phiBin γ y i) ≤ ∑ _i ∈ Rneg, (1 : ℝ) := sum_le_sum fun i hi ↦ by
              simp only [Rneg, mem_filter] at hi; simp only [phiBin_apply]
              exact Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonneg_of_nonpos hγ.le (not_le.mp hi.2).le)
            _ = l := by simp [l]
        have hRpos_le : (∑ i ∈ Rpos, phiBin γ y i) ≤ (Rpos.card : ℝ) + M₂ * t := by
          calc
            (∑ i ∈ Rpos, phiBin γ y i) ≤ ∑ i ∈ Rpos, (1 + (y i / u) * t) :=
              sum_le_sum fun i hi ↦ exp_mul_le_one_add_div_mul_exp hu_pos
                (mem_filter.mp hi).2 (hy_anti (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
            _ = (Rpos.card : ℝ) + M₂ * t := by
                rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_mul, ← sum_div]
        linarith only [hRpos_le, hRneg_le, hR_cards]
      have hsum_Rneg : (1 + M₂) * u ≤ ∑ i ∈ Rneg, (-y i) := by
        have huniv_split : (∑ i : Fin n, y i) = y i₀ + ∑ i ∈ B₂, y i := by
          have h := (sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
            (fun i : Fin n ↦ (i : ℕ) < 1) y).symm
          have hB₁_val : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 1) = B₁ := rfl
          rw [hB₁_val, hB_not, hB₁_eq, sum_singleton] at h; exact h
        have hB₂_split : (∑ i ∈ B₂, y i) = (∑ i ∈ Rpos, y i) + ∑ i ∈ Rneg, y i :=
          (sum_filter_add_sum_filter_not B₂ (fun i : Fin n ↦ 0 ≤ y i) y).symm
        have hRpos_eq : (∑ i ∈ Rpos, y i) = M₂ * u := (div_mul_cancel₀ _ hu_pos.ne').symm
        rw [sum_neg_distrib]
        dsimp only [u] at hRpos_eq ⊢
        linarith only [hy_sum, huniv_split, hB₂_split, hRpos_eq]
      set r : ℝ := (1 + M₂) / l
      have hBΨ_ge : l * t ^ r ≤ ∑ i ∈ B₂, psiBin γ y i := by
        have hj := card_mul_rpow_exp_le_sum_exp hRneg_ne hγ.le hu_pos.le hsum_Rneg
        refine hj.trans ?_
        have hrew : (∑ i ∈ Rneg, Real.exp (γ * -y i)) = ∑ i ∈ Rneg, psiBin γ y i :=
          sum_congr rfl fun i _ ↦ by simp [psiBin_apply, neg_mul]
        rw [hrew]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ psiBin_nonneg γ y i
      have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hBΨ_nn : 0 ≤ ∑ i ∈ B₂, psiBin γ y i := sum_nonneg fun i _ ↦ psiBin_nonneg γ y i
      rw [hΦ0_eq]
      rcases le_or_gt ((5 / 4) * M₂) ((n : ℝ) - 5 / 4) with hcoeff | hcoeff
      · have ht_term : (-(n : ℝ) + 5 / 4 + (5 / 4) * M₂) * t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hcoeff]) (by linarith only [ht1])
        have hBΦ_sub := mul_le_mul_of_nonneg_left hBΦ_le (by norm_num : (0 : ℝ) ≤ 5 / 4)
        have hBΨ_neg : -(3 / 4) * ∑ i ∈ B₂, psiBin γ y i ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by norm_num) hBΨ_nn
        have hrew : (-((n : ℝ) - 1) * t + ((n : ℝ) - 1 + M₂ * t) +
            (((n : ℝ) - 1) * psiBin γ y i₀ - ∑ i ∈ B₂, psiBin γ y i)) +
            (1 / 4) * (t + ((n : ℝ) - 1 + M₂ * t) + psiBin γ y i₀ +
              ∑ i ∈ B₂, psiBin γ y i) =
            ((n : ℝ) - 3 / 4) * psiBin γ y i₀ + (-(n : ℝ) + 5 / 4 + (5 / 4) * M₂) * t +
              (5 / 4) * ((n : ℝ) - 1) - (3 / 4) * ∑ i ∈ B₂, psiBin γ y i := by ring
        linarith only [hBΦ_sub, hΨ0_part, ht_term, hBΨ_neg, hrew, hn2_real]
      · have h1M₂_gt : (4 / 5) * (n : ℝ) < 1 + M₂ := by linarith only [hcoeff]
        have hl_lt : l < (1 / 5) * (n : ℝ) := by linarith only [hM₂_le, h1M₂_gt]
        have hr2 : 2 ≤ r := by
          have : 4 < r := by dsimp only [r]; rw [lt_div_iff₀ hl_pos]; linarith only [hl_lt, h1M₂_gt]
          linarith only [this]
        have hcomb : (5 / 4) * M₂ * t - (3 / 4) * (l * t ^ r) ≤ (9 / 2) * (n : ℝ) := by
          have hrl : r * l = 1 + M₂ := div_mul_cancel₀ _ hl_pos.ne'
          exact young_drift_cancel hl_pos.le zero_le_one ht1 hr2 hM₂_nn
            (by norm_num) (by norm_num) (by linarith only [hrl])
            (by linarith only [hrl, hM₂_le, hl_pos])
        have hΦ0_part : 0 ≤ ((n : ℝ) - 5 / 4) * t :=
          mul_nonneg (by linarith only [hn2_real]) (by linarith only [ht1])
        have hBΨ_part : (3 / 4) * (l * t ^ r) ≤ (3 / 4) * ∑ i ∈ B₂, psiBin γ y i :=
          mul_le_mul_of_nonneg_left hBΨ_ge (by norm_num)
        have hrew : (-((n : ℝ) - 1) * t + ((n : ℝ) - 1 + M₂ * t) +
            (((n : ℝ) - 1) * psiBin γ y i₀ - ∑ i ∈ B₂, psiBin γ y i)) +
            (1 / 4) * (t + ((n : ℝ) - 1 + M₂ * t) + psiBin γ y i₀ +
              ∑ i ∈ B₂, psiBin γ y i) =
            ((n : ℝ) - 3 / 4) * psiBin γ y i₀ + (5 / 4) * ((n : ℝ) - 1) -
              ((n : ℝ) - 5 / 4) * t + (5 / 4) * M₂ * t - (3 / 4) * ∑ i ∈ B₂, psiBin γ y i := by ring
        have h_rhs :
            (-((n : ℝ) - 1) * t + ((n : ℝ) - 1 + M₂ * t) +
              (((n : ℝ) - 1) * psiBin γ y i₀ - ∑ i ∈ B₂, psiBin γ y i)) +
              (1 / 4) * (t + ((n : ℝ) - 1 + M₂ * t) + psiBin γ y i₀ +
                ∑ i ∈ B₂, psiBin γ y i) ≤ 7 * (n : ℝ) := by
          linarith only [hΨ0_part, hcomb, hΦ0_part, hBΨ_part, hn2_real, hrew]
        have hBΦ_sub := mul_le_mul_of_nonneg_left hBΦ_le (by norm_num : (0 : ℝ) ≤ 5 / 4)
        linarith only [hBΦ_sub, h_rhs]
  set X : ℝ := -((n - 1 : ℕ) : ℝ) * phiBin γ y i₀ + (∑ i ∈ B₂, phiBin γ y i) +
    (((n - 1 : ℕ) : ℝ) * psiBin γ y i₀ - ∑ i ∈ B₂, psiBin γ y i)
  have hX_nonpos : X ≤ 0 := by
    dsimp only [X]; rw [hB₁_eq, sum_singleton] at hXΦ_nonpos hXΨ_nonpos
    linarith only [hXΦ_nonpos, hXΨ_nonpos]
  have hηX : (η / (n : ℝ)) * X ≤ (ε * δ / (n : ℝ)) * X :=
    mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_right hη_ge hn_pos.le) hX_nonpos
  have hmul_bound := mul_le_mul_of_nonneg_left hsmall_bound (by positivity : 0 ≤ ε * δ / (n : ℝ))
  have h7 : 7 * δ * ε ≤ (8 / (1 - δ)) * ε := by
    have h1 : δ ≤ 1 / (1 - δ) := (le_div_iff₀ h1δ_pos).mpr (by nlinarith only [hδ0, hδ1])
    have h2 : 7 * δ ≤ 8 / (1 - δ) := by
      have h3 : 7 * δ ≤ 8 * δ := by linarith only [hδ0]
      have h4 : 8 * δ ≤ 8 * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h5 : (8 : ℝ) * (1 / (1 - δ)) = 8 / (1 - δ) := by ring
      linarith only [h3, h4, h5]
    exact mul_le_mul_of_nonneg_right h2 hε0.le
  have hrew1 : (ε * δ / (n : ℝ)) * (7 * (n : ℝ)) = 7 * δ * ε := by field_simp [hn0]
  have hrew2 : (ε * δ / (n : ℝ)) * (X + (1 / 4) * gammaPotential γ y) =
      (ε * δ / (n : ℝ)) * X + (ε * δ / (4 * (n : ℝ))) * gammaPotential γ y := by ring
  rw [hrew1, hrew2] at hmul_bound
  have hq_sum_X : (∑ i : Fin n, (q i - 1 / (n : ℝ)) * phiBin γ y i) +
        (∑ i : Fin n, (1 / (n : ℝ) - q i) * psiBin γ y i) = (η / (n : ℝ)) * X := by
    rw [hqΦ_eq, hqΨ_eq]; dsimp only [X]; rw [hB₁_eq, sum_singleton, sum_singleton]; ring
  linarith only [hp_to_q, hq_sum_X, hηX, hmul_bound, h7]

private lemma linear_drift_core {n : ℕ} (hn : 1 ≤ n) {y p : Fin n → ℝ} {δ ε γ : ℝ}
    (hy : IsSortedNormalized y) (hp : IsProbVec p) (hC1 : SatisfiesC1 p δ ε) (hγ : 0 < γ) :
    (∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
      (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) ≤
      -(ε * δ / (4 * (n : ℝ))) * gammaPotential γ y + (8 / (1 - δ)) * ε := by
  rcases (isSortedNormalized_iff y).mp hy with ⟨hy_anti, hy_sum⟩
  rcases (satisfiesC1_iff p δ ε).mp hC1 with ⟨hδ0, hδ1, hε0, _hε1, _hC1_lo, _hC1_hi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hy0 : y 0 = 0 := by simpa using hy_sum
    have hp0 : p 0 = 1 := by simpa using (isProbVec_iff p |>.mp hp).2
    simp only [Fin.sum_univ_one, hy0, hp0, Nat.cast_one, div_one, sub_self, zero_mul, add_zero,
      gammaPotential_apply, mul_zero, Real.exp_zero]
    have h8 : 1 ≤ 8 / (1 - δ) := (one_le_div h1δ_pos).mpr (by linarith only [hδ0, hδ1])
    nlinarith only [hδ0, hδ1, hε0, h8]
  · set m₀ : ℕ := ⌊δ * (n : ℝ)⌋₊ with hm₀_def
    have hanti_Φ : Antitone (phiBin γ y) := antitone_phiBin hγ.le hy_anti
    have hanti_neg_Ψ : Antitone (fun i ↦ -psiBin γ y i) := fun i j hij ↦
      neg_le_neg (monotone_psiBin hγ.le hy_anti hij)
    rcases Nat.eq_zero_or_pos m₀ with hm0 | hm1
    · have hδn_lt1 : δ * (n : ℝ) < 1 := by
        by_contra hge; push Not at hge
        have : 1 ≤ m₀ := (Nat.one_le_floor_iff _).mpr hge; omega
      exact linear_drift_smallN hn2 hδ0 hδ1 hε0 hγ hy_anti hy_sum hp hC1 hδn_lt1
    · have hm₀_lt : m₀ < n := by
        rw [hm₀_def]; exact (Nat.floor_lt (by positivity)).mpr (by nlinarith only [hδ1, hn_pos])
      have hmaj := majorizes_stepVec_of_satisfiesC1 hp hC1 hm₀_def hm1 hm₀_lt
      set ρ : ℝ := (m₀ : ℝ) / ((n - m₀ : ℕ) : ℝ)
      set q : Fin n → ℝ := fun i ↦
        if (i : ℕ) < m₀ then (1 - ε) / (n : ℝ) else (1 + ε * ρ) / (n : ℝ)
      have hΦ_maj := vecInner_le_of_majorizes hmaj hanti_Φ
      have hΨ_maj := vecInner_le_of_majorizes hmaj hanti_neg_Ψ
      simp only [vecInner_apply, mul_neg, sum_neg_distrib, neg_le_neg_iff] at hΦ_maj hΨ_maj
      have hp_to_q :
          (∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
            (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) ≤
            (∑ i : Fin n, (q i - 1 / (n : ℝ)) * phiBin γ y i) +
              (∑ i : Fin n, (1 / (n : ℝ) - q i) * psiBin γ y i) := by
        simp only [sub_mul, sum_sub_distrib] at hΦ_maj hΨ_maj ⊢; linarith only [hΦ_maj, hΨ_maj]
      let B₁ := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m₀)
      let B₂ := Finset.univ.filter (fun i : Fin n ↦ m₀ ≤ (i : ℕ))
      have hB_not : Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m₀) = B₂ := by
        ext i; simp [B₂]
      have hqΦ_eq : (∑ i : Fin n, (q i - 1 / (n : ℝ)) * phiBin γ y i) =
          (ε / (n : ℝ)) * (-(∑ i ∈ B₁, phiBin γ y i) + ρ * ∑ i ∈ B₂, phiBin γ y i) := by
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m₀)
          (fun i ↦ (q i - 1 / (n : ℝ)) * phiBin γ y i), hB_not]
        have h1 : (∑ i ∈ B₁, (q i - 1 / (n : ℝ)) * phiBin γ y i) =
            (-(ε / (n : ℝ))) * ∑ i ∈ B₁, phiBin γ y i := by
          rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
          simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [q, hi, ↓reduceIte]; ring
        have h2 : (∑ i ∈ B₂, (q i - 1 / (n : ℝ)) * phiBin γ y i) =
            (ε * ρ / (n : ℝ)) * ∑ i ∈ B₂, phiBin γ y i := by
          rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
          simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hnot : ¬ (i : ℕ) < m₀ := by omega
          simp only [q, hnot, ↓reduceIte]; ring
        change (∑ i ∈ B₁, _) + (∑ i ∈ B₂, _) = _; rw [h1, h2]; ring
      have hqΨ_eq : (∑ i : Fin n, (1 / (n : ℝ) - q i) * psiBin γ y i) =
          (ε / (n : ℝ)) * ((∑ i ∈ B₁, psiBin γ y i) - ρ * ∑ i ∈ B₂, psiBin γ y i) := by
        rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m₀)
          (fun i ↦ (1 / (n : ℝ) - q i) * psiBin γ y i), hB_not]
        have h1 : (∑ i ∈ B₁, (1 / (n : ℝ) - q i) * psiBin γ y i) =
            (ε / (n : ℝ)) * ∑ i ∈ B₁, psiBin γ y i := by
          rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
          simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [q, hi, ↓reduceIte]; ring
        have h2 : (∑ i ∈ B₂, (1 / (n : ℝ) - q i) * psiBin γ y i) =
            (-(ε * ρ / (n : ℝ))) * ∑ i ∈ B₂, psiBin γ y i := by
          rw [mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
          simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hnot : ¬ (i : ℕ) < m₀ := by omega
          simp only [q, hnot, ↓reduceIte]; ring
        change (∑ i ∈ B₁, _) + (∑ i ∈ B₂, _) = _; rw [h1, h2]; ring
      have hnm₀_pos : (0 : ℝ) < ((n - m₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hρ_gt : δ / 2 < ρ := by
        dsimp only [ρ]; rw [lt_div_iff₀ hnm₀_pos]
        have hlt1 : δ * (n : ℝ) < (m₀ : ℝ) + 1 := by rw [hm₀_def]; exact Nat.lt_floor_add_one _
        have hm₀_ge1 : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm1
        have hnm₀_le : ((n - m₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          rw [Nat.cast_sub hm₀_lt.le]; linarith only [hm₀_ge1]
        nlinarith only [hlt1, hm₀_ge1, hnm₀_le, hδ0]
      have hρ_le : ρ ≤ δ / (1 - δ) := by
        dsimp only [ρ]; rw [div_le_div_iff₀ hnm₀_pos h1δ_pos, Nat.cast_sub hm₀_lt.le]
        have hm₀_le : (m₀ : ℝ) ≤ δ * (n : ℝ) := by rw [hm₀_def]; exact Nat.floor_le (by positivity)
        nlinarith only [hm₀_le, hδ0, hδ1]
      have hcore := split_drift_bound_of_pos_m hδ0 hδ1 hγ hy_anti hy_sum hm1 hm₀_lt hρ_gt hρ_le
      have hΓ_split : gammaPotential γ y =
          (∑ i ∈ B₁, phiBin γ y i) + (∑ i ∈ B₂, phiBin γ y i) +
            (∑ i ∈ B₁, psiBin γ y i) + ∑ i ∈ B₂, psiBin γ y i := by
        rw [gammaPotential_eq_add, phiPotential_eq_sum_phiBin, psiPotential_eq_sum_psiBin,
          ← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m₀) (phiBin γ y),
          ← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m₀) (psiBin γ y),
          hB_not]
        change ((∑ i ∈ B₁, phiBin γ y i) + ∑ i ∈ B₂, phiBin γ y i) +
          ((∑ i ∈ B₁, psiBin γ y i) + ∑ i ∈ B₂, psiBin γ y i) = _; ring
      have hmul := mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ ε / (n : ℝ))
      have hrew_rhs : (ε / (n : ℝ)) * ((8 / (1 - δ)) * (n : ℝ)) = (8 / (1 - δ)) * ε := by
        field_simp [hn0]
      have hrew_lhs :
          (ε / (n : ℝ)) *
            (-(1 - δ / 4) * (∑ i ∈ B₁, phiBin γ y i) +
              (ρ + δ / 4) * (∑ i ∈ B₂, phiBin γ y i) +
              (1 + δ / 4) * (∑ i ∈ B₁, psiBin γ y i) -
              (ρ - δ / 4) * (∑ i ∈ B₂, psiBin γ y i)) =
          (∑ i : Fin n, (q i - 1 / (n : ℝ)) * phiBin γ y i) +
            (∑ i : Fin n, (1 / (n : ℝ) - q i) * psiBin γ y i) +
            (ε * δ / (4 * (n : ℝ))) * gammaPotential γ y := by
        rw [hqΦ_eq, hqΨ_eq, hΓ_split]; dsimp only [ρ]; ring
      change (ε / (n : ℝ)) * _ ≤ _ at hmul
      rw [hrew_lhs, hrew_rhs] at hmul; linarith only [hp_to_q, hmul]

/-- **Sharp half-constant deterministic drift inequality for the hyperbolic cosine potential**:
under Condition `C₁` with `δ, ε ∈ (0, 1)` and `0 < γ ≤ ε * δ / (8 * K)`, the combined one-step
upper bound for `Φ` and `Ψ` is at most
`-Γ(y) * R * (γ * ε * δ / (8 * n)) + R * (8 / (1 - δ)) * γ * ε` (whose additive term is half of
`R * hyperbolic_cosine_drift_const δ * γ * ε`). -/
theorem hyperbolic_cosine_half_deterministic_drift {n : ℕ} (hn : 1 ≤ n) {y p : Fin n → ℝ}
    {δ ε γ K R : ℝ}
    (hy : IsSortedNormalized y) (hp : IsProbVec p) (hC1 : SatisfiesC1 p δ ε)
    (hγ : 0 < γ) (hK : 0 < K) (hγK : γ ≤ ε * δ / (8 * K)) (hR : 0 < R) :
    (∑ i : Fin n, phiBin γ y i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) +
      (∑ i : Fin n, psiBin γ y i * ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ≤
      -gammaPotential γ y * R * (γ * ε * δ / (8 * (n : ℝ))) +
        R * (8 / (1 - δ)) * γ * ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlin := linear_drift_core hn hy hp hC1 hγ
  have hKγ : K * γ ≤ ε * δ / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * K)).mp hγK; linarith
  have hquad : (K * γ / (n : ℝ)) * gammaPotential γ y ≤
      (ε * δ / (8 * (n : ℝ))) * gammaPotential γ y :=
    mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ hn_pos (by positivity)).mpr (by nlinarith))
      (gammaPotential_nonneg γ y)
  have hcomb :
      (∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
        (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) +
        (K * γ / (n : ℝ)) * gammaPotential γ y ≤
        -(ε * δ / (8 * (n : ℝ))) * gammaPotential γ y + (8 / (1 - δ)) * ε := by
    have h48 : -(ε * δ / (4 * (n : ℝ))) * gammaPotential γ y +
        (ε * δ / (8 * (n : ℝ))) * gammaPotential γ y =
      -(ε * δ / (8 * (n : ℝ))) * gammaPotential γ y := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ R * γ)
  have hL :
      (∑ i : Fin n, phiBin γ y i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) +
        (∑ i : Fin n, psiBin γ y i *
          ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
      (R * γ) *
        ((∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
          (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) +
          (K * γ / (n : ℝ)) * gammaPotential γ y) := by
    have hs1 : (∑ i : Fin n,
          phiBin γ y i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
        (R * γ) * (∑ i : Fin n, (p i - 1 / (n : ℝ)) * phiBin γ y i) +
          (R * γ) * ((K * γ / (n : ℝ)) * ∑ i : Fin n, phiBin γ y i) := by
      have hterm : (∑ i : Fin n,
            phiBin γ y i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
          ∑ i : Fin n, ((R * γ) * ((p i - 1 / (n : ℝ)) * phiBin γ y i) +
            (R * γ) * ((K * γ / (n : ℝ)) * phiBin γ y i)) := sum_congr rfl fun i _ ↦ by ring
      rw [hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have hs2 : (∑ i : Fin n,
          psiBin γ y i * ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
        (R * γ) * (∑ i : Fin n, (1 / (n : ℝ) - p i) * psiBin γ y i) +
          (R * γ) * ((K * γ / (n : ℝ)) * ∑ i : Fin n, psiBin γ y i) := by
      have hterm : (∑ i : Fin n,
            psiBin γ y i * ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) =
          ∑ i : Fin n, ((R * γ) * ((1 / (n : ℝ) - p i) * psiBin γ y i) +
            (R * γ) * ((K * γ / (n : ℝ)) * psiBin γ y i)) := sum_congr rfl fun i _ ↦ by ring
      rw [hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    rw [hs1, hs2, gammaPotential_eq_add, phiPotential_eq_sum_phiBin, psiPotential_eq_sum_psiBin]
    ring
  rw [hL]; refine hmul.trans_eq ?_; ring

/-- **Deterministic drift inequality for the hyperbolic cosine potential**
(algebraic core of Theorem 3.3, `\label{thm:hyperbolic_cosine_expectation}`, lines 458–469):
for any sorted normalized load vector `y : Fin n → ℝ`, any probability vector `p : Fin n → ℝ`
satisfying Condition `C₁` with parameters `δ, ε ∈ (0, 1)`, and any `γ, K, R > 0` with
`γ ≤ ε * δ / (8 * K)`, the combined one-step upper bound for `Φ` and `Ψ` is at most
`-Γ(y) * R * (γ * ε * δ / (8 * n)) + R * c(δ) * γ * ε` with
`c(δ) = hyperbolic_cosine_drift_const δ = 16 / (1 - δ)`. -/
theorem hyperbolic_cosine_deterministic_drift {n : ℕ} (hn : 1 ≤ n) {y p : Fin n → ℝ}
    {δ ε γ K R : ℝ}
    (hy : IsSortedNormalized y) (hp : IsProbVec p) (hC1 : SatisfiesC1 p δ ε)
    (hγ : 0 < γ) (hK : 0 < K) (hγK : γ ≤ ε * δ / (8 * K)) (hR : 0 < R) :
    (∑ i : Fin n, phiBin γ y i * ((p i - 1 / (n : ℝ)) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) +
      (∑ i : Fin n, psiBin γ y i * ((1 / (n : ℝ) - p i) * R * γ + K * R * (γ ^ 2 / (n : ℝ)))) ≤
      -gammaPotential γ y * R * (γ * ε * δ / (8 * (n : ℝ))) +
        R * hyperbolic_cosine_drift_const δ * γ * ε := by
  rcases (satisfiesC1_iff p δ ε).mp hC1 with ⟨_hδ0, hδ1, hε0, _hε1, _, _⟩
  refine (hyperbolic_cosine_half_deterministic_drift hn hy hp hC1 hγ hK hγK hR).trans ?_
  rw [hyperbolic_cosine_drift_const_apply]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hmul : R * (8 / (1 - δ)) * γ * ε ≤ R * (16 / (1 - δ)) * γ * ε := by
    have hRγε : 0 ≤ R * γ * ε := by positivity
    have h16 : 8 / (1 - δ) ≤ 16 / (1 - δ) :=
      div_le_div_of_nonneg_right (by norm_num) h1δ.le
    nlinarith only [hRγε, h16]
  linarith only [hmul]

end Papers.arxiv_2302_04399
