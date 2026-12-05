module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.UnivariateHahn

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

/-!
# Krawtchouk and Meixner Scaling Limits of Single-Variable Hahn Polynomials

This module formalizes single-variable Krawtchouk (`sasakiKrawtchoukPoly`) and Meixner
(`sasakiMeixnerPoly`) polynomials, their `₂F₁` hypergeometric representations, degree bounds,
`b → +∞` scaling limits from `hahnPoly`, and difference equations from Secs. 5–6 of
`arXiv:2305.09170v3` under standard Lean axioms.

## Main declarations

* `sasakiKrawtchoukPoly`, `sasakiKrawtchoukPoly_def`, `sasakiKrawtchoukPoly_zero`,
  `eval_sasakiKrawtchoukPoly`, `eval_zero_sasakiKrawtchoukPoly`,
  `eval_sasakiKrawtchoukPoly_eq_terminatingGeneralized`,
  `eval_sasakiKrawtchoukPoly_eq_ordinaryHypergeometric`, `degree_sasakiKrawtchoukPoly_le`,
  `natDegree_sasakiKrawtchoukPoly_le`, `coeff_sasakiKrawtchoukPoly_self`,
  `natDegree_sasakiKrawtchoukPoly`, `sasakiKrawtchoukPoly_ne_zero`,
  `tendsto_eval_hahnPoly_sasakiKrawtchoukPoly`, `sasakiKrawtchoukPoly_diffEq_param`,
  `sasakiKrawtchoukPoly_diffEq`.
* `sasakiMeixnerPoly`, `sasakiMeixnerPoly_def`, `sasakiMeixnerPoly_zero`,
  `eval_sasakiMeixnerPoly`, `eval_zero_sasakiMeixnerPoly`,
  `eval_sasakiMeixnerPoly_eq_terminatingGeneralized`,
  `eval_sasakiMeixnerPoly_eq_ordinaryHypergeometric`, `degree_sasakiMeixnerPoly_le`,
  `natDegree_sasakiMeixnerPoly_le`, `coeff_sasakiMeixnerPoly_self`,
  `natDegree_sasakiMeixnerPoly`, `sasakiMeixnerPoly_ne_zero`,
  `tendsto_eval_hahnPoly_sasakiMeixnerPoly`, `sasakiMeixnerPoly_diffEq_param`,
  `sasakiMeixnerPoly_diffEq`.

## Source correspondence

* `arXiv:2305.09170v3`, Sec. 5: `sasakiKrawtchoukPoly`,
  `tendsto_eval_hahnPoly_sasakiKrawtchoukPoly`, `sasakiKrawtchoukPoly_diffEq`.
* `arXiv:2305.09170v3`, Sec. 6: `sasakiMeixnerPoly`,
  `tendsto_eval_hahnPoly_sasakiMeixnerPoly`, `sasakiMeixnerPoly_diffEq`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open Polynomial Filter Finset
open scoped Nat Topology

section Helpers

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x := map_sum (evalRingHom x) p s

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (m : ℕ) :
    (∑ k ∈ s, p k).coeff m = ∑ k ∈ s, (p k).coeff m := map_sum (lcoeff ℝ m) p s

private lemma tendsto_sum_range (n : ℕ) {f : ℕ → ℝ → ℝ} {l : ℕ → ℝ}
    (hf : ∀ k ∈ range n, Tendsto (f k) atTop (nhds (l k))) :
    Tendsto (fun b ↦ ∑ k ∈ range n, f k b) atTop (nhds (∑ k ∈ range n, l k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [sum_range_succ]
    exact (ih fun k hk ↦ hf k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))).add
      (hf n (mem_range.mpr (Nat.lt_succ_self n)))

private lemma tendsto_affine_inv (α β : ℝ) :
    Tendsto (fun b : ℝ ↦ α * b⁻¹ + β) atTop (nhds β) := by
  simpa only [mul_zero, zero_add] using
    (Tendsto.mul (tendsto_const_nhds (x := α)) tendsto_inv_atTop_zero).add
      (tendsto_const_nhds (x := β))

private lemma natDegree_ascPochhammer_comp_neg_X (k : ℕ) :
    ((ascPochhammer ℝ k).comp (-X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_neg_X (k : ℕ) :
    ((ascPochhammer ℝ k).comp (-X)).leadingCoeff = (-1 : ℝ) ^ k := by
  rw [leadingCoeff_comp (by simp), (monic_ascPochhammer ℝ k).leadingCoeff, one_mul,
    ascPochhammer_natDegree, leadingCoeff_neg, leadingCoeff_X]

private lemma degree_ascPochhammer_comp_neg_X (k : ℕ) :
    ((ascPochhammer ℝ k).comp (-X)).degree = k := by
  have hne : (ascPochhammer ℝ k).comp (-X) ≠ 0 := fun h0 ↦ by
    have hlc := leadingCoeff_ascPochhammer_comp_neg_X k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0) hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_neg_X]

private lemma degree_sum_C_mul_ascPochhammer_comp_neg_X_le (c : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer ℝ k).comp (-X)).degree ≤ m := by
  refine (degree_sum_le (range (m + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkm : (k : WithBot ℕ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le (degree_ascPochhammer_comp_neg_X k).le).trans (by simpa using hkm))

private lemma coeff_sum_C_mul_ascPochhammer_comp_neg_X_self (c : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer ℝ k).comp (-X)).coeff m =
      c m * (-1 : ℝ) ^ m := by
  have hself : ((ascPochhammer ℝ m).comp (-X)).coeff m = (-1 : ℝ) ^ m := by
    rw [← leadingCoeff_ascPochhammer_comp_neg_X, ← coeff_natDegree,
      natDegree_ascPochhammer_comp_neg_X]
  rw [poly_coeff_sum, sum_eq_single m]
  · rw [coeff_C_mul, hself]
  · intro k hk hkm
    have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkm
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_ascPochhammer_comp_neg_X]; exact hlt), mul_zero]
  · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm

private lemma eval_zero_sum_C_mul_ascPochhammer_comp_neg_X (c : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range (m + 1), C (c k) * (ascPochhammer ℝ k).comp (-X)).eval 0 = c 0 := by
  rw [poly_eval_sum, sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [ascPochhammer_ne_zero_eval_zero (S := ℝ) hk0]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos m)) h0

private lemma ascPochhammer_eval_neg_natCast_self (m : ℕ) :
    (ascPochhammer ℝ m).eval (-(m : ℝ)) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer ℝ (m : ℝ) m,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

private lemma cancel_neg_natCast_factorial (u d : ℝ) (m : ℕ) :
    ((ascPochhammer ℝ m).eval (-(m : ℝ)) * u / (d * (m.factorial : ℝ))) * (-1 : ℝ) ^ m = u / d := by
  rw [ascPochhammer_eval_neg_natCast_self]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; simp
  calc
    ((-1 : ℝ) ^ m * (m.factorial : ℝ) * u / (d * (m.factorial : ℝ))) * (-1 : ℝ) ^ m
        = (((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * u * (m.factorial : ℝ)) / (d * (m.factorial : ℝ)) := by
          ring
    _ = u / d := by rw [hsign, one_mul, mul_div_mul_right _ _ hfac]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {m N : ℕ} (hm : m ≤ N) :
    (ascPochhammer ℝ m).eval (-(N : ℝ)) ≠ 0 := fun h0 ↦ by
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨j, hjm, hj⟩
  have h2 : N = j := Nat.cast_injective (by linarith : (N : ℝ) = (j : ℝ))
  omega

private lemma tendsto_ascPochhammer_div_ascPochhammer (α γ δ : ℝ) (hγ : γ ≠ 0) (k : ℕ) :
    Tendsto
      (fun b : ℝ ↦ (ascPochhammer ℝ k).eval (α * b + δ) / (ascPochhammer ℝ k).eval (γ * b))
      atTop (nhds ((α / γ) ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        Tendsto (fun b : ℝ ↦ (α * b + δ + (k : ℝ)) / (γ * b + (k : ℝ))) atTop (nhds (α / γ)) := by
      refine ((tendsto_affine_inv (δ + (k : ℝ)) α).div (tendsto_affine_inv (k : ℝ) γ) hγ).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      have hb0 : b ≠ 0 := hb.ne'
      change ((δ + (k : ℝ)) * b⁻¹ + α) / ((k : ℝ) * b⁻¹ + γ) =
        (α * b + δ + (k : ℝ)) / (γ * b + (k : ℝ))
      field_simp [hb0]; ring
    have hmul := ih.mul hstep
    rw [← pow_succ] at hmul
    exact hmul.congr fun b ↦ by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]

private lemma eventually_ascPochhammer_eval_mul_ne_zero (γ : ℝ) (hγ : γ ≠ 0) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, (ascPochhammer ℝ m).eval (γ * b) ≠ 0 := by
  filter_upwards [eventually_gt_atTop ((m : ℝ) / |γ|)] with b hb h0
  rw [ascPochhammer_eval_eq_zero_iff] at h0
  rcases h0 with ⟨j, hjm, hj⟩
  have hbpos : 0 < b := lt_of_le_of_lt (by positivity) hb
  have habs : |γ| * b = (j : ℝ) := by
    calc
      |γ| * b = |γ * b| := by rw [abs_mul, abs_of_pos hbpos]
      _ = |-(j : ℝ)| := by rw [show γ * b = -(j : ℝ) by linarith]
      _ = (j : ℝ) := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
  have hgt : (m : ℝ) < b * |γ| := (div_lt_iff₀ (abs_pos.mpr hγ)).mp hb
  have hjm' : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hjm
  linarith

end Helpers

/-! ### 1. Single-Variable Krawtchouk Polynomials and Scaling Limit -/

/-- The single-variable Krawtchouk polynomial `K_m(X; p, N) ∈ ℝ[X]` given by
`∑ k ∈ range (m + 1), ((-m)_k / ((-N)_k k!)) p⁻¹ ^ k (-X)_k`. -/
noncomputable def sasakiKrawtchoukPoly (p N : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ k ∈ range (m + 1),
    C (((ascPochhammer ℝ k).eval (-(m : ℝ)) /
      ((ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ))) * p⁻¹ ^ k) *
      (ascPochhammer ℝ k).comp (-X)

/-- Definitional expansion of `sasakiKrawtchoukPoly`. -/
theorem sasakiKrawtchoukPoly_def (p N : ℝ) (m : ℕ) :
    sasakiKrawtchoukPoly p N m =
      ∑ k ∈ range (m + 1),
        C (((ascPochhammer ℝ k).eval (-(m : ℝ)) /
          ((ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ))) * p⁻¹ ^ k) *
          (ascPochhammer ℝ k).comp (-X) := rfl

/-- The degree-`0` Krawtchouk polynomial is identically `1`. -/
@[simp, grind =] theorem sasakiKrawtchoukPoly_zero (p N : ℝ) :
    sasakiKrawtchoukPoly p N 0 = 1 := by simp [sasakiKrawtchoukPoly_def]

/-- Pointwise evaluation of `sasakiKrawtchoukPoly p N m` at `x : ℝ`. -/
theorem eval_sasakiKrawtchoukPoly (p N x : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).eval x =
      ∑ k ∈ range (m + 1),
        (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (-x)) /
          ((ascPochhammer ℝ k).eval (-N) * (k.factorial : ℝ))) * p⁻¹ ^ k := by
  rw [sasakiKrawtchoukPoly_def, poly_eval_sum]
  exact sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X]; ring

/-- Every Krawtchouk polynomial takes the value `1` at `x = 0`. -/
@[simp, grind =] theorem eval_zero_sasakiKrawtchoukPoly (p N : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).eval 0 = 1 := by
  rw [sasakiKrawtchoukPoly_def, eval_zero_sum_C_mul_ascPochhammer_comp_neg_X]; simp

/-- Representation of `(sasakiKrawtchoukPoly p N m).eval x` as the terminating `₂F₁` sum. -/
theorem eval_sasakiKrawtchoukPoly_eq_terminatingGeneralized (p N x : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).eval x =
      Hypergeometric.terminatingGeneralized m ![-(m : ℝ), -x] ![-N] p⁻¹ := by
  rw [eval_sasakiKrawtchoukPoly, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Representation of `(sasakiKrawtchoukPoly p N m).eval x` as Gauss's hypergeometric function
`₂F₁(-m, -x; -N; p⁻¹)`. -/
theorem eval_sasakiKrawtchoukPoly_eq_ordinaryHypergeometric (p N x : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).eval x = ordinaryHypergeometric (-(m : ℝ)) (-x) (-N) p⁻¹ := by
  rw [eval_sasakiKrawtchoukPoly_eq_terminatingGeneralized,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![-N] p⁻¹ rfl,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]

/-- Degree upper bound `(sasakiKrawtchoukPoly p N m).degree ≤ m`. -/
theorem degree_sasakiKrawtchoukPoly_le (p N : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).degree ≤ m :=
  degree_sum_C_mul_ascPochhammer_comp_neg_X_le _ m

/-- Natural-degree upper bound `(sasakiKrawtchoukPoly p N m).natDegree ≤ m`. -/
theorem natDegree_sasakiKrawtchoukPoly_le (p N : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).natDegree ≤ m :=
  natDegree_le_of_degree_le (degree_sasakiKrawtchoukPoly_le p N m)

/-- Exact coefficient of `X ^ m` in `sasakiKrawtchoukPoly p N m`. -/
theorem coeff_sasakiKrawtchoukPoly_self (p N : ℝ) (m : ℕ) :
    (sasakiKrawtchoukPoly p N m).coeff m = p⁻¹ ^ m / (ascPochhammer ℝ m).eval (-N) := by
  rw [sasakiKrawtchoukPoly_def, coeff_sum_C_mul_ascPochhammer_comp_neg_X_self, div_mul_eq_mul_div]
  exact cancel_neg_natCast_factorial _ _ m

/-- For `p ≠ 0` and `m ≤ N`, `sasakiKrawtchoukPoly p N m` has exact degree `m`. -/
theorem natDegree_sasakiKrawtchoukPoly {p : ℝ} {N m : ℕ} (hp : p ≠ 0) (hm : m ≤ N) :
    (sasakiKrawtchoukPoly p (N : ℝ) m).natDegree = m := by
  apply le_antisymm (natDegree_sasakiKrawtchoukPoly_le p (N : ℝ) m)
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_sasakiKrawtchoukPoly_self]
  exact div_ne_zero (pow_ne_zero m (inv_ne_zero hp)) (ascPochhammer_eval_neg_natCast_ne_zero hm)

/-- Every Krawtchouk polynomial `sasakiKrawtchoukPoly p N m` is nonzero (since it evaluates to `1`
at `0`). -/
theorem sasakiKrawtchoukPoly_ne_zero (p N : ℝ) (m : ℕ) : sasakiKrawtchoukPoly p N m ≠ 0 :=
  fun h0 ↦ by
    have h1 := eval_zero_sasakiKrawtchoukPoly p N m
    rw [h0, eval_zero] at h1; norm_num at h1

/-- Scaling limit of the single-variable Hahn polynomial to the Krawtchouk polynomial as
`b → +∞` with `a ↦ aJ * b` and `b' ↦ (1 + aSum - aJ) * b` for `aJ ≠ 0`. -/
theorem tendsto_eval_hahnPoly_sasakiKrawtchoukPoly (aJ aSum N x : ℝ) (m : ℕ) (haJ : aJ ≠ 0) :
    Tendsto (fun b : ℝ ↦ (hahnPoly (aJ * b) ((1 + aSum - aJ) * b) N m).eval x) atTop
      (nhds ((sasakiKrawtchoukPoly (aJ / (1 + aSum)) N m).eval x)) := by
  simp_rw [eval_hahnPoly, eval_sasakiKrawtchoukPoly]
  refine tendsto_sum_range (m + 1) fun k _ ↦ ?_
  have hlim := tendsto_ascPochhammer_div_ascPochhammer (1 + aSum) aJ ((m : ℝ) - 1) haJ k
  rw [← inv_div] at hlim
  refine (tendsto_const_nhds.mul hlim).congr fun b ↦ ?_
  rw [show (1 + aSum) * b + ((m : ℝ) - 1) = (m : ℝ) + aJ * b + (1 + aSum - aJ) * b - 1 by ring]
  ring

/-- Canonical `(p, N)`-parametrized difference equation for `sasakiKrawtchoukPoly p N m`, valid
whenever `p ≠ 0` and `(-N)_m ≠ 0`. -/
theorem sasakiKrawtchoukPoly_diffEq_param (p N : ℝ) (m : ℕ) (hp : p ≠ 0)
    (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    (C N - X) * C p *
        (sasakiKrawtchoukPoly p N m - (sasakiKrawtchoukPoly p N m).comp (X + 1)) +
      X * C (1 - p) *
        (sasakiKrawtchoukPoly p N m - (sasakiKrawtchoukPoly p N m).comp (X - 1)) =
      C (m : ℝ) * sasakiKrawtchoukPoly p N m := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp]
  have h0 := tendsto_eval_hahnPoly_sasakiKrawtchoukPoly p 0 N x m hp
  have hp1 := tendsto_eval_hahnPoly_sasakiKrawtchoukPoly p 0 N (x + 1) m hp
  have hm1 := tendsto_eval_hahnPoly_sasakiKrawtchoukPoly p 0 N (x - 1) m hp
  simp only [add_zero, div_one] at h0 hp1 hm1
  have hc1 : Tendsto (fun b : ℝ ↦ (N - x) * (x * b⁻¹ + p)) atTop (nhds ((N - x) * p)) :=
    tendsto_const_nhds.mul (tendsto_affine_inv x p)
  have hc2 : Tendsto (fun b : ℝ ↦ x * ((N - x) * b⁻¹ + (1 - p))) atTop (nhds (x * (1 - p))) :=
    tendsto_const_nhds.mul (tendsto_affine_inv (N - x) (1 - p))
  have hlhs := (hc1.mul (h0.sub hp1)).add (hc2.mul (h0.sub hm1))
  have hcoeff : Tendsto (fun b : ℝ ↦ (m : ℝ) * (((m : ℝ) - 1) * b⁻¹ + 1)) atTop (nhds (m : ℝ)) := by
    simpa only [mul_one] using
      (tendsto_const_nhds (x := (m : ℝ))).mul (tendsto_affine_inv ((m : ℝ) - 1) 1)
  have hrhs := hcoeff.mul h0
  refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ascPochhammer_eval_mul_ne_zero p hp m] with b hb hpa
  have hb0 : b ≠ 0 := hb.ne'
  have hde := eval_univariateHahnDiffOp_hahnPoly (p * b) ((1 - p) * b) N x m hpa hN
  generalize hahnPoly (p * b) ((1 - p) * b) N m = H at hde ⊢
  change (m : ℝ) * (((m : ℝ) - 1) * b⁻¹ + 1) * H.eval x =
    (N - x) * (x * b⁻¹ + p) * (H.eval x - H.eval (x + 1)) +
      x * ((N - x) * b⁻¹ + (1 - p)) * (H.eval x - H.eval (x - 1))
  field_simp [hb0]; linear_combination -hde

/-- Single-variable Krawtchouk difference equation in the multivariate-limit parameterization
`p = aJ / (1 + aSum)` for `aJ ≠ 0`, `1 + aSum ≠ 0`, and `(-N)_m ≠ 0`. -/
theorem sasakiKrawtchoukPoly_diffEq (aJ aSum N : ℝ) (m : ℕ) (haJ : aJ ≠ 0)
    (haSum : 1 + aSum ≠ 0) (hN : (ascPochhammer ℝ m).eval (-N) ≠ 0) :
    let K := sasakiKrawtchoukPoly (aJ / (1 + aSum)) N m
    (C N - X) * C aJ * (K - K.comp (X + 1)) +
      X * C (1 + aSum - aJ) * (K - K.comp (X - 1)) =
        C ((m : ℝ) * (aSum + 1)) * K := by
  set K := sasakiKrawtchoukPoly (aJ / (1 + aSum)) N m
  have hp : aJ / (1 + aSum) ≠ 0 := div_ne_zero haJ haSum
  have hde : C (1 + aSum) *
      ((C N - X) * C (aJ / (1 + aSum)) * (K - K.comp (X + 1)) +
        X * C (1 - aJ / (1 + aSum)) * (K - K.comp (X - 1))) =
      C (1 + aSum) * (C (m : ℝ) * K) :=
    congrArg (C (1 + aSum) * ·)
      (sasakiKrawtchoukPoly_diffEq_param (aJ / (1 + aSum)) N m hp hN)
  have h1 : C (1 + aSum) * C (aJ / (1 + aSum)) = C aJ := by
    rw [← C_mul, mul_div_cancel₀ aJ haSum]
  have h2 : C (1 + aSum) * C (1 - aJ / (1 + aSum)) = C (1 + aSum - aJ) := by
    rw [← C_mul, mul_sub, mul_one, mul_div_cancel₀ aJ haSum]
  calc
    (C N - X) * C aJ * (K - K.comp (X + 1)) + X * C (1 + aSum - aJ) * (K - K.comp (X - 1))
        = C (1 + aSum) * ((C N - X) * C (aJ / (1 + aSum)) * (K - K.comp (X + 1)) +
            X * C (1 - aJ / (1 + aSum)) * (K - K.comp (X - 1))) := by rw [← h1, ← h2]; ring
    _ = C (1 + aSum) * (C (m : ℝ) * K) := hde
    _ = C ((m : ℝ) * (aSum + 1)) * K := by
        rw [← mul_assoc, ← C_mul, show (1 + aSum) * (m : ℝ) = (m : ℝ) * (aSum + 1) by ring]

/-! ### 2. Single-Variable Meixner Polynomials and Scaling Limit -/

/-- The single-variable Meixner polynomial `M_m(X; c, β) ∈ ℝ[X]` given by
`∑ k ∈ range (m + 1), ((-m)_k / ((β)_k k!)) (1 - c⁻¹) ^ k (-X)_k`. -/
noncomputable def sasakiMeixnerPoly (c β : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ k ∈ range (m + 1),
    C (((ascPochhammer ℝ k).eval (-(m : ℝ)) /
      ((ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) * (1 - c⁻¹) ^ k) *
      (ascPochhammer ℝ k).comp (-X)

/-- Definitional expansion of `sasakiMeixnerPoly`. -/
theorem sasakiMeixnerPoly_def (c β : ℝ) (m : ℕ) :
    sasakiMeixnerPoly c β m =
      ∑ k ∈ range (m + 1),
        C (((ascPochhammer ℝ k).eval (-(m : ℝ)) /
          ((ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) * (1 - c⁻¹) ^ k) *
          (ascPochhammer ℝ k).comp (-X) := rfl

/-- The degree-`0` Meixner polynomial is identically `1`. -/
@[simp, grind =] theorem sasakiMeixnerPoly_zero (c β : ℝ) : sasakiMeixnerPoly c β 0 = 1 := by
  simp [sasakiMeixnerPoly_def]

/-- Pointwise evaluation of `sasakiMeixnerPoly c β m` at `x : ℝ`. -/
theorem eval_sasakiMeixnerPoly (c β x : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).eval x =
      ∑ k ∈ range (m + 1),
        (((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ k).eval (-x)) /
          ((ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) * (1 - c⁻¹) ^ k := by
  rw [sasakiMeixnerPoly_def, poly_eval_sum]
  exact sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_comp, eval_neg, eval_X]; ring

/-- Every Meixner polynomial takes the value `1` at `x = 0`. -/
@[simp, grind =] theorem eval_zero_sasakiMeixnerPoly (c β : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).eval 0 = 1 := by
  rw [sasakiMeixnerPoly_def, eval_zero_sum_C_mul_ascPochhammer_comp_neg_X]; simp

/-- Representation of `(sasakiMeixnerPoly c β m).eval x` as the terminating `₂F₁` sum. -/
theorem eval_sasakiMeixnerPoly_eq_terminatingGeneralized (c β x : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).eval x =
      Hypergeometric.terminatingGeneralized m ![-(m : ℝ), -x] ![β] (1 - c⁻¹) := by
  rw [eval_sasakiMeixnerPoly, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Representation of `(sasakiMeixnerPoly c β m).eval x` as Gauss's hypergeometric function
`₂F₁(-m, -x; β; 1 - c⁻¹)`. -/
theorem eval_sasakiMeixnerPoly_eq_ordinaryHypergeometric (c β x : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).eval x = ordinaryHypergeometric (-(m : ℝ)) (-x) β (1 - c⁻¹) := by
  rw [eval_sasakiMeixnerPoly_eq_terminatingGeneralized,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) ![β] (1 - c⁻¹) rfl,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]

/-- Degree upper bound `(sasakiMeixnerPoly c β m).degree ≤ m`. -/
theorem degree_sasakiMeixnerPoly_le (c β : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).degree ≤ m :=
  degree_sum_C_mul_ascPochhammer_comp_neg_X_le _ m

/-- Natural-degree upper bound `(sasakiMeixnerPoly c β m).natDegree ≤ m`. -/
theorem natDegree_sasakiMeixnerPoly_le (c β : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).natDegree ≤ m :=
  natDegree_le_of_degree_le (degree_sasakiMeixnerPoly_le c β m)

/-- Exact coefficient of `X ^ m` in `sasakiMeixnerPoly c β m`. -/
theorem coeff_sasakiMeixnerPoly_self (c β : ℝ) (m : ℕ) :
    (sasakiMeixnerPoly c β m).coeff m = (1 - c⁻¹) ^ m / (ascPochhammer ℝ m).eval β := by
  rw [sasakiMeixnerPoly_def, coeff_sum_C_mul_ascPochhammer_comp_neg_X_self, div_mul_eq_mul_div]
  exact cancel_neg_natCast_factorial _ _ m

/-- For `c ≠ 0`, `c ≠ 1`, and `0 < β`, `sasakiMeixnerPoly c β m` has exact degree `m`. -/
theorem natDegree_sasakiMeixnerPoly {c β : ℝ} (m : ℕ) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hβ : 0 < β) :
    (sasakiMeixnerPoly c β m).natDegree = m := by
  apply le_antisymm (natDegree_sasakiMeixnerPoly_le c β m)
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_sasakiMeixnerPoly_self,
    show 1 - c⁻¹ = (c - 1) / c by rw [sub_div, div_self hc0, one_div]]
  exact div_ne_zero (pow_ne_zero m (div_ne_zero (sub_ne_zero.mpr hc1) hc0))
    (ascPochhammer_pos m β hβ).ne'

/-- Every Meixner polynomial `sasakiMeixnerPoly c β m` is nonzero (since it evaluates to `1` at
`0`). -/
theorem sasakiMeixnerPoly_ne_zero (c β : ℝ) (m : ℕ) : sasakiMeixnerPoly c β m ≠ 0 := fun h0 ↦ by
  have h1 := eval_zero_sasakiMeixnerPoly c β m
  rw [h0, eval_zero] at h1; norm_num at h1

/-- Scaling limit of the single-variable Hahn polynomial to the Meixner polynomial as
`b → +∞` with `N ↦ -β`, `a ↦ -aJ * b`, and `b' ↦ (1 - aSum) * b + aJ * b` for `aJ ≠ 0`. -/
theorem tendsto_eval_hahnPoly_sasakiMeixnerPoly (aJ aSum β x : ℝ) (m : ℕ) (haJ : aJ ≠ 0) :
    Tendsto (fun b : ℝ ↦ (hahnPoly (-aJ * b) ((1 - aSum) * b + aJ * b) (-β) m).eval x) atTop
      (nhds ((sasakiMeixnerPoly (aJ / (1 - aSum + aJ)) β m).eval x)) := by
  simp_rw [eval_hahnPoly, eval_sasakiMeixnerPoly]
  refine tendsto_sum_range (m + 1) fun k _ ↦ ?_
  have hlim := tendsto_ascPochhammer_div_ascPochhammer (1 - aSum) (-aJ) ((m : ℝ) - 1)
    (neg_ne_zero.mpr haJ) k
  have hrat : (1 - aSum) / (-aJ) = 1 - (aJ / (1 - aSum + aJ))⁻¹ := by
    rw [inv_div]; field_simp [haJ]; ring
  rw [hrat] at hlim
  refine (tendsto_const_nhds.mul hlim).congr fun b ↦ ?_
  rw [show (1 - aSum) * b + ((m : ℝ) - 1) =
    (m : ℝ) + (-aJ * b) + ((1 - aSum) * b + aJ * b) - 1 by ring, neg_neg]
  ring

/-- Canonical `(c, β)`-parametrized difference equation for `sasakiMeixnerPoly c β m`, valid
whenever `c ≠ 0` and `(β)_m ≠ 0`. -/
theorem sasakiMeixnerPoly_diffEq_param (c β : ℝ) (m : ℕ) (hc : c ≠ 0)
    (hβ : (ascPochhammer ℝ m).eval β ≠ 0) :
    (C β + X) * C c *
        (sasakiMeixnerPoly c β m - (sasakiMeixnerPoly c β m).comp (X + 1)) +
      X * (sasakiMeixnerPoly c β m - (sasakiMeixnerPoly c β m).comp (X - 1)) =
      C ((m : ℝ) * (1 - c)) * sasakiMeixnerPoly c β m := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp]
  have h0 := tendsto_eval_hahnPoly_sasakiMeixnerPoly c c β x m hc
  have hp1 := tendsto_eval_hahnPoly_sasakiMeixnerPoly c c β (x + 1) m hc
  have hm1 := tendsto_eval_hahnPoly_sasakiMeixnerPoly c c β (x - 1) m hc
  simp only [sub_add_cancel, div_one] at h0 hp1 hm1
  have hc1 : Tendsto (fun b : ℝ ↦ (-β - x) * (x * b⁻¹ + -c)) atTop (nhds ((β + x) * c)) := by
    have h := (tendsto_const_nhds (x := -β - x)).mul (tendsto_affine_inv x (-c))
    simpa only [show (-β - x) * -c = (β + x) * c by ring] using h
  have hc2 : Tendsto (fun b : ℝ ↦ x * ((-β - x) * b⁻¹ + 1)) atTop (nhds x) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := x)).mul (tendsto_affine_inv (-β - x) 1)
  have hlhs := (hc1.mul (h0.sub hp1)).add (hc2.mul (h0.sub hm1))
  have hcoeff : Tendsto (fun b : ℝ ↦ (m : ℝ) * (((m : ℝ) - 1) * b⁻¹ + (1 - c))) atTop
      (nhds ((m : ℝ) * (1 - c))) :=
    (tendsto_const_nhds (x := (m : ℝ))).mul (tendsto_affine_inv ((m : ℝ) - 1) (1 - c))
  have hrhs := hcoeff.mul h0
  refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ascPochhammer_eval_mul_ne_zero (-c) (neg_ne_zero.mpr hc) m] with b hb hpa
  have hb0 : b ≠ 0 := hb.ne'
  have hde := eval_univariateHahnDiffOp_hahnPoly (-c * b) ((1 - c) * b + c * b) (-β) x m hpa
    (by simpa [neg_neg] using hβ)
  generalize hahnPoly (-c * b) ((1 - c) * b + c * b) (-β) m = H at hde ⊢
  change (m : ℝ) * (((m : ℝ) - 1) * b⁻¹ + (1 - c)) * H.eval x =
    (-β - x) * (x * b⁻¹ + -c) * (H.eval x - H.eval (x + 1)) +
      x * ((-β - x) * b⁻¹ + 1) * (H.eval x - H.eval (x - 1))
  field_simp [hb0]; linear_combination -hde

/-- Single-variable Meixner difference equation in the multivariate-limit parameterization
`c = aJ / (1 - aSum + aJ)` for `aJ ≠ 0`, `1 - aSum + aJ ≠ 0`, and `(β)_m ≠ 0`. -/
theorem sasakiMeixnerPoly_diffEq (aJ aSum β : ℝ) (m : ℕ) (haJ : aJ ≠ 0)
    (hden : 1 - aSum + aJ ≠ 0) (hβ : (ascPochhammer ℝ m).eval β ≠ 0) :
    let M := sasakiMeixnerPoly (aJ / (1 - aSum + aJ)) β m
    (C β + X) * C aJ * (M - M.comp (X + 1)) +
      X * C (1 - aSum + aJ) * (M - M.comp (X - 1)) =
        C ((m : ℝ) * (1 - aSum)) * M := by
  set M := sasakiMeixnerPoly (aJ / (1 - aSum + aJ)) β m
  have hc : aJ / (1 - aSum + aJ) ≠ 0 := div_ne_zero haJ hden
  have hde : C (1 - aSum + aJ) *
      ((C β + X) * C (aJ / (1 - aSum + aJ)) * (M - M.comp (X + 1)) + X * (M - M.comp (X - 1))) =
      C (1 - aSum + aJ) * (C ((m : ℝ) * (1 - aJ / (1 - aSum + aJ))) * M) :=
    congrArg (C (1 - aSum + aJ) * ·)
      (sasakiMeixnerPoly_diffEq_param (aJ / (1 - aSum + aJ)) β m hc hβ)
  have h1 : C (1 - aSum + aJ) * C (aJ / (1 - aSum + aJ)) = C aJ := by
    rw [← C_mul, mul_div_cancel₀ aJ hden]
  have h2 : (1 - aSum + aJ) * ((m : ℝ) * (1 - aJ / (1 - aSum + aJ))) = (m : ℝ) * (1 - aSum) := by
    calc
      (1 - aSum + aJ) * ((m : ℝ) * (1 - aJ / (1 - aSum + aJ)))
          = (m : ℝ) * ((1 - aSum + aJ) - (1 - aSum + aJ) * (aJ / (1 - aSum + aJ))) := by ring
      _ = (m : ℝ) * (1 - aSum) := by rw [mul_div_cancel₀ aJ hden]; ring
  calc
    (C β + X) * C aJ * (M - M.comp (X + 1)) + X * C (1 - aSum + aJ) * (M - M.comp (X - 1))
        = C (1 - aSum + aJ) *
            ((C β + X) * C (aJ / (1 - aSum + aJ)) * (M - M.comp (X + 1)) +
              X * (M - M.comp (X - 1))) := by rw [← h1]; ring
    _ = C (1 - aSum + aJ) * (C ((m : ℝ) * (1 - aJ / (1 - aSum + aJ))) * M) := hde
    _ = C ((m : ℝ) * (1 - aSum)) * M := by rw [← mul_assoc, ← C_mul, h2]

end Papers.arxiv_2305_09170
