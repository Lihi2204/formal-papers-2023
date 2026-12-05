module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.A2Lattices
public import Papers.arxiv_2307_15822.LargeABounds
public import Papers.arxiv_2307_15822.SmallAFourierBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 3 Potential Decompositions, `A₂` Polynomials, Base Cases, and LP Bridges

Formalizes Section 3 of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the
Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms:

* Cosine-coordinate Gaussian potentials `tildeFL` and `tildeFA2`, bridges to the small-`a` and
  large-`a` normalizations (`potA2Small` and `potA2Large`), and theta-product decompositions of
  `gaussianPeriodicPotential` on `rectLatticeL` and `hexLatticeA2` (`\eqref{FaL}`,
  `\eqref{FaA2}`).
* Corollary `evenpartials` on positivity of even-order mixed partial
  derivatives of `tildeFA2` on `[-1, 1]²`, and Lemma `pospartials` on the
  signs of `∂₁ tildeFA2` and `∂₂ tildeFA2` on `[-1, 1] × [1 / 2, 1]` and `tildeDeltaA2`.
* Explicit `G_{A₂}`-symmetrized polynomials `P^{A₂}_{v'}` and `P^{A₂}_{v''}`, unique `(k₀, k₁)`
  coordinates on `dualFundDomA2`, `a2Degree`, and non-zero dual-index degree containments for
  `indexSet1`, `indexSet2`, `indexSet3`, and `indexSet6`.
* Base-case universal optimality of `twoPointRect`, `omega2Star`, `omega3Star`, and
  `honeycomb2Config`, plus magic-interpolant bridges `isOptimalConfig_fourPoint_of_interpolant`
  and `isOptimalConfig_sixPoint_of_interpolant`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Module Submodule
open scoped InnerProductSpace Pointwise

/-! ### 1. Cosine-Coordinate Potentials `tildeFL` and `tildeFA2` -/

/-- Cosine-transformed Gaussian periodic potential `F̃_{a, L}(t₁, t₂)` (`main.tex` line 848). -/
def tildeFL (a : ℝ) (t : ℝ × ℝ) : ℝ :=
  (Real.pi / (Real.sqrt 3 * a)) * thetaTilde (Real.pi / a) t.1 *
    thetaTilde (Real.pi / (3 * a)) t.2

theorem tildeFL_def (a : ℝ) (t : ℝ × ℝ) :
    tildeFL a t = (Real.pi / (Real.sqrt 3 * a)) * thetaTilde (Real.pi / a) t.1 *
      thetaTilde (Real.pi / (3 * a)) t.2 := rfl

theorem tildeFL_eq_f1Small_mul_f2Small (a : ℝ) (t : ℝ × ℝ) :
    tildeFL a t = (Real.pi / (Real.sqrt 3 * a)) * (f1Small a t.1 * f2Small a t.2) := by
  rw [tildeFL_def, f1Small_def, f2Small_def]; ring

theorem tildeFL_eq_f1Large_mul_f2Large {a : ℝ} (ha : 0 < a) (t : ℝ × ℝ) :
    tildeFL a t = f1Large a t.1 * f2Large a t.2 := by
  rw [tildeFL_def, f1Large_mul_f2Large_eq ha]

/-- Jacobi theta product decomposition `\eqref{FaL}` for `F_{a, L}(x)`. -/
theorem gaussianPeriodicPotential_rectLatticeL_eq {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPeriodicPotential a rectLatticeL x =
      (Real.pi / (Real.sqrt 3 * a)) * jacobiTheta3 (Real.pi / a) (x 0) *
        jacobiTheta3 (Real.pi / (3 * a)) (x 1 / Real.sqrt 3) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rectLatticeL_def, gaussianPeriodicPotential_rectLattice ha aL_ne_zero x, Fin.prod_univ_two,
    aL_zero, aL_one]
  have h0 : (∑' k : ℤ, Real.exp (-a * (x 0 + (k : ℝ) * 1) ^ 2)) =
      Real.sqrt (Real.pi / a) * jacobiTheta3 (Real.pi / a) (x 0) := by
    simp_rw [mul_one]; exact tsum_exp_neg_mul_sq_eq_jacobiTheta3 ha (x 0)
  have h1 : (∑' k : ℤ, Real.exp (-a * (x 1 + (k : ℝ) * Real.sqrt 3) ^ 2)) =
      Real.sqrt (Real.pi / (3 * a)) * jacobiTheta3 (Real.pi / (3 * a)) (x 1 / Real.sqrt 3) := by
    have hexp : ∀ k : ℤ, -a * (x 1 + (k : ℝ) * Real.sqrt 3) ^ 2 =
        -(3 * a) * (x 1 / Real.sqrt 3 + (k : ℝ)) ^ 2 := fun k ↦ by
      have hdiv : x 1 / Real.sqrt 3 + (k : ℝ) = (x 1 + (k : ℝ) * Real.sqrt 3) / Real.sqrt 3 := by
        field_simp [hs3.ne']
      rw [hdiv, div_pow, hsq3]; ring
    simp_rw [hexp]; exact tsum_exp_neg_mul_sq_eq_jacobiTheta3 (by positivity) (x 1 / Real.sqrt 3)
  have hsqrt : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a)) =
      Real.pi / (Real.sqrt 3 * a) := by
    rw [← Real.sqrt_mul (by positivity),
      show (Real.pi / a) * (Real.pi / (3 * a)) = (Real.pi / a) ^ 2 / 3 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [h0, h1]; linear_combination jacobiTheta3 (Real.pi / a) (x 0) *
    jacobiTheta3 (Real.pi / (3 * a)) (x 1 / Real.sqrt 3) * hsqrt

theorem gaussianPeriodicPotential_rectLatticeL_eq_tildeFL_cosTransform {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPeriodicPotential a rectLatticeL x =
      tildeFL a (cosTransform aL x 0, cosTransform aL x 1) := by
  rw [gaussianPeriodicPotential_rectLatticeL_eq ha, tildeFL_def, cosTransform_aL_apply_zero,
    cosTransform_aL_apply_one, show 2 * Real.pi * x 1 / Real.sqrt 3 =
      2 * Real.pi * (x 1 / Real.sqrt 3) by ring,
    thetaTilde_cos (by positivity), thetaTilde_cos (by positivity)]

theorem gaussianPeriodicPotential_rectLatticeL_invCosTransform {a : ℝ} (ha : 0 < a)
    {t : Fin 2 → ℝ} (ht : ∀ i, t i ∈ Set.Icc (-1) 1) :
    gaussianPeriodicPotential a rectLatticeL (invCosTransform aL t) = tildeFL a (t 0, t 1) := by
  rw [gaussianPeriodicPotential_rectLatticeL_eq_tildeFL_cosTransform ha,
    cosTransform_invCosTransform aL_ne_zero ht]

/-- Cosine-transformed Gaussian periodic potential `F̃_{a, A₂}(t₁, t₂)` (`main.tex` line 871). -/
def tildeFA2 (a : ℝ) (t : ℝ × ℝ) : ℝ :=
  (Real.pi / (Real.sqrt 3 * a)) *
    (thetaTilde (Real.pi / a) t.1 * thetaTilde (Real.pi / (3 * a)) t.2 +
      thetaTilde (Real.pi / a) (-t.1) * thetaTilde (Real.pi / (3 * a)) (-t.2))

theorem tildeFA2_def (a : ℝ) (t : ℝ × ℝ) :
    tildeFA2 a t = (Real.pi / (Real.sqrt 3 * a)) *
      (thetaTilde (Real.pi / a) t.1 * thetaTilde (Real.pi / (3 * a)) t.2 +
        thetaTilde (Real.pi / a) (-t.1) * thetaTilde (Real.pi / (3 * a)) (-t.2)) := rfl

theorem tildeFA2_eq_add_tildeFL (a : ℝ) (t : ℝ × ℝ) :
    tildeFA2 a t = tildeFL a t + tildeFL a (-t) := by
  rw [tildeFA2_def, tildeFL_def, tildeFL_def, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] theorem tildeFA2_neg (a : ℝ) (t : ℝ × ℝ) : tildeFA2 a (-t) = tildeFA2 a t := by
  rw [tildeFA2_def, tildeFA2_def]; simp [add_comm]

theorem tildeFA2_eq_potA2Small (a : ℝ) (t : ℝ × ℝ) :
    tildeFA2 a t = (Real.pi / (Real.sqrt 3 * a)) * potA2Small a t := by
  rw [tildeFA2_def, potA2Small_def, f1Small_def, f2Small_def, f1Small_def, f2Small_def]

theorem tildeFA2_eq_potA2Large {a : ℝ} (ha : 0 < a) (t : ℝ × ℝ) :
    tildeFA2 a t = potA2Large a t := by
  rw [tildeFA2_def, potA2Large_eq_thetaTilde ha]

/-- Jacobi theta decomposition `\eqref{FaA2}` for `F_{a, A₂}(x)`. -/
theorem gaussianPeriodicPotential_hexLatticeA2_eq {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPeriodicPotential a hexLatticeA2 x =
      (Real.pi / (Real.sqrt 3 * a)) *
        (jacobiTheta3 (Real.pi / a) (x 0) * jacobiTheta3 (Real.pi / (3 * a)) (x 1 / Real.sqrt 3) +
          jacobiTheta3 (Real.pi / a) (x 0 + 1 / 2) *
            jacobiTheta3 (Real.pi / (3 * a)) (x 1 / Real.sqrt 3 + 1 / 2)) := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [gaussianPeriodicPotential_coset_sum ha rectLatticeL_le_hexLatticeA2
      isCosetReps_omega2Star x, Fin.sum_univ_two, omega2Star_zero, omega2Star_one, add_zero,
    gaussianPeriodicPotential_rectLatticeL_eq ha, gaussianPeriodicPotential_rectLatticeL_eq ha]
  have hx0 : (x + vec2 (1 / 2) (Real.sqrt 3 / 2)) 0 = x 0 + 1 / 2 := by simp
  have hx1 : (x + vec2 (1 / 2) (Real.sqrt 3 / 2)) 1 / Real.sqrt 3 =
      x 1 / Real.sqrt 3 + 1 / 2 := by
    simp only [PiLp.add_apply, vec2_apply_one]; field_simp [hs3]
  rw [hx0, hx1]; ring

theorem gaussianPeriodicPotential_hexLatticeA2_eq_tildeFA2_cosTransform {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianPeriodicPotential a hexLatticeA2 x =
      tildeFA2 a (cosTransform aL x 0, cosTransform aL x 1) := by
  rw [gaussianPeriodicPotential_hexLatticeA2_eq ha, tildeFA2_def, cosTransform_aL_apply_zero,
    cosTransform_aL_apply_one, show 2 * Real.pi * x 1 / Real.sqrt 3 =
      2 * Real.pi * (x 1 / Real.sqrt 3) by ring,
    thetaTilde_cos (by positivity), thetaTilde_cos (by positivity),
    thetaTilde_neg_cos (by positivity), thetaTilde_neg_cos (by positivity)]

theorem gaussianPeriodicPotential_hexLatticeA2_invCosTransform {a : ℝ} (ha : 0 < a)
    {t : Fin 2 → ℝ} (ht : ∀ i, t i ∈ Set.Icc (-1) 1) :
    gaussianPeriodicPotential a hexLatticeA2 (invCosTransform aL t) = tildeFA2 a (t 0, t 1) := by
  rw [gaussianPeriodicPotential_hexLatticeA2_eq_tildeFA2_cosTransform ha,
    cosTransform_invCosTransform aL_ne_zero ht]

/-! ### 2. Corollary `evenpartials` and Lemma `pospartials` -/

private lemma iteratedDeriv_linear_comb {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (A B : ℝ) :
    ∀ (l : ℕ) (t : ℝ),
      iteratedDeriv l (fun s ↦ A * f s + B * f (-s)) t =
        A * iteratedDeriv l f t + (-1 : ℝ) ^ l * B * iteratedDeriv l f (-t)
  | 0, t => by simp
  | l + 1, t => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_linear_comb hf A B l)]
    have hdf : Differentiable ℝ (iteratedDeriv l f) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hf.of_le (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv l).differentiable
        (by simp)
    have hd : HasDerivAt (fun s ↦ A * iteratedDeriv l f s +
        (-1 : ℝ) ^ l * B * iteratedDeriv l f (-s))
        (A * deriv (iteratedDeriv l f) t +
          (-1 : ℝ) ^ l * B * (deriv (iteratedDeriv l f) (-t) * -1)) t :=
      ((hdf t).hasDerivAt.const_mul A).add
        (((hdf (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).const_mul ((-1 : ℝ) ^ l * B))
    rw [hd.deriv, ← iteratedDeriv_succ, pow_succ]; ring

/-- Mixed partial derivative formula for `tildeFA2` of arbitrary order `(l₁, l₂)`. -/
theorem iteratedDeriv_tildeFA2_eq {a : ℝ} (ha : 0 < a) (l₁ l₂ : ℕ) (t₁ t₂ : ℝ) :
    iteratedDeriv l₁ (fun s₁ ↦ iteratedDeriv l₂ (fun s₂ ↦ tildeFA2 a (s₁, s₂)) t₂) t₁ =
      iteratedDeriv l₁ (f1Large a) t₁ * iteratedDeriv l₂ (f2Large a) t₂ +
        (-1 : ℝ) ^ (l₁ + l₂) *
          iteratedDeriv l₁ (f1Large a) (-t₁) * iteratedDeriv l₂ (f2Large a) (-t₂) := by
  have hinner : ∀ s₁, iteratedDeriv l₂ (fun s₂ ↦ tildeFA2 a (s₁, s₂)) t₂ =
      iteratedDeriv l₂ (f2Large a) t₂ * f1Large a s₁ +
        ((-1 : ℝ) ^ l₂ * iteratedDeriv l₂ (f2Large a) (-t₂)) * f1Large a (-s₁) := fun s₁ ↦ by
    have hfun : (fun s₂ ↦ tildeFA2 a (s₁, s₂)) =
        fun s₂ ↦ f1Large a s₁ * f2Large a s₂ + f1Large a (-s₁) * f2Large a (-s₂) :=
      funext fun s₂ ↦ (tildeFA2_eq_potA2Large ha (s₁, s₂)).trans (potA2Large_def a (s₁, s₂))
    rw [hfun, iteratedDeriv_linear_comb (contDiff_f2Large ha) _ _ l₂ t₂]; ring
  rw [funext hinner, iteratedDeriv_linear_comb (contDiff_f1Large ha) _ _ l₁ t₁, pow_add]; ring

private lemma iteratedDeriv_f2Large_pos {a : ℝ} (ha : 0 < a) (n : ℕ) {t₂ : ℝ}
    (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (f2Large a) t₂ := by
  rw [f2Large_eq_f1Large_fun]; exact iteratedDeriv_f1Large_pos (by positivity) n ht₂

private lemma neg_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : -t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Corollary `evenpartials` (`\label{evenpartials}`, `main.tex` line 879): every even-order mixed
partial derivative of `tildeFA2 a` is strictly positive on `[-1, 1]²`. -/
theorem evenpartials {a : ℝ} (ha : 0 < a) {l₁ l₂ : ℕ} (heven : Even (l₁ + l₂))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < iteratedDeriv l₁ (fun s₁ ↦ iteratedDeriv l₂ (fun s₂ ↦ tildeFA2 a (s₁, s₂)) t₂) t₁ := by
  rw [iteratedDeriv_tildeFA2_eq ha l₁ l₂ t₁ t₂, heven.neg_one_pow, one_mul]
  exact add_pos
    (mul_pos (iteratedDeriv_f1Large_pos ha l₁ ht₁) (iteratedDeriv_f2Large_pos ha l₂ ht₂))
    (mul_pos (iteratedDeriv_f1Large_pos ha l₁ (neg_mem_Icc ht₁))
      (iteratedDeriv_f2Large_pos ha l₂ (neg_mem_Icc ht₂)))

theorem evenpartials_potA2Large {a : ℝ} (ha : 0 < a) {l₁ l₂ : ℕ} (heven : Even (l₁ + l₂))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1) :
    0 < iteratedDeriv l₁ (fun s₁ ↦ iteratedDeriv l₂ (fun s₂ ↦ potA2Large a (s₁, s₂)) t₂) t₁ := by
  have heq : ∀ s₁, (fun s₂ ↦ potA2Large a (s₁, s₂)) = fun s₂ ↦ tildeFA2 a (s₁, s₂) :=
    fun s₁ ↦ funext fun s₂ ↦ (tildeFA2_eq_potA2Large ha (s₁, s₂)).symm
  simp_rw [heq]; exact evenpartials ha heven ht₁ ht₂

/-- Vanishing of `∂₂ tildeFA2 a` at `(-1, 1 / 2)` for `0 < a`. -/
theorem deriv_tildeFA2_snd_neg_one_half {a : ℝ} (ha : 0 < a) :
    deriv (fun s₂ ↦ tildeFA2 a (-1, s₂)) (1 / 2) = 0 := by
  rw [funext fun s₂ ↦ tildeFA2_eq_potA2Large ha (-1, s₂), deriv_potA2Large_snd ha (-1) (1 / 2)]
  have h1 := a01Large_def a; have h2 := a01Large_eq ha
  rw [neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]; linarith

private lemma deriv_potA2Small_fst_neg_one_half_pos {a : ℝ} (ha0 : 0 < a) (ha : a ≤ Real.pi ^ 2) :
    0 < deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) := by
  have hdf1 : Differentiable ℝ (f1Small a) := by
    rw [funext (f1Small_def a)]
    exact (contDiff_thetaTilde (div_pos Real.pi_pos ha0)).differentiable (by simp)
  have hd_pot : deriv (fun s₁ ↦ potA2Small a (s₁, 1 / 2)) (-1) =
      deriv (f1Small a) (-1) * f2Small a (1 / 2) - deriv (f1Small a) 1 * f2Small a (-1 / 2) := by
    rw [funext fun s₁ ↦ potA2Small_def a (s₁, 1 / 2)]
    have hd : HasDerivAt (fun s₁ ↦ f1Small a s₁ * f2Small a (1 / 2) +
        f1Small a (-s₁) * f2Small a (-(1 / 2 : ℝ)))
        (deriv (f1Small a) (-1) * f2Small a (1 / 2) +
          (deriv (f1Small a) (- -1) * -1) * f2Small a (-(1 / 2 : ℝ))) (-1) :=
      ((hdf1 (-1)).hasDerivAt.mul_const _).add
        (((hdf1 (- -1)).hasDerivAt.comp (-1) (hasDerivAt_neg (-1))).mul_const _)
    rw [hd.deriv, neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]; ring
  rw [hd_pot]
  have htr1_pos := (f1SmallTrunc_eval_pm_one a).2.2.2.2.1
  have htr1_neg := (f1SmallTrunc_eval_pm_one a).2.2.2.2.2.1
  have htr2_pos := (f2SmallTrunc_eval_nodes a).2.2.1
  have htr2_neg := (f2SmallTrunc_eval_nodes a).2.2.2.1
  have hd_neg := (deriv_f1Small_trunc_two_bounds (t₁ := -1) ha0 ha ⟨by norm_num, by norm_num⟩).1
  have hd_pos := (deriv_f1Small_trunc_two_bounds (t₁ := 1) ha0 ha ⟨by norm_num, by norm_num⟩).2
  have hf_pos := (f2Small_trunc_four_bounds (t₂ := 1 / 2) ha0 ha ⟨by norm_num, by norm_num⟩).1
  have hf_neg := (f2Small_trunc_four_bounds (t₂ := -1 / 2) ha0 ha ⟨by norm_num, by norm_num⟩).2
  set d : ℝ := Real.pi ^ 2 / a; have hd : 1 ≤ d := (one_le_div ha0).mpr ha
  set q : ℝ := Real.exp (-d / 3); have hq0 : 0 < q := Real.exp_pos _
  have hq_hi : q < 18 / 25 := by
    linarith [Real.exp_le_exp.mpr (by linarith : -d / 3 ≤ -1 / 3), exp_neg_one_div_three_bounds.2]
  have hexp12 : Real.exp (-4 * d) = q ^ 12 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp16 : Real.exp (-16 * d / 3) = q ^ 16 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hq4 : q ^ 4 ≤ (2 / 5 : ℝ) * q := by
    have h3 : q ^ 3 ≤ 2 / 5 := (pow_le_pow_left₀ hq0.le hq_hi.le 3).trans (by norm_num)
    nlinarith
  have hq9 : q ^ 9 ≤ (3 / 40 : ℝ) * q := by
    have h8 : q ^ 8 ≤ 3 / 40 := (pow_le_pow_left₀ hq0.le hq_hi.le 8).trans (by norm_num)
    nlinarith
  have hq16 : q ^ 16 ≤ (1 / 100 : ℝ) * q := by
    have h15 : q ^ 15 ≤ 1 / 100 := (pow_le_pow_left₀ hq0.le hq_hi.le 15).trans (by norm_num)
    nlinarith
  rw [htr1_neg, hexp12] at hd_neg; rw [htr1_pos, hexp12] at hd_pos
  rw [htr2_pos, hexp16] at hf_pos; rw [htr2_neg, hexp16] at hf_neg
  have hq12 : q ^ 12 ≤ (3 / 40 : ℝ) * q ^ 4 := by
    calc q ^ 12 = q ^ 9 * q ^ 3 := by ring
      _ ≤ ((3 / 40 : ℝ) * q) * q ^ 3 := mul_le_mul_of_nonneg_right hq9 (by positivity)
      _ = (3 / 40 : ℝ) * q ^ 4 := by ring
  have h04 : 0 ≤ q ^ 4 := by positivity
  have h016 : 0 ≤ q ^ 16 := by positivity
  have hb_dneg : q ^ 3 * (2 - (7 / 10 : ℝ) * q) < deriv (f1Small a) (-1) := by
    rw [show q ^ 3 * (2 - (7 / 10 : ℝ) * q) = 2 * q ^ 3 - (7 / 10 : ℝ) * q ^ 4 by ring]
    linarith only [hd_neg, hq12, h04]
  have hb_dpos : deriv (f1Small a) 1 < q ^ 3 * (2 + (7 / 10 : ℝ) * q) := by
    rw [show q ^ 3 * (2 + (7 / 10 : ℝ) * q) = 2 * q ^ 3 + (7 / 10 : ℝ) * q ^ 4 by ring]
    linarith only [hd_pos, hq12, h04]
  have hb_fpos : 1 + (2 / 5 : ℝ) * q < f2Small a (1 / 2) := by
    linarith only [hf_pos, hq4, hq9, hq16, hq0]
  have hb_fneg : f2Small a (-1 / 2) < 1 - (4 / 5 : ℝ) * q := by
    linarith only [hf_neg, hq9, h04, h016, hq0]
  have hf2_pos : 0 < f2Small a (-1 / 2) := by
    rw [f2Small_def]; exact thetaTilde_pos (by positivity) (by norm_num)
  have hmul1 : deriv (f1Small a) 1 * f2Small a (-1 / 2) <
      (q ^ 3 * (2 + (7 / 10 : ℝ) * q)) * (1 - (4 / 5 : ℝ) * q) :=
    lt_trans (mul_lt_mul_of_pos_right hb_dpos hf2_pos)
      (mul_lt_mul_of_pos_left hb_fneg (by positivity))
  have h2pos : 0 < q ^ 3 * (2 - (7 / 10 : ℝ) * q) :=
    mul_pos (by positivity) (by linarith only [hq_hi])
  have hmul2 : (q ^ 3 * (2 - (7 / 10 : ℝ) * q)) * (1 + (2 / 5 : ℝ) * q) <
      deriv (f1Small a) (-1) * f2Small a (1 / 2) :=
    lt_trans (mul_lt_mul_of_pos_right hb_dneg (by positivity))
      (mul_lt_mul_of_pos_left hb_fpos (lt_trans h2pos hb_dneg))
  have hdiff : (q ^ 3 * (2 - (7 / 10 : ℝ) * q)) * (1 + (2 / 5 : ℝ) * q) -
      (q ^ 3 * (2 + (7 / 10 : ℝ) * q)) * (1 - (4 / 5 : ℝ) * q) =
        q ^ 4 * (1 + (7 / 25 : ℝ) * q) := by ring
  have hpos_diff : 0 < q ^ 4 * (1 + (7 / 25 : ℝ) * q) := by positivity
  linarith only [hmul1, hmul2, hdiff, hpos_diff]

/-- Strict positivity of `∂₁ tildeFA2 a` at `(-1, 1 / 2)` for every `0 < a`. -/
theorem deriv_tildeFA2_fst_neg_one_half_pos {a : ℝ} (ha : 0 < a) :
    0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (-1) := by
  by_cases ha_hi : 96 / 10 ≤ a
  · rw [funext fun s₁ ↦ tildeFA2_eq_potA2Large ha (s₁, 1 / 2),
      deriv_potA2Large_fst ha (-1) (1 / 2), neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    have hd_neg := (deriv_f1Large_neg_one_bounds ha_hi).1
    have hd_pos := (deriv_f1Large_one_bounds ha_hi).2
    have hf_pos := (f2Large_half_bounds ha_hi).1
    have hf_neg := (f2Large_neg_half_bounds ha_hi).2; rw [epsLarge_def] at hf_neg
    have hmul1 : deriv (f1Large a) 1 * f2Large a (-1 / 2) <
        (a / (2 * Real.pi ^ 2)) * ((1 + 1 / 1000) * Real.exp (-a / 3)) :=
      lt_trans (mul_lt_mul_of_pos_right hd_pos (f2Large_pos ha (by norm_num)))
        (mul_lt_mul_of_pos_left hf_neg (by positivity))
    have h2pos : 0 < a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (Real.exp_pos _)
    have hmul2 : (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) * Real.exp (-a / 12) <
        deriv (f1Large a) (-1) * f2Large a (1 / 2) :=
      lt_trans (mul_lt_mul_of_pos_right hd_neg (Real.exp_pos _))
        (mul_lt_mul_of_pos_left hf_pos (lt_trans h2pos hd_neg))
    have hexp : Real.exp (-a / 4) * Real.exp (-a / 12) = Real.exp (-a / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : (a / (2 * Real.pi ^ 2) * (a - 2) * Real.exp (-a / 4)) * Real.exp (-a / 12) =
        (a / (2 * Real.pi ^ 2)) * ((a - 2) * Real.exp (-a / 3)) := by
      calc _ = a / (2 * Real.pi ^ 2) * (a - 2) *
              (Real.exp (-a / 4) * Real.exp (-a / 12)) := by ring
        _ = (a / (2 * Real.pi ^ 2)) * ((a - 2) * Real.exp (-a / 3)) := by rw [hexp]; ring
    rw [hrew] at hmul2
    have hcmp : (a / (2 * Real.pi ^ 2)) * ((1 + 1 / 1000) * Real.exp (-a / 3)) <
        (a / (2 * Real.pi ^ 2)) * ((a - 2) * Real.exp (-a / 3)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))
        (by positivity)
    linarith
  · have ha_pi : a ≤ Real.pi ^ 2 := by have hpi := Real.pi_gt_d2; nlinarith
    rw [funext fun s₁ ↦ tildeFA2_eq_potA2Small a (s₁, 1 / 2), deriv_const_mul_field]
    exact mul_pos (by positivity) (deriv_potA2Small_fst_neg_one_half_pos ha ha_pi)

private lemma diff_linear_neg {g : ℝ → ℝ} (hg : Differentiable ℝ g) (A B : ℝ) :
    Differentiable ℝ fun s ↦ A * g s + B * g (-s) :=
  fun s ↦ ((hg s).const_mul A).add
    (((hg (-s)).comp s differentiable_neg.differentiableAt).const_mul B)

private lemma differentiable_deriv_tildeFA2_fst {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    Differentiable ℝ fun s₁ ↦ deriv (fun u ↦ tildeFA2 a (u, t₂)) s₁ := by
  have heq : (fun s₁ ↦ deriv (fun u ↦ tildeFA2 a (u, t₂)) s₁) = fun s₁ ↦
      f2Large a t₂ * deriv (f1Large a) s₁ + (-f2Large a (-t₂)) * deriv (f1Large a) (-s₁) :=
    funext fun s₁ ↦ by
      rw [funext fun u ↦ tildeFA2_eq_potA2Large ha (u, t₂), deriv_potA2Large_fst ha]; ring
  rw [heq]
  exact diff_linear_neg ((((contDiff_f1Large ha).of_le
    (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)) _ _

private lemma differentiable_deriv_tildeFA2_fst_in_snd {a : ℝ} (ha : 0 < a) (t₁ : ℝ) :
    Differentiable ℝ fun s₂ ↦ deriv (fun u ↦ tildeFA2 a (u, s₂)) t₁ := by
  have heq : (fun s₂ ↦ deriv (fun u ↦ tildeFA2 a (u, s₂)) t₁) = fun s₂ ↦
      deriv (f1Large a) t₁ * f2Large a s₂ + (-deriv (f1Large a) (-t₁)) * f2Large a (-s₂) :=
    funext fun s₂ ↦ by
      rw [funext fun u ↦ tildeFA2_eq_potA2Large ha (u, s₂), deriv_potA2Large_fst ha]; ring
  rw [heq]; exact diff_linear_neg ((contDiff_f2Large ha).differentiable (by simp)) _ _

private lemma differentiable_deriv_tildeFA2_snd_in_fst {a : ℝ} (ha : 0 < a) (t₂ : ℝ) :
    Differentiable ℝ fun s₁ ↦ deriv (fun u ↦ tildeFA2 a (s₁, u)) t₂ := by
  have heq : (fun s₁ ↦ deriv (fun u ↦ tildeFA2 a (s₁, u)) t₂) = fun s₁ ↦
      deriv (f2Large a) t₂ * f1Large a s₁ + (-deriv (f2Large a) (-t₂)) * f1Large a (-s₁) :=
    funext fun s₁ ↦ by
      rw [funext fun u ↦ tildeFA2_eq_potA2Large ha (s₁, u), deriv_potA2Large_snd ha]; ring
  rw [heq]; exact diff_linear_neg ((contDiff_f1Large ha).differentiable (by simp)) _ _

private lemma differentiable_deriv_tildeFA2_snd {a : ℝ} (ha : 0 < a) (t₁ : ℝ) :
    Differentiable ℝ fun s₂ ↦ deriv (fun u ↦ tildeFA2 a (t₁, u)) s₂ := by
  have heq : (fun s₂ ↦ deriv (fun u ↦ tildeFA2 a (t₁, u)) s₂) = fun s₂ ↦
      f1Large a t₁ * deriv (f2Large a) s₂ + (-f1Large a (-t₁)) * deriv (f2Large a) (-s₂) :=
    funext fun s₂ ↦ by
      rw [funext fun u ↦ tildeFA2_eq_potA2Large ha (t₁, u), deriv_potA2Large_snd ha]; ring
  rw [heq]
  exact diff_linear_neg ((((contDiff_f2Large ha).of_le
    (le_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).iterate_deriv 1).differentiable (by simp)) _ _

/-- Lemma `pospartials` (`\label{pospartials}`, `main.tex` line 889): on `[-1, 1] × [1 / 2, 1]`,
`∂₁ tildeFA2 a > 0`, `∂₂ tildeFA2 a ≥ 0`, and `∂₂ tildeFA2 a (t₁, t₂) = 0 ↔ (t₁, t₂) = (-1, 1/2)`.
-/
theorem pospartials {a : ℝ} (ha : 0 < a) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, t₂)) t₁ ∧
      0 ≤ deriv (fun s₂ ↦ tildeFA2 a (t₁, s₂)) t₂ ∧
      (deriv (fun s₂ ↦ tildeFA2 a (t₁, s₂)) t₂ = 0 ↔ (t₁, t₂) = (-1, 1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht₂' : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₂.1], ht₂.2⟩
  have hmono_fst1 : StrictMonoOn (fun s₁ ↦ deriv (fun u ↦ tildeFA2 a (u, 1 / 2)) s₁)
      (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (differentiable_deriv_tildeFA2_fst ha (1 / 2)).continuous.continuousOn fun x hx ↦ by
        have h := evenpartials ha (l₁ := 2) (l₂ := 0) (by decide) (interior_subset hx) hhalf
        simpa only [iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one] using h
  have hmono_fst2 : StrictMonoOn (fun s₂ ↦ deriv (fun u ↦ tildeFA2 a (u, s₂)) t₁)
      (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (differentiable_deriv_tildeFA2_fst_in_snd ha t₁).continuous.continuousOn fun y hy ↦ by
        rw [funext fun s₂ ↦ show deriv (fun u ↦ tildeFA2 a (u, s₂)) t₁ =
          deriv (fun u ↦ potA2Large a (u, s₂)) t₁ by
            rw [funext fun u ↦ tildeFA2_eq_potA2Large ha (u, s₂)],
          mixed_deriv_potA2Large ha t₁ y]
        have hy' := interior_subset hy
        exact add_pos (mul_pos (deriv_f1Large_pos ha ht₁)
            (by simpa [iteratedDeriv_one] using iteratedDeriv_f2Large_pos ha 1 hy'))
          (mul_pos (deriv_f1Large_pos ha (neg_mem_Icc ht₁))
            (by simpa [iteratedDeriv_one] using iteratedDeriv_f2Large_pos ha 1 (neg_mem_Icc hy')))
  have hfst_pos : 0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, t₂)) t₁ :=
    lt_of_lt_of_le (deriv_tildeFA2_fst_neg_one_half_pos ha)
      ((hmono_fst1.monotoneOn ⟨by norm_num, by norm_num⟩ ht₁ ht₁.1).trans
        (hmono_fst2.monotoneOn hhalf ht₂' ht₂.1))
  have hmono_snd1 : StrictMonoOn (fun s₁ ↦ deriv (fun u ↦ tildeFA2 a (s₁, u)) (1 / 2))
      (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (differentiable_deriv_tildeFA2_snd_in_fst ha (1 / 2)).continuous.continuousOn fun x hx ↦ by
        simpa only [iteratedDeriv_one] using
          evenpartials ha (l₁ := 1) (l₂ := 1) (by decide) (interior_subset hx) hhalf
  have hmono_snd2 : StrictMonoOn (fun s₂ ↦ deriv (fun u ↦ tildeFA2 a (t₁, u)) s₂)
      (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (differentiable_deriv_tildeFA2_snd ha t₁).continuous.continuousOn fun y hy ↦ by
        simpa only [iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one] using
          evenpartials ha (l₁ := 0) (l₂ := 2) (by decide) ht₁ (interior_subset hy)
  have hsnd_base := hmono_snd1.monotoneOn ⟨by norm_num, by norm_num⟩ ht₁ ht₁.1
  have hsnd_step := hmono_snd2.monotoneOn hhalf ht₂' ht₂.1
  have hsnd_zero := deriv_tildeFA2_snd_neg_one_half ha
  refine ⟨hfst_pos, by linarith, ⟨fun h0 ↦ ?_, fun hp ↦ ?_⟩⟩
  · have heq1 : t₁ = -1 := by
      by_contra hne
      linarith [hmono_snd1 ⟨by norm_num, by norm_num⟩ ht₁ (lt_of_le_of_ne ht₁.1 (Ne.symm hne))]
    have heq2 : t₂ = 1 / 2 := by
      by_contra hne
      linarith [hmono_snd2 hhalf ht₂' (lt_of_le_of_ne ht₂.1 (Ne.symm hne))]
    exact Prod.ext heq1 heq2
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact hsnd_zero

/-- Specialization of Lemma `pospartials` to `tildeDeltaA2`. -/
theorem pospartials_tildeDeltaA2 {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ tildeDeltaA2) :
    0 < deriv (fun s₁ ↦ tildeFA2 a (s₁, p.2)) p.1 ∧
      0 ≤ deriv (fun s₂ ↦ tildeFA2 a (p.1, s₂)) p.2 ∧
      (deriv (fun s₂ ↦ tildeFA2 a (p.1, s₂)) p.2 = 0 ↔ p = (-1, 1 / 2)) := by
  obtain ⟨hp1, hp2, _⟩ := (mem_tildeDeltaA2_iff p).mp hp; simpa using pospartials ha hp1 hp2

/-- Global minimum of `tildeFA2 a` on `[-1, 1] × [1 / 2, 1]` at `(-1, 1 / 2)`. -/
theorem tildeFA2_neg_one_half_le {a : ℝ} (ha : 0 < a) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    tildeFA2 a (-1, 1 / 2) ≤ tildeFA2 a (t₁, t₂) := by
  have hdiff1 : Differentiable ℝ fun s₁ ↦ tildeFA2 a (s₁, 1 / 2) := by
    have heq : (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) =
        fun s₁ ↦ f2Large a (1 / 2) * f1Large a s₁ + f2Large a (-(1 / 2 : ℝ)) * f1Large a (-s₁) :=
      funext fun s₁ ↦ by
        rw [(tildeFA2_eq_potA2Large ha (s₁, 1 / 2)).trans (potA2Large_def a (s₁, 1 / 2))]; ring
    rw [heq]; exact diff_linear_neg ((contDiff_f1Large ha).differentiable (by simp)) _ _
  have hdiff2 : Differentiable ℝ fun s₂ ↦ tildeFA2 a (t₁, s₂) := by
    have heq : (fun s₂ ↦ tildeFA2 a (t₁, s₂)) =
        fun s₂ ↦ f1Large a t₁ * f2Large a s₂ + f1Large a (-t₁) * f2Large a (-s₂) :=
      funext fun s₂ ↦ (tildeFA2_eq_potA2Large ha (t₁, s₂)).trans (potA2Large_def a (t₁, s₂))
    rw [heq]; exact diff_linear_neg ((contDiff_f2Large ha).differentiable (by simp)) _ _
  have hm1 : StrictMonoOn (fun s₁ ↦ tildeFA2 a (s₁, 1 / 2)) (Set.Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hdiff1.continuous.continuousOn fun x hx ↦
      (pospartials ha (interior_subset hx) ⟨by norm_num, by norm_num⟩).1
  have hm2 : MonotoneOn (fun s₂ ↦ tildeFA2 a (t₁, s₂)) (Set.Icc (1 / 2) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff2.continuous.continuousOn
      hdiff2.differentiableOn fun y hy ↦ (pospartials ha ht₁ (interior_subset hy)).2.1
  exact (hm1.monotoneOn ⟨by norm_num, by norm_num⟩ ht₁ ht₁.1).trans
    (hm2 ⟨by norm_num, by norm_num⟩ ht₂ ht₂.1)

/-! ### 3. Polynomials `P^{A₂}_{v'}` and `P^{A₂}_{v''}`, `a2Degree`, and Index Sets -/

/-- Shortest non-zero generator `v' = (1, 1 / √3)` of `dualFundDomA2` (`main.tex` line 985). -/
def dualGenV1 : EuclideanSpace ℝ (Fin 2) := vec2 1 (1 / Real.sqrt 3)
theorem dualGenV1_def : dualGenV1 = vec2 1 (1 / Real.sqrt 3) := rfl
@[simp] theorem dualGenV1_apply_zero : dualGenV1 0 = 1 := rfl
@[simp] theorem dualGenV1_apply_one : dualGenV1 1 = 1 / Real.sqrt 3 := rfl

theorem dualGenV1_mem_dualFundDomA2 : dualGenV1 ∈ dualFundDomA2 :=
  ⟨1, 1, le_rfl, rfl, vec2_ext (by simp) (by simp)⟩

theorem dualGenV1_mem_dual : dualGenV1 ∈ ZLattice.dual hexLatticeA2 :=
  dualFundDomA2_subset_dual dualGenV1_mem_dualFundDomA2

/-- Second generator `v'' = (2, 0)` of `dualFundDomA2` (`main.tex` line 985). -/
def dualGenV2 : EuclideanSpace ℝ (Fin 2) := vec2 2 0
theorem dualGenV2_def : dualGenV2 = vec2 2 0 := rfl
@[simp] theorem dualGenV2_apply_zero : dualGenV2 0 = 2 := rfl
@[simp] theorem dualGenV2_apply_one : dualGenV2 1 = 0 := rfl

theorem dualGenV2_mem_dualFundDomA2 : dualGenV2 ∈ dualFundDomA2 :=
  ⟨2, 0, Nat.zero_le 2, rfl, vec2_ext (by simp) (by simp)⟩

theorem dualGenV2_mem_dual : dualGenV2 ∈ ZLattice.dual hexLatticeA2 :=
  dualFundDomA2_subset_dual dualGenV2_mem_dualFundDomA2

private lemma rot2_pi_div_three_mul (k : Fin 6) (x y : ℝ) :
    rot2 ((k.1 : ℝ) * (Real.pi / 3)) (vec2 x y) =
      match k.1 with
      | 0 => vec2 x y
      | 1 => vec2 (x / 2 - Real.sqrt 3 / 2 * y) (Real.sqrt 3 / 2 * x + y / 2)
      | 2 => vec2 (-x / 2 - Real.sqrt 3 / 2 * y) (Real.sqrt 3 / 2 * x - y / 2)
      | 3 => vec2 (-x) (-y)
      | 4 => vec2 (-x / 2 + Real.sqrt 3 / 2 * y) (-Real.sqrt 3 / 2 * x - y / 2)
      | _ => vec2 (x / 2 + Real.sqrt 3 / 2 * y) (-Real.sqrt 3 / 2 * x + y / 2) := by
  fin_cases k
  · apply vec2_ext <;> simp
  · apply vec2_ext <;> simp [Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring]
    apply vec2_ext <;> simp only [rot2_apply_vec2, vec2_apply_zero, vec2_apply_one,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring]
    apply vec2_ext <;> simp only [rot2_apply_vec2, vec2_apply_zero, vec2_apply_one,
      Real.cos_pi, Real.sin_pi] <;> ring
  · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring]
    apply vec2_ext <;> simp only [rot2_apply_vec2, vec2_apply_zero, vec2_apply_one,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring]
    apply vec2_ext <;> simp only [rot2_apply_vec2, vec2_apply_zero, vec2_apply_one,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three] <;> ring

private lemma hexSym_dualGenV1_eq (k : Fin 6) (b : Bool) :
    hexSym (k, b) dualGenV1 =
      match b, k.1 with
      | true, 0 => vec2 1 (-1 / Real.sqrt 3) | true, 1 => vec2 1 (1 / Real.sqrt 3)
      | true, 2 => vec2 0 (2 / Real.sqrt 3) | true, 3 => vec2 (-1) (1 / Real.sqrt 3)
      | true, 4 => vec2 (-1) (-1 / Real.sqrt 3) | true, _ => vec2 0 (-2 / Real.sqrt 3)
      | false, 0 => vec2 1 (1 / Real.sqrt 3) | false, 1 => vec2 0 (2 / Real.sqrt 3)
      | false, 2 => vec2 (-1) (1 / Real.sqrt 3) | false, 3 => vec2 (-1) (-1 / Real.sqrt 3)
      | false, 4 => vec2 0 (-2 / Real.sqrt 3) | false, _ => vec2 1 (-1 / Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrefl : ∀ c : Bool, (if c then coordRefl 1 else 1) dualGenV1 =
      vec2 1 (match c with | true => -1 / Real.sqrt 3 | false => 1 / Real.sqrt 3) := fun c ↦ by
    cases c <;> apply vec2_ext <;> simp [coordRefl_apply, dualGenV1_def]; ring
  rw [hexSym_def]
  change rot2 ((k.1 : ℝ) * (Real.pi / 3)) ((if b then coordRefl 1 else 1) dualGenV1) = _
  rw [hrefl b, rot2_pi_div_three_mul]
  fin_cases k <;> cases b <;> apply vec2_ext <;>
    simp only [vec2_apply_zero, vec2_apply_one] <;>
    field_simp [hs3] <;> ring_nf <;> rw [hsq3] <;> ring

private lemma hexSym_dualGenV1_cos_prod (p : Fin 6 × Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    ∏ i : Fin 2, Real.cos (2 * Real.pi * (hexSym p dualGenV1) i * x i) =
      if p.1.1 = 1 ∧ p.2 = false ∨ p.1.1 = 2 ∧ p.2 = true ∨
          p.1.1 = 4 ∧ p.2 = false ∨ p.1.1 = 5 ∧ p.2 = true then
        2 * cosTransform aL x 1 ^ 2 - 1
      else cosTransform aL x 0 * cosTransform aL x 1 := by
  rcases p with ⟨k, b⟩
  rw [Fin.prod_univ_two, hexSym_dualGenV1_eq k b, cosTransform_aL_apply_zero,
    cosTransform_aL_apply_one]
  have hc2 : Real.cos (2 * (2 * Real.pi * x 1 / Real.sqrt 3)) =
      2 * Real.cos (2 * Real.pi * x 1 / Real.sqrt 3) ^ 2 - 1 := Real.cos_two_mul _
  fin_cases k <;> cases b <;> dsimp only <;> simp only [vec2_apply_zero, vec2_apply_one]
  · rw [show 2 * Real.pi * 1 * x 0 = 2 * Real.pi * x 0 by ring,
      show 2 * Real.pi * (1 / Real.sqrt 3) * x 1 = 2 * Real.pi * x 1 / Real.sqrt 3 by ring]; simp
  · rw [show 2 * Real.pi * 1 * x 0 = 2 * Real.pi * x 0 by ring,
      show 2 * Real.pi * (-1 / Real.sqrt 3) * x 1 = -(2 * Real.pi * x 1 / Real.sqrt 3) by ring,
      Real.cos_neg]; simp
  · rw [show 2 * Real.pi * (2 / Real.sqrt 3) * x 1 =
      2 * (2 * Real.pi * x 1 / Real.sqrt 3) by ring, hc2]; simp
  · rw [show 2 * Real.pi * 1 * x 0 = 2 * Real.pi * x 0 by ring,
      show 2 * Real.pi * (1 / Real.sqrt 3) * x 1 = 2 * Real.pi * x 1 / Real.sqrt 3 by ring]; simp
  · rw [show 2 * Real.pi * -1 * x 0 = -(2 * Real.pi * x 0) by ring,
      show 2 * Real.pi * (1 / Real.sqrt 3) * x 1 = 2 * Real.pi * x 1 / Real.sqrt 3 by ring,
      Real.cos_neg]; simp
  · rw [show 2 * Real.pi * (2 / Real.sqrt 3) * x 1 =
      2 * (2 * Real.pi * x 1 / Real.sqrt 3) by ring, hc2]; simp
  · rw [show 2 * Real.pi * -1 * x 0 = -(2 * Real.pi * x 0) by ring,
      show 2 * Real.pi * (-1 / Real.sqrt 3) * x 1 = -(2 * Real.pi * x 1 / Real.sqrt 3) by ring,
      Real.cos_neg, Real.cos_neg]; simp
  · rw [show 2 * Real.pi * -1 * x 0 = -(2 * Real.pi * x 0) by ring,
      show 2 * Real.pi * (1 / Real.sqrt 3) * x 1 = 2 * Real.pi * x 1 / Real.sqrt 3 by ring,
      Real.cos_neg]; simp
  · rw [show 2 * Real.pi * (-2 / Real.sqrt 3) * x 1 =
      -(2 * (2 * Real.pi * x 1 / Real.sqrt 3)) by ring, Real.cos_neg, hc2]; simp
  · rw [show 2 * Real.pi * -1 * x 0 = -(2 * Real.pi * x 0) by ring,
      show 2 * Real.pi * (-1 / Real.sqrt 3) * x 1 = -(2 * Real.pi * x 1 / Real.sqrt 3) by ring,
      Real.cos_neg, Real.cos_neg]; simp
  · rw [show 2 * Real.pi * 1 * x 0 = 2 * Real.pi * x 0 by ring,
      show 2 * Real.pi * (-1 / Real.sqrt 3) * x 1 = -(2 * Real.pi * x 1 / Real.sqrt 3) by ring,
      Real.cos_neg]; simp
  · rw [show 2 * Real.pi * (-2 / Real.sqrt 3) * x 1 =
      -(2 * (2 * Real.pi * x 1 / Real.sqrt 3)) by ring, Real.cos_neg, hc2]; simp

/-- Explicit formula `P^{A₂}_{v'}(t) = (1 / 3) (-1 + 2 t₂ (t₁ + t₂))` (`main.tex` line 988). -/
theorem symBasis_hexLatticeA2_dualGenV1 (x : EuclideanSpace ℝ (Fin 2)) :
    symBasis (pointSymGroup hexLatticeA2) dualGenV1 x =
      (((1 / 3 : ℝ) * (-1 + 2 * cosTransform aL x 1 *
        (cosTransform aL x 0 + cosTransform aL x 1)) : ℝ) : ℂ) := by
  rw [symBasis_subgroup_avg coordReflGroup_le_pointSymGroup_hexLatticeA2,
    card_pointSymGroup_hexLatticeA2, ← Equiv.sum_comp equivHexSym]
  simp_rw [coe_equivHexSym, symBasis_coordReflGroup_eq_prod_cos, ← Complex.ofReal_prod,
    hexSym_dualGenV1_cos_prod]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_six, Fintype.sum_bool, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num; push_cast; ring

theorem symBasis_hexLatticeA2_dualGenV1_invCosTransform {t : Fin 2 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (-1) 1) :
    symBasis (pointSymGroup hexLatticeA2) dualGenV1 (invCosTransform aL t) =
      (((1 / 3 : ℝ) * (-1 + 2 * t 1 * (t 0 + t 1)) : ℝ) : ℂ) := by
  rw [symBasis_hexLatticeA2_dualGenV1, cosTransform_invCosTransform aL_ne_zero ht]

private lemma hexSym_dualGenV2_eq (k : Fin 6) (b : Bool) :
    hexSym (k, b) dualGenV2 =
      match k.1 with
      | 0 => vec2 2 0 | 1 => vec2 1 (Real.sqrt 3) | 2 => vec2 (-1) (Real.sqrt 3)
      | 3 => vec2 (-2) 0 | 4 => vec2 (-1) (-Real.sqrt 3) | _ => vec2 1 (-Real.sqrt 3) := by
  have hb_fix : (if b then coordRefl 1 else 1) dualGenV2 = vec2 2 0 := by
    cases b <;> apply vec2_ext <;> simp [coordRefl_apply, dualGenV2_def]
  rw [hexSym_def]
  change rot2 ((k.1 : ℝ) * (Real.pi / 3)) ((if b then coordRefl 1 else 1) dualGenV2) = _
  rw [hb_fix, rot2_pi_div_three_mul]
  fin_cases k <;> apply vec2_ext <;> simp only [vec2_apply_zero, vec2_apply_one] <;> ring

private lemma hexSym_dualGenV2_cos_prod (p : Fin 6 × Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    ∏ i : Fin 2, Real.cos (2 * Real.pi * (hexSym p dualGenV2) i * x i) =
      if p.1.1 = 0 ∨ p.1.1 = 3 then 2 * cosTransform aL x 0 ^ 2 - 1
      else cosTransform aL x 0 * (4 * cosTransform aL x 1 ^ 3 - 3 * cosTransform aL x 1) := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases p with ⟨k, b⟩
  rw [Fin.prod_univ_two, hexSym_dualGenV2_eq k b, cosTransform_aL_apply_zero,
    cosTransform_aL_apply_one]
  have hc2 : Real.cos (2 * (2 * Real.pi * x 0)) = 2 * Real.cos (2 * Real.pi * x 0) ^ 2 - 1 :=
    Real.cos_two_mul _
  have hc3 : Real.cos (3 * (2 * Real.pi * x 1 / Real.sqrt 3)) =
      4 * Real.cos (2 * Real.pi * x 1 / Real.sqrt 3) ^ 3 -
        3 * Real.cos (2 * Real.pi * x 1 / Real.sqrt 3) := Real.cos_three_mul _
  have h3x : 2 * Real.pi * Real.sqrt 3 * x 1 = 3 * (2 * Real.pi * x 1 / Real.sqrt 3) := by
    field_simp [hs3]; rw [hsq3]; ring
  fin_cases k <;> dsimp only <;> simp only [vec2_apply_zero, vec2_apply_one]
  · rw [show 2 * Real.pi * 2 * x 0 = 2 * (2 * Real.pi * x 0) by ring, hc2]; simp
  · rw [show 2 * Real.pi * 1 * x 0 = 2 * Real.pi * x 0 by ring, h3x, hc3]; simp
  · rw [show 2 * Real.pi * -1 * x 0 = -(2 * Real.pi * x 0) by ring, Real.cos_neg, h3x, hc3]; simp
  · rw [show 2 * Real.pi * -2 * x 0 = -(2 * (2 * Real.pi * x 0)) by ring, Real.cos_neg, hc2]; simp
  · rw [show 2 * Real.pi * -1 * x 0 = -(2 * Real.pi * x 0) by ring,
      show 2 * Real.pi * -Real.sqrt 3 * x 1 = -(2 * Real.pi * Real.sqrt 3 * x 1) by ring,
      Real.cos_neg, Real.cos_neg, h3x, hc3]; simp
  · rw [show 2 * Real.pi * 1 * x 0 = 2 * Real.pi * x 0 by ring,
      show 2 * Real.pi * -Real.sqrt 3 * x 1 = -(2 * Real.pi * Real.sqrt 3 * x 1) by ring,
      Real.cos_neg, h3x, hc3]; simp

/-- Explicit formula `P^{A₂}_{v''}(t) = (1 / 3) (-1 + 2 t₁ (t₁ - 3 t₂ + 4 t₂³))`
(`main.tex` line 989). -/
theorem symBasis_hexLatticeA2_dualGenV2 (x : EuclideanSpace ℝ (Fin 2)) :
    symBasis (pointSymGroup hexLatticeA2) dualGenV2 x =
      (((1 / 3 : ℝ) * (-1 + 2 * cosTransform aL x 0 *
        (cosTransform aL x 0 - 3 * cosTransform aL x 1 +
          4 * cosTransform aL x 1 ^ 3)) : ℝ) : ℂ) := by
  rw [symBasis_subgroup_avg coordReflGroup_le_pointSymGroup_hexLatticeA2,
    card_pointSymGroup_hexLatticeA2, ← Equiv.sum_comp equivHexSym]
  simp_rw [coe_equivHexSym, symBasis_coordReflGroup_eq_prod_cos, ← Complex.ofReal_prod,
    hexSym_dualGenV2_cos_prod]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_six, Fintype.sum_bool, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num; push_cast; ring

theorem symBasis_hexLatticeA2_dualGenV2_invCosTransform {t : Fin 2 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (-1) 1) :
    symBasis (pointSymGroup hexLatticeA2) dualGenV2 (invCosTransform aL t) =
      (((1 / 3 : ℝ) * (-1 + 2 * t 0 * (t 0 - 3 * t 1 + 4 * t 1 ^ 3)) : ℝ) : ℂ) := by
  rw [symBasis_hexLatticeA2_dualGenV2, cosTransform_invCosTransform aL_ne_zero ht]

theorem nsmul_dualGen_mem_dualFundDomA2 (k₀ k₁ : ℕ) :
    k₀ • dualGenV1 + k₁ • dualGenV2 ∈ dualFundDomA2 :=
  ⟨k₀ + 2 * k₁, k₀, Nat.le_add_right _ _, by omega,
    vec2_ext (by simp [nsmul_eq_mul]; ring) (by simp [nsmul_eq_mul]; ring)⟩

/-- Unique `(k₀, k₁) ∈ ℕ × ℕ` coordinates `v = k₀ • v' + k₁ • v''` on `dualFundDomA2`
(`main.tex` line 1000). -/
theorem existsUnique_nsmul_dualFundDomA2 {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ dualFundDomA2) :
    ∃! p : ℕ × ℕ, v = p.1 • dualGenV1 + p.2 • dualGenV2 := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨m₁, m₂, hmle, hpar, rfl⟩ := (mem_dualFundDomA2_iff v).mp hv
  refine ⟨(m₂, (m₁ - m₂) / 2), ?_, fun ⟨j₀, j₁⟩ hj ↦ ?_⟩
  · have hm : ((m₂ : ℝ) + 2 * (((m₁ - m₂) / 2 : ℕ) : ℝ)) = m₁ := by
      exact_mod_cast (by omega : m₂ + 2 * ((m₁ - m₂) / 2) = m₁)
    apply vec2_ext <;> simp [nsmul_eq_mul]
    · linarith
    · ring
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hj
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hj
    simp only [PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul, dualGenV1_apply_zero,
      dualGenV1_apply_one, dualGenV2_apply_zero, dualGenV2_apply_one, vec2_apply_zero,
      vec2_apply_one] at h0 h1
    have hj0_eq : j₀ = m₂ := by
      field_simp [hne] at h1; exact_mod_cast (by linarith : (j₀ : ℝ) = m₂)
    have hj1_eq : m₁ = j₀ + 2 * j₁ := by exact_mod_cast (by linarith : (m₁ : ℝ) = j₀ + 2 * j₁)
    ext <;> omega

/-- Nonnegative integer coordinates `(k₀, k₁)` of `v ∈ dualFundDomA2` in the `(v', v'')` basis. -/
def a2Coords (v : EuclideanSpace ℝ (Fin 2)) : ℕ × ℕ :=
  ((round (Real.sqrt 3 * v 1)).toNat, (round ((v 0 - Real.sqrt 3 * v 1) / 2)).toNat)
theorem a2Coords_def (v : EuclideanSpace ℝ (Fin 2)) :
    a2Coords v =
      ((round (Real.sqrt 3 * v 1)).toNat, (round ((v 0 - Real.sqrt 3 * v 1) / 2)).toNat) := rfl

@[simp] theorem a2Coords_nsmul_add (k₀ k₁ : ℕ) :
    a2Coords (k₀ • dualGenV1 + k₁ • dualGenV2) = (k₀, k₁) := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [a2Coords_def]
  have h1 : Real.sqrt 3 * (k₀ • dualGenV1 + k₁ • dualGenV2) 1 = ((k₀ : ℤ) : ℝ) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul, dualGenV1_apply_one,
      dualGenV2_apply_one, Int.cast_natCast]; field_simp [hne]; ring
  have h0 : ((k₀ • dualGenV1 + k₁ • dualGenV2) 0 -
      Real.sqrt 3 * (k₀ • dualGenV1 + k₁ • dualGenV2) 1) / 2 = ((k₁ : ℤ) : ℝ) := by
    rw [h1]; simp only [PiLp.add_apply, PiLp.smul_apply, nsmul_eq_mul, dualGenV1_apply_zero,
      dualGenV2_apply_zero, Int.cast_natCast]; ring
  rw [h0, h1, round_intCast, round_intCast, Int.toNat_natCast, Int.toNat_natCast]

theorem eq_nsmul_a2Coords {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ dualFundDomA2) :
    v = (a2Coords v).1 • dualGenV1 + (a2Coords v).2 • dualGenV2 := by
  obtain ⟨⟨k₀, k₁⟩, h_eq, _⟩ := existsUnique_nsmul_dualFundDomA2 hv
  subst h_eq; rw [a2Coords_nsmul_add]

/-- The `A₂`-degree `𝒟(k₀ v' + k₁ v'') = 2 k₀ + 3 k₁` on `dualFundDomA2` (`main.tex` line 998). -/
def a2Degree (v : EuclideanSpace ℝ (Fin 2)) : ℕ := 2 * (a2Coords v).1 + 3 * (a2Coords v).2
theorem a2Degree_def (v : EuclideanSpace ℝ (Fin 2)) :
    a2Degree v = 2 * (a2Coords v).1 + 3 * (a2Coords v).2 := rfl
@[simp] theorem a2Degree_nsmul_add (k₀ k₁ : ℕ) :
    a2Degree (k₀ • dualGenV1 + k₁ • dualGenV2) = 2 * k₀ + 3 * k₁ := by
  rw [a2Degree_def, a2Coords_nsmul_add]
@[simp] theorem a2Degree_zero : a2Degree 0 = 0 := by simpa using a2Degree_nsmul_add 0 0
@[simp] theorem a2Degree_dualGenV1 : a2Degree dualGenV1 = 2 := by
  simpa using a2Degree_nsmul_add 1 0
@[simp] theorem a2Degree_dualGenV2 : a2Degree dualGenV2 = 3 := by
  simpa using a2Degree_nsmul_add 0 1

/-- Non-zero `A₂`-degree truncation containment `{v ∈ W_{A₂} | v ≠ 0 ∧ 𝒟(v) < 2m} ⊆ ℐ_{m²}`
(`main.tex` line 1035). -/
theorem indexSet1_subset_of_a2Degree_lt (m : ℕ) :
    {v ∈ dualFundDomA2 | v ≠ 0 ∧ a2Degree v < 2 * m} ⊆ indexSet1 m := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rintro v ⟨hv, hv0, hdeg⟩; refine ⟨hv, fun hmem ↦ ?_⟩
  rw [eq_nsmul_a2Coords hv] at hv0 hdeg hmem
  set k₀ := (a2Coords v).1; set k₁ := (a2Coords v).2
  rw [a2Degree_nsmul_add] at hdeg; rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨w, hw, hw_eq⟩ := hmem; obtain ⟨j₁, j₂, hmod, rfl⟩ := (mem_dual_hexLatticeA2_iff w).mp hw
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw_eq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw_eq
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, nsmul_eq_mul, vec2_apply_zero,
    vec2_apply_one, dualGenV1_apply_zero, dualGenV1_apply_one, dualGenV2_apply_zero,
    dualGenV2_apply_one] at h0 h1
  have hk0_eq : (k₀ : ℤ) = m * j₂ := by
    have h1' : (m : ℝ) * j₂ = k₀ := (div_left_inj₀ hne).mp (by linear_combination h1)
    exact_mod_cast h1'.symm
  have hk1_eq : (k₀ : ℤ) + 2 * k₁ = m * j₁ := by
    exact_mod_cast (by linarith : (k₀ : ℝ) + 2 * k₁ = m * j₁)
  have hm_pos : (0 : ℤ) < m := by omega
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
  have hknz : ¬(k₀ = 0 ∧ k₁ = 0) := fun ⟨h00, h01⟩ ↦ hv0 (by simp [h00, h01])
  have hj₂0 : 0 ≤ j₂ := by nlinarith
  rcases (by omega : j₂ = 0 ∨ 1 ≤ j₂) with rfl | hj₂_pos
  · have hk₀0 : k₀ = 0 := by omega
    have hj₁_pos : 1 ≤ j₁ := by nlinarith [show 0 < k₁ by omega]
    have hj₁_two : 2 ≤ j₁ := by omega
    nlinarith
  · nlinarith

/-- Total-degree truncation containment into `ℐ_{2m²}` (`main.tex` line 1065). -/
theorem indexSet2_subset_of_add_lt (m : ℕ) :
    {v | ∃ k₁ k₂ : ℕ, (k₁, k₂) ≠ (0, 0) ∧ k₁ + k₂ < 2 * m ∧
      v = vec2 k₁ (k₂ / Real.sqrt 3)} ⊆ indexSet2 m := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rintro v ⟨k₁, k₂, hne0, hlt, rfl⟩; refine ⟨⟨k₁, k₂, rfl⟩, fun hmem ↦ ?_⟩
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem; obtain ⟨w, hw, hw_eq⟩ := hmem
  obtain ⟨j₁, j₂, hmod, rfl⟩ := (mem_dual_hexLatticeA2_iff w).mp hw
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw_eq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw_eq
  simp only [PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one] at h0 h1
  have hk1_eq : (k₁ : ℤ) = m * j₁ := by exact_mod_cast h0.symm
  have hk2_eq : (k₂ : ℤ) = m * j₂ := by
    have h1' : (m : ℝ) * j₂ = k₂ := (div_left_inj₀ hne).mp (by linear_combination h1)
    exact_mod_cast h1'.symm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
  have hknz : ¬(k₁ = 0 ∧ k₂ = 0) := fun ⟨h00, h01⟩ ↦ hne0 (Prod.ext h00 h01)
  have hm_pos : (0 : ℤ) < m := by omega
  have hj10 : 0 ≤ j₁ := by nlinarith
  have hj20 : 0 ≤ j₂ := by nlinarith
  have hsum_pos : 1 ≤ j₁ + j₂ := by nlinarith [show 0 < k₁ + k₂ by omega]
  have hsum_two : 2 ≤ j₁ + j₂ := by omega
  nlinarith

/-- Non-zero `A₂`-degree truncation containment `{v ∈ W_{A₂} | v ≠ 0 ∧ 𝒟(v) < 3m} ⊆ ℐ_{3m²}`
(`main.tex` line 1127). -/
theorem indexSet3_subset_of_a2Degree_lt (m : ℕ) :
    {v ∈ dualFundDomA2 | v ≠ 0 ∧ a2Degree v < 3 * m} ⊆ indexSet3 m := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rintro v ⟨hv, hv0, hdeg⟩; refine ⟨hv, fun hmem ↦ ?_⟩
  rw [eq_nsmul_a2Coords hv] at hv0 hdeg hmem
  set k₀ := (a2Coords v).1; set k₁ := (a2Coords v).2
  rw [a2Degree_nsmul_add] at hdeg; rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨w, hw, hw_eq⟩ := hmem
  obtain ⟨j₁, j₂, hmod, ⟨r, rfl⟩, rfl⟩ := (mem_dual_rotHexLattice_iff w).mp hw
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw_eq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw_eq
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, nsmul_eq_mul, vec2_apply_zero,
    vec2_apply_one, dualGenV1_apply_zero, dualGenV1_apply_one, dualGenV2_apply_zero,
    dualGenV2_apply_one] at h0 h1
  have hk0_eq : (k₀ : ℤ) = m * (3 * r) := by
    have h1' : (m : ℝ) * ((3 * r : ℤ) : ℝ) = k₀ :=
      (div_left_inj₀ hne).mp (by linear_combination h1)
    exact_mod_cast h1'.symm
  have hk1_eq : (k₀ : ℤ) + 2 * k₁ = m * j₁ := by
    exact_mod_cast (by linarith : (k₀ : ℝ) + 2 * k₁ = m * j₁)
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
  have hknz : ¬(k₀ = 0 ∧ k₁ = 0) := fun ⟨h00, h01⟩ ↦ hv0 (by simp [h00, h01])
  have hm_pos : (0 : ℤ) < m := by omega
  have hr0 : 0 ≤ r := by nlinarith
  rcases (by omega : r = 0 ∨ 1 ≤ r) with rfl | hr_pos
  · have hk₀0 : k₀ = 0 := by omega
    have hj₁_pos : 1 ≤ j₁ := by nlinarith [show 0 < k₁ by omega]
    have hj₁_two : 2 ≤ j₁ := by omega
    nlinarith
  · nlinarith

/-- Tensor-degree truncation containment into `ℐ_{6m²}` (`main.tex` line 1151). -/
theorem indexSet6_subset_of_lt (m : ℕ) :
    {v | ∃ k₁ k₂ : ℕ, (k₁, k₂) ≠ (0, 0) ∧ k₁ < 2 * m ∧ k₂ < 3 * m ∧
      v = vec2 k₁ (k₂ / Real.sqrt 3)} ⊆ indexSet6 m := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rintro v ⟨k₁, k₂, hne0, hk1, hk2, rfl⟩; refine ⟨⟨k₁, k₂, rfl⟩, fun hmem ↦ ?_⟩
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem; obtain ⟨w, hw, hw_eq⟩ := hmem
  obtain ⟨j₁, j₂, hmod, ⟨r, rfl⟩, rfl⟩ := (mem_dual_rotHexLattice_iff w).mp hw
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hw_eq
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw_eq
  simp only [PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one] at h0 h1
  have hk1_eq : (k₁ : ℤ) = m * j₁ := by exact_mod_cast h0.symm
  have hk2_eq : (k₂ : ℤ) = m * (3 * r) := by
    have h1' : (m : ℝ) * ((3 * r : ℤ) : ℝ) = k₂ :=
      (div_left_inj₀ hne).mp (by linear_combination h1)
    exact_mod_cast h1'.symm
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
  have hknz : ¬(k₁ = 0 ∧ k₂ = 0) := fun ⟨h00, h01⟩ ↦ hne0 (Prod.ext h00 h01)
  have hm_pos : (0 : ℤ) < m := by omega
  have hr0 : 0 ≤ r := by nlinarith
  have hr_eq : r = 0 := by nlinarith
  subst hr_eq
  have hk₂0 : k₂ = 0 := by omega
  have hj₁_pos : 1 ≤ j₁ := by nlinarith [show 0 < k₁ by omega]
  have hj₁_two : 2 ≤ j₁ := by omega
  nlinarith

/-! ### 4. Base-Case Universal Optimality (`twoPointRect`, `omega2Star`, `omega3Star`) -/

private lemma isOptimalConfig_of_global_min {d n : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hmin : ∀ z, F x₀ ≤ F z)
    {ω : Fin n → EuclideanSpace ℝ (Fin d)}
    (hω : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, F (ω i - ω j) = F x₀) :
    IsOptimalConfig F ω := by
  rw [isOptimalConfig_iff]; intro ω'; rw [periodicEnergy_def, periodicEnergy_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ (hω i j hj).trans_le (hmin _)

/-- Two-point rectangular centroid configuration `{0, (r₁ / 2, ..., r_d / 2)}`
(`main.tex` line 1061). -/
def twoPointRect {d : ℕ} (r : Fin d → ℝ) : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  ![0, WithLp.toLp 2 fun i ↦ r i / 2]
theorem twoPointRect_def {d : ℕ} (r : Fin d → ℝ) :
    twoPointRect r = ![0, WithLp.toLp 2 fun i ↦ r i / 2] := rfl
@[simp] theorem twoPointRect_zero {d : ℕ} (r : Fin d → ℝ) : twoPointRect r 0 = 0 := rfl
@[simp] theorem twoPointRect_one {d : ℕ} (r : Fin d → ℝ) :
    twoPointRect r 1 = WithLp.toLp 2 fun i ↦ r i / 2 := rfl

/-- Universal optimality of `{0, (r₁ / 2, ..., r_d / 2)}` for any rectangular lattice
(`main.tex` line 1061). -/
theorem isLatticeUniversallyOptimal_twoPointRect {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    IsLatticeUniversallyOptimal (rectLattice r) (twoPointRect r) := by
  rw [isLatticeUniversallyOptimal_iff]; intro a ha
  let x₀ : EuclideanSpace ℝ (Fin d) := twoPointRect r 1
  have hfactor : ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      (∑' k : ℤ, Real.exp (-a * (z i + (k : ℝ) * r i) ^ 2)) =
        Real.sqrt (Real.pi / (a * r i ^ 2)) *
          thetaTilde (Real.pi / (a * r i ^ 2)) (Real.cos (2 * Real.pi * (z i / r i))) :=
    fun z i ↦ by
      have hexp : ∀ k : ℤ, -a * (z i + (k : ℝ) * r i) ^ 2 =
          -(a * r i ^ 2) * (z i / r i + (k : ℝ)) ^ 2 := fun k ↦ by
        have hdiv : z i / r i + (k : ℝ) = (z i + (k : ℝ) * r i) / r i := by
          field_simp [(hr i).ne']
        rw [hdiv, div_pow]; field_simp [(hr i).ne']
      simp_rw [hexp]
      rw [tsum_exp_neg_mul_sq_eq_jacobiTheta3 (mul_pos ha (sq_pos_of_pos (hr i))),
        ← thetaTilde_cos (div_pos Real.pi_pos (mul_pos ha (sq_pos_of_pos (hr i))))]
  have hprod_le : ∀ (s : Finset (Fin d)) {f g : Fin d → ℝ},
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact mul_le_mul (hfg j (Finset.mem_insert_self j s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf j (Finset.mem_insert_self j s)).trans (hfg j (Finset.mem_insert_self j s)))
  have hmin : ∀ z, gaussianPeriodicPotential a (rectLattice r) x₀ ≤
      gaussianPeriodicPotential a (rectLattice r) z := fun z ↦ by
    rw [gaussianPeriodicPotential_rectLattice ha (fun i ↦ (hr i).ne') x₀,
      gaussianPeriodicPotential_rectLattice ha (fun i ↦ (hr i).ne') z,
      Finset.prod_congr rfl fun i _ ↦ hfactor x₀ i, Finset.prod_congr rfl fun i _ ↦ hfactor z i]
    refine hprod_le Finset.univ (fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (thetaTilde_pos (div_pos Real.pi_pos (mul_pos ha (sq_pos_of_pos (hr i))))
        (Real.neg_one_le_cos _)).le) fun i _ ↦ ?_
    have ha_ri : 0 < Real.pi / (a * r i ^ 2) :=
      div_pos Real.pi_pos (mul_pos ha (sq_pos_of_pos (hr i)))
    have hx0_cos : Real.cos (2 * Real.pi * (x₀ i / r i)) = -1 := by
      have hxi : x₀ i / r i = 1 / 2 := by change (r i / 2) / r i = 1 / 2; field_simp [(hr i).ne']
      rw [hxi, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    rw [hx0_cos]
    exact mul_le_mul_of_nonneg_left ((strictMonoOn_thetaTilde ha_ri).monotoneOn
      ⟨le_rfl, by norm_num⟩ (Real.cos_mem_Icc _) (Real.neg_one_le_cos _)) (Real.sqrt_nonneg _)
  refine isOptimalConfig_of_global_min hmin fun i j hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.isValue, twoPointRect_zero, Fin.mk_one, zero_sub]
    have hneg : -x₀ = signFlip (fun _ ↦ true) x₀ + 0 := by ext k; simp
    rw [hneg]
    exact gaussianPeriodicPotential_sym_add a (rectLattice r)
      (coordReflGroup_le_pointSymGroup_rectLattice r (signFlip_mem_coordReflGroup _))
      (zero_mem _) x₀
  · simp [x₀]
  · exact absurd rfl hij

/-- `L`-universal optimality of `omega2Star` (`main.tex` line 1054). -/
theorem isLatticeUniversallyOptimal_omega2Star :
    IsLatticeUniversallyOptimal rectLatticeL omega2Star := by
  have heq : twoPointRect aL = omega2Star := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [rectLatticeL_def, ← heq]; exact isLatticeUniversallyOptimal_twoPointRect aL_pos

/-- Global minimum of `gaussianPeriodicPotential a hexLatticeA2` at `(1 / 2, √3 / 6)`. -/
theorem gaussianPeriodicPotential_hexLatticeA2_min {a : ℝ} (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 2)) :
    gaussianPeriodicPotential a hexLatticeA2 (vec2 (1 / 2) (Real.sqrt 3 / 6)) ≤
      gaussianPeriodicPotential a hexLatticeA2 z := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨y, hy, σ, hσ, v, hv, rfl⟩ := exists_mem_fundDomA2 z
  rw [gaussianPeriodicPotential_sym_add a hexLatticeA2 hσ hv y,
    gaussianPeriodicPotential_hexLatticeA2_eq_tildeFA2_cosTransform ha y,
    gaussianPeriodicPotential_hexLatticeA2_eq_tildeFA2_cosTransform ha]
  have hx0 : (cosTransform aL (vec2 (1 / 2) (Real.sqrt 3 / 6)) 0,
      cosTransform aL (vec2 (1 / 2) (Real.sqrt 3 / 6)) 1) = (-1, 1 / 2) := by
    rw [cosTransform_aL_apply_zero, cosTransform_aL_apply_one, vec2_apply_zero, vec2_apply_one,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show 2 * Real.pi * (Real.sqrt 3 / 6) / Real.sqrt 3 = Real.pi / 3 by field_simp [hs3]; ring,
      Real.cos_pi, Real.cos_pi_div_three]
  rw [hx0]
  obtain ⟨hy0, hy1, _⟩ := (mem_tildeDeltaA2_iff _).mp
    ((mem_image_cosTransform_fundDomA2_iff _).mp ⟨y, hy, rfl⟩)
  exact tildeFA2_neg_one_half_le ha hy0 hy1

/-- `A₂`-universal optimality of `omega3Star` (`main.tex` line 1123). -/
theorem isLatticeUniversallyOptimal_omega3Star :
    IsLatticeUniversallyOptimal hexLatticeA2 omega3Star := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hrhs : (cosTransform aL (vec2 (1 / 2) (Real.sqrt 3 / 6)) 0,
      cosTransform aL (vec2 (1 / 2) (Real.sqrt 3 / 6)) 1) = (-1, 1 / 2) := by
    rw [cosTransform_aL_apply_zero, cosTransform_aL_apply_one, vec2_apply_zero, vec2_apply_one,
      show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show 2 * Real.pi * (Real.sqrt 3 / 6) / Real.sqrt 3 = Real.pi / 3 by field_simp [hs3]; ring,
      Real.cos_pi, Real.cos_pi_div_three]
  have hneg_v : ∀ v : EuclideanSpace ℝ (Fin 2),
      (cosTransform aL (-v) 0, cosTransform aL (-v) 1) =
        (cosTransform aL v 0, cosTransform aL v 1) := fun v ↦ by
    rw [cosTransform_aL_apply_zero, cosTransform_aL_apply_one, cosTransform_aL_apply_zero,
      cosTransform_aL_apply_one, PiLp.neg_apply, PiLp.neg_apply,
      show 2 * Real.pi * -v 0 = -(2 * Real.pi * v 0) by ring,
      show 2 * Real.pi * -v 1 / Real.sqrt 3 = -(2 * Real.pi * v 1 / Real.sqrt 3) by ring,
      Real.cos_neg, Real.cos_neg]
  have hv2 : (cosTransform aL (omega3Star 2) 0, cosTransform aL (omega3Star 2) 1) =
      -(-1, 1 / 2) := by
    rw [omega3Star_two, cosTransform_aL_apply_zero, cosTransform_aL_apply_one, vec2_apply_zero,
      vec2_apply_one, show 2 * Real.pi * (Real.sqrt 3 / 3) / Real.sqrt 3 = 2 * Real.pi / 3 by
        field_simp [hs3], hc2pi3]; (ext <;> simp); norm_num
  have hv12 : (cosTransform aL (omega3Star 1 - omega3Star 2) 0,
      cosTransform aL (omega3Star 1 - omega3Star 2) 1) = (-1, 1 / 2) := by
    simp only [omega3Star_one, omega3Star_two, vec2_sub, cosTransform_aL_apply_zero,
      cosTransform_aL_apply_one, vec2_apply_zero, vec2_apply_one]
    rw [show 2 * Real.pi * (1 / 2 - 0 : ℝ) = Real.pi by ring,
      show 2 * Real.pi * (Real.sqrt 3 / 6 - Real.sqrt 3 / 3) / Real.sqrt 3 = -(Real.pi / 3) by
        field_simp [hs3]; ring, Real.cos_neg, Real.cos_pi, Real.cos_pi_div_three]
  rw [isLatticeUniversallyOptimal_iff]; intro a ha
  refine isOptimalConfig_of_global_min (gaussianPeriodicPotential_hexLatticeA2_min ha)
    fun i j hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [gaussianPeriodicPotential_hexLatticeA2_eq_tildeFA2_cosTransform ha,
    gaussianPeriodicPotential_hexLatticeA2_eq_tildeFA2_cosTransform ha, hrhs]
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj'⟩
  · exact absurd rfl hij
  · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, show (⟨1, hj'⟩ : Fin 3) = 1 from rfl,
      omega3Star_zero, zero_sub, hneg_v, omega3Star_one, hrhs]
  · rw [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, show (⟨2, hj'⟩ : Fin 3) = 2 from rfl,
      omega3Star_zero, zero_sub, hneg_v, hv2, tildeFA2_neg]
  · omega
  · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, show (⟨0, hj'⟩ : Fin 3) = 0 from rfl,
      omega3Star_one, omega3Star_zero, sub_zero, hrhs]
  · exact absurd rfl hij
  · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, show (⟨2, hj'⟩ : Fin 3) = 2 from rfl, hv12]
  · omega
  · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, show (⟨0, hj'⟩ : Fin 3) = 0 from rfl,
      omega3Star_zero, sub_zero, hv2, tildeFA2_neg]
  · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, show (⟨1, hj'⟩ : Fin 3) = 1 from rfl,
      show omega3Star 2 - omega3Star 1 = -(omega3Star 1 - omega3Star 2) by abel, hneg_v, hv12]
  · exact absurd rfl hij
  · omega
  all_goals omega

/-- `A₂`-universal optimality of the 2-point honeycomb configuration (`main.tex` line 1123). -/
theorem isLatticeUniversallyOptimal_honeycomb2Config :
    IsLatticeUniversallyOptimal hexLatticeA2 honeycomb2Config := by
  rw [isLatticeUniversallyOptimal_iff]; intro a ha
  refine isOptimalConfig_of_global_min (gaussianPeriodicPotential_hexLatticeA2_min ha)
    fun i j hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.isValue, honeycomb2Config_zero, Fin.mk_one, honeycomb2Config_one,
      zero_sub]
    have hneg : -vec2 (1 / 2) (Real.sqrt 3 / 6) =
        signFlip ![true, true] (vec2 (1 / 2) (Real.sqrt 3 / 6)) + 0 := by apply vec2_ext <;> simp
    rw [hneg]
    exact gaussianPeriodicPotential_sym_add a hexLatticeA2
      (coordReflGroup_le_pointSymGroup_hexLatticeA2 (signFlip_mem_coordReflGroup _))
      (zero_mem _) _
  · simp
  · exact absurd rfl hij

/-! ### 5. Four-Point and Six-Point Magic-Interpolant Bridges for Wave 3 -/

private def orbitIndicator {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [Fintype (pointSymGroup Φ)] (v₀ v : ZLattice.dual Φ) : ℝ :=
  ((Finset.univ.filter fun σ : pointSymGroup Φ ↦ σ • v₀ = v).card : ℝ) /
    (Fintype.card (pointSymGroup Φ) : ℝ)

private lemma orbitIndicator_nonneg {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [Fintype (pointSymGroup Φ)] (v₀ v : ZLattice.dual Φ) : 0 ≤ orbitIndicator Φ v₀ v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma orbitIndicator_zero_of_ne_zero {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [Fintype (pointSymGroup Φ)] {v : ZLattice.dual Φ} (hv : v ≠ 0) :
    orbitIndicator Φ 0 v = 0 := by simp [orbitIndicator, hv.symm]

private lemma orbitIndicator_eq_zero_of_not_orbit {d : ℕ}
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [Fintype (pointSymGroup Φ)]
    (v₀ v : ZLattice.dual Φ) (h : ∀ σ : pointSymGroup Φ, σ • v₀ ≠ v) :
    orbitIndicator Φ v₀ v = 0 := by simp [orbitIndicator, h]

private lemma orbitIndicator_smul {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [Fintype (pointSymGroup Φ)] (v₀ : ZLattice.dual Φ) (τ : pointSymGroup Φ)
    (v : ZLattice.dual Φ) : orbitIndicator Φ v₀ (τ • v) = orbitIndicator Φ v₀ v := by
  dsimp only [orbitIndicator]; congr 2
  refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
    fun σ hσ ↦ ⟨τ * σ, ?_, by group⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [mul_smul, hσ, inv_smul_smul]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rw [mul_smul, hσ]

private lemma summable_abs_orbitIndicator_sum {d r : ℕ}
    (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [Fintype (pointSymGroup Φ)]
    (α : Fin r → ℝ) (w : Fin r → ZLattice.dual Φ) :
    Summable fun v : ZLattice.dual Φ ↦ |∑ k : Fin r, α k * orbitIndicator Φ (w k) v| := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.biUnion fun k : Fin r ↦
    Finset.univ.image fun σ : pointSymGroup Φ ↦ σ • w k) fun v hv ↦ ?_
  have hz : ∀ k : Fin r, orbitIndicator Φ (w k) v = 0 := fun k ↦
    orbitIndicator_eq_zero_of_not_orbit Φ (w k) v fun σ hσ ↦ hv <| Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩⟩
  simp [hz]

private lemma tsum_orbitIndicator_fourier {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [Fintype (pointSymGroup Φ)] (v₀ : ZLattice.dual Φ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑' v : ZLattice.dual Φ, (orbitIndicator Φ v₀ v : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ)) =
      symBasis (pointSymGroup Φ) (v₀ : EuclideanSpace ℝ (Fin d)) x := by
  classical
  let S : Finset (ZLattice.dual Φ) := Finset.univ.image fun σ : pointSymGroup Φ ↦ σ • v₀
  rw [tsum_eq_sum (s := S) fun v hv ↦ by
    have hz := orbitIndicator_eq_zero_of_not_orbit Φ v₀ v fun σ hσ ↦
      hv (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)
    simp [hz]]
  rw [symBasis_def]
  have hfib : (∑ σ ∈ (Finset.univ : Finset (pointSymGroup Φ)),
      Complex.exp (2 * Real.pi * Complex.I * ⟪σ.1 v₀.1, x⟫_ℝ)) =
      ∑ v ∈ S, ((Finset.univ.filter fun σ : pointSymGroup Φ ↦ σ • v₀ = v).card : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : pointSymGroup Φ ↦ σ • v₀)
      (fun σ _ ↦ Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have heq : ∀ σ ∈ Finset.univ.filter (fun σ : pointSymGroup Φ ↦ σ • v₀ = v),
        Complex.exp (2 * Real.pi * Complex.I * ⟪σ.1 v₀.1, x⟫_ℝ) =
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) :=
      fun σ hσ ↦ by rw [← coe_pointSym_smul_dual, (Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp [orbitIndicator]; push_cast; ring

private lemma summable_fourier_orbitIndicator {d : ℕ} (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [Fintype (pointSymGroup Φ)] (v₀ : ZLattice.dual Φ) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun v : ZLattice.dual Φ ↦ (orbitIndicator Φ v₀ v : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫_ℝ) := by
  classical
  exact summable_of_ne_finset_zero (s := Finset.univ.image fun σ : pointSymGroup Φ ↦ σ • v₀)
    fun v hv ↦ by
      have hz := orbitIndicator_eq_zero_of_not_orbit Φ v₀ v fun σ hσ ↦
        hv (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩)
      simp [hz]

private lemma smul_mem_smul_dual {d : ℕ} {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (hSym : pointSymGroup Φ ≤ pointSymGroup Λ) (m : ℕ) (σ : pointSymGroup Φ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ (m : ℝ) • ZLattice.dual Λ) :
    σ.1.symm u ∈ (m : ℝ) • ZLattice.dual Λ := by
  rw [Submodule.mem_smul_pointwise_iff_exists] at hu ⊢
  obtain ⟨w, hw, rfl⟩ := hu; refine ⟨σ.1.symm w, ?_, by simp⟩
  have hσ_inv : (⟨σ.1, hSym σ.2⟩ : pointSymGroup Λ)⁻¹.1 = σ.1.symm := rfl
  rw [← hσ_inv]
  exact (pointSymGroup_le_pointSymGroup_dual Λ (⟨σ.1, hSym σ.2⟩ : pointSymGroup Λ)⁻¹.2 _).mpr hw

/-- Ready-to-apply four-point magic-interpolant bridge (`main.tex` Section 3.3 & Section 4):
any linear interpolant `tildeFA2 a (-1, 1) + b₁ t₂ (t₁ + t₂) ≤ tildeFA2 a (t₁, t₂)` on
`tildeDeltaA2` with `0 ≤ b₁` certifies `F_{a, A₂}`-optimality of every coset configuration `ω`
representing `((1 / 2) A₂) ⧸ A₂`. -/
theorem isOptimalConfig_fourPoint_of_interpolant {a b₁ : ℝ} (ha : 0 < a) (hb₁ : 0 ≤ b₁)
    (hle_delta : ∀ p ∈ tildeDeltaA2, tildeFA2 a (-1, 1) + b₁ * p.2 * (p.1 + p.2) ≤ tildeFA2 a p)
    {ω : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hω : IsCosetReps hexLatticeA2 ((2 : ℝ)⁻¹ • hexLatticeA2) ω) :
    IsOptimalConfig (gaussianPeriodicPotential a hexLatticeA2) ω := by
  let v₁ : ZLattice.dual hexLatticeA2 := ⟨dualGenV1, dualGenV1_mem_dual⟩
  let α : Fin 2 → ℝ := ![tildeFA2 a (-1, 1) + b₁ / 2, (3 / 2 : ℝ) * b₁]
  let w : Fin 2 → ZLattice.dual hexLatticeA2 := ![0, v₁]
  let c : ZLattice.dual hexLatticeA2 → ℝ :=
    fun v ↦ ∑ k : Fin 2, α k * orbitIndicator hexLatticeA2 (w k) v
  let g_tilde : (Fin 2 → ℝ) → ℝ := fun t ↦ tildeFA2 a (-1, 1) + b₁ * t 1 * (t 0 + t 1)
  have hω' : IsCosetReps hexLatticeA2 (((2 : ℕ) : ℝ)⁻¹ • hexLatticeA2) ω := by simpa using hω
  refine isOptimalConfig_of_magic_interpolant (m := 2) hexLatticeA2 hexLatticeA2 le_rfl
    coordReflGroup_le_pointSymGroup_hexLatticeA2 le_rfl (by decide) aL_pos
    (rectLatticeL_def ▸ rectLatticeL_le_hexLatticeA2)
    (fun _ hσ _ hv x ↦ gaussianPeriodicPotential_sym_add a hexLatticeA2 hσ hv x)
    fundDomA2 exists_mem_fundDomA2 c ?_ (summable_abs_orbitIndicator_sum hexLatticeA2 α w)
    (fun σ v ↦ by simp only [c, orbitIndicator_smul]) g_tilde ?_ ?_ hω' ?_ ?_
  · intro v hv0; dsimp only [c]; rw [Fin.sum_univ_two]
    simp only [α, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      orbitIndicator_zero_of_ne_zero hexLatticeA2 hv0, mul_zero, zero_add]
    exact mul_nonneg (by positivity) (orbitIndicator_nonneg _ _ _)
  · intro x
    have hsum0 := (summable_fourier_orbitIndicator hexLatticeA2 (w 0) x).mul_left (α 0 : ℂ)
    have hsum1 := (summable_fourier_orbitIndicator hexLatticeA2 (w 1) x).mul_left (α 1 : ℂ)
    have hfun : (fun v ↦ (c v : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ)) =
        fun v ↦ (α 0 : ℂ) * ((orbitIndicator hexLatticeA2 (w 0) v : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ)) +
          (α 1 : ℂ) * ((orbitIndicator hexLatticeA2 (w 1) v : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ)) := by
      ext v; simp only [c, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]; ring
    rw [hfun, hsum0.tsum_add hsum1, tsum_mul_left, tsum_mul_left,
      tsum_orbitIndicator_fourier, tsum_orbitIndicator_fourier]
    simp only [α, w, v₁, Matrix.cons_val_zero, Matrix.cons_val_one, ZeroMemClass.coe_zero,
      symBasis_zero_left, symBasis_hexLatticeA2_dualGenV1, g_tilde]
    push_cast; ring
  · intro t ht
    have hmem : (t 0, t 1) ∈ tildeDeltaA2 := (mem_image_cosTransform_fundDomA2_iff t).mp ht
    obtain ⟨ht0, ht1, _⟩ := (mem_tildeDeltaA2_iff _).mp hmem
    have ht_all : ∀ i : Fin 2, t i ∈ Set.Icc (-1) 1 := fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact ht0
      · exact ⟨by linarith [ht1.1], ht1.2⟩
    rw [gaussianPeriodicPotential_hexLatticeA2_invCosTransform ha ht_all]
    exact hle_delta (t 0, t 1) hmem
  · intro v hv0 hmem; dsimp only [c]; rw [Fin.sum_univ_two]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
      orbitIndicator_zero_of_ne_zero hexLatticeA2 hv0, mul_zero, zero_add]
    have hnot : ∀ σ : pointSymGroup hexLatticeA2, σ • v₁ ≠ v := fun σ hσ ↦ by
      have hv1_mem : dualGenV1 ∈ ((2 : ℕ) : ℝ) • ZLattice.dual hexLatticeA2 := by
        have hcoe : (σ • v₁ : ZLattice.dual hexLatticeA2).1 = v.1 := congrArg Subtype.val hσ
        rw [coe_pointSym_smul_dual] at hcoe
        simpa [← hcoe] using smul_mem_smul_dual (le_refl (pointSymGroup hexLatticeA2)) 2 σ hmem
      exact (indexSet1_subset_of_a2Degree_lt 2 ⟨dualGenV1_mem_dualFundDomA2,
        fun h ↦ by have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at this,
        by simp⟩).2 hv1_mem
    rw [orbitIndicator_eq_zero_of_not_orbit _ _ _ hnot, mul_zero]
  · intro t ht
    rw [Nat.cast_ofNat, image_cosTransform_omega4_nodes, Set.mem_singleton_iff] at ht; subst ht
    have ht_all : ∀ i : Fin 2, (![-1, 1] : Fin 2 → ℝ) i ∈ Set.Icc (-1) 1 := fun i ↦ by
      fin_cases i <;> simp
    rw [gaussianPeriodicPotential_hexLatticeA2_invCosTransform ha ht_all]; simp [g_tilde]

/-- Specialization of `isOptimalConfig_fourPoint_of_interpolant` to `omega4Star`. -/
theorem isOptimalConfig_omega4Star_of_interpolant {a b₁ : ℝ} (ha : 0 < a) (hb₁ : 0 ≤ b₁)
    (hle_delta : ∀ p ∈ tildeDeltaA2, tildeFA2 a (-1, 1) + b₁ * p.2 * (p.1 + p.2) ≤ tildeFA2 a p) :
    IsOptimalConfig (gaussianPeriodicPotential a hexLatticeA2) omega4Star :=
  isOptimalConfig_fourPoint_of_interpolant ha hb₁ hle_delta isCosetReps_omega4Star

private lemma symBasis_rectLatticeL_eval (k₁ k₂ : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    symBasis (pointSymGroup rectLatticeL) (vec2 k₁ (k₂ / Real.sqrt 3)) x =
      (Real.cos (k₁ * (2 * Real.pi * x 0)) *
        Real.cos (k₂ * (2 * Real.pi * x 1 / Real.sqrt 3)) : ℂ) := by
  have hgrp : ∀ (H G : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)))
      [Fintype H] [Fintype G], H = G →
      symBasis H (vec2 k₁ (k₂ / Real.sqrt 3)) x = symBasis G (vec2 k₁ (k₂ / Real.sqrt 3)) x := by
    rintro H _ _ _ rfl; convert rfl
  rw [hgrp _ _ pointSymGroup_rectLatticeL_eq_coordReflGroup, symBasis_coordReflGroup_eq_prod_cos,
    Fin.prod_univ_two, vec2_apply_zero, vec2_apply_one]
  congr 1 <;> congr 2 <;> ring

/-- Ready-to-apply six-point magic-interpolant bridge (`main.tex` Section 3.6 & Section 5):
any degree-`(1, 2)` interpolant `g̃(t₁, t₂) = b₀₀ + b₁₀ t₁ + b₀₁ t₂ + b₁₁ t₁ t₂ + b₀₂ t₂²` with
nonnegative non-constant coefficients satisfying `g̃ ≤ tildeFL a` on `[-1, 1]²` and agreeing with
`tildeFL a` at `(-1, -1)`, `(1, -1 / 2)`, and `(-1, 1 / 2)` certifies `F_{a, L}`-optimality of
every coset configuration `ω` representing `rotHexLattice ⧸ rectLatticeL`. -/
theorem isOptimalConfig_sixPoint_of_interpolant {a b₀₀ b₁₀ b₀₁ b₁₁ b₀₂ : ℝ} (ha : 0 < a)
    (hb₁₀ : 0 ≤ b₁₀) (hb₀₁ : 0 ≤ b₀₁) (hb₁₁ : 0 ≤ b₁₁) (hb₀₂ : 0 ≤ b₀₂)
    (hle : ∀ t₁ ∈ Set.Icc (-1) 1, ∀ t₂ ∈ Set.Icc (-1) 1,
      b₀₀ + b₁₀ * t₁ + b₀₁ * t₂ + b₁₁ * t₁ * t₂ + b₀₂ * t₂ ^ 2 ≤ tildeFL a (t₁, t₂))
    (heq₁ : b₀₀ + b₁₀ * (-1) + b₀₁ * (-1) + b₁₁ * (-1) * (-1) + b₀₂ * (-1) ^ 2 =
      tildeFL a (-1, -1))
    (heq₂ : b₀₀ + b₁₀ * 1 + b₀₁ * (-1 / 2) + b₁₁ * 1 * (-1 / 2) + b₀₂ * (-1 / 2) ^ 2 =
      tildeFL a (1, -1 / 2))
    (heq₃ : b₀₀ + b₁₀ * (-1) + b₀₁ * (1 / 2) + b₁₁ * (-1) * (1 / 2) + b₀₂ * (1 / 2) ^ 2 =
      tildeFL a (-1, 1 / 2))
    {ω : Fin 6 → EuclideanSpace ℝ (Fin 2)} (hω : IsCosetReps rectLatticeL rotHexLattice ω) :
    IsOptimalConfig (gaussianPeriodicPotential a rectLatticeL) ω := by
  have hd_mem : ∀ k₁ k₂ : ℕ, vec2 k₁ (k₂ / Real.sqrt 3) ∈ ZLattice.dual rectLatticeL :=
    fun k₁ k₂ ↦ dualFundDomL_subset_dual ⟨k₁, k₂, rfl⟩
  let w : Fin 5 → ZLattice.dual rectLatticeL :=
    ![0, ⟨vec2 (1 : ℕ) ((0 : ℕ) / Real.sqrt 3), hd_mem 1 0⟩,
      ⟨vec2 (0 : ℕ) ((1 : ℕ) / Real.sqrt 3), hd_mem 0 1⟩,
      ⟨vec2 (1 : ℕ) ((1 : ℕ) / Real.sqrt 3), hd_mem 1 1⟩,
      ⟨vec2 (0 : ℕ) ((2 : ℕ) / Real.sqrt 3), hd_mem 0 2⟩]
  let α : Fin 5 → ℝ := ![b₀₀ + b₀₂ / 2, b₁₀, b₀₁, b₁₁, b₀₂ / 2]
  let c : ZLattice.dual rectLatticeL → ℝ :=
    fun v ↦ ∑ k : Fin 5, α k * orbitIndicator rectLatticeL (w k) v
  let g_tilde : (Fin 2 → ℝ) → ℝ :=
    fun t ↦ b₀₀ + b₁₀ * t 0 + b₀₁ * t 1 + b₁₁ * t 0 * t 1 + b₀₂ * t 1 ^ 2
  have hω' : IsCosetReps rectLatticeL (((1 : ℕ) : ℝ)⁻¹ • rotHexLattice) ω := by simpa using hω
  refine isOptimalConfig_of_magic_interpolant (m := 1) rectLatticeL rotHexLattice
    rectLatticeL_le_rotHexLattice (pointSymGroup_rectLatticeL_eq_coordReflGroup ▸ le_rfl)
    pointSymGroup_rectLatticeL_le_rotHexLattice (by decide) aL_pos (rectLatticeL_def ▸ le_rfl)
    (fun _ hσ _ hv x ↦ gaussianPeriodicPotential_sym_add a rectLatticeL hσ hv x)
    fundDomL exists_mem_fundDomL c ?_ (summable_abs_orbitIndicator_sum rectLatticeL α w)
    (fun σ v ↦ by simp only [c, orbitIndicator_smul]) g_tilde ?_ ?_ hω' ?_ ?_
  · intro v hv0; dsimp only [c]; rw [Fin.sum_univ_five]
    simp only [α, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      orbitIndicator_zero_of_ne_zero rectLatticeL hv0, mul_zero, zero_add]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hb₁₀ (orbitIndicator_nonneg _ _ _))
      (mul_nonneg hb₀₁ (orbitIndicator_nonneg _ _ _)))
      (mul_nonneg hb₁₁ (orbitIndicator_nonneg _ _ _)))
      (mul_nonneg (by positivity) (orbitIndicator_nonneg _ _ _))
  · intro x
    have hsum : ∀ k : Fin 5, Summable fun v : ZLattice.dual rectLatticeL ↦
        (α k : ℂ) * ((orbitIndicator rectLatticeL (w k) v : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ)) :=
      fun k ↦ (summable_fourier_orbitIndicator rectLatticeL (w k) x).mul_left (α k : ℂ)
    have hfun : (fun v ↦ (c v : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ)) =
        fun v ↦ ∑ k : Fin 5, (α k : ℂ) * ((orbitIndicator rectLatticeL (w k) v : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪(v : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ)) := by
      ext v; simp only [c, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
    rw [hfun, Summable.tsum_finsetSum fun k _ ↦ hsum k]
    simp_rw [tsum_mul_left, tsum_orbitIndicator_fourier]
    simp only [Fin.sum_univ_five, α, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, ZeroMemClass.coe_zero, symBasis_zero_left]
    rw [symBasis_rectLatticeL_eval, symBasis_rectLatticeL_eval, symBasis_rectLatticeL_eval,
      symBasis_rectLatticeL_eval]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, Real.cos_zero,
      Real.cos_two_mul, ← cosTransform_aL_apply_zero, ← cosTransform_aL_apply_one, g_tilde]
    push_cast; ring
  · intro t ht; rw [image_cosTransform_fundDomL] at ht
    have ht_all : ∀ i : Fin 2, t i ∈ Set.Icc (-1) 1 := fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact ht.1
      · exact ht.2
    rw [gaussianPeriodicPotential_rectLatticeL_invCosTransform ha ht_all]
    exact hle (t 0) ht.1 (t 1) ht.2
  · intro v hv0 hmem
    have hnot_mem : ∀ k : Fin 5, k ≠ 0 → ∀ σ : pointSymGroup rectLatticeL, σ • w k ≠ v := by
      intro k hk0 σ hσ
      have hwk_mem : (w k).1 ∈ ((1 : ℕ) : ℝ) • ZLattice.dual rotHexLattice := by
        have hcoe : (σ • w k : ZLattice.dual rectLatticeL).1 = v.1 := congrArg Subtype.val hσ
        rw [coe_pointSym_smul_dual] at hcoe
        simpa [← hcoe] using
          smul_mem_smul_dual pointSymGroup_rectLatticeL_le_rotHexLattice 1 σ hmem
      rcases k with ⟨_ | _ | _ | _ | _ | k, hk⟩
      · exact absurd rfl hk0
      · exact (indexSet6_subset_of_lt 1 ⟨1, 0, by decide, by decide, by decide, rfl⟩).2 hwk_mem
      · exact (indexSet6_subset_of_lt 1 ⟨0, 1, by decide, by decide, by decide, rfl⟩).2 hwk_mem
      · exact (indexSet6_subset_of_lt 1 ⟨1, 1, by decide, by decide, by decide, rfl⟩).2 hwk_mem
      · exact (indexSet6_subset_of_lt 1 ⟨0, 2, by decide, by decide, by decide, rfl⟩).2 hwk_mem
      · omega
    have hw0 : w 0 = 0 := rfl
    dsimp only [c]; rw [Fin.sum_univ_five, hw0]
    simp only [orbitIndicator_zero_of_ne_zero rectLatticeL hv0,
      orbitIndicator_eq_zero_of_not_orbit _ _ _ (hnot_mem 1 (by decide)),
      orbitIndicator_eq_zero_of_not_orbit _ _ _ (hnot_mem 2 (by decide)),
      orbitIndicator_eq_zero_of_not_orbit _ _ _ (hnot_mem 3 (by decide)),
      orbitIndicator_eq_zero_of_not_orbit _ _ _ (hnot_mem 4 (by decide)), mul_zero, add_zero]
  · intro t ht
    have ht_dom : t ∈ cosTransform aL '' fundDomL := by
      have h1 := ht.1; simp only [Nat.cast_one, inv_one, one_smul] at h1
      exact Set.image_mono Set.inter_subset_right h1
    rw [image_cosTransform_fundDomL] at ht_dom
    have ht_all : ∀ i : Fin 2, t i ∈ Set.Icc (-1) 1 := fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact ht_dom.1
      · exact ht_dom.2
    rw [gaussianPeriodicPotential_rectLatticeL_invCosTransform ha ht_all]
    have hpair : (t 0, t 1) ∈ ({(-1, -1), (1, -1 / 2), (-1, 1 / 2)} : Set (ℝ × ℝ)) := by
      rw [← image_cosTransform_omega6_nodes]; exact ⟨t, by simpa using ht, rfl⟩
    rcases hpair with hp | hp | hp <;> obtain ⟨h0, h1⟩ := Prod.mk.inj hp <;>
      dsimp [g_tilde] <;> rw [h0, h1]
    · exact heq₁
    · exact heq₂
    · exact heq₃

/-- Specialization of `isOptimalConfig_sixPoint_of_interpolant` to `omega6Star`. -/
theorem isOptimalConfig_omega6Star_of_interpolant {a b₀₀ b₁₀ b₀₁ b₁₁ b₀₂ : ℝ} (ha : 0 < a)
    (hb₁₀ : 0 ≤ b₁₀) (hb₀₁ : 0 ≤ b₀₁) (hb₁₁ : 0 ≤ b₁₁) (hb₀₂ : 0 ≤ b₀₂)
    (hle : ∀ t₁ ∈ Set.Icc (-1) 1, ∀ t₂ ∈ Set.Icc (-1) 1,
      b₀₀ + b₁₀ * t₁ + b₀₁ * t₂ + b₁₁ * t₁ * t₂ + b₀₂ * t₂ ^ 2 ≤ tildeFL a (t₁, t₂))
    (heq₁ : b₀₀ + b₁₀ * (-1) + b₀₁ * (-1) + b₁₁ * (-1) * (-1) + b₀₂ * (-1) ^ 2 =
      tildeFL a (-1, -1))
    (heq₂ : b₀₀ + b₁₀ * 1 + b₀₁ * (-1 / 2) + b₁₁ * 1 * (-1 / 2) + b₀₂ * (-1 / 2) ^ 2 =
      tildeFL a (1, -1 / 2))
    (heq₃ : b₀₀ + b₁₀ * (-1) + b₀₁ * (1 / 2) + b₁₁ * (-1) * (1 / 2) + b₀₂ * (1 / 2) ^ 2 =
      tildeFL a (-1, 1 / 2)) :
    IsOptimalConfig (gaussianPeriodicPotential a rectLatticeL) omega6Star :=
  isOptimalConfig_sixPoint_of_interpolant ha hb₁₀ hb₀₁ hb₁₁ hb₀₂ hle heq₁ heq₂ heq₃
    isCosetReps_omega6Star

end

end Papers.arxiv_2307_15822

