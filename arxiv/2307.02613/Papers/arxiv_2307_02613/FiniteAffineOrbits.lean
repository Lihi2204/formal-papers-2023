module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Finite Coxeter Orbits and Affine `(A₂)_0` Coxeter Orbits

This module formalizes Subsections 2.1 and 2.2 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. **Finite-dimensional Coxeter orbits (§2.1)**: exact orbit formulas and orders for `σ_{A2}`
   (order 3, plus `σ̃_{A2}`, `σ̂_{A2}`, `σ̄_{A2}`), `σ_{A3}` (order 4), `σ_{A4}` (order 5),
   and `σ_{A12}` (order 6), both in the Coxeter group `a2ExtCoxeterMatrix.Group` and on the
   generic `(A₂)_{-2}` root `α = p α_{-2} + q α_{-1} + l α_0 + m α_1 + n α_2`.
2. **Affine `(A₂)_0` Coxeter orbits (§2.2)**: the integer unit `sigmaAUnit`, its two-sided
   4th-order matrix recurrence `M^{k+4} = 2 M^{k+3} - 2 M^{k+1} + M^k` (Eq. (269)),
   factorization of `X^4 - 2 X^3 + 2 X - 1 = (X + 1)(X - 1)^3`, the closed-form polynomial and
   alternating formula for `σ_a^k(α)` for all `k : ℤ` (Eqs. (284–293)), and proof that `σ_a`
   has infinite order.

## Source correspondence

* `LorentzianWeyl.tex` §§2.1–2.2 (Eqs. (148–295)).

## Formalization Notes

* Eq. (269) prints `b_\nu^\mu(k - 3)` as a typo for `a_\nu^\mu(k - 3)`; the corrected recurrence
  `a(k + 1) = 2 a(k) - 2 a(k - 2) + a(k - 3)` is verified for all `k : ℤ`.
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap
open scoped Matrix

private lemma vec5_ext {α : Type*} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : α}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    ![a₀, a₁, a₂, a₃, a₄] = ![b₀, b₁, b₂, b₃, b₄] := by
  ext i
  fin_cases i <;> assumption

private lemma fin5_fun_ext {α : Type*} {f g : Fin 5 → α}
    (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (h₂ : f 2 = g 2) (h₃ : f 3 = g 3) (h₄ : f 4 = g 4) :
    f = g := by
  ext i
  fin_cases i <;> assumption

private lemma a2Ext_commute {i j : Fin 5} (hij : a2ExtCoxeterMatrix i j = 2) :
    a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j =
      a2ExtCoxeterMatrix.simple j * a2ExtCoxeterMatrix.simple i := by
  have sinv (k : Fin 5) : (a2ExtCoxeterMatrix.simple k)⁻¹ = a2ExtCoxeterMatrix.simple k :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple k
  have hp : (a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j) ^ 2 = 1 := by
    have h := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow i j
    change (a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j) ^
      (a2ExtCoxeterMatrix i j) = 1 at h
    rwa [hij] at h
  have hp' : (a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j) *
      (a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j) = 1 := by
    simpa only [sq] using hp
  have hinv := mul_eq_one_iff_eq_inv.mp hp'
  rw [hinv, mul_inv_rev, sinv, sinv]

private lemma a2Ext_commute_0_2 :
    a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 2 =
      a2ExtCoxeterMatrix.simple 2 * a2ExtCoxeterMatrix.simple 0 :=
  a2Ext_commute (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)

private lemma a2Ext_commute_0_3 :
    a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 3 =
      a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 0 :=
  a2Ext_commute (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)

private lemma a2Ext_commute_1_3 :
    a2ExtCoxeterMatrix.simple 1 * a2ExtCoxeterMatrix.simple 3 =
      a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 1 :=
  a2Ext_commute (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)

private lemma a2Ext_braid (i j : Fin 5) (hij : a2ExtCoxeterMatrix i j = 3) :
    a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j * a2ExtCoxeterMatrix.simple i =
      a2ExtCoxeterMatrix.simple j * a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j := by
  have sinv (k : Fin 5) : (a2ExtCoxeterMatrix.simple k)⁻¹ = a2ExtCoxeterMatrix.simple k :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple k
  have h := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow i j
  change (a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j) ^
    (a2ExtCoxeterMatrix i j) = 1 at h
  rw [hij, pow_three] at h
  have h' : (a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j *
      a2ExtCoxeterMatrix.simple i) * (a2ExtCoxeterMatrix.simple j *
      a2ExtCoxeterMatrix.simple i * a2ExtCoxeterMatrix.simple j) = 1 := by
    simpa only [mul_assoc] using h
  have hinv := mul_eq_one_iff_eq_inv.mp h'
  rw [hinv, mul_inv_rev, mul_inv_rev, sinv, sinv, mul_assoc]

/-- Order-3 relation `σ_{A2}^3 = 1` and its three `A_2` siblings on the Dynkin diagram. -/
theorem sigmaA2_pow_three :
    sigmaA2 ^ 3 = 1 ∧ sigmaA2Tilde ^ 3 = 1 ∧ sigmaA2Hat ^ 3 = 1 ∧ sigmaA2Bar ^ 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sigmaA2_def]
    have h := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow 3 4
    rwa [CoxeterMatrix.toCoxeterSystem_simple,
      show a2ExtCoxeterMatrix 3 4 = 3 by
        rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide] at h
  · rw [sigmaA2Tilde_def]
    have h := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow 0 1
    rwa [CoxeterMatrix.toCoxeterSystem_simple,
      show a2ExtCoxeterMatrix 0 1 = 3 by
        rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide] at h
  · rw [sigmaA2Hat_def]
    have h := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow 2 3
    rwa [CoxeterMatrix.toCoxeterSystem_simple,
      show a2ExtCoxeterMatrix 2 3 = 3 by
        rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide] at h
  · rw [sigmaA2Bar_def]
    have h := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_pow 1 2
    rwa [CoxeterMatrix.toCoxeterSystem_simple,
      show a2ExtCoxeterMatrix 1 2 = 3 by
        rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide] at h

/-- Explicit `A_2` Coxeter orbit formulas (Eqs. (152–154)). -/
theorem sigmaA2_orbit (p q l m n : ℤ) :
    let α := a2ExtRootVec ![p, q, l, m, n]
    a2ExtWeylRep sigmaA2 α = a2ExtRootVec ![p, q, l, 2 * l - n, l + m - n] ∧
    a2ExtWeylRep (sigmaA2 ^ 2) α = a2ExtRootVec ![p, q, l, l - m + n, 2 * l - m] ∧
    a2ExtWeylRep (sigmaA2 ^ 3) α = α := by
  intro α
  have step : ∀ p' q' l' m' n' : ℤ,
      a2ExtWeylRep sigmaA2 (a2ExtRootVec ![p', q', l', m', n']) =
        a2ExtRootVec ![p', q', l', 2 * l' - n', l' + m' - n'] := by
    intro p' q' l' m' n'
    rw [sigmaA2_def, map_mul, mul_apply_eq_comp, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.2.2.2,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.2.2.1]
    congr 1; apply vec5_ext <;> ring
  have h1 := step p q l m n
  have h2 : a2ExtWeylRep (sigmaA2 ^ 2) α = a2ExtRootVec ![p, q, l, l - m + n, 2 * l - m] := by
    rw [sq, map_mul, mul_apply_eq_comp, h1, step]
    congr 1; apply vec5_ext <;> ring
  exact ⟨h1, h2, by rw [sigmaA2_pow_three.1, map_one, FunLike.coe_one_eq_id, id_eq]⟩

/-- Order-4 relation `σ_{A3}^4 = 1` in `W((A₂)_{-2})`. -/
theorem sigmaA3_pow_four : sigmaA3 ^ 4 = 1 := by
  let s0 := a2ExtCoxeterMatrix.simple 0
  let s1 := a2ExtCoxeterMatrix.simple 1
  let s2 := a2ExtCoxeterMatrix.simple 2
  have hc02 : s0 * s2 = s2 * s0 := a2Ext_commute_0_2
  have hb01 : s0 * s1 * s0 = s1 * s0 * s1 :=
    a2Ext_braid 0 1 (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)
  have hb12 : s1 * s2 * s1 = s2 * s1 * s2 :=
    a2Ext_braid 1 2 (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)
  have hsq0 : s0 * s0 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 0
  have hsq1 : s1 * s1 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 1
  have hsq2 : s2 * s2 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 2
  have h2 : (s0 * s2 * s1) ^ 2 = s1 * s0 * s1 * s2 * s1 * s0 := by
    calc
      (s0 * s2 * s1) ^ 2 = s0 * s2 * s1 * (s0 * s2) * s1 := by simp only [sq, mul_assoc]
      _ = s0 * s2 * s1 * (s2 * s0) * s1 := by rw [hc02]
      _ = s0 * (s2 * s1 * s2) * s0 * s1 := by simp only [mul_assoc]
      _ = s0 * (s1 * s2 * s1) * s0 * s1 := by rw [← hb12]
      _ = s0 * s1 * s2 * (s1 * s0 * s1) := by simp only [mul_assoc]
      _ = s0 * s1 * s2 * (s0 * s1 * s0) := by rw [← hb01]
      _ = s0 * s1 * (s2 * s0) * s1 * s0 := by simp only [mul_assoc]
      _ = (s0 * s1 * s0) * s2 * s1 * s0 := by rw [← hc02]; simp only [mul_assoc]
      _ = s1 * s0 * s1 * s2 * s1 * s0 := by rw [hb01]
  have h4 : (s0 * s2 * s1) ^ 4 = ((s0 * s2 * s1) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [sigmaA3_def]
  change (s0 * s2 * s1) ^ 4 = 1
  rw [h4, h2]
  calc
    (s1 * s0 * s1 * s2 * s1 * s0) ^ 2
      = s1 * s0 * s1 * s2 * s1 * (s0 * s1 * s0) * s1 * s2 * s1 * s0 := by
          simp only [sq, mul_assoc]
    _ = s1 * s0 * s1 * s2 * s1 * (s1 * s0 * s1) * s1 * s2 * s1 * s0 := by rw [hb01]
    _ = s1 * s0 * s1 * s2 * (s1 * s1) * s0 * (s1 * s1) * s2 * s1 * s0 := by
          simp only [mul_assoc]
    _ = s1 * s0 * s1 * (s2 * s0) * s2 * s1 * s0 := by
          rw [hsq1]; simp only [mul_one, mul_assoc]
    _ = s1 * s0 * s1 * s0 * (s2 * s2) * s1 * s0 := by
          rw [← hc02]; simp only [mul_assoc]
    _ = s1 * s0 * (s1 * s0 * s1) * s0 := by
          rw [hsq2]; simp only [mul_one, mul_assoc]
    _ = s1 * s0 * (s0 * s1 * s0) * s0 := by rw [← hb01]
    _ = s1 * (s0 * s0) * s1 * (s0 * s0) := by simp only [mul_assoc]
    _ = 1 := by rw [hsq0, mul_one, mul_one, hsq1]

/-- Explicit `A_3` Coxeter orbit formulas (Eqs. (166–169)). -/
theorem sigmaA3_orbit (p q l m n : ℤ) :
    let α := a2ExtRootVec ![p, q, l, m, n]
    a2ExtWeylRep sigmaA3 α = a2ExtRootVec ![l - q, l + p - q, m + n + p - q, m, n] ∧
    a2ExtWeylRep (sigmaA3 ^ 2) α = a2ExtRootVec ![-l + m + n, m + n - q, m + n - p, m, n] ∧
    a2ExtWeylRep (sigmaA3 ^ 3) α =
      a2ExtRootVec ![q - p, -l + m + n - p + q, -l + m + n + q, m, n] ∧
    a2ExtWeylRep (sigmaA3 ^ 4) α = α := by
  intro α
  have step : ∀ p' q' l' m' n' : ℤ,
      a2ExtWeylRep sigmaA3 (a2ExtRootVec ![p', q', l', m', n']) =
        a2ExtRootVec ![l' - q', l' + p' - q', m' + n' + p' - q', m', n'] := by
    intro p' q' l' m' n'
    rw [sigmaA3_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.2.1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).1]
    congr 1; apply vec5_ext <;> ring
  have h1 := step p q l m n
  have h2 : a2ExtWeylRep (sigmaA3 ^ 2) α =
      a2ExtRootVec ![-l + m + n, m + n - q, m + n - p, m, n] := by
    rw [sq, map_mul, mul_apply_eq_comp, h1, step]
    congr 1; apply vec5_ext <;> ring
  have h3 : a2ExtWeylRep (sigmaA3 ^ 3) α =
      a2ExtRootVec ![q - p, -l + m + n - p + q, -l + m + n + q, m, n] := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h2, step]
    congr 1; apply vec5_ext <;> ring
  exact ⟨h1, h2, h3, by rw [sigmaA3_pow_four, map_one, FunLike.coe_one_eq_id, id_eq]⟩

/-- Explicit `A_4` Coxeter orbit formulas (Eqs. (181–189)) and order 5 on roots and in
`W((A₂)_{-2})`. -/
theorem sigmaA4_orbit (p q l m n : ℤ) :
    let α := a2ExtRootVec ![p, q, l, m, n]
    a2ExtWeylRep sigmaA4 α =
      a2ExtRootVec ![l - q, l + p - q, l - m + 2 * n + p - q, l - m + n, n] ∧
    a2ExtWeylRep (sigmaA4 ^ 2) α =
      a2ExtRootVec ![2 * n - m, l - m + 2 * n - q, 3 * n - q, 2 * n + p - q, n] ∧
    a2ExtWeylRep (sigmaA4 ^ 3) α =
      a2ExtRootVec ![m + n - l, 3 * n - l, 3 * n - p + q - l, 2 * n - p, n] ∧
    a2ExtWeylRep (sigmaA4 ^ 4) α =
      a2ExtRootVec ![q - p, m + n - p + q - l, m + n + q - l, 2 * n + q - l, n] ∧
    a2ExtWeylRep (sigmaA4 ^ 5) α = α := by
  intro α
  have step : ∀ p' q' l' m' n' : ℤ,
      a2ExtWeylRep sigmaA4 (a2ExtRootVec ![p', q', l', m', n']) =
        a2ExtRootVec ![l' - q', l' + p' - q', l' - m' + 2 * n' + p' - q', l' - m' + n', n'] := by
    intro p' q' l' m' n'
    rw [sigmaA4_def, map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      a2ExtWeylRep_simple,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.2.2.1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.2.1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).1]
    congr 1; apply vec5_ext <;> ring
  have h1 := step p q l m n
  have h2 : a2ExtWeylRep (sigmaA4 ^ 2) α =
      a2ExtRootVec ![2 * n - m, l - m + 2 * n - q, 3 * n - q, 2 * n + p - q, n] := by
    rw [sq, map_mul, mul_apply_eq_comp, h1, step]
    congr 1; apply vec5_ext <;> ring
  have h3 : a2ExtWeylRep (sigmaA4 ^ 3) α =
      a2ExtRootVec ![m + n - l, 3 * n - l, 3 * n - p + q - l, 2 * n - p, n] := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h2, step]
    congr 1; apply vec5_ext <;> ring
  have h4 : a2ExtWeylRep (sigmaA4 ^ 4) α =
      a2ExtRootVec ![q - p, m + n - p + q - l, m + n + q - l, 2 * n + q - l, n] := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h3, step]
    congr 1; apply vec5_ext <;> ring
  have h5 : a2ExtWeylRep (sigmaA4 ^ 5) α = α := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h4, step]
    congr 1; apply vec5_ext <;> ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Order-5 relation `σ_{A4}^5 = 1` in `W((A₂)_{-2})`. -/
theorem sigmaA4_pow_five : sigmaA4 ^ 5 = 1 := by
  let s0 := a2ExtCoxeterMatrix.simple 0
  let s1 := a2ExtCoxeterMatrix.simple 1
  let s2 := a2ExtCoxeterMatrix.simple 2
  let s3 := a2ExtCoxeterMatrix.simple 3
  have sinv (k : Fin 5) : (a2ExtCoxeterMatrix.simple k)⁻¹ = a2ExtCoxeterMatrix.simple k :=
    a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple k
  have hc02 : s0 * s2 = s2 * s0 := a2Ext_commute_0_2
  have hc03 : s0 * s3 = s3 * s0 := a2Ext_commute_0_3
  have hc13 : s1 * s3 = s3 * s1 := a2Ext_commute_1_3
  have hb01 : s0 * s1 * s0 = s1 * s0 * s1 :=
    a2Ext_braid 0 1 (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)
  have hb12 : s1 * s2 * s1 = s2 * s1 * s2 :=
    a2Ext_braid 1 2 (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)
  have hb23 : s2 * s3 * s2 = s3 * s2 * s3 :=
    a2Ext_braid 2 3 (by rw [a2ExtCoxeterMatrix_apply, a2ExtCartanMatrix_apply]; decide)
  have hsq0 : s0 * s0 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 0
  have hsq1 : s1 * s1 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 1
  have hsq2 : s2 * s2 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 2
  have hsq3 : s3 * s3 = 1 := a2ExtCoxeterMatrix.toCoxeterSystem.simple_mul_simple_self 3
  let c := s0 * s1 * s2 * s3
  have hc2 : c ^ 2 = s1 * s0 * s2 * s1 * s3 * s2 := by
    dsimp [c]
    calc
      (s0 * s1 * s2 * s3) ^ 2 = s0 * s1 * s2 * (s3 * s0) * s1 * s2 * s3 := by
        simp only [sq, mul_assoc]
      _ = s0 * s1 * (s2 * s0) * (s3 * s1) * s2 * s3 := by
        rw [← hc03]; simp only [mul_assoc]
      _ = (s0 * s1 * s0) * s2 * s1 * (s3 * s2 * s3) := by
        rw [← hc02, ← hc13]; simp only [mul_assoc]
      _ = s1 * s0 * (s1 * s2 * s1) * (s2 * s3 * s2) := by
        rw [hb01, ← hb23]; simp only [mul_assoc]
      _ = s1 * s0 * s2 * s1 * (s2 * s2) * s3 * s2 := by
        rw [hb12]; simp only [mul_assoc]
      _ = s1 * s0 * s2 * s1 * s3 * s2 := by
        rw [hsq2]; simp only [mul_one, mul_assoc]
  have hc3 : c ^ 3 = s2 * s3 * s1 * s2 * s0 * s1 := by
    have h3' : c ^ 3 = c ^ 2 * c := by rw [← pow_succ]
    rw [h3', hc2]
    dsimp [c]
    calc
      s1 * s0 * s2 * s1 * s3 * s2 * (s0 * s1 * s2 * s3)
        = s1 * s0 * s2 * s1 * s3 * (s2 * s0) * s1 * s2 * s3 := by simp only [mul_assoc]
      _ = s1 * s0 * s2 * s1 * (s3 * s0) * s2 * s1 * s2 * s3 := by
        rw [← hc02]; simp only [mul_assoc]
      _ = s1 * s0 * s2 * s1 * s0 * s3 * (s2 * s1 * s2) * s3 := by
        rw [← hc03]; simp only [mul_assoc]
      _ = s1 * s0 * s2 * s1 * s0 * s3 * (s1 * s2 * s1) * s3 := by
        rw [← hb12]
      _ = (s1 * s0 * s2 * s1 * s0) * (s3 * s1) * s2 * (s1 * s3) := by
        simp only [mul_assoc]
      _ = (s1 * s0 * s2 * s1 * s0) * (s1 * s3) * s2 * (s1 * s3) := by
        rw [← hc13]
      _ = s1 * s0 * s2 * (s1 * s0 * s1) * (s3 * s2) * (s1 * s3) := by
        simp only [mul_assoc]
      _ = s1 * s0 * s2 * (s1 * s0 * s1) * (s3 * s2 * s3) * s1 := by
        conv_lhs => rhs; rw [hc13]
        simp only [mul_assoc]
      _ = s1 * s0 * (s2 * s0) * s1 * s0 * (s2 * s3 * s2) * s1 := by
        rw [← hb01, ← hb23]; simp only [mul_assoc]
      _ = s1 * (s0 * s0) * s2 * s1 * s0 * s2 * s3 * s2 * s1 := by
        rw [← hc02]; simp only [mul_assoc]
      _ = (s1 * s2 * s1) * s0 * s2 * s3 * s2 * s1 := by
        rw [hsq0]; simp only [mul_one, mul_assoc]
      _ = s2 * s1 * (s2 * s0) * s2 * s3 * s2 * s1 := by
        rw [hb12]; simp only [mul_assoc]
      _ = s2 * s1 * s0 * (s2 * s2) * s3 * s2 * s1 := by
        rw [← hc02]; simp only [mul_assoc]
      _ = s2 * s1 * (s0 * s3) * s2 * s1 := by
        rw [hsq2]; simp only [mul_one, mul_assoc]
      _ = s2 * (s1 * s3) * s0 * s2 * s1 := by
        rw [hc03]; simp only [mul_assoc]
      _ = s2 * s3 * s1 * (s0 * s2) * s1 := by
        rw [hc13]; simp only [mul_assoc]
      _ = s2 * s3 * s1 * s2 * s0 * s1 := by
        rw [hc02]; simp only [mul_assoc]
  have hc5 : c ^ 5 = 1 := by
    have h5' : c ^ 5 = c ^ 3 * c ^ 2 := by rw [← pow_add]
    rw [h5', hc3, hc2]
    calc
      s2 * s3 * s1 * s2 * s0 * s1 * (s1 * s0 * s2 * s1 * s3 * s2)
        = s2 * s3 * s1 * s2 * s0 * (s1 * s1) * s0 * s2 * s1 * s3 * s2 := by
            simp only [mul_assoc]
      _ = s2 * s3 * s1 * s2 * (s0 * s0) * s2 * s1 * s3 * s2 := by
            rw [hsq1]; simp only [mul_one, mul_assoc]
      _ = s2 * s3 * s1 * (s2 * s2) * s1 * s3 * s2 := by
            rw [hsq0]; simp only [mul_one, mul_assoc]
      _ = s2 * s3 * (s1 * s1) * s3 * s2 := by
            rw [hsq2]; simp only [mul_one, mul_assoc]
      _ = s2 * (s3 * s3) * s2 := by
            rw [hsq1]; simp only [mul_one, mul_assoc]
      _ = 1 := by rw [hsq3, mul_one, hsq2]
  have hconj : sigmaA4 = (s2 * s3) * c * (s2 * s3)⁻¹ := by
    have hinv : (s2 * s3)⁻¹ = s3 * s2 := by
      rw [mul_inv_rev, sinv 3, sinv 2]
    rw [hinv, sigmaA4_def]
    change s0 * s2 * s1 * s3 = s2 * s3 * c * (s3 * s2)
    dsimp [c]
    calc
      s0 * s2 * s1 * s3 = (s0 * s2) * (s1 * s3) := by simp only [mul_assoc]
      _ = s2 * (s0 * s3) * s1 := by rw [hc02, hc13]; simp only [mul_assoc]
      _ = s2 * s3 * s0 * s1 * (s2 * (s3 * s3) * s2) := by
        rw [hc03, hsq3, mul_one, hsq2, mul_one]; simp only [mul_assoc]
      _ = s2 * s3 * (s0 * s1 * s2 * s3) * (s3 * s2) := by
        simp only [mul_assoc]
  rw [hconj, conj_pow, hc5, mul_one, mul_inv_cancel]

/-- Order-6 relation `σ_{A12}^6 = 1` in `W((A₂)_{-2})`. -/
theorem sigmaA12_pow_six : sigmaA12 ^ 6 = 1 := by
  have hc03 := a2Ext_commute_0_3
  have hc13 := a2Ext_commute_1_3
  have hcomm : Commute (a2ExtCoxeterMatrix.simple 3)
      (a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1) := by
    simp only [Commute, SemiconjBy]
    rw [← mul_assoc (a2ExtCoxeterMatrix.simple 3), ← hc03, mul_assoc, ← hc13, ← mul_assoc]
  rw [sigmaA12_def, mul_assoc, hcomm.mul_pow]
  have hsq3 : a2ExtCoxeterMatrix.simple 3 ^ 2 = 1 :=
    a2ExtCoxeterMatrix.toCoxeterSystem.simple_sq 3
  have hs3 : a2ExtCoxeterMatrix.simple 3 ^ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hsq3, one_pow]
  have hs01 : (a2ExtCoxeterMatrix.simple 0 * a2ExtCoxeterMatrix.simple 1) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, ← sigmaA2Tilde_def,
      sigmaA2_pow_three.2.1, one_pow]
  rw [hs3, hs01, mul_one]

/-- Explicit `A_1 ⊗ A_2` Coxeter orbit formulas (Eqs. (201–211)). -/
theorem sigmaA12_orbit (p q l m n : ℤ) :
    let α := a2ExtRootVec ![p, q, l, m, n]
    a2ExtWeylRep sigmaA12 α = a2ExtRootVec ![l - q, l + p - q, l, l - m + n, n] ∧
    a2ExtWeylRep (sigmaA12 ^ 2) α = a2ExtRootVec ![q - p, l - p, l, m, n] ∧
    a2ExtWeylRep (sigmaA12 ^ 3) α = a2ExtRootVec ![p, q, l, l - m + n, n] ∧
    a2ExtWeylRep (sigmaA12 ^ 4) α = a2ExtRootVec ![l - q, l + p - q, l, m, n] ∧
    a2ExtWeylRep (sigmaA12 ^ 5) α = a2ExtRootVec ![q - p, l - p, l, l - m + n, n] ∧
    a2ExtWeylRep (sigmaA12 ^ 6) α = α := by
  intro α
  have step : ∀ p' q' l' m' n' : ℤ,
      a2ExtWeylRep sigmaA12 (a2ExtRootVec ![p', q', l', m', n']) =
        a2ExtRootVec ![l' - q', l' + p' - q', l', l' - m' + n', n'] := by
    intro p' q' l' m' n'
    rw [sigmaA12_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).1,
      (a2ExtSimpleRefl_coords _ _ _ _ _).2.2.2.1]
    congr 1; apply vec5_ext <;> ring
  have h1 := step p q l m n
  have h2 : a2ExtWeylRep (sigmaA12 ^ 2) α = a2ExtRootVec ![q - p, l - p, l, m, n] := by
    rw [sq, map_mul, mul_apply_eq_comp, h1, step]
    congr 1; apply vec5_ext <;> ring
  have h3 : a2ExtWeylRep (sigmaA12 ^ 3) α = a2ExtRootVec ![p, q, l, l - m + n, n] := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h2, step]
    congr 1; apply vec5_ext <;> ring
  have h4 : a2ExtWeylRep (sigmaA12 ^ 4) α = a2ExtRootVec ![l - q, l + p - q, l, m, n] := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h3, step]
    congr 1; apply vec5_ext <;> ring
  have h5 : a2ExtWeylRep (sigmaA12 ^ 5) α =
      a2ExtRootVec ![q - p, l - p, l, l - m + n, n] := by
    rw [pow_succ', map_mul, mul_apply_eq_comp, h4, step]
    congr 1; apply vec5_ext <;> ring
  exact ⟨h1, h2, h3, h4, h5, by rw [sigmaA12_pow_six, map_one, FunLike.coe_one_eq_id, id_eq]⟩

/-! ### §2.2 Infinite `(A₂)_0`-affine Kac–Moody Coxeter orbits -/

/-- Inverse of `sigmaAMat` over `ℤ`, formed by reversing the simple reflections. -/
def sigmaAMatInv : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.reflMatrix a2ExtCartanMatrix 4 *
    Matrix.reflMatrix a2ExtCartanMatrix 3 *
    Matrix.reflMatrix a2ExtCartanMatrix 2

/-- `sigmaAMat` packaged as a unit in `Matrix (Fin 5) (Fin 5) ℤ` so arbitrary integer powers
`sigmaAUnit ^ k` (`k : ℤ`) are well-typed. -/
def sigmaAUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ where
  val := sigmaAMat
  inv := sigmaAMatInv
  val_inv := by
    rw [sigmaAMat_def, sigmaAMatInv]
    calc
      (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 4) *
        (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 2)
        = Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
            (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 4) *
            Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 2 := by
            simp only [mul_assoc]
      _ = Matrix.reflMatrix a2ExtCartanMatrix 2 *
            (Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 3) *
            Matrix.reflMatrix a2ExtCartanMatrix 2 := by
            rw [a2ExtReflMatrix_sq 4, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [a2ExtReflMatrix_sq 3, mul_one, a2ExtReflMatrix_sq 2]
  inv_val := by
    rw [sigmaAMat_def, sigmaAMatInv]
    calc
      (Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 2) *
        (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
          Matrix.reflMatrix a2ExtCartanMatrix 4)
        = Matrix.reflMatrix a2ExtCartanMatrix 4 * Matrix.reflMatrix a2ExtCartanMatrix 3 *
            (Matrix.reflMatrix a2ExtCartanMatrix 2 * Matrix.reflMatrix a2ExtCartanMatrix 2) *
            Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 4 := by
            simp only [mul_assoc]
      _ = Matrix.reflMatrix a2ExtCartanMatrix 4 *
            (Matrix.reflMatrix a2ExtCartanMatrix 3 * Matrix.reflMatrix a2ExtCartanMatrix 3) *
            Matrix.reflMatrix a2ExtCartanMatrix 4 := by
            rw [a2ExtReflMatrix_sq 2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [a2ExtReflMatrix_sq 3, mul_one, a2ExtReflMatrix_sq 4]

@[simp] theorem sigmaAUnit_val : (sigmaAUnit : Matrix (Fin 5) (Fin 5) ℤ) = sigmaAMat := (rfl)

theorem sigmaAUnit_inv_val :
    ((sigmaAUnit⁻¹ : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) = sigmaAMatInv :=
  (rfl)

/-- Action of `σ_a^k` (`k : ℤ`) on root coordinates equals multiplication by `(sigmaAUnit ^ k)`. -/
theorem a2ExtWeylRep_sigmaA_zpow (k : ℤ) (c : Fin 5 → ℤ) :
    a2ExtWeylRep (sigmaA ^ k) (a2ExtRootVec c) =
      a2ExtRootVec ((sigmaAUnit ^ k).val *ᵥ c) := by
  have h1 : ∀ c' : Fin 5 → ℤ,
      a2ExtWeylRep sigmaA (a2ExtRootVec c') = a2ExtRootVec (sigmaAMat *ᵥ c') := by
    intro c'
    rw [sigmaA_def, sigmaAMat_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple]
    simp only [a2ExtSimpleRefl_rootVec, Matrix.mulVec_mulVec, mul_assoc]
  have h1inv : ∀ c' : Fin 5 → ℤ,
      a2ExtWeylRep sigmaA⁻¹ (a2ExtRootVec c') = a2ExtRootVec (sigmaAMatInv *ᵥ c') := by
    intro c'
    have sinv (k : Fin 5) : (a2ExtCoxeterMatrix.simple k)⁻¹ = a2ExtCoxeterMatrix.simple k :=
      a2ExtCoxeterMatrix.toCoxeterSystem.inv_simple k
    have hinv : sigmaA⁻¹ = a2ExtCoxeterMatrix.simple 4 *
        a2ExtCoxeterMatrix.simple 3 * a2ExtCoxeterMatrix.simple 2 := by
      rw [sigmaA_def, mul_inv_rev, mul_inv_rev, sinv, sinv, sinv, mul_assoc]
    rw [hinv, sigmaAMatInv, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      a2ExtWeylRep_simple, a2ExtWeylRep_simple, a2ExtWeylRep_simple]
    simp only [a2ExtSimpleRefl_rootVec, Matrix.mulVec_mulVec, mul_assoc]
  have hnat : ∀ (n : ℕ) (c' : Fin 5 → ℤ),
      a2ExtWeylRep (sigmaA ^ n) (a2ExtRootVec c') =
        a2ExtRootVec ((sigmaAUnit ^ n).val *ᵥ c') := by
    intro n
    induction n with
    | zero => intro c'; simp
    | succ n ih =>
      intro c'
      rw [pow_succ, map_mul, mul_apply_eq_comp, h1, ih]
      simp only [pow_succ, Units.val_mul, Matrix.mulVec_mulVec, sigmaAUnit_val]
  have hneg : ∀ (n : ℕ) (c' : Fin 5 → ℤ),
      a2ExtWeylRep (sigmaA⁻¹ ^ n) (a2ExtRootVec c') =
        a2ExtRootVec ((sigmaAUnit⁻¹ ^ n).val *ᵥ c') := by
    intro n
    induction n with
    | zero => intro c'; simp
    | succ n ih =>
      intro c'
      rw [pow_succ, map_mul, mul_apply_eq_comp, h1inv, ih]
      simp only [pow_succ, Units.val_mul, Matrix.mulVec_mulVec, sigmaAUnit_inv_val]
  cases k with
  | ofNat n => simpa using hnat n c
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
    exact hneg (n + 1) c

/-- Two-sided 4th-order recurrence for `(sigmaAUnit ^ k).val` over all
`k : ℤ`: `M^{k+4} = 2 M^{k+3} - 2 M^{k+1} + M^k`. -/
theorem sigmaAUnit_recurrence (k : ℤ) :
    (sigmaAUnit ^ (k + 4)).val =
      (2 : ℤ) • (sigmaAUnit ^ (k + 3)).val -
      (2 : ℤ) • (sigmaAUnit ^ (k + 1)).val +
      (sigmaAUnit ^ k).val := by
  have hmul := congrArg (fun X : Matrix (Fin 5) (Fin 5) ℤ ↦ (sigmaAUnit ^ k).val * X)
    sigmaAMat_recurrence
  have hpow (m : ℕ) : (sigmaAUnit ^ k).val * sigmaAMat ^ m = (sigmaAUnit ^ (k + (m : ℤ))).val := by
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, sigmaAUnit_val]
  have hpow1 : (sigmaAUnit ^ k).val * sigmaAMat = (sigmaAUnit ^ (k + 1)).val := by
    simpa only [pow_one, Nat.cast_one] using hpow 1
  rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
    hpow 4, hpow 3, hpow1] at hmul
  exact hmul

/-- Factorization of the affine 4th-order characteristic polynomial `X^4 - 2 X^3 + 2 X - 1`
(Eq. (273)): roots `-1` (simple) and `1` (triple). -/
theorem sigmaACharPoly_factor :
    (Polynomial.X ^ 4 - Polynomial.C (2 : ℤ) * Polynomial.X ^ 3 +
      Polynomial.C (2 : ℤ) * Polynomial.X - 1 : Polynomial ℤ) =
      (Polynomial.X + 1) * (Polynomial.X - 1) ^ 3 := by
  simp only [Polynomial.C_ofNat]
  ring

/-- Closed-form polynomial and alternating coefficient vector in `ℚ⁵` for `σ_a^k(α)`
(`k : ℤ`) on `(p, q, l, m, n)` from Eqs. (284–293). -/
def sigmaAClosedCoeffs (k : ℤ) (p q l m n : ℤ) : Fin 5 → ℚ :=
  let s : ℚ := (-1 : ℚ) ^ k
  let alt : ℚ := s * (2 * l - 4 * m + 2 * n - q) / 8
  ![p, q,
    (1 / 8 : ℚ) * (6 * (k : ℚ) ^ 2 + 1) * q + (1 / 4 : ℚ) * (6 * k + 3) * l -
      (1 / 4 : ℚ) * (6 * k + 1) * n + (m : ℚ) / 2 + alt,
    (1 / 8 : ℚ) * (6 * (k : ℚ) ^ 2 - 4 * k - 1) * q + (1 / 4 : ℚ) * (6 * k + 1) * l -
      (1 / 4 : ℚ) * (6 * k - 1) * n + (m : ℚ) / 2 - alt,
    (1 / 8 : ℚ) * (6 * (k : ℚ) ^ 2 - 8 * k + 1) * q + (1 / 4 : ℚ) * (6 * k - 1) * l -
      (1 / 4 : ℚ) * (6 * k - 3) * n + (m : ℚ) / 2 + alt]

/-- Closed-form root vector in `Fin 7 → ℝ` for `σ_a^k(α)` matching Eqs. (284–293). -/
noncomputable def sigmaAClosedRootVec (k : ℤ) (p q l m n : ℤ) : Fin 7 → ℝ :=
  ∑ i : Fin 5, ((sigmaAClosedCoeffs k p q l m n i : ℝ)) • a2ExtSimpleRoot i

theorem sigmaAClosedCoeffs_def (k p q l m n : ℤ) :
    sigmaAClosedCoeffs k p q l m n =
      let s : ℚ := (-1 : ℚ) ^ k
      let alt : ℚ := s * (2 * l - 4 * m + 2 * n - q) / 8
      ![(p : ℚ), (q : ℚ),
        (1 / 8 : ℚ) * (6 * (k : ℚ) ^ 2 + 1) * q + (1 / 4 : ℚ) * (6 * k + 3) * l -
          (1 / 4 : ℚ) * (6 * k + 1) * n + (m : ℚ) / 2 + alt,
        (1 / 8 : ℚ) * (6 * (k : ℚ) ^ 2 - 4 * k - 1) * q + (1 / 4 : ℚ) * (6 * k + 1) * l -
          (1 / 4 : ℚ) * (6 * k - 1) * n + (m : ℚ) / 2 - alt,
        (1 / 8 : ℚ) * (6 * (k : ℚ) ^ 2 - 8 * k + 1) * q + (1 / 4 : ℚ) * (6 * k - 1) * l -
          (1 / 4 : ℚ) * (6 * k - 3) * n + (m : ℚ) / 2 + alt] := (rfl)

theorem sigmaAClosedRootVec_def (k p q l m n : ℤ) :
    sigmaAClosedRootVec k p q l m n =
      ∑ i : Fin 5, ((sigmaAClosedCoeffs k p q l m n i : ℝ)) • a2ExtSimpleRoot i := (rfl)

private lemma twoSided_orderFour_unique {R : Type*} [CommRing R] (u v : ℤ → R)
    (hu : ∀ k : ℤ, u (k + 4) = 2 * u (k + 3) - 2 * u (k + 1) + u k)
    (hv : ∀ k : ℤ, v (k + 4) = 2 * v (k + 3) - 2 * v (k + 1) + v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) :
    ∀ k : ℤ, u k = v k := by
  let d : ℤ → R := fun k ↦ u k - v k
  have hd (k : ℤ) : d (k + 4) = 2 * d (k + 3) - 2 * d (k + 1) + d k := by
    simp only [d, hu k, hv k]; ring
  have hd0 : d 0 = 0 := sub_eq_zero.mpr h0
  have hd1 : d 1 = 0 := sub_eq_zero.mpr h1
  have hd2 : d 2 = 0 := sub_eq_zero.mpr h2
  have hd3 : d 3 = 0 := sub_eq_zero.mpr h3
  have hfwd : ∀ n : ℕ, d n = 0 ∧ d (n + 1) = 0 ∧ d (n + 2) = 0 ∧ d (n + 3) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨hd0, hd1, hd2, hd3⟩
    | succ n ih =>
      obtain ⟨hn0, hn1, hn2, hn3⟩ := ih
      refine ⟨by push_cast; exact hn1, by push_cast; rw [add_assoc]; exact hn2,
        by push_cast; rw [add_assoc]; exact hn3, ?_⟩
      have hstep := hd n
      rw [show ((n + 1 : ℕ) : ℤ) + 3 = (n : ℤ) + 4 by push_cast; ring, hstep, hn0, hn1, hn3]
      ring
  have hbwd : ∀ n : ℕ, d (-n) = 0 ∧ d (-n + 1) = 0 ∧ d (-n + 2) = 0 ∧ d (-n + 3) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨hd0, hd1, hd2, hd3⟩
    | succ n ih =>
      obtain ⟨hn0, hn1, hn2, hn3⟩ := ih
      have ha : -(n + 1 : ℕ) + 1 = -(n : ℤ) := by push_cast; ring
      have hb : -(n + 1 : ℕ) + 2 = -(n : ℤ) + 1 := by push_cast; ring
      have hc : -(n + 1 : ℕ) + 3 = -(n : ℤ) + 2 := by push_cast; ring
      have hd4 : -(n + 1 : ℕ) + 4 = -(n : ℤ) + 3 := by push_cast; ring
      have hstep := hd (-(n + 1 : ℕ))
      rw [hd4, hc, ha, hn3, hn2, hn0] at hstep
      refine ⟨?_, ha ▸ hn0, hb ▸ hn1, hc ▸ hn2⟩
      linear_combination -hstep
  intro k
  refine sub_eq_zero.mp ?_
  cases k with
  | ofNat n => exact (hfwd n).1
  | negSucc n => exact (hbwd (n + 1)).1

/-- Exact closed-form formula for the `(A₂)_0`-affine Coxeter orbit `σ_a^k(α)` for all `k : ℤ`
(Eqs. (284–293)). -/
theorem sigmaA_zpow_eq_closed (k : ℤ) (p q l m n : ℤ) :
    a2ExtWeylRep (sigmaA ^ k) (a2ExtRootVec ![p, q, l, m, n]) =
      sigmaAClosedRootVec k p q l m n := by
  rw [a2ExtWeylRep_sigmaA_zpow, a2ExtRootVec_def]
  dsimp [sigmaAClosedRootVec]
  congr 1
  ext idx
  have hcast :
      (((sigmaAUnit ^ k).val *ᵥ ![p, q, l, m, n]) idx : ℚ) =
      sigmaAClosedCoeffs k p q l m n idx := by
    let u : ℤ → Fin 5 → ℚ := fun j i ↦ (((sigmaAUnit ^ j).val *ᵥ ![p, q, l, m, n]) i : ℚ)
    let v : ℤ → Fin 5 → ℚ := fun j i ↦ sigmaAClosedCoeffs j p q l m n i
    have hu : ∀ j : ℤ, u (j + 4) = 2 * u (j + 3) - 2 * u (j + 1) + u j := by
      intro j
      ext i
      have hr := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ ↦ ((M *ᵥ ![p, q, l, m, n]) i : ℚ))
        (sigmaAUnit_recurrence j)
      rw [Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec] at hr
      simp only [u, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.ofNat_apply,
        smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hr ⊢
      exact hr
    have hv : ∀ j : ℤ, v (j + 4) = 2 * v (j + 3) - 2 * v (j + 1) + v j := by
      intro j
      have hs1 : (-1 : ℚ) ^ (j + 4) = (-1 : ℚ) ^ j := by
        rw [zpow_add₀ (by norm_num)]; norm_num
      have hs3 : (-1 : ℚ) ^ (j + 3) = -((-1 : ℚ) ^ j) := by
        rw [zpow_add₀ (by norm_num)]; norm_num
      have hs2 : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ j) := by
        rw [zpow_add₀ (by norm_num)]; norm_num
      refine fin5_fun_ext ?_ ?_ ?_ ?_ ?_
      · simp [v, sigmaAClosedCoeffs]
      · simp [v, sigmaAClosedCoeffs]
      · simp [v, sigmaAClosedCoeffs, hs1, hs3, hs2]; ring
      · simp [v, sigmaAClosedCoeffs, hs1, hs3, hs2]; ring
      · simp [v, sigmaAClosedCoeffs, hs1, hs3, hs2]; ring
    have hM1 : ∀ p' q' l' m' n' : ℤ, sigmaAMat *ᵥ ![p', q', l', m', n'] =
        ![p', q', 2 * l' + m' - 2 * n' + q', 2 * l' - n', l' + m' - n'] := by
      intro p' q' l' m' n'
      ext i
      rw [sigmaAMat_eq]
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
    have hM2 : sigmaAMat ^ 2 *ᵥ ![p, q, l, m, n] =
        ![p, q, 4 * l - 3 * n + 3 * q, 3 * l + m - 3 * n + 2 * q, 3 * l - 2 * n + q] := by
      rw [sq, ← Matrix.mulVec_mulVec, hM1, hM1]
      apply vec5_ext <;> ring
    have hM3 : sigmaAMat ^ 3 *ᵥ ![p, q, l, m, n] =
        ![p, q, 5 * l + m - 5 * n + 7 * q, 5 * l - 4 * n + 5 * q, 4 * l + m - 4 * n + 4 * q] := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hM2, hM1]
      apply vec5_ext <;> ring
    have h0 : u 0 = v 0 := by
      refine fin5_fun_ext ?_ ?_ ?_ ?_ ?_
      · simp [u, v, sigmaAClosedCoeffs]
      · simp [u, v, sigmaAClosedCoeffs]
      · simp [u, v, sigmaAClosedCoeffs]; ring
      · simp [u, v, sigmaAClosedCoeffs]; ring
      · simp [u, v, sigmaAClosedCoeffs]; ring
    have h1 : u 1 = v 1 := by
      refine fin5_fun_ext ?_ ?_ ?_ ?_ ?_
      · simp [u, v, sigmaAClosedCoeffs, hM1]
      · simp [u, v, sigmaAClosedCoeffs, hM1]
      · simp [u, v, sigmaAClosedCoeffs, hM1]; ring
      · simp [u, v, sigmaAClosedCoeffs, hM1]; ring
      · simp [u, v, sigmaAClosedCoeffs, hM1]; ring
    have h2 : u 2 = v 2 := by
      refine fin5_fun_ext ?_ ?_ ?_ ?_ ?_
      · simp [u, v, sigmaAClosedCoeffs, hM2]
      · simp [u, v, sigmaAClosedCoeffs, hM2]
      · simp [u, v, sigmaAClosedCoeffs, hM2]; ring
      · simp [u, v, sigmaAClosedCoeffs, hM2]; ring
      · simp [u, v, sigmaAClosedCoeffs, hM2]; ring
    have h3 : u 3 = v 3 := by
      refine fin5_fun_ext ?_ ?_ ?_ ?_ ?_
      · simp [u, v, sigmaAClosedCoeffs, hM3]
      · simp [u, v, sigmaAClosedCoeffs, hM3]
      · simp [u, v, sigmaAClosedCoeffs, hM3]; ring
      · simp [u, v, sigmaAClosedCoeffs, hM3]; ring
      · simp [u, v, sigmaAClosedCoeffs, hM3]; ring
    exact congrFun (twoSided_orderFour_unique u v hu hv h0 h1 h2 h3 k) idx
  have hr : (((((sigmaAUnit ^ k).val *ᵥ ![p, q, l, m, n]) idx : ℤ) : ℝ)) =
      ((sigmaAClosedCoeffs k p q l m n idx : ℚ) : ℝ) := by
    exact_mod_cast hcast
  rw [hr]

/-- The affine Coxeter element `σ_a = σ_0 σ_1 σ_2` has infinite order in `W((A₂)_{-2})`. -/
theorem sigmaA_infinite_order : ¬IsOfFinOrder sigmaA := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨k, hk_pos, hpow⟩ := hfin
  have hact := congrArg (fun w ↦ a2ExtWeylRep w (a2ExtRootVec ![0, 1, 0, 0, 0])) hpow
  rw [map_one, FunLike.coe_one_eq_id, id_eq] at hact
  have hz := sigmaA_zpow_eq_closed k 0 1 0 0 0
  rw [← zpow_natCast sigmaA k, hz] at hact
  have hcoord0 := congrFun hact 0
  dsimp [sigmaAClosedRootVec, sigmaAClosedCoeffs] at hcoord0
  rw [a2ExtRootVec_apply_coords] at hcoord0
  simp only [Fin.sum_univ_five, Fin.isValue, a2ExtSimpleRoot_zero, a2ExtSimpleRoot_one,
    a2ExtSimpleRoot_two, a2ExtSimpleRoot_three, a2ExtSimpleRoot_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Int.cast_zero, Int.cast_one, zero_sub, sub_zero, zpow_natCast] at hcoord0
  norm_num at hcoord0
  have hlin : (-1 : ℝ) ^ k - 2 * (k : ℝ) - 1 = 0 := by linear_combination 4 * hcoord0
  have hpow1 : (-1 : ℝ) ^ k ≤ 1 := (abs_le.mp (by simp : |(-1 : ℝ) ^ k| ≤ 1)).2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  linarith

end Papers.arxiv_2307_02613
