module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peisheng Yu, "On a specific problem of
   partition of graph", arXiv:2308.07349 (v1, 2023-08-14), https://arxiv.org/abs/2308.07349.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2308_07349.Defs
public import Papers.arxiv_2308_07349.MainBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refined Cut Bound (`arXiv:2308.07349`, Section 3.2)

This module formalizes Section 3.2 of Peisheng Yu, *On a specific problem of partition of graph*
(`arXiv:2308.07349` `v1`, `main.tex`), which retains the
`c * p * q * n` term in Eq. (13) to obtain the sharpened piecewise bound Eq. (16)–(20).

## Main declarations

- `Papers.arxiv_2308_07349.refinedBoundFn`: the function `f(p)` of Eq. (16),
  `(2*(1-c)*(1-2*p+2*p^2)*e + c*(p-p^2)*n) / (c + 2*(1-c)*(p-p^2))`.
- `Papers.arxiv_2308_07349.hasDerivAt_refinedBoundFn`: the corrected derivative Eq. (17) with
  squared denominator `(c + 2 * (1 - c) * (p - p^2))^2`.
- `Papers.arxiv_2308_07349.refinedBoundFn_ge_half` and
  `Papers.arxiv_2308_07349.refinedBoundFn_ge_zero`: global minimization of `f(p)` on `[0, 1]` at
  `p = 1/2` (Case 1, `4 * (1 - c) * e ≥ c^2 * n`) and at `p ∈ {0, 1}` (Case 2,
  `4 * (1 - c) * e ≤ c^2 * n`).
- `Papers.arxiv_2308_07349.edgeCutCount_ge_refinedBoundFn`: Eq. (16), `e(S, Sᶜ) ≥ f(|S|/n)`.
- `Papers.arxiv_2308_07349.edgeCutCount_ge_sharpCaseOne`,
  `Papers.arxiv_2308_07349.edgeCutCount_ge_caseOne`,
  `Papers.arxiv_2308_07349.edgeCutCount_ge_caseTwo`,
  `Papers.arxiv_2308_07349.edgeCutCount_ge_refined_piecewise`, and
  `Papers.arxiv_2308_07349.edgeCutCount_ge_refined_piecewise_of_noIsolated`: the tight Case 1
  bound `f(1/2) = λ(c) * e + (c / (2 * (1 + c))) * n`, the Eq. (18) Case 1 bound
  `λ(c) * e + (c / 4) * n`, the Eq. (19) Case 2 bound `(2 * (1 - c) / c) * e`, and the full
  piecewise bound Eq. (20).

## Source correspondence

- `main.tex` Section 3.2:
  - Eq. (16) (line 121): `refinedBoundFn`, `edgeCutCount_ge_refinedBoundFn`.
  - Eq. (17) (line 125, corrected denominator): `hasDerivAt_refinedBoundFn`.
  - Eq. (18) (line 131): `edgeCutCount_ge_sharpCaseOne`, `edgeCutCount_ge_caseOne`.
  - Eq. (19) (line 135): `edgeCutCount_ge_caseTwo`.
  - Eq. (20) (lines 139–142): `edgeCutCount_ge_refined_piecewise`,
    `edgeCutCount_ge_refined_piecewise_of_noIsolated`.

## Formalization Notes

Section 3.2 Eq. (17) omits the square on the denominator, and Eq. (18)–(20) implicitly require
`0 < c < 1` and `r(v) ≤ G.degree v`. See `Papers/arxiv_2308_07349/Errata.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_07349

open Finset SimpleGraph

section FunctionAnalysis

/-- The refined bound function `f(p)` of Section 3.2 Eq. (16):
`f(p) = (2(1-c)(1-2p+2p^2)e + c(p-p^2)n) / (c + 2(1-c)(p-p^2))`. -/
@[expose] noncomputable def refinedBoundFn (c e n p : ℝ) : ℝ :=
  (2 * (1 - c) * (1 - 2 * p + 2 * p ^ 2) * e + c * (p - p ^ 2) * n) /
    (c + 2 * (1 - c) * (p - p ^ 2))

/-- Definitional unfolding of `refinedBoundFn`. -/
lemma refinedBoundFn_def (c e n p : ℝ) :
    refinedBoundFn c e n p =
      (2 * (1 - c) * (1 - 2 * p + 2 * p ^ 2) * e + c * (p - p ^ 2) * n) /
        (c + 2 * (1 - c) * (p - p ^ 2)) :=
  rfl

/-- Positivity of the denominator `c + 2(1 - c)(p - p^2)` for `0 < c < 1` and `0 ≤ p ≤ 1`. -/
lemma refinedBoundFn_denom_pos {c p : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 < c + 2 * (1 - c) * (p - p ^ 2) := by
  have hp_prod : 0 ≤ p * (1 - p) := mul_nonneg hp₀ (sub_nonneg.mpr hp₁)
  have hp_sub : 0 ≤ p - p ^ 2 := by nlinarith
  have h1mc : 0 < 1 - c := sub_pos.mpr hc₁
  nlinarith

/-- Evaluation of `refinedBoundFn` at `p = 0`. -/
@[simp]
lemma refinedBoundFn_zero (c e n : ℝ) : refinedBoundFn c e n 0 = 2 * (1 - c) / c * e := by
  rw [refinedBoundFn_def]
  ring

/-- Evaluation of `refinedBoundFn` at `p = 1`. -/
@[simp]
lemma refinedBoundFn_one (c e n : ℝ) : refinedBoundFn c e n 1 = 2 * (1 - c) / c * e := by
  rw [refinedBoundFn_def]
  ring

/-- Evaluation of `refinedBoundFn` at `p = 1/2`. -/
lemma refinedBoundFn_half (c e n : ℝ) (hc1 : 1 + c ≠ 0) :
    refinedBoundFn c e n (1 / 2) = lambdaFactor c * e + c / (2 * (1 + c)) * n := by
  rw [refinedBoundFn_def, lambdaFactor_def]
  have hden : c + 2 * (1 - c) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) = (1 + c) / 2 := by ring
  rw [hden]
  field_simp [hc1]
  ring

/-- Corrected derivative Eq. (17) of `refinedBoundFn c e n` at any point `p` with nonzero
denominator:
`f'(p) = (2 * p - 1) * (4 * (1 - c) * e - c^2 * n) / (c + 2 * (1 - c) * (p - p^2))^2`. -/
theorem hasDerivAt_refinedBoundFn {c e n p : ℝ} (hden : c + 2 * (1 - c) * (p - p ^ 2) ≠ 0) :
    HasDerivAt (refinedBoundFn c e n)
      ((2 * p - 1) * (4 * (1 - c) * e - c ^ 2 * n) /
        (c + 2 * (1 - c) * (p - p ^ 2)) ^ 2) p := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * p) p := by
    simpa using hasDerivAt_pow 2 p
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t + 2 * t ^ 2) (-2 + 4 * p) p := by
    have ht1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (0 - 2 * 1) p :=
      HasDerivAt.sub (hasDerivAt_const p (1 : ℝ)) ((hasDerivAt_id p).const_mul 2)
    have ht2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * p)) p := hpow.const_mul 2
    convert HasDerivAt.add ht1 ht2 using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * p) p :=
    HasDerivAt.sub (hasDerivAt_id p) hpow
  have hnum :
      HasDerivAt
        (fun t : ℝ => 2 * (1 - c) * (1 - 2 * t + 2 * t ^ 2) * e + c * (t - t ^ 2) * n)
        (2 * (1 - c) * (-2 + 4 * p) * e + c * (1 - 2 * p) * n) p :=
    HasDerivAt.add ((h1.const_mul (2 * (1 - c))).mul_const e) ((h2.const_mul c).mul_const n)
  have hd :
      HasDerivAt (fun t : ℝ => c + 2 * (1 - c) * (t - t ^ 2))
        (2 * (1 - c) * (1 - 2 * p)) p := by
    have hsum := HasDerivAt.add (hasDerivAt_const p c) (h2.const_mul (2 * (1 - c)))
    convert hsum using 1
    ring
  have hq := hnum.div hd hden
  have heq :
      ((2 * (1 - c) * (-2 + 4 * p) * e + c * (1 - 2 * p) * n) *
            (c + 2 * (1 - c) * (p - p ^ 2)) -
          (2 * (1 - c) * (1 - 2 * p + 2 * p ^ 2) * e + c * (p - p ^ 2) * n) *
            (2 * (1 - c) * (1 - 2 * p))) /
        (c + 2 * (1 - c) * (p - p ^ 2)) ^ 2 =
      (2 * p - 1) * (4 * (1 - c) * e - c ^ 2 * n) /
        (c + 2 * (1 - c) * (p - p ^ 2)) ^ 2 := by
    congr 1
    ring
  rw [heq] at hq
  exact hq

/-- Difference identity used for global minimization of `refinedBoundFn`:
`f(p) - f(1/2) = (2p - 1)^2 * (4(1-c)e - c^2 n) / (2 * (1 + c) * (c + 2(1-c)(p-p^2)))`. -/
lemma refinedBoundFn_sub_half (c e n p : ℝ)
    (hc1 : 1 + c ≠ 0) (hden : c + 2 * (1 - c) * (p - p ^ 2) ≠ 0) :
    refinedBoundFn c e n p - refinedBoundFn c e n (1 / 2) =
      (2 * p - 1) ^ 2 * (4 * (1 - c) * e - c ^ 2 * n) /
        (2 * (1 + c) * (c + 2 * (1 - c) * (p - p ^ 2))) := by
  rw [refinedBoundFn_def, refinedBoundFn_half c e n hc1, lambdaFactor_def]
  have h2c : 2 * (1 + c) ≠ 0 := mul_ne_zero (by norm_num) hc1
  have hden2 : 2 * (1 + c) * (c + 2 * (1 - c) * (p - p ^ 2)) ≠ 0 :=
    mul_ne_zero h2c hden
  have hadd :
      2 * (1 - c) / (1 + c) * e + c / (2 * (1 + c)) * n =
        (4 * (1 - c) * e + c * n) / (2 * (1 + c)) := by
    rw [eq_div_iff h2c]
    field_simp [hc1, h2c]
    ring
  rw [hadd, div_sub_div _ _ hden h2c, div_eq_div_iff (mul_ne_zero hden h2c) hden2]
  ring

/-- Difference identity at `p = 0` (equivalently `p = 1`):
`f(p) - f(0) = p * (1 - p) * (c^2 * n - 4 * (1 - c) * e) / (c * (c + 2(1-c)(p-p^2)))`. -/
lemma refinedBoundFn_sub_zero (c e n p : ℝ)
    (hc0 : c ≠ 0) (hden : c + 2 * (1 - c) * (p - p ^ 2) ≠ 0) :
    refinedBoundFn c e n p - refinedBoundFn c e n 0 =
      p * (1 - p) * (c ^ 2 * n - 4 * (1 - c) * e) /
        (c * (c + 2 * (1 - c) * (p - p ^ 2))) := by
  rw [refinedBoundFn_def, refinedBoundFn_zero]
  have hmul : 2 * (1 - c) / c * e = (2 * (1 - c) * e) / c := by ring
  rw [hmul, div_sub_div _ _ hden hc0,
    div_eq_div_iff (mul_ne_zero hden hc0) (mul_ne_zero hc0 hden)]
  ring

/-- Case 1 minimum of `f(p)` on `[0, 1]`: when `4 * (1 - c) * e ≥ c^2 * n`, `f(1/2) ≤ f(p)`. -/
lemma refinedBoundFn_ge_half {c e n p : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hcase : c ^ 2 * n ≤ 4 * (1 - c) * e) :
    refinedBoundFn c e n (1 / 2) ≤ refinedBoundFn c e n p := by
  have hc1 : 1 + c ≠ 0 := by linarith
  have hden : 0 < c + 2 * (1 - c) * (p - p ^ 2) := refinedBoundFn_denom_pos hc₀ hc₁ hp₀ hp₁
  have hdiff := refinedBoundFn_sub_half c e n p hc1 hden.ne'
  have hnum : 0 ≤ (2 * p - 1) ^ 2 * (4 * (1 - c) * e - c ^ 2 * n) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcase)
  have hden2 : 0 < 2 * (1 + c) * (c + 2 * (1 - c) * (p - p ^ 2)) := by positivity
  have hnonneg : 0 ≤ refinedBoundFn c e n p - refinedBoundFn c e n (1 / 2) := by
    rw [hdiff]
    exact div_nonneg hnum hden2.le
  linarith

/-- Comparison between the exact `f(1/2)` Case 1 bound and the paper's Eq. (18)/(20) bound:
`λ(c) * e + (c / 4) * n ≤ f(1/2) = λ(c) * e + (c / (2 * (1 + c))) * n` for `0 < c < 1` and
`0 ≤ n`. -/
lemma refinedBoundFn_half_ge_paperCaseOne {c e n : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hn : 0 ≤ n) :
    lambdaFactor c * e + c / 4 * n ≤ refinedBoundFn c e n (1 / 2) := by
  have hc1 : 1 + c ≠ 0 := by linarith
  rw [refinedBoundFn_half c e n hc1]
  have h1c : 0 < 1 + c := by linarith
  have hcoeff : c / 4 ≤ c / (2 * (1 + c)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hcoeff hn]

/-- Case 2 minimum of `f(p)` on `[0, 1]`: when `4 * (1 - c) * e ≤ c^2 * n`, `f(0) ≤ f(p)`. -/
lemma refinedBoundFn_ge_zero {c e n p : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hcase : 4 * (1 - c) * e ≤ c ^ 2 * n) :
    2 * (1 - c) / c * e ≤ refinedBoundFn c e n p := by
  have hden : 0 < c + 2 * (1 - c) * (p - p ^ 2) := refinedBoundFn_denom_pos hc₀ hc₁ hp₀ hp₁
  have hdiff := refinedBoundFn_sub_zero c e n p hc₀.ne' hden.ne'
  have hnum : 0 ≤ p * (1 - p) * (c ^ 2 * n - 4 * (1 - c) * e) :=
    mul_nonneg (mul_nonneg hp₀ (sub_nonneg.mpr hp₁)) (sub_nonneg.mpr hcase)
  have hden2 : 0 < c * (c + 2 * (1 - c) * (p - p ^ 2)) := mul_pos hc₀ hden
  have hnonneg : 0 ≤ refinedBoundFn c e n p - refinedBoundFn c e n 0 := by
    rw [hdiff]
    exact div_nonneg hnum hden2.le
  rw [refinedBoundFn_zero] at hnonneg
  linarith

end FunctionAnalysis

section RefinedCutBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eq. (16): `e(S, Sᶜ) ≥ f(|S|/n)` where `e = min(e(S), e(Sᶜ))` and `n = Fintype.card V`. -/
theorem edgeCutCount_ge_refinedBoundFn {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V) :
    refinedBoundFn c (min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ))
        (Fintype.card V) ((#S : ℝ) / Fintype.card V) ≤
      G.edgeCutCount S := by
  by_cases hV : IsEmpty V
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have hSc : (∅ : Finset V)ᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hSc, refinedBoundFn_def]
  · rw [not_isEmpty_iff] at hV
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    set p : ℝ := (#S : ℝ) / Fintype.card V
    set q : ℝ := (#Sᶜ : ℝ) / Fintype.card V
    set e : ℝ := min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)
    have hq_eq : q = 1 - p := by
      dsimp [p, q]
      have hcard : (#S : ℝ) + (#Sᶜ : ℝ) = Fintype.card V := by
        exact_mod_cast Finset.card_add_card_compl S
      field_simp [hn_pos.ne']
      linarith
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by positivity
    have hp1 : p ≤ 1 := by
      rw [hq_eq] at hq0
      linarith
    have hwt := edgeCutCount_weighted_ineq G h𝒜 hc₀ hcSmall hrle S
    have h1mc : 0 ≤ 1 - c := sub_nonneg.mpr hc₁.le
    have he1 : e ≤ TauCeti.inducedEdgeCount G S := min_le_left _ _
    have he2 : e ≤ TauCeti.inducedEdgeCount G Sᶜ := min_le_right _ _
    have hlhs :
        2 * (1 - c) * (1 - 2 * p + 2 * p ^ 2) * e + c * (p - p ^ 2) * Fintype.card V ≤
          (1 - (1 - c) * (p ^ 2 + q ^ 2)) * G.edgeCutCount S := by
      have hmin :
          (1 - 2 * p + 2 * p ^ 2) * e ≤
            q ^ 2 * TauCeti.inducedEdgeCount G S + p ^ 2 * TauCeti.inducedEdgeCount G Sᶜ := by
        rw [hq_eq]
        have hid : (1 - p) ^ 2 + p ^ 2 = 1 - 2 * p + 2 * p ^ 2 := by ring
        calc
          (1 - 2 * p + 2 * p ^ 2) * e
              = (1 - p) ^ 2 * e + p ^ 2 * e := by linear_combination e * hid.symm
          _ ≤ (1 - p) ^ 2 * TauCeti.inducedEdgeCount G S +
                p ^ 2 * TauCeti.inducedEdgeCount G Sᶜ :=
                add_le_add (mul_le_mul_of_nonneg_left he1 (sq_nonneg _))
                  (mul_le_mul_of_nonneg_left he2 (sq_nonneg _))
      have hpq_id : p * q = p - p ^ 2 := by rw [hq_eq]; ring
      calc
        2 * (1 - c) * (1 - 2 * p + 2 * p ^ 2) * e + c * (p - p ^ 2) * Fintype.card V
            = 2 * (1 - c) * ((1 - 2 * p + 2 * p ^ 2) * e) + c * p * q * Fintype.card V := by
                rw [← hpq_id]; ring
        _ ≤ 2 * (1 - c) *
              (q ^ 2 * TauCeti.inducedEdgeCount G S + p ^ 2 * TauCeti.inducedEdgeCount G Sᶜ) +
              c * p * q * Fintype.card V := by
                gcongr
        _ ≤ (1 - (1 - c) * (p ^ 2 + q ^ 2)) * G.edgeCutCount S := hwt
    have hden_id : 1 - (1 - c) * (p ^ 2 + q ^ 2) = c + 2 * (1 - c) * (p - p ^ 2) := by
      rw [hq_eq]; ring
    have hden_pos : 0 < c + 2 * (1 - c) * (p - p ^ 2) := refinedBoundFn_denom_pos hc₀ hc₁ hp0 hp1
    rw [refinedBoundFn_def, div_le_iff₀ hden_pos]
    rw [hden_id] at hlhs
    simpa [mul_comm (G.edgeCutCount S : ℝ)] using hlhs

/-- Tight Case 1 bound (sharpening Eq. (18)):
when `min(e(S), e(Sᶜ)) > c^2 / (4(1 - c)) * |V|`,
`e(S, Sᶜ) ≥ λ(c) * min(e(S), e(Sᶜ)) + (c / (2 * (1 + c))) * |V|`. -/
theorem edgeCutCount_ge_sharpCaseOne {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V)
    (hcase : c ^ 2 / (4 * (1 - c)) * Fintype.card V <
      min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)) :
    lambdaFactor c *
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) +
        c / (2 * (1 + c)) * Fintype.card V ≤
      G.edgeCutCount S := by
  by_cases hV : IsEmpty V
  · exfalso
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have hSc : (∅ : Finset V)ᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hSc] at hcase
  · rw [not_isEmpty_iff] at hV
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hp₀ : 0 ≤ (#S : ℝ) / Fintype.card V := by positivity
    have hp₁ : (#S : ℝ) / Fintype.card V ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ S)) hn_pos.le
    have h1mc : 0 < 4 * (1 - c) := mul_pos (by norm_num) (sub_pos.mpr hc₁)
    have hcase' :
        c ^ 2 * Fintype.card V ≤
          4 * (1 - c) *
            min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) := by
      have hlt :
          c ^ 2 * Fintype.card V <
            4 * (1 - c) *
              min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ h1mc] at hcase
        linarith
      exact hlt.le
    have hc1 : 1 + c ≠ 0 := by linarith
    have hge := refinedBoundFn_ge_half hc₀ hc₁ hp₀ hp₁ hcase'
    rw [refinedBoundFn_half _ _ _ hc1] at hge
    exact hge.trans (edgeCutCount_ge_refinedBoundFn G h𝒜 hc₀ hc₁ hcSmall hrle S)

/-- Case 1 bound (Eq. (18), repaired):
when `min(e(S), e(Sᶜ)) > c^2 / (4(1 - c)) * |V|`,
`e(S, Sᶜ) ≥ λ(c) * min(e(S), e(Sᶜ)) + (c / 4) * |V|`. -/
theorem edgeCutCount_ge_caseOne {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V)
    (hcase : c ^ 2 / (4 * (1 - c)) * Fintype.card V <
      min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)) :
    lambdaFactor c *
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) +
        c / 4 * Fintype.card V ≤
      G.edgeCutCount S := by
  have h1 := refinedBoundFn_half_ge_paperCaseOne hc₀ hc₁ (Nat.cast_nonneg (Fintype.card V))
    (e := min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ))
  have hc1 : 1 + c ≠ 0 := by linarith
  rw [refinedBoundFn_half _ _ _ hc1] at h1
  exact h1.trans (edgeCutCount_ge_sharpCaseOne G h𝒜 hc₀ hc₁ hcSmall hrle S hcase)

/-- Case 2 bound (Eq. (19), repaired):
when `min(e(S), e(Sᶜ)) ≤ c^2 / (4(1 - c)) * |V|`,
`e(S, Sᶜ) ≥ (2 * (1 - c) / c) * min(e(S), e(Sᶜ))`. -/
theorem edgeCutCount_ge_caseTwo {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V)
    (hcase : min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
      c ^ 2 / (4 * (1 - c)) * Fintype.card V) :
    2 * (1 - c) / c *
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
      G.edgeCutCount S := by
  by_cases hV : IsEmpty V
  · have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    have hSc : (∅ : Finset V)ᶜ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hSc]
  · rw [not_isEmpty_iff] at hV
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hp₀ : 0 ≤ (#S : ℝ) / Fintype.card V := by positivity
    have hp₁ : (#S : ℝ) / Fintype.card V ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ S)) hn_pos.le
    have h1mc : 0 < 4 * (1 - c) := mul_pos (by norm_num) (sub_pos.mpr hc₁)
    have hcase' :
        4 * (1 - c) *
            min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) ≤
          c ^ 2 * Fintype.card V := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1mc] at hcase
      linarith
    have h2 := refinedBoundFn_ge_zero hc₀ hc₁ hp₀ hp₁ hcase'
    exact h2.trans (edgeCutCount_ge_refinedBoundFn G h𝒜 hc₀ hc₁ hcSmall hrle S)

/-- **Refined Piecewise Lower Bound (Eq. (18)–(20), repaired)**:
Under `0 < c < 1` and `blockDegree 𝒜 v ≤ G.degree v`, for any `S : Finset V`:
- if `min(e(S), e(Sᶜ)) > c^2 / (4(1 - c)) * |V|`, then
  `e(S, Sᶜ) ≥ (2(1 - c) / (1 + c)) * min(e(S), e(Sᶜ)) + (c / 4) * |V|`;
- if `min(e(S), e(Sᶜ)) ≤ c^2 / (4(1 - c)) * |V|`, then
  `e(S, Sᶜ) ≥ (2(1 - c) / c) * min(e(S), e(Sᶜ))`. -/
theorem edgeCutCount_ge_refined_piecewise {𝒜 : Finset (Finset V)} (h𝒜 : IsTwoPartition 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c)
    (hrle : ∀ v : V, blockDegree 𝒜 v ≤ G.degree v) (S : Finset V) :
    (if c ^ 2 / (4 * (1 - c)) * Fintype.card V <
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)
      then lambdaFactor c *
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) +
        c / 4 * Fintype.card V
      else 2 * (1 - c) / c *
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)) ≤
      G.edgeCutCount S := by
  split_ifs with hcase
  · exact edgeCutCount_ge_caseOne G h𝒜 hc₀ hc₁ hcSmall hrle S hcase
  · push Not at hcase
    exact edgeCutCount_ge_caseTwo G h𝒜 hc₀ hc₁ hcSmall hrle S hcase

/-- Corollary of `edgeCutCount_ge_refined_piecewise` assuming `IsTwoPartition.NoIsolatedSubgraphs`
instead of the explicit degree inequality `blockDegree 𝒜 v ≤ G.degree v`. -/
theorem edgeCutCount_ge_refined_piecewise_of_noIsolated {𝒜 : Finset (Finset V)}
    (h𝒜 : IsTwoPartition 𝒜) (hnoiso : IsTwoPartition.NoIsolatedSubgraphs G 𝒜)
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hcSmall : ∀ A ∈ 𝒜, IsCSmall (G.induce (A : Set V)) c) (S : Finset V) :
    (if c ^ 2 / (4 * (1 - c)) * Fintype.card V <
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)
      then lambdaFactor c *
          min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ) +
        c / 4 * Fintype.card V
      else 2 * (1 - c) / c *
        min (TauCeti.inducedEdgeCount G S : ℝ) (TauCeti.inducedEdgeCount G Sᶜ : ℝ)) ≤
      G.edgeCutCount S :=
  edgeCutCount_ge_refined_piecewise G h𝒜 hc₀ hc₁ hcSmall
    (blockDegree_le_degree_of_noIsolated G h𝒜 hnoiso) S

end RefinedCutBounds

end Papers.arxiv_2308_07349
