module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
   univalent functions", arXiv:2307.14365, https://arxiv.org/abs/2307.14365. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Preliminary Results on Carathéodory Coefficients and Quadratic Maxima

This module formalizes Section 2 of Sanju Mandal and Molla Basir Ahamed,
*Second Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
univalent functions* (`arXiv:2307.14365`):

1. **Lemma 2.1 (Libera–Złotkiewicz coefficient parameterization and extremal uniqueness):**
   real-normalized coefficient parameterization `c₁ = 2 τ₁`,
   `c₂ = 2 τ₁² + 2 (1 - τ₁²) τ₂`, and
   `c₃ = 2 τ₁³ + 4 (1 - τ₁²) τ₁ τ₂ - 2 (1 - τ₁²) τ₁ τ₂² + 2 (1 - τ₁²)(1 - |τ₂|²) τ₃`
   for `τ₁ ∈ [0, 1]` and `τ₂, τ₃ ∈ closedBall 0 1`, together with the first-, second-, and
   third-order rational extremal Carathéodory functions, their membership and Taylor
   coefficients, and their uniqueness on `ball 0 1`.

## Main declarations

- `Papers.arxiv_2307_14365.exists_liberaZlotkiewicz_params`: real-normalized third-order
  Libera–Złotkiewicz parameterization (`\label{lem-2.1}`, `\eqref{eq-2.2}`–`\eqref{eq-2.4}`).
- `Papers.arxiv_2307_14365.caratheodoryExtremalThree`,
  `Papers.arxiv_2307_14365.isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `Papers.arxiv_2307_14365.deriv_caratheodoryExtremalThree_zero`,
  `Papers.arxiv_2307_14365.iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two`,
  `Papers.arxiv_2307_14365.iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six`:
  third-order rational Carathéodory extremal function, normalized Carathéodory membership, and
  Taylor coefficients at `0`.
- `Papers.arxiv_2307_14365.eqOn_caratheodoryExtremalOne_of_norm_eq_one`,
  `Papers.arxiv_2307_14365.eqOn_caratheodoryExtremalTwo_of_norm_eq_one`,
  `Papers.arxiv_2307_14365.eqOn_caratheodoryExtremalThree_of_norm_eq_one`: first-, second-, and
  third-order extremal uniqueness characterizations.

## Source correspondence

In `main.tex` (Section 2):
- `\label{lem-2.1}` (`\eqref{eq-2.2}`, `\eqref{eq-2.3}`, `\eqref{eq-2.4}`):
  `exists_liberaZlotkiewicz_params`, `caratheodoryExtremalThree`,
  `isNormalizedCaratheodory_caratheodoryExtremalThree`, `deriv_caratheodoryExtremalThree_zero`,
  `iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two`,
  `iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six`,
  `eqOn_caratheodoryExtremalOne_of_norm_eq_one`,
  `eqOn_caratheodoryExtremalTwo_of_norm_eq_one`,
  `eqOn_caratheodoryExtremalThree_of_norm_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_14365

open Complex Metric Set Filter Topology

/-! ### Lemma 2.1: Libera–Złotkiewicz parameterization and extremal uniqueness -/

section LiberaZlotkiewicz

/-- **Libera–Złotkiewicz coefficient parameterization.**
If `p` is a normalized Carathéodory function with `(deriv p 0).im = 0` and `0 ≤ (deriv p 0).re`,
then there exist `τ₁ ∈ [0, 1]` and `τ₂, τ₃ : ℂ` with `‖τ₂‖ ≤ 1`, `‖τ₃‖ ≤ 1` parameterizing
`c₁ = deriv p 0`, `c₂ = iteratedDeriv 2 p 0 / 2`, and `c₃ = iteratedDeriv 3 p 0 / 6`. -/
theorem exists_liberaZlotkiewicz_params {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p)
    (him : (deriv p 0).im = 0) (hre : 0 ≤ (deriv p 0).re) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ), 0 ≤ τ₁ ∧ τ₁ ≤ 1 ∧ ‖τ₂‖ ≤ 1 ∧ ‖τ₃‖ ≤ 1 ∧
      deriv p 0 = 2 * (τ₁ : ℂ) ∧
      iteratedDeriv 2 p 0 / 2 =
        2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  let τ₁ : ℝ := (deriv p 0).re / 2
  have hc1_norm : ‖deriv p 0‖ ≤ 2 := by
    simpa [iteratedDeriv_one] using
      hp.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  have hc1_eq : deriv p 0 = ((deriv p 0).re : ℂ) := by
    have h := (re_add_im (deriv p 0)).symm
    simpa [him] using h
  have hc1_re_le : (deriv p 0).re ≤ 2 := by
    have hnorm : ‖((deriv p 0).re : ℂ)‖ = (deriv p 0).re := by
      rw [Complex.norm_real, Real.norm_of_nonneg hre]
    rw [← hc1_eq] at hnorm
    linarith
  have hτ₁_nonneg : 0 ≤ τ₁ := by dsimp only [τ₁]; linarith
  have hτ₁_le : τ₁ ≤ 1 := by dsimp only [τ₁]; linarith
  have hc1_τ₁ : deriv p 0 = 2 * (τ₁ : ℂ) := by
    rw [hc1_eq]
    dsimp only [τ₁]
    push_cast
    ring
  have h4_eq : 4 - (deriv p 0) ^ 2 = 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) := by
    rw [hc1_τ₁]
    push_cast
    ring
  obtain ⟨τ₂, τ₃, hτ₂, hτ₃, h2, h3⟩ := hp.exists_liberaZlotkiewicz_repr_of_im_zero him
  refine ⟨τ₁, τ₂, τ₃, hτ₁_nonneg, hτ₁_le, hτ₂, hτ₃, hc1_τ₁, ?_, ?_⟩
  · rw [h4_eq, hc1_τ₁] at h2
    linear_combination h2 / 2
  · rw [h4_eq, hc1_τ₁] at h3
    linear_combination h3 / 4

/-- Third-order rational extremal Carathéodory function `p_3(t₁, t₂, t₃; z)` from Lemma 2.1. -/
noncomputable def caratheodoryExtremalThree (t₁ t₂ t₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
      (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
    (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
      (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3)

/-- Definitional formula for `caratheodoryExtremalThree t₁ t₂ t₃` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalThree_def (t₁ t₂ t₃ : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ = fun z ↦
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
        (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) := by
  rfl

/-- Pointwise evaluation formula for `caratheodoryExtremalThree`. -/
@[simp, grind =]
theorem caratheodoryExtremalThree_apply (t₁ t₂ t₃ z : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ z =
      (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁) * z +
          (starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂) * z ^ 2 + t₃ * z ^ 3) /
        (1 + (starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁) * z +
          (starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂) * z ^ 2 - t₃ * z ^ 3) := by
  rfl

/-- Every third-order extremal Carathéodory function takes the value `1` at `0`. -/
theorem caratheodoryExtremalThree_zero (t₁ t₂ t₃ : ℂ) :
    caratheodoryExtremalThree t₁ t₂ t₃ 0 = 1 := by
  simp

private lemma hasDerivAt_iteratedDeriv_two_of_isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three_of_isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_two_disc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : z ∈ ball 0 1) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z :=
  hasDerivAt_iteratedDeriv_two_of_isOpen isOpen_ball hf hz

private lemma hasDerivAt_iteratedDeriv_three_disc {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ} (hz : z ∈ ball 0 1) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z :=
  hasDerivAt_iteratedDeriv_three_of_isOpen isOpen_ball hf hz

private lemma moebius_comp_diff_mapsTo {t : ℂ} (ht : ‖t‖ < 1) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg_maps : MapsTo g (ball 0 1) (ball 0 1)) :
    let ψ : ℂ → ℂ := fun z ↦ (t + g z) / (1 + starRingEnd ℂ t * g z)
    DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) (ball 0 1) := by
  intro ψ
  have hneg : ‖-t‖ < 1 := by simpa using ht
  have hψ_eq : ψ = (fun w : ℂ ↦ (w - (-t)) / (1 - starRingEnd ℂ (-t) * w)) ∘ g := by
    ext z
    simp only [ψ, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm t (g z)]
  rw [hψ_eq]
  exact ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp
      hg_diff hg_maps,
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hg_maps⟩

private lemma one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := fun h0 ↦ by
  have hn : ‖w‖ = 1 := by
    simpa [norm_neg] using congrArg norm (show -w = 1 by linear_combination -h0)
  linarith

private lemma one_add_div_one_sub_eq_caratheodoryExtremalThree {t₁ t₂ t₃ z : ℂ}
    (ht₁ : ‖t₁‖ < 1) (hD₁ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0)
    (hg₁ : ‖(t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z)‖ < 1) :
    let g₁ := (t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z)
    let ω := z * ((t₁ + g₁) / (1 + starRingEnd ℂ t₁ * g₁))
    (1 + ω) / (1 - ω) = caratheodoryExtremalThree t₁ t₂ t₃ z := by
  intro g₁ ω
  let D₁ : ℂ := 1 + starRingEnd ℂ t₂ * t₃ * z
  let N₁ : ℂ := t₂ * z + t₃ * z ^ 2
  let A_num : ℂ := z * (t₁ * D₁ + N₁)
  let A_den : ℂ := D₁ + starRingEnd ℂ t₁ * N₁
  have h1g₁ : 1 + starRingEnd ℂ t₁ * g₁ ≠ 0 := one_add_ne_zero_of_norm_lt_one (by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg t₁, norm_nonneg g₁])
  have hden : 1 + starRingEnd ℂ t₁ * (N₁ / D₁) = A_den / D₁ := by
    dsimp only [D₁, N₁, A_den]; rw [mul_div_assoc', one_add_div hD₁]
  have hA_den : A_den ≠ 0 := fun h0 ↦
    h1g₁ (by change 1 + starRingEnd ℂ t₁ * (N₁ / D₁) = 0; rw [hden, h0, zero_div])
  have hω_z : ω = A_num / A_den := by
    have hnum : t₁ + N₁ / D₁ = (t₁ * D₁ + N₁) / D₁ := add_div' _ _ _ hD₁
    change z * ((t₁ + N₁ / D₁) / (1 + starRingEnd ℂ t₁ * (N₁ / D₁))) = A_num / A_den
    rw [hnum, hden, div_div_div_cancel_right₀ hD₁]; dsimp only [A_num]; ring
  rw [caratheodoryExtremalThree_apply, hω_z, one_add_div hA_den, one_sub_div hA_den,
    div_div_div_cancel_right₀ hA_den]
  congr 1 <;> dsimp only [A_den, A_num, D₁, N₁] <;> ring

/-- For `t₁, t₂, t₃ : ℂ` with `‖t₁‖ < 1`, `‖t₂‖ < 1`, and `‖t₃‖ ≤ 1`,
`caratheodoryExtremalThree t₁ t₂ t₃` belongs to the normalized Carathéodory class. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {t₁ t₂ t₃ : ℂ}
    (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) (ht₃ : ‖t₃‖ ≤ 1) :
    Complex.IsNormalizedCaratheodory (caratheodoryExtremalThree t₁ t₂ t₃) := by
  let g₂ : ℂ → ℂ := fun z ↦ t₃ * z
  have hg₂_maps : MapsTo g₂ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht₃).trans_lt (mem_ball_zero_iff.mp hz)
  let ψ₂ : ℂ → ℂ := fun z ↦ (t₂ + g₂ z) / (1 + starRingEnd ℂ t₂ * g₂ z)
  obtain ⟨hψ₂_diff, hψ₂_maps⟩ := moebius_comp_diff_mapsTo ht₂
    ((differentiableOn_const t₃).mul differentiableOn_id) hg₂_maps
  let g₁ : ℂ → ℂ := fun z ↦ z * ψ₂ z
  have hg₁_maps : MapsTo g₁ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    have hlt : ‖ψ₂ z‖ < 1 := mem_ball_zero_iff.mp (hψ₂_maps hz)
    exact (mul_le_of_le_one_right (norm_nonneg z) hlt.le).trans_lt (mem_ball_zero_iff.mp hz)
  let ψ₁ : ℂ → ℂ := fun z ↦ (t₁ + g₁ z) / (1 + starRingEnd ℂ t₁ * g₁ z)
  obtain ⟨hψ₁_diff, hψ₁_maps⟩ := moebius_comp_diff_mapsTo ht₁
    (differentiableOn_id.mul hψ₂_diff) hg₁_maps
  let ω : ℂ → ℂ := fun z ↦ z * ψ₁ z
  refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, differentiableOn_id.mul hψ₁_diff, by simp [ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg z) (mem_ball_zero_iff.mp (hψ₁_maps hz)).le
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hD₁ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0 := one_add_ne_zero_of_norm_lt_one (by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have : ‖t₂‖ * ‖t₃‖ ≤ ‖t₂‖ := mul_le_of_le_one_right (norm_nonneg t₂) ht₃
      nlinarith [norm_nonneg t₂, norm_nonneg z])
    have hg₁_z : g₁ z = (t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z) := by
      dsimp only [g₁, ψ₂, g₂]; rw [mul_assoc (starRingEnd ℂ t₂) t₃ z]; field_simp [hD₁]
    have hg₁_lt : ‖(t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z)‖ < 1 := by
      rw [← hg₁_z]; exact mem_ball_zero_iff.mp (hg₁_maps hz)
    have hω_z : ω z = z * ((t₁ + (t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z)) /
        (1 + starRingEnd ℂ t₁ * ((t₂ * z + t₃ * z ^ 2) /
          (1 + starRingEnd ℂ t₂ * t₃ * z)))) := by
      dsimp only [ω, ψ₁]; rw [hg₁_z]
    rw [hω_z]
    exact (one_add_div_one_sub_eq_caratheodoryExtremalThree ht₁ hD₁ hg₁_lt).symm

private lemma hasDerivAt_cubic (c₀ c₁ c₂ c₃ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3)
      (c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
  have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * z) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul c₂
  have h3 : HasDerivAt (fun w : ℂ ↦ c₃ * w ^ 3) (3 * c₃ * z ^ 2) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 3 z).const_mul c₃
  exact (h1.add h2).add h3

private lemma hasDerivAt_quad (c₀ c₁ c₂ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w + c₂ * w ^ 2) (c₁ + 2 * c₂ * z) z := by
  simpa using hasDerivAt_cubic c₀ c₁ c₂ 0 z

private lemma hasDerivAt_caratheodoryExtremalThree_coeffs (t₁ t₂ t₃ : ℂ) :
    deriv (caratheodoryExtremalThree t₁ t₂ t₃) 0 = 2 * t₁ ∧
      iteratedDeriv 2 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 2 =
        2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      iteratedDeriv 3 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 6 =
        2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
          2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
  let a₁ : ℂ := starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ + t₁
  let a₂ : ℂ := starRingEnd ℂ t₁ * t₃ + t₁ * starRingEnd ℂ t₂ * t₃ + t₂
  let b₁ : ℂ := starRingEnd ℂ t₂ * t₃ + starRingEnd ℂ t₁ * t₂ - t₁
  let b₂ : ℂ := starRingEnd ℂ t₁ * t₃ - t₁ * starRingEnd ℂ t₂ * t₃ - t₂
  let N : ℂ → ℂ := fun z ↦ 1 + a₁ * z + a₂ * z ^ 2 + t₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 + (-t₃) * z ^ 3
  let f : ℂ → ℂ := caratheodoryExtremalThree t₁ t₂ t₃
  let U : Set ℂ := {z : ℂ | D z ≠ 0}
  have hN_d : ∀ z : ℂ, HasDerivAt N (a₁ + 2 * a₂ * z + 3 * t₃ * z ^ 2) z :=
    hasDerivAt_cubic 1 a₁ a₂ t₃
  have hD_d : ∀ z : ℂ, HasDerivAt D (b₁ + 2 * b₂ * z + 3 * (-t₃) * z ^ 2) z :=
    hasDerivAt_cubic 1 b₁ b₂ (-t₃)
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hD_d z).continuousAt)
  have h0U : (0 : ℂ) ∈ U := by simp [U, D]
  have hf_eq : f = fun z ↦ N z / D z := by
    ext z
    simp only [f, N, D, a₁, a₂, b₁, b₂, caratheodoryExtremalThree_apply]
    ring
  have hf_diff : DifferentiableOn ℂ f U := by
    rw [hf_eq]
    exact DifferentiableOn.div (fun z _ ↦ (hN_d z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (hD_d z).differentiableAt.differentiableWithinAt) fun _ hz ↦ hz
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [hf_eq]
    exact div_mul_cancel₀ (N z) hz
  have hderiv1_ev :
      (fun z ↦ deriv f z * D z + f z * (b₁ + 2 * b₂ * z + 3 * (-t₃) * z ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ a₁ + 2 * a₂ * z + 3 * t₃ * z ^ 2 := by
    filter_upwards [hU_open.mem_nhds h0U, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hfd : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    exact (hfd.fun_mul (hD_d z)).deriv.symm.trans (heq.deriv_eq.trans (hN_d z).deriv)
  have hf0 : f 0 = 1 := caratheodoryExtremalThree_zero t₁ t₂ t₃
  have hD0 : D 0 = 1 := by simp [D]
  have hc1 : deriv f 0 = 2 * t₁ := by
    have h := hderiv1_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at h
    dsimp only [a₁, b₁] at h
    linear_combination h
  have hderiv2_ev :
      (fun z ↦ iteratedDeriv 2 f z * D z +
          2 * deriv f z * (b₁ + 2 * b₂ * z + 3 * (-t₃) * z ^ 2) +
          f z * (2 * b₂ + 2 * (3 * (-t₃)) * z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ 2 * a₂ + 2 * (3 * t₃) * z := by
    filter_upwards [hU_open.mem_nhds h0U, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hf1 : HasDerivAt f (deriv f z) z :=
      (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f z) z :=
      hasDerivAt_iteratedDeriv_two_of_isOpen hU_open hf_diff hz
    have hD' := hasDerivAt_quad b₁ (2 * b₂) (3 * (-t₃)) z
    have hR := hasDerivAt_quad a₁ (2 * a₂) (3 * t₃) z
    have hL := (hf2.fun_mul (hD_d z)).fun_add (hf1.fun_mul hD')
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hconj₁ : t₁ * starRingEnd ℂ t₁ = ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hconj₂ : t₂ * starRingEnd ℂ t₂ = ((‖t₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hcast₁ : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖t₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hcast₂ : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖t₂‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : iteratedDeriv 2 f 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    have h := hderiv2_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, hc1] at h
    rw [hcast₁, ← hconj₁]
    dsimp only [a₂, b₁, b₂] at h
    linear_combination h / 2
  refine ⟨hc1, hc2, ?_⟩
  have hf1_0 : HasDerivAt f (deriv f 0) 0 :=
    (hf_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt
  have hf2_0 : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 :=
    hasDerivAt_iteratedDeriv_two_of_isOpen hU_open hf_diff h0U
  have hf3_0 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f 0) 0 :=
    hasDerivAt_iteratedDeriv_three_of_isOpen hU_open hf_diff h0U
  have hD'_0 : HasDerivAt (fun w : ℂ ↦ b₁ + 2 * b₂ * w + 3 * (-t₃) * w ^ 2) (2 * b₂) 0 := by
    simpa using hasDerivAt_quad b₁ (2 * b₂) (3 * (-t₃)) 0
  have hD''_0 : HasDerivAt (fun w : ℂ ↦ 2 * b₂ + 2 * (3 * (-t₃)) * w) (2 * (3 * (-t₃))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * (3 * (-t₃)))).const_add (2 * b₂)
  have hR0 : HasDerivAt (fun w : ℂ ↦ 2 * a₂ + 2 * (3 * t₃) * w) (2 * (3 * t₃)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * (3 * t₃))).const_add (2 * a₂)
  have hL0 := ((hf3_0.fun_mul (hD_d 0)).fun_add
    ((hf2_0.const_mul 2).fun_mul hD'_0)).fun_add (hf1_0.fun_mul hD''_0)
  have hEq := hL0.deriv.symm.trans (hderiv2_ev.deriv_eq.trans hR0.deriv)
  have hc2' : iteratedDeriv 2 f 0 =
      2 * (2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) := by
    linear_combination 2 * hc2
  simp only [hf0, hD0, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, hc1, hc2'] at hEq
  rw [hcast₁, ← hconj₁] at hEq ⊢
  rw [hcast₂, ← hconj₂]
  dsimp only [b₁, b₂] at hEq
  linear_combination hEq / 6

/-- First Taylor coefficient at `0` of `caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem deriv_caratheodoryExtremalThree_zero (t₁ t₂ t₃ : ℂ) :
    deriv (caratheodoryExtremalThree t₁ t₂ t₃) 0 = 2 * t₁ :=
  (hasDerivAt_caratheodoryExtremalThree_coeffs t₁ t₂ t₃).1

/-- Second Taylor coefficient at `0` of `caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two (t₁ t₂ t₃ : ℂ) :
    iteratedDeriv 2 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ :=
  (hasDerivAt_caratheodoryExtremalThree_coeffs t₁ t₂ t₃).2.1

/-- Third Taylor coefficient at `0` of `caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six (t₁ t₂ t₃ : ℂ) :
    iteratedDeriv 3 (caratheodoryExtremalThree t₁ t₂ t₃) 0 / 6 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ :=
  (hasDerivAt_caratheodoryExtremalThree_coeffs t₁ t₂ t₃).2.2

private lemma isSchwarzMap_dslope_coeffs {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (ball 0 1) ∧
      dslope ω 0 0 = deriv ω 0 ∧
      (∀ z : ℂ, ω z = z * dslope ω 0 z) ∧
      iteratedDeriv 2 ω 0 / 2 = deriv (dslope ω 0) 0 ∧
      iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 (dslope ω 0) 0 / 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = deriv ω 0 := dslope_same ω 0
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    exact h.symm
  have hd1_ev : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hψz : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [show ω = fun w ↦ w * ψ w from funext hω_eq]
      exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hd2_ev : iteratedDeriv 2 ω =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv ψ z + z * iteratedDeriv 2 ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1_ev.eventuallyEq_nhds] with z hz heq
    have hψ1 : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hψ2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ z) z :=
      hasDerivAt_iteratedDeriv_two_disc hψ_diff hz
    have hR := hψ1.fun_add ((hasDerivAt_id' z).fun_mul hψ2)
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hR.deriv]
    ring
  have h2_eq : iteratedDeriv 2 ω 0 / 2 = deriv ψ 0 := by
    have h := hd2_ev.self_of_nhds
    linear_combination h / 2
  have h3_eq : iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 ψ 0 / 2 := by
    have hψ2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_two_disc hψ_diff h0
    have hψ3 : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_three_disc hψ_diff h0
    have hR := (hψ2.const_mul 2).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hψ3)
    rw [iteratedDeriv_succ, hd2_ev.deriv_eq, hR.deriv]
    ring
  exact ⟨hψ_diff, hψ0, hω_eq, h2_eq, h3_eq⟩

private lemma isSchwarzMap_eqOn_mul_of_norm_eq_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    {t : ℂ} (ht : ‖t‖ = 1) (hd : deriv ω 0 = t) :
    EqOn ω (fun z ↦ t * z) (ball 0 1) := by
  obtain ⟨hψ_diff, hψ0, hω_eq, _, _⟩ := isSchwarzMap_dslope_coeffs hω
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, hψ0, hd, ht]
    exact hω.norm_dslope_le_one hz
  have hconst : EqOn (dslope ω 0) (Function.const ℂ (dslope ω 0 0)) (ball 0 1) :=
    eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  intro z hz
  rw [hω_eq z, hconst hz, Function.const_apply, hψ0, hd, mul_comm]

private lemma isSchwarzMap_moebius_step {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (ht : ‖deriv ω 0‖ < 1) :
    let t := deriv ω 0
    let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t) / (1 - starRingEnd ℂ t * dslope ω 0 z)
    MapsTo (dslope ω 0) (ball 0 1) (ball 0 1) ∧
      IsSchwarzMap g ∧
      iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * deriv g 0 ∧
      iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t * (deriv g 0) ^ 2 := by
  intro t g
  obtain ⟨hψ_diff, hψ0, _, hω2, hω3⟩ := isSchwarzMap_dslope_coeffs hω
  let ψ : ℂ → ℂ := dslope ω 0
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
      eq_const_of_exists_max hψ_diff hz hismax
    have h0' : ‖ψ 0‖ = 1 := by rw [hconst h0]; exact hmax
    have h0'' : ‖deriv ω 0‖ = 1 := by rwa [show ψ 0 = deriv ω 0 from hψ0] at h0'
    linarith
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht).comp hψ_maps, by
        dsimp only [g, t]; rw [dslope_same]; simp⟩
  let c : ℂ := starRingEnd ℂ t
  have hbilin : (fun z ↦ ψ z * (1 + c * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hψz : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    have hcψ : ‖c * ψ z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      dsimp only [t]
      nlinarith [norm_nonneg (deriv ω 0), norm_nonneg (ψ z)]
    have hden : 1 - c * ψ z ≠ 0 := fun h0' ↦ by
      have heq : c * ψ z = 1 := by linear_combination -h0'
      have hn : ‖c * ψ z‖ = 1 := by simpa using congrArg norm heq
      linarith
    have hmul : g z * (1 - c * ψ z) = ψ z - t := div_mul_cancel₀ (ψ z - t) hden
    linear_combination -hmul
  have hd1_ev :
      (fun z ↦ deriv ψ z * (1 + c * g z) + c * ψ z * deriv g z) =ᶠ[𝓝 (0 : ℂ)] deriv g := by
    filter_upwards [isOpen_ball.mem_nhds h0, hbilin.eventuallyEq_nhds] with z hz heq
    have hψd : HasDerivAt ψ (deriv ψ z) z :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgd : HasDerivAt g (deriv g z) z :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL := hψd.fun_mul ((hgd.const_mul c).const_add 1)
    have hR := hgd.const_add t
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have h1t_eq : 1 - c * t = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]
    rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hdψ0 : deriv ψ 0 = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
    have h := hd1_ev.self_of_nhds
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t from hψ0] at h
    rw [← h1t_eq]
    linear_combination h
  have hd2ψ0 : iteratedDeriv 2 ψ 0 / 2 =
      ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
        ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * c * (deriv g 0) ^ 2 := by
    have hψ1 : HasDerivAt ψ (deriv ψ 0) 0 :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hψ2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ 0) 0 :=
      hasDerivAt_iteratedDeriv_two_disc hψ_diff h0
    have hg1 : HasDerivAt g (deriv g 0) 0 :=
      (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g 0) 0 :=
      hasDerivAt_iteratedDeriv_two_disc hg.differentiableOn h0
    have hL := (hψ2.fun_mul ((hg1.const_mul c).const_add 1)).fun_add
      ((hψ1.const_mul c).fun_mul hg2)
    have hEq := hL.deriv.symm.trans (hd1_ev.deriv_eq.trans hg2.deriv)
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t from hψ0] at hEq
    rw [hdψ0, ← h1t_eq] at hEq
    rw [← h1t_eq]
    linear_combination hEq / 2
  exact ⟨hψ_maps, hg, hω2.trans hdψ0, hω3.trans hd2ψ0⟩

private lemma cayleySchwarzMap_deriv_relations {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    let ω := Complex.cayleySchwarzMap p
    IsSchwarzMap ω ∧
      deriv p 0 = 2 * deriv ω 0 ∧
      iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (deriv ω 0) ^ 3) := by
  intro ω
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff,
      fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have hd1 : (fun z ↦ deriv p z * (1 - ω z) - p z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds h0, hrel.eventuallyEq_nhds] with z hz heq
    have hpd : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωd : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL := hpd.fun_mul (hωd.const_sub 1)
    have hR := hωd.const_add 1
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hR.deriv)
    linear_combination hEq
  have hd2 :
      (fun z ↦ iteratedDeriv 2 p z * (1 - ω z) - 2 * deriv p z * deriv ω z -
        p z * iteratedDeriv 2 ω z) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 ω := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1.eventuallyEq_nhds] with z hz heq
    have hp1 : HasDerivAt p (deriv p z) z :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p z) z :=
      hasDerivAt_iteratedDeriv_two_disc hp_diff hz
    have hω1 : HasDerivAt ω (deriv ω z) z :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω z) z :=
      hasDerivAt_iteratedDeriv_two_disc hω.differentiableOn hz
    have hL := (hp2.fun_mul (hω1.const_sub 1)).fun_sub (hp1.fun_mul hω2)
    have hEq := hL.deriv.symm.trans (heq.deriv_eq.trans hω2.deriv)
    linear_combination hEq
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by
    have h := hd1.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at h
    linear_combination h
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    have h := hd2.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul, hc1] at h
    linear_combination h / 2
  have hc3 : iteratedDeriv 3 p 0 / 6 =
      2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (deriv ω 0) ^ 3) := by
    have hp1 : HasDerivAt p (deriv p 0) 0 :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hp2 : HasDerivAt (deriv p) (iteratedDeriv 2 p 0) 0 :=
      hasDerivAt_iteratedDeriv_two_disc hp_diff h0
    have hp3 : HasDerivAt (iteratedDeriv 2 p) (iteratedDeriv 3 p 0) 0 :=
      hasDerivAt_iteratedDeriv_three_disc hp_diff h0
    have hω1 : HasDerivAt ω (deriv ω 0) 0 :=
      (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω 0) 0 :=
      hasDerivAt_iteratedDeriv_two_disc hω.differentiableOn h0
    have hω3 : HasDerivAt (iteratedDeriv 2 ω) (iteratedDeriv 3 ω 0) 0 :=
      hasDerivAt_iteratedDeriv_three_disc hω.differentiableOn h0
    have hL := ((hp3.fun_mul (hω1.const_sub 1)).fun_sub
      ((hp2.const_mul 2).fun_mul hω2)).fun_sub (hp1.fun_mul hω3)
    have hEq := hL.deriv.symm.trans (hd2.deriv_eq.trans hω3.deriv)
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at hEq
    linear_combination hEq / 6 + (deriv ω 0) * hc2 + (iteratedDeriv 2 ω 0 / 2) * hc1
  exact ⟨hω, hc1, hc2, hc3⟩

/-- **First-order extremal uniqueness.** If `p` is a normalized Carathéodory
function with `deriv p 0 = 2 * t₁` and `‖t₁‖ = 1`, then `p` agrees on `Metric.ball 0 1` with
`Complex.caratheodoryExtremalOne t₁`. -/
theorem eqOn_caratheodoryExtremalOne_of_norm_eq_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {t₁ : ℂ} (ht₁ : ‖t₁‖ = 1)
    (hp₁ : deriv p 0 = 2 * t₁) :
    EqOn p (Complex.caratheodoryExtremalOne t₁) (Metric.ball 0 1) :=
  hp.eqOn_caratheodoryExtremalOne_of_deriv_zero ht₁ hp₁

/-- **Second-order extremal uniqueness.** If `p` is a normalized Carathéodory
function with `‖t₁‖ < 1`, `‖t₂‖ = 1`, `deriv p 0 = 2 * t₁`, and
`iteratedDeriv 2 p 0 / 2 = 2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂`, then `p` agrees on
`Metric.ball 0 1` with `Complex.caratheodoryExtremalTwo t₁ t₂`. -/
theorem eqOn_caratheodoryExtremalTwo_of_norm_eq_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {t₁ t₂ : ℂ}
    (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ = 1)
    (hp₁ : deriv p 0 = 2 * t₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) :
    EqOn p (Complex.caratheodoryExtremalTwo t₁ t₂) (Metric.ball 0 1) :=
  hp.eqOn_caratheodoryExtremalTwo_of_coeff ht₁ ht₂ hp₁ hp₂

/-- **Third-order extremal uniqueness.** If `p` is a normalized Carathéodory
function with `‖t₁‖ < 1`, `‖t₂‖ < 1`, `‖t₃‖ = 1`, and Taylor coefficients matching
`t₁, t₂, t₃`, then `p` agrees on `Metric.ball 0 1` with `caratheodoryExtremalThree t₁ t₂ t₃`. -/
theorem eqOn_caratheodoryExtremalThree_of_norm_eq_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {t₁ t₂ t₃ : ℂ}
    (ht₁ : ‖t₁‖ < 1) (ht₂ : ‖t₂‖ < 1) (ht₃ : ‖t₃‖ = 1)
    (hp₁ : deriv p 0 = 2 * t₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 =
      2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂)
    (hp₃ : iteratedDeriv 3 p 0 / 6 =
      2 * t₁ ^ 3 + 4 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₁ * t₂ -
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 +
        2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃) :
    EqOn p (caratheodoryExtremalThree t₁ t₂ t₃) (Metric.ball 0 1) := by
  obtain ⟨hω, hc1, hc2, hc3⟩ := cayleySchwarzMap_deriv_relations hp
  set ω : ℂ → ℂ := Complex.cayleySchwarzMap p
  have hdω : deriv ω 0 = t₁ := by linear_combination -(hp₁.symm.trans hc1) / 2
  have h1t₁_ne : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg t₁])
  have h1t₂_ne : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg t₂])
  have hω2 : iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ := by
    have h := hp₂.symm.trans hc2
    rw [hdω] at h
    linear_combination -h / 2
  have hω3 : iteratedDeriv 3 ω 0 / 6 =
      ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ -
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * t₂ ^ 2 := by
    have h := hp₃.symm.trans hc3
    rw [hdω, hω2] at h
    linear_combination -h / 2
  obtain ⟨hψ₁_maps, hg₁, hg₁_2, hg₁_3⟩ := isSchwarzMap_moebius_step hω (by rwa [hdω])
  let g₁ : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
  have hg₁' : IsSchwarzMap g₁ := by rw [hdω] at hg₁; exact hg₁
  have hdg₁ : deriv g₁ 0 = t₂ := by
    rw [hdω] at hg₁_2
    have h2 : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g₁ 0 :=
      hω2.symm.trans hg₁_2
    exact mul_left_cancel₀ h1t₁_ne h2.symm
  have hd2g₁ : iteratedDeriv 2 g₁ 0 / 2 = ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ := by
    rw [hdω] at hg₁_3
    have h3 : iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g₁ 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (deriv g₁ 0) ^ 2 := hg₁_3
    rw [hdg₁, hω3] at h3
    have hmul : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g₁ 0 / 2) =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃) := by
      linear_combination -h3
    exact mul_left_cancel₀ h1t₁_ne hmul
  obtain ⟨hψ₂_maps, hg₂, hg₂_2, _⟩ := isSchwarzMap_moebius_step hg₁' (by rwa [hdg₁])
  let g₂ : ℂ → ℂ := fun z ↦ (dslope g₁ 0 z - t₂) / (1 - starRingEnd ℂ t₂ * dslope g₁ 0 z)
  have hg₂' : IsSchwarzMap g₂ := by rw [hdg₁] at hg₂; exact hg₂
  have hdg₂ : deriv g₂ 0 = t₃ := by
    rw [hdg₁] at hg₂_2
    have h2 : ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ = ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * deriv g₂ 0 :=
      hd2g₁.symm.trans hg₂_2
    exact mul_left_cancel₀ h1t₂_ne h2.symm
  have hg₂_eq : EqOn g₂ (fun z ↦ t₃ * z) (ball 0 1) :=
    isSchwarzMap_eqOn_mul_of_norm_eq_one hg₂' ht₃ hdg₂
  have hω_dslope := (isSchwarzMap_dslope_coeffs hω).2.2.1
  have hg₁_dslope := (isSchwarzMap_dslope_coeffs hg₁').2.2.1
  have hp_rep := hp.cayleySchwarzMap_spec.2.2.2
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hinv₂ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht₂ (hψ₂_maps hz)
  have hψ₂_z : dslope g₁ 0 z = (t₂ + t₃ * z) / (1 + starRingEnd ℂ t₂ * t₃ * z) := by
    have hgz : g₂ z = t₃ * z := hg₂_eq hz
    dsimp only [g₂] at hgz hinv₂
    rw [hgz] at hinv₂
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (t₃ * z) t₂, mul_assoc] using
      hinv₂.symm
  have hD₁ : 1 + starRingEnd ℂ t₂ * t₃ * z ≠ 0 := one_add_ne_zero_of_norm_lt_one (by
    rw [norm_mul, norm_mul, Complex.norm_conj, ht₃, mul_one]
    nlinarith [norm_nonneg t₂, norm_nonneg z])
  have hg₁_z : g₁ z = (t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z) := by
    rw [hg₁_dslope z, hψ₂_z]
    field_simp [hD₁]
  have hinv₁ := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁ (hψ₁_maps hz)
  have hψ₁_z : dslope ω 0 z = (t₁ + g₁ z) / (1 + starRingEnd ℂ t₁ * g₁ z) := by
    have hgz : g₁ z = (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z) := rfl
    dsimp only at hinv₁
    rw [← hgz] at hinv₁
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (g₁ z) t₁, mul_assoc] using hinv₁.symm
  have hg₁_lt : ‖(t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z)‖ < 1 := by
    rw [← hg₁_z]
    exact mem_ball_zero_iff.mp (hg₁'.mapsTo hz)
  have hω_z : ω z = z * ((t₁ + (t₂ * z + t₃ * z ^ 2) / (1 + starRingEnd ℂ t₂ * t₃ * z)) /
      (1 + starRingEnd ℂ t₁ * ((t₂ * z + t₃ * z ^ 2) /
        (1 + starRingEnd ℂ t₂ * t₃ * z)))) := by
    rw [hω_dslope z, hψ₁_z, hg₁_z]
  rw [hp_rep z hz, show Complex.cayleySchwarzMap p z = ω z from rfl, hω_z]
  exact one_add_div_one_sub_eq_caratheodoryExtremalThree ht₁ hD₁ hg₁_lt

end LiberaZlotkiewicz

end Papers.arxiv_2307_14365
