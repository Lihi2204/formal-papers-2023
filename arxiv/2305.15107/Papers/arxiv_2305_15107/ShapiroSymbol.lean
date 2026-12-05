module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15107.SpectralSplits

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spectral Radius Bound and Shapiro–Böttcher Symbol Analysis (`arXiv:2305.15107`)

This module formalizes Subsection 2.2 (`\eqref{eq:shapirob}`, `main.tex:226-227, 241-244`) and
Remark 4 (`main.tex:549-563`) of Sven-Erik Ekström and David Meadon, *On the eigenvalues of Toeplitz
matrices with two off-diagonals* (`arXiv:2305.15107`):

- Positivity, power identity `R^σ = σ^σ / (r^r s^s)`, and product form
  `R = σ / (r^{r / σ} s^{s / σ})` (`spectralRadiusBound_pos`, `spectralRadiusBound_pow_sigma`,
  `spectralRadiusBound_eq_sigma_div_rpow`).
- Strict antitonicity and antitonicity of the real-valued Shapiro–Böttcher symbol `𝔟_{r,s}` on
  `(0, π]` (`strictAntiOn_shapiroRealSymbol`, `antitoneOn_shapiroRealSymbol`).
- Limit `lim_{θ → 0} 𝔟_{r,s}(θ) = R^σ` (`tendsto_shapiroRealSymbol_zero`) and global strict
  upper bound `𝔟_{r,s}(θ) < R^σ` on `[-π, π] \ {0}` (`shapiroRealSymbol_lt_spectralRadiusBoundPow`,
  `shapiroRealSymbol_lt_spectralRadiusBound_pow`).

## Main declarations

- `Papers.arxiv_2305_15107.spectralRadiusBound_pos`,
  `Papers.arxiv_2305_15107.spectralRadiusBound_pow_sigma`,
  `Papers.arxiv_2305_15107.spectralRadiusBound_eq_sigma_div_rpow`.
- `Papers.arxiv_2305_15107.strictAntiOn_shapiroRealSymbol`,
  `Papers.arxiv_2305_15107.antitoneOn_shapiroRealSymbol`,
  `Papers.arxiv_2305_15107.tendsto_shapiroRealSymbol_zero`,
  `Papers.arxiv_2305_15107.shapiroRealSymbol_lt_spectralRadiusBoundPow`,
  `Papers.arxiv_2305_15107.shapiroRealSymbol_lt_spectralRadiusBound_pow`.

## Source correspondence

Corresponds to Subsection `\ref{sec:main:propposreal}` (`main.tex:226-227, 241-244`) and Remark 4
(`main.tex:549-563`) of `arXiv:2305.15107`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15107

open Filter
open scoped Topology

/-! ### Spectral Radius Bound and Monotonicity / Maximum of `𝔟_{r,s}` -/

section ShapiroSymbolAnalysis

/-- Positivity of `spectralRadiusBound r s = (σ^σ / (r^r s^s))^{1/σ}` (`1 ≤ r`, `1 ≤ s`). -/
theorem spectralRadiusBound_pos {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    0 < spectralRadiusBound r s := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hσpos : (0 : ℝ) < ((r + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [spectralRadiusBound_def, spectralRadiusBoundPow_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Power identity `(spectralRadiusBound r s) ^ (r + s) = spectralRadiusBoundPow r s`
(`1 ≤ r`, `1 ≤ s`, `main.tex:227, 552-554`). -/
theorem spectralRadiusBound_pow_sigma {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    spectralRadiusBound r s ^ (r + s) = spectralRadiusBoundPow r s := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hσne : ((r + s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : 0 ≤ spectralRadiusBoundPow r s := by rw [spectralRadiusBoundPow_def]; positivity
  rw [spectralRadiusBound_def, ← Real.rpow_natCast, ← Real.rpow_mul hpow,
    one_div_mul_cancel hσne, Real.rpow_one]

/-- Closed-form expression `R = σ / (r^{r / σ} s^{s / σ})` matching `main.tex:227`
(`1 ≤ r`, `1 ≤ s`). -/
theorem spectralRadiusBound_eq_sigma_div_rpow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    spectralRadiusBound r s =
      ((r + s : ℕ) : ℝ) /
        ((r : ℝ) ^ ((r : ℝ) / ((r + s : ℕ) : ℝ)) *
          (s : ℝ) ^ ((s : ℝ) / ((r + s : ℕ) : ℝ))) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hσpos : (0 : ℝ) < ((r + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ0 : (0 : ℝ) ≤ ((r + s : ℕ) : ℝ) := le_of_lt hσpos
  have hσne : ((r + s : ℕ) : ℝ) ≠ 0 := ne_of_gt hσpos
  have hrp : 0 ≤ (r : ℝ) ^ r := by positivity
  have hsp : 0 ≤ (s : ℝ) ^ s := by positivity
  rw [spectralRadiusBound_def, spectralRadiusBoundPow_def,
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hrp hsp]
  have hnum : (((r + s : ℕ) : ℝ) ^ (r + s)) ^ ((1 : ℝ) / ((r + s : ℕ) : ℝ)) =
      ((r + s : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ0, mul_one_div_cancel hσne, Real.rpow_one]
  have hden1 : ((r : ℝ) ^ r) ^ ((1 : ℝ) / ((r + s : ℕ) : ℝ)) =
      (r : ℝ) ^ ((r : ℝ) / ((r + s : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, mul_one_div]
  have hden2 : ((s : ℝ) ^ s) ^ ((1 : ℝ) / ((r + s : ℕ) : ℝ)) =
      (s : ℝ) ^ ((s : ℝ) / ((r + s : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0, mul_one_div]
  rw [hnum, hden1, hden2]

private lemma strictAntiOn_mul_cot_Ioo :
    StrictAntiOn (fun x : ℝ ↦ x * Real.cos x / Real.sin x) (Set.Ioo 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  · intro x hx
    rw [interior_Ioo] at hx
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hsin_ne : Real.sin x ≠ 0 := ne_of_gt hsin
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
        (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
        (((1 * Real.cos x + x * (-Real.sin x)) * Real.sin x -
          x * Real.cos x * Real.cos x) / Real.sin x ^ 2) x :=
      hd1.div (Real.hasDerivAt_sin x) hsin_ne
    rw [hd.deriv]
    have h2 : Real.sin (2 * x) < 2 * x := Real.sin_lt (by linarith [hx.1])
    have hnum : (1 * Real.cos x + x * -Real.sin x) * Real.sin x -
        x * Real.cos x * Real.cos x = (Real.sin (2 * x) - 2 * x) / 2 := by
      have hsq : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      calc (1 * Real.cos x + x * -Real.sin x) * Real.sin x - x * Real.cos x * Real.cos x
          = Real.sin x * Real.cos x - x * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
        _ = Real.sin x * Real.cos x - x * 1 := by rw [hsq]
        _ = (Real.sin (2 * x) - 2 * x) / 2 := by rw [Real.sin_two_mul]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) two_pos) (sq_pos_of_pos hsin)

private lemma cot_lt_convex_sq {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    Real.cos θ / Real.sin θ <
      a ^ 2 * (Real.cos (a * θ) / Real.sin (a * θ)) +
        b ^ 2 * (Real.cos (b * θ) / Real.sin (b * θ)) := by
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have hθmem : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ0, hθpi⟩
  have haθmem : a * θ ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos ha hθ0, (mul_lt_of_lt_one_left hθ0 ha1).trans hθpi⟩
  have hbθmem : b * θ ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos hb hθ0, (mul_lt_of_lt_one_left hθ0 hb1).trans hθpi⟩
  have h1 : θ * Real.cos θ / Real.sin θ < (a * θ) * Real.cos (a * θ) / Real.sin (a * θ) :=
    strictAntiOn_mul_cot_Ioo haθmem hθmem (mul_lt_of_lt_one_left hθ0 ha1)
  have h2 : θ * Real.cos θ / Real.sin θ < (b * θ) * Real.cos (b * θ) / Real.sin (b * θ) :=
    strictAntiOn_mul_cot_Ioo hbθmem hθmem (mul_lt_of_lt_one_left hθ0 hb1)
  have hsum : a * (θ * Real.cos θ / Real.sin θ) + b * (θ * Real.cos θ / Real.sin θ) <
      a * ((a * θ) * Real.cos (a * θ) / Real.sin (a * θ)) +
        b * ((b * θ) * Real.cos (b * θ) / Real.sin (b * θ)) :=
    add_lt_add (mul_lt_mul_of_pos_left h1 ha) (mul_lt_mul_of_pos_left h2 hb)
  have hlhs : a * (θ * Real.cos θ / Real.sin θ) + b * (θ * Real.cos θ / Real.sin θ) =
      θ * (Real.cos θ / Real.sin θ) := by
    calc a * (θ * Real.cos θ / Real.sin θ) + b * (θ * Real.cos θ / Real.sin θ)
        = (a + b) * (θ * Real.cos θ / Real.sin θ) := by ring
      _ = θ * (Real.cos θ / Real.sin θ) := by rw [hab, one_mul]; ring
  have hrhs : a * ((a * θ) * Real.cos (a * θ) / Real.sin (a * θ)) +
      b * ((b * θ) * Real.cos (b * θ) / Real.sin (b * θ)) =
      θ * (a ^ 2 * (Real.cos (a * θ) / Real.sin (a * θ)) +
        b ^ 2 * (Real.cos (b * θ) / Real.sin (b * θ))) := by ring
  rw [hlhs, hrhs] at hsum
  exact lt_of_mul_lt_mul_left hsum (le_of_lt hθ0)

/-- Strict antitonicity of `𝔟_{r,s}` on `(0, π]` (Remark 4, `main.tex:562`). -/
theorem strictAntiOn_shapiroRealSymbol {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    StrictAntiOn (shapiroRealSymbol r s) (Set.Ioc 0 Real.pi) := by
  have hσpos : 0 < r + s := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hσrpos : (0 : ℝ) < ((r + s : ℕ) : ℝ) := Nat.cast_pos.mpr hσpos
  set a : ℝ := (r : ℝ) / ((r + s : ℕ) : ℝ)
  set b : ℝ := (s : ℝ) / ((r + s : ℕ) : ℝ)
  have ha : 0 < a := div_pos hrpos hσrpos
  have hb : 0 < b := div_pos hspos hσrpos
  have hab : a + b = 1 := by
    dsimp only [a, b]; rw [← add_div, ← Nat.cast_add, div_self (ne_of_gt hσrpos)]
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have hstrict_Ioo : StrictAntiOn (shapiroRealSymbol r s) (Set.Ioo 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_
    · have hcont : ContinuousOn (fun θ : ℝ ↦ Real.sin θ ^ (r + s) /
          (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s)) (Set.Ioo 0 Real.pi) := by
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
        have hsa : 0 < Real.sin (a * θ) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hθ.1)
            ((mul_lt_of_lt_one_left hθ.1 ha1).trans hθ.2)
        have hsb : 0 < Real.sin (b * θ) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hθ.1)
            ((mul_lt_of_lt_one_left hθ.1 hb1).trans hθ.2)
        exact mul_ne_zero (pow_ne_zero r (ne_of_gt hsa)) (pow_ne_zero s (ne_of_gt hsb))
      have heq : shapiroRealSymbol r s = fun θ : ℝ ↦ Real.sin θ ^ (r + s) /
          (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s) := by
        ext θ; rw [shapiroRealSymbol_def]
      rw [heq]
      exact hcont
    · intro θ hθ
      rw [interior_Ioo] at hθ
      have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hsa : 0 < Real.sin (a * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hθ.1)
          ((mul_lt_of_lt_one_left hθ.1 ha1).trans hθ.2)
      have hsb : 0 < Real.sin (b * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hθ.1)
          ((mul_lt_of_lt_one_left hθ.1 hb1).trans hθ.2)
      have hda_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * θ) * a) θ :=
        (Real.hasDerivAt_sin (a * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul a)
      have hdb_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (b * t)) (Real.cos (b * θ) * b) θ :=
        (Real.hasDerivAt_sin (b * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul b)
      have hda := hda_sin.fun_pow r
      have hdb := hdb_sin.fun_pow s
      have hden_ne : Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s ≠ 0 :=
        mul_ne_zero (pow_ne_zero r (ne_of_gt hsa)) (pow_ne_zero s (ne_of_gt hsb))
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (r + s) /
          (Real.sin (a * t) ^ r * Real.sin (b * t) ^ s))
          ((((r + s : ℕ) : ℝ) * Real.sin θ ^ (r + s - 1) * Real.cos θ *
              (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s) -
            Real.sin θ ^ (r + s) *
              (((r : ℝ) * Real.sin (a * θ) ^ (r - 1) * (Real.cos (a * θ) * a) *
                  Real.sin (b * θ) ^ s +
                Real.sin (a * θ) ^ r *
                  ((s : ℝ) * Real.sin (b * θ) ^ (s - 1) * (Real.cos (b * θ) * b))))) /
            (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s) ^ 2) θ :=
        ((Real.hasDerivAt_sin θ).fun_pow (r + s)).fun_div (hda.fun_mul hdb) hden_ne
      have heq : shapiroRealSymbol r s = fun t : ℝ ↦ Real.sin t ^ (r + s) /
          (Real.sin (a * t) ^ r * Real.sin (b * t) ^ s) := by
        ext t; rw [shapiroRealSymbol_def]
      have hd' := heq ▸ hd
      rw [hd'.deriv]
      have hsin_eq : Real.sin θ ^ (r + s) = Real.sin θ ^ (r + s - 1) * Real.sin θ := by
        conv_lhs => rw [show r + s = (r + s - 1) + 1 by omega, pow_succ]
      have hsa_eq : Real.sin (a * θ) ^ r = Real.sin (a * θ) ^ (r - 1) * Real.sin (a * θ) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hsb_eq : Real.sin (b * θ) ^ s = Real.sin (b * θ) ^ (s - 1) * Real.sin (b * θ) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      have hform :
          (((r + s : ℕ) : ℝ) * Real.sin θ ^ (r + s - 1) * Real.cos θ *
              (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s) -
            Real.sin θ ^ (r + s) *
              (((r : ℝ) * Real.sin (a * θ) ^ (r - 1) * (Real.cos (a * θ) * a) *
                  Real.sin (b * θ) ^ s +
                Real.sin (a * θ) ^ r *
                  ((s : ℝ) * Real.sin (b * θ) ^ (s - 1) * (Real.cos (b * θ) * b))))) /
            (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s) ^ 2 =
          ((r + s : ℕ) : ℝ) * shapiroRealSymbol r s θ *
            (Real.cos θ / Real.sin θ -
              a ^ 2 * (Real.cos (a * θ) / Real.sin (a * θ)) -
              b ^ 2 * (Real.cos (b * θ) / Real.sin (b * θ))) := by
        have hσ0 : ((r + s : ℕ) : ℝ) ≠ 0 := ne_of_gt hσrpos
        have hr_eq : (r : ℝ) = ((r + s : ℕ) : ℝ) * a := by
          dsimp only [a]; rw [mul_div_cancel₀ _ hσ0]
        have hs_eq : (s : ℝ) = ((r + s : ℕ) : ℝ) * b := by
          dsimp only [b]; rw [mul_div_cancel₀ _ hσ0]
        have hform_alg (σ a' b' S0 Sr1 Sa Sa1 Sb Sb1 C0 Ca Cb : ℝ)
            (hS0 : S0 ≠ 0) (hSa : Sa ≠ 0) (hSa1 : Sa1 ≠ 0)
            (hSb : Sb ≠ 0) (hSb1 : Sb1 ≠ 0) :
            (σ * Sr1 * C0 * ((Sa1 * Sa) * (Sb1 * Sb)) -
              (Sr1 * S0) * ((σ * a') * Sa1 * (Ca * a') * (Sb1 * Sb) +
                (Sa1 * Sa) * ((σ * b') * Sb1 * (Cb * b')))) /
              ((Sa1 * Sa) * (Sb1 * Sb)) ^ 2 =
            σ * ((Sr1 * S0) / ((Sa1 * Sa) * (Sb1 * Sb))) *
              (C0 / S0 - a' ^ 2 * (Ca / Sa) - b' ^ 2 * (Cb / Sb)) := by
          field_simp
          ring
        rw [shapiroRealSymbol_def]
        change _ = ((r + s : ℕ) : ℝ) *
          (Real.sin θ ^ (r + s) / (Real.sin (a * θ) ^ r * Real.sin (b * θ) ^ s)) *
            (Real.cos θ / Real.sin θ -
              a ^ 2 * (Real.cos (a * θ) / Real.sin (a * θ)) -
              b ^ 2 * (Real.cos (b * θ) / Real.sin (b * θ)))
        rw [hsin_eq, hsa_eq, hsb_eq, hr_eq, hs_eq]
        exact hform_alg ((r + s : ℕ) : ℝ) a b (Real.sin θ) (Real.sin θ ^ (r + s - 1))
          (Real.sin (a * θ)) (Real.sin (a * θ) ^ (r - 1))
          (Real.sin (b * θ)) (Real.sin (b * θ) ^ (s - 1))
          (Real.cos θ) (Real.cos (a * θ)) (Real.cos (b * θ))
          (ne_of_gt hsθ) (ne_of_gt hsa) (pow_ne_zero _ (ne_of_gt hsa))
          (ne_of_gt hsb) (pow_ne_zero _ (ne_of_gt hsb))
      rw [hform]
      have hsym_pos : 0 < shapiroRealSymbol r s θ := by
        rw [shapiroRealSymbol_def]
        exact div_pos (pow_pos hsθ _) (mul_pos (pow_pos hsa _) (pow_pos hsb _))
      have hcot := cot_lt_convex_sq ha hb hab hθ.1 hθ.2
      exact mul_neg_of_pos_of_neg (mul_pos hσrpos hsym_pos) (by linarith)
  intro x hx y hy hxy
  rcases lt_or_eq_of_le hy.2 with hy_lt | rfl
  · exact hstrict_Ioo ⟨hx.1, hxy.trans hy_lt⟩ ⟨hy.1, hy_lt⟩ hxy
  · have hx_lt : x < Real.pi := hxy
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx_lt
    have hsa : 0 < Real.sin (a * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx.1)
        ((mul_lt_of_lt_one_left hx.1 ha1).trans hx_lt)
    have hsb : 0 < Real.sin (b * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hx.1)
        ((mul_lt_of_lt_one_left hx.1 hb1).trans hx_lt)
    have hpos_x : 0 < shapiroRealSymbol r s x := by
      rw [shapiroRealSymbol_def]
      exact div_pos (pow_pos hsx _) (mul_pos (pow_pos hsa _) (pow_pos hsb _))
    have hpi0 : shapiroRealSymbol r s Real.pi = 0 := by
      rw [shapiroRealSymbol_def, Real.sin_pi, zero_pow (by omega), zero_div]
    rwa [hpi0]

/-- Antitonicity of `𝔟_{r,s}` on `(0, π]` (Remark 4, `main.tex:562`). -/
theorem antitoneOn_shapiroRealSymbol {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    AntitoneOn (shapiroRealSymbol r s) (Set.Ioc 0 Real.pi) :=
  (strictAntiOn_shapiroRealSymbol hr hs).antitoneOn

/-- Remark 4 (`\eqref{eq:shapirob}`, `main.tex:556-561`):
`lim_{θ → 0} 𝔟_{r,s}(θ) = σ^σ / (r^r s^s) = R^σ`. -/
theorem tendsto_shapiroRealSymbol_zero {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Tendsto (shapiroRealSymbol r s) (nhdsWithin 0 {0}ᶜ) (𝓝 (spectralRadiusBoundPow r s)) := by
  have hσpos : 0 < r + s := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσrpos : (0 : ℝ) < ((r + s : ℕ) : ℝ) := Nat.cast_pos.mpr hσpos
  set a : ℝ := (r : ℝ) / ((r + s : ℕ) : ℝ)
  set b : ℝ := (s : ℝ) / ((r + s : ℕ) : ℝ)
  have ha : a ≠ 0 := div_ne_zero (ne_of_gt hrpos) (ne_of_gt hσrpos)
  have hb : b ≠ 0 := div_ne_zero (ne_of_gt hspos) (ne_of_gt hσrpos)
  have hsin0 : Tendsto (fun θ : ℝ ↦ θ⁻¹ * Real.sin θ) (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
    simpa [Real.sin_zero, smul_eq_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hsina : Tendsto (fun θ : ℝ ↦ θ⁻¹ * Real.sin (a * θ)) (nhdsWithin 0 {0}ᶜ) (𝓝 a) := by
    have hmul : Tendsto (fun θ : ℝ ↦ a * θ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun θ : ℝ ↦ a * θ) := continuous_const.mul continuous_id
        have ht : Tendsto (fun θ : ℝ ↦ a * θ) (nhdsWithin 0 {0}ᶜ) (𝓝 (a * 0)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [mul_zero] at ht
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        exact mul_ne_zero ha hθ
    have hscale := (hsin0.comp hmul).const_mul a
    rw [mul_one] at hscale
    refine hscale.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    dsimp only [Function.comp_apply]
    field_simp
  have hsinb : Tendsto (fun θ : ℝ ↦ θ⁻¹ * Real.sin (b * θ)) (nhdsWithin 0 {0}ᶜ) (𝓝 b) := by
    have hmul : Tendsto (fun θ : ℝ ↦ b * θ) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun θ : ℝ ↦ b * θ) := continuous_const.mul continuous_id
        have ht : Tendsto (fun θ : ℝ ↦ b * θ) (nhdsWithin 0 {0}ᶜ) (𝓝 (b * 0)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [mul_zero] at ht
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        exact mul_ne_zero hb hθ
    have hscale := (hsin0.comp hmul).const_mul b
    rw [mul_one] at hscale
    refine hscale.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ _
    dsimp only [Function.comp_apply]
    field_simp
  have hnum : Tendsto (fun θ : ℝ ↦ (θ⁻¹ * Real.sin θ) ^ (r + s))
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((1 : ℝ) ^ (r + s))) := hsin0.pow (r + s)
  have hden : Tendsto (fun θ : ℝ ↦ (θ⁻¹ * Real.sin (a * θ)) ^ r * (θ⁻¹ * Real.sin (b * θ)) ^ s)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (a ^ r * b ^ s)) := (hsina.pow r).mul (hsinb.pow s)
  have hquot := hnum.div hden (mul_ne_zero (pow_ne_zero r ha) (pow_ne_zero s hb))
  have hlim : (1 : ℝ) ^ (r + s) / (a ^ r * b ^ s) = spectralRadiusBoundPow r s := by
    rw [one_pow, spectralRadiusBoundPow_def]
    dsimp only [a, b]
    rw [div_pow, div_pow, pow_add]
    field_simp
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (_hθ : θ ≠ 0)
  rw [Pi.div_apply, shapiroRealSymbol_def]
  dsimp only [a, b]
  simp only [mul_pow, pow_add]
  field_simp

/-- Remark 4 global bound (`main.tex:562`): for all `θ ∈ [-π, π] \ {0}`,
`𝔟_{r,s}(θ) < R^σ`. -/
theorem shapiroRealSymbol_lt_spectralRadiusBoundPow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    shapiroRealSymbol r s θ < spectralRadiusBoundPow r s := by
  have hred : ∀ {t : ℝ}, 0 < t → t ≤ Real.pi →
      shapiroRealSymbol r s t < spectralRadiusBoundPow r s := by
    intro t ht0 htpi
    have hlt1 : shapiroRealSymbol r s t < shapiroRealSymbol r s (t / 2) :=
      strictAntiOn_shapiroRealSymbol hr hs ⟨by linarith, by linarith⟩ ⟨ht0, htpi⟩ (by linarith)
    have htend : Tendsto (shapiroRealSymbol r s) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (spectralRadiusBoundPow r s)) :=
      (tendsto_shapiroRealSymbol_zero hr hs).mono_left
        (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have hmem : Set.Ioo 0 (t / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by linarith)
    have hle : shapiroRealSymbol r s (t / 2) ≤ spectralRadiusBoundPow r s := by
      refine ge_of_tendsto htend ?_
      filter_upwards [hmem] with u hu
      exact antitoneOn_shapiroRealSymbol hr hs ⟨hu.1, by linarith [hu.2, htpi]⟩
        ⟨by linarith, by linarith⟩ (le_of_lt hu.2)
    exact lt_of_lt_of_le hlt1 hle
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · rw [← shapiroRealSymbol_neg r s θ]
    exact hred (by linarith) (by linarith [hθ.1])
  · exact hred hpos hθ.2

/-- Strict upper bound `𝔟_{r,s}(θ) < R^{r + s}` for all `θ ∈ [-π, π] \ {0}`
(`1 ≤ r`, `1 ≤ s`, `main.tex:550-563`). -/
theorem shapiroRealSymbol_lt_spectralRadiusBound_pow {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    shapiroRealSymbol r s θ < spectralRadiusBound r s ^ (r + s) := by
  rw [spectralRadiusBound_pow_sigma hr hs]
  exact shapiroRealSymbol_lt_spectralRadiusBoundPow hr hs hθ hθ0

end ShapiroSymbolAnalysis

end Papers.arxiv_2305_15107
