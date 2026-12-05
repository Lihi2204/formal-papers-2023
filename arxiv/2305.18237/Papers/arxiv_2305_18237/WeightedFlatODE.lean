module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, Dae Won Yoon,
   "Timelike General Rotational Surfaces in Minkowski 4-Space with Density", arXiv:2305.18237
   (v1), https://arxiv.org/abs/2305.18237. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18237.WeightedCurvature
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Flat Rotational Surfaces: Specializations and Characterizing ODEs

This module formalizes Section 3.2 of *Timelike General Rotational Surfaces in Minkowski 4-Space
with Density* (`arXiv:2305.18237v1`, Kazan, Altın, and Yoon, 2023), characterizing timelike general
rotational surfaces $\mathcal{S}_i$ with prescribed or zero weighted Gaussian curvature in
$\mathbb{E}_1^4$ with density $e^{\lambda_1 x^2 + \lambda_2 y^2 + \lambda_3 z^2 + \lambda_4 t^2}$,
under standard Lean axioms.

## Main declarations

- `rotWeightedGaussCurvConstFExpr`, `weightedGaussCurv_rotSurface_const_fst`,
  `rotWeightedGaussCurvConstGFirstExpr`, `weightedGaussCurv_rotSurface1_const_snd`,
  `rotWeightedGaussCurvParamConstF`, `rotWeightedGaussCurvParamConstG`,
  `weightedGaussCurv_const_fst_param_iff`, `weightedGaussCurv_const_snd_param_iff`,
  `not_const_weightedGaussCurv_of_const_fst`, `not_const_weightedGaussCurv_of_const_snd`:
  specializations $f(u) = c_0$ (`(s42)`, `(s44)`) and $g(u) = l$ (`(s43)`, `(s45)`),
  **Theorem 8** (`(s46)`–`(s48)`), and **Corollary 4**.
- `rotWeightedGaussCurvIdFExpr`, `weightedGaussCurv_rotSurface_id_fst`, `rotFlatCoeffA3`,
  `isWeightedFlatAt_rotSurface_id_fst_iff`: specialization $f(u) = u$ (`(s49)`) and
  **Theorem 9** (`(s50)`–`(s52)`).
- `rotWeightedGaussCurvIdGExpr`, `weightedGaussCurv_rotSurface_id_snd`, `rotFlatCoeffA4`,
  `isWeightedFlatAt_rotSurface_id_snd_iff`: specialization $g(u) = u$ (`(s53)`) and
  **Theorem 10** (`(s54)`–`(s56)`).
-/

@[expose] public section

open PseudoEuclidean Real Matrix

namespace Papers.arxiv_2305_18237

noncomputable section

/-! ### 1. Constant Profile Functions $f(u) = c_0$ and $g(u) = l$: Theorem 8 and Corollary 4 -/

/-- **Equation `(s42)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_i}$ when $f(u) = c_0$. -/
def rotWeightedGaussCurvConstFExpr (k : RotType) (lam : Fin 4 → ℝ) (α β c₀ : ℝ)
    (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (α ^ 2 * β ^ 2 * c₀ ^ 2 -
      2 * densityDelta lam * ((α * c₀) ^ 2 + k.sign * (β * g u) ^ 2) ^ 2) /
    ((α * c₀) ^ 2 + k.sign * (β * g u) ^ 2) ^ 2

/-- **Equation `(s42)`**: weighted Gaussian curvature of `rotSurface` when $f(u) = c_0$. -/
theorem weightedGaussCurv_rotSurface_const_fst {k : RotType} {lam : Fin 4 → ℝ}
    {α β c₀ : ℝ} {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β (fun _ ↦ c₀) g u) :
    weightedGaussCurv (densityExp lam)
        (rotSurface k α β (fun _ ↦ c₀) g)
        (rotNormal1 k α β (fun _ ↦ c₀) g) (rotNormal2 k α β (fun _ ↦ c₀) g) ![u, v] =
      rotWeightedGaussCurvConstFExpr k lam α β c₀ g u := by
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def,
    rotWeightedGaussCurvConstFExpr]
  have hg' : deriv g u ≠ 0 := by
    have hsp := hreg.speedFactor_pos
    simp only [speedFactor_def, deriv_const', sq, mul_zero, zero_add] at hsp
    intro h0; simp [h0] at hsp
  have hG_ne : (α * c₀) ^ 2 + k.sign * (β * g u) ^ 2 ≠ 0 := by
    have := hreg.firstCoeffG_ne_zero
    simpa [firstCoeffG_def, mul_pow] using this
  simp only [deriv_const', sq, mul_zero, zero_mul, sub_zero, zero_sub, zero_add]
  field_simp [hG_ne, hg']
  ring

/-- **Equation `(s43)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_1}$ when $g(u) = l$. -/
def rotWeightedGaussCurvConstGFirstExpr (lam : Fin 4 → ℝ) (α β l : ℝ)
    (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (α ^ 2 * β ^ 2 * l ^ 2 -
      2 * densityDelta lam * ((β * l) ^ 2 - (α * f u) ^ 2) ^ 2) /
    ((β * l) ^ 2 - (α * f u) ^ 2) ^ 2

/-- **Equation `(s43)`**: weighted Gaussian curvature of $\mathcal{S}_1$ when $g(u) = l$. -/
theorem weightedGaussCurv_rotSurface1_const_snd {lam : Fin 4 → ℝ}
    {α β l : ℝ} {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt .first α β f (fun _ ↦ l) u) :
    weightedGaussCurv (densityExp lam)
        (rotSurface .first α β f (fun _ ↦ l))
        (rotNormal1 .first α β f (fun _ ↦ l))
        (rotNormal2 .first α β f (fun _ ↦ l)) ![u, v] =
      rotWeightedGaussCurvConstGFirstExpr lam α β l f u := by
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def,
    rotWeightedGaussCurvConstGFirstExpr]
  have hf' : deriv f u ≠ 0 := by
    have hsp := hreg.speedFactor_pos
    simp only [speedFactor_first, deriv_const', sq, mul_zero, add_zero] at hsp
    intro h0; simp [h0] at hsp
  have hG_ne : (β * l) ^ 2 - (α * f u) ^ 2 ≠ 0 := by
    have := hreg.radiusFactor_pos
    simpa [radiusFactor_first, mul_pow, sub_eq_add_neg, add_comm] using this.ne'
  simp only [RotType.sign_first, deriv_const', sq, mul_zero, sub_zero, add_zero]
  field_simp [hG_ne, hf']
  ring

/-- **Equation `(s44)` and `(s46)`–`(s47)`**: parametrization of `rotSurface` in terms of
constant/prescribed weighted Gaussian curvature $K$ when $f(u) = c_0$. -/
def rotWeightedGaussCurvParamConstF (k : RotType) (pmOuter pmInner : ℝ)
    (lam : Fin 4 → ℝ) (α β c₀ K : ℝ) (v : ℝ) : Fin 4 → ℝ :=
  let gVal := pmOuter * (1 / β) *
    Real.sqrt (k.sign * (-(α * c₀) ^ 2 +
      pmInner * (α * β * c₀ / Real.sqrt (K + 2 * densityDelta lam))))
  rotSurface k α β (fun _ ↦ c₀) (fun _ ↦ gVal) ![0, v]

/-- **Equation `(s45)` and `(s48)`**: parametrization of $\mathcal{S}_1$ in terms of
constant/prescribed weighted Gaussian curvature $K$ when $g(u) = l$. -/
def rotWeightedGaussCurvParamConstG (pmOuter pmInner : ℝ)
    (lam : Fin 4 → ℝ) (α β l K : ℝ) (v : ℝ) : Fin 4 → ℝ :=
  let fVal := pmOuter * (1 / α) *
    Real.sqrt ((β * l) ^ 2 +
      pmInner * (α * β * l / Real.sqrt (K + 2 * densityDelta lam)))
  rotSurface .first α β (fun _ ↦ fVal) (fun _ ↦ l) ![0, v]

/-- **Theorem 8 (`(s44)`, `(s46)`–`(s47)`)**: for a regular rotational surface with $f(u) = c_0$
($\alpha, \beta, c_0 \neq 0$), $K_\phi^{\mathcal{S}_i} + 2\delta > 0$ and $g(u)$ satisfies the
square of `(s44)`. -/
theorem weightedGaussCurv_const_fst_param_iff {k : RotType} {lam : Fin 4 → ℝ}
    {α β c₀ : ℝ} {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β (fun _ ↦ c₀) g u)
    (hβ : β ≠ 0) (hc₀ : c₀ ≠ 0) :
    let K := weightedGaussCurv (densityExp lam)
      (rotSurface k α β (fun _ ↦ c₀) g)
      (rotNormal1 k α β (fun _ ↦ c₀) g) (rotNormal2 k α β (fun _ ↦ c₀) g) ![u, v]
    0 < K + 2 * densityDelta lam ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      g u ^ 2 = (1 / β ^ 2) *
        (k.sign * (-(α * c₀) ^ 2 +
          s * (α * β * c₀ / Real.sqrt (K + 2 * densityDelta lam)))) := by
  dsimp only
  rw [weightedGaussCurv_rotSurface_const_fst hreg, rotWeightedGaussCurvConstFExpr]
  have hα : α ≠ 0 := hreg.alpha_pos.ne'
  set G₀ : ℝ := (α * c₀) ^ 2 + k.sign * (β * g u) ^ 2
  have hG_ne : G₀ ≠ 0 := by
    have := hreg.firstCoeffG_ne_zero
    simpa [G₀, firstCoeffG_def, mul_pow] using this
  have hshift : (α ^ 2 * β ^ 2 * c₀ ^ 2 - 2 * densityDelta lam * G₀ ^ 2) / G₀ ^ 2 +
      2 * densityDelta lam = (α * β * c₀) ^ 2 / G₀ ^ 2 := by
    field_simp [hG_ne]
    ring
  rw [hshift]
  have habc : α * β * c₀ ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hc₀
  have hpos : 0 < (α * β * c₀) ^ 2 / G₀ ^ 2 :=
    div_pos (sq_pos_of_ne_zero habc) (sq_pos_of_ne_zero hG_ne)
  refine ⟨hpos, ?_⟩
  have hsqrt_eq : Real.sqrt ((α * β * c₀) ^ 2 / G₀ ^ 2) = |α * β * c₀| / |G₀| := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hsqrt_eq]
  rcases abs_cases (α * β * c₀) with ⟨hnum_abs, _⟩ | ⟨hnum_abs, _⟩ <;>
    rcases abs_cases G₀ with ⟨hden_abs, _⟩ | ⟨hden_abs, _⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : α * β * c₀ / (α * β * c₀ / G₀) = G₀ := by field_simp [habc, hG_ne]
    rw [one_mul, hdiv]
    dsimp only [G₀]
    cases k <;> (simp; field_simp [hβ])
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : -1 * (α * β * c₀ / (α * β * c₀ / -G₀)) = G₀ := by field_simp [habc, hG_ne]
    rw [hdiv]
    dsimp only [G₀]
    cases k <;> (simp; field_simp [hβ])
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : -1 * (α * β * c₀ / (-(α * β * c₀) / G₀)) = G₀ := by field_simp [habc, hG_ne]
    rw [hdiv]
    dsimp only [G₀]
    cases k <;> (simp; field_simp [hβ])
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : 1 * (α * β * c₀ / (-(α * β * c₀) / -G₀)) = G₀ := by field_simp [habc, hG_ne]
    rw [hdiv]
    dsimp only [G₀]
    cases k <;> (simp; field_simp [hβ])

/-- **Theorem 8 (`(s45)`, `(s48)`)**: for a regular first-type rotational surface $\mathcal{S}_1$
with $g(u) = l$ ($\alpha, \beta, l \neq 0$), $K_\phi^{\mathcal{S}_1} + 2\delta > 0$ and $f(u)$
satisfies the square of `(s45)`. -/
theorem weightedGaussCurv_const_snd_param_iff {lam : Fin 4 → ℝ}
    {α β l : ℝ} {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt .first α β f (fun _ ↦ l) u)
    (hβ : β ≠ 0) (hl : l ≠ 0) :
    let K := weightedGaussCurv (densityExp lam)
      (rotSurface .first α β f (fun _ ↦ l))
      (rotNormal1 .first α β f (fun _ ↦ l))
      (rotNormal2 .first α β f (fun _ ↦ l)) ![u, v]
    0 < K + 2 * densityDelta lam ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      f u ^ 2 = (1 / α ^ 2) *
        ((β * l) ^ 2 +
          s * (α * β * l / Real.sqrt (K + 2 * densityDelta lam))) := by
  dsimp only
  rw [weightedGaussCurv_rotSurface1_const_snd hreg, rotWeightedGaussCurvConstGFirstExpr]
  have hα : α ≠ 0 := hreg.alpha_pos.ne'
  set G₁ : ℝ := (β * l) ^ 2 - (α * f u) ^ 2
  have hG_ne : G₁ ≠ 0 := by
    have := hreg.radiusFactor_pos
    simpa [G₁, radiusFactor_first, mul_pow, sub_eq_add_neg, add_comm] using this.ne'
  have hshift : (α ^ 2 * β ^ 2 * l ^ 2 - 2 * densityDelta lam * G₁ ^ 2) / G₁ ^ 2 +
      2 * densityDelta lam = (α * β * l) ^ 2 / G₁ ^ 2 := by
    field_simp [hG_ne]
    ring
  rw [hshift]
  have habl : α * β * l ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hl
  have hpos : 0 < (α * β * l) ^ 2 / G₁ ^ 2 :=
    div_pos (sq_pos_of_ne_zero habl) (sq_pos_of_ne_zero hG_ne)
  refine ⟨hpos, ?_⟩
  have hsqrt_eq : Real.sqrt ((α * β * l) ^ 2 / G₁ ^ 2) = |α * β * l| / |G₁| := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hsqrt_eq]
  rcases abs_cases (α * β * l) with ⟨hnum_abs, _⟩ | ⟨hnum_abs, _⟩ <;>
    rcases abs_cases G₁ with ⟨hden_abs, _⟩ | ⟨hden_abs, _⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : -1 * (α * β * l / (α * β * l / G₁)) = -G₁ := by field_simp [habl, hG_ne]
    rw [hdiv]; dsimp only [G₁]; field_simp [hα]; ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : 1 * (α * β * l / (α * β * l / -G₁)) = -G₁ := by field_simp [habl, hG_ne]
    rw [hdiv]; dsimp only [G₁]; field_simp [hα]; ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : 1 * (α * β * l / (-(α * β * l) / G₁)) = -G₁ := by field_simp [habl, hG_ne]
    rw [hdiv]; dsimp only [G₁]; field_simp [hα]; ring
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hnum_abs, hden_abs]
    have hdiv : -1 * (α * β * l / (-(α * β * l) / -G₁)) = -G₁ := by field_simp [habl, hG_ne]
    rw [hdiv]; dsimp only [G₁]; field_simp [hα]; ring

private lemma sq_const_not_of_deriv_ne_zero' {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdiff : ContDiffAt ℝ 2 φ ((a + b) / 2)) (hd_ne : deriv φ ((a + b) / 2) ≠ 0)
    (hsq : ∀ t ∈ Set.Ioo a b, φ t ^ 2 = φ ((a + b) / 2) ^ 2) : False := by
  have hc_mid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hdiff_sq : HasDerivAt (fun t ↦ φ t ^ 2) 0 ((a + b) / 2) := by
    have hcon : (fun t ↦ φ t ^ 2) =ᶠ[nhds ((a + b) / 2)] fun _ ↦ φ ((a + b) / 2) ^ 2 := by
      filter_upwards [Ioo_mem_nhds hc_mid.1 hc_mid.2] with t ht using hsq t ht
    exact (hasDerivAt_const ((a + b) / 2) (φ ((a + b) / 2) ^ 2)).congr_of_eventuallyEq hcon
  have hφ_diff := (hdiff.differentiableAt (by decide)).hasDerivAt
  have hchain := (hasDerivAt_pow 2 (φ ((a + b) / 2))).comp ((a + b) / 2) hφ_diff
  have hder0 : 2 * φ ((a + b) / 2) * deriv φ ((a + b) / 2) = 0 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hchain.unique hdiff_sq
  have hφ0 : φ ((a + b) / 2) = 0 := by
    rcases mul_eq_zero.mp hder0 with h2 | hd
    · linarith
    · exact absurd hd hd_ne
  have hcon1 : (fun t ↦ φ t ^ 2) =ᶠ[nhds ((a + b) / 2)] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hc_mid.1 hc_mid.2] with t ht
    rw [hsq t ht, hφ0]; norm_num
  have hcon_lin : φ =ᶠ[nhds ((a + b) / 2)] fun _ ↦ 0 := by
    filter_upwards [hcon1] with t ht
    exact sq_eq_zero_iff.mp ht
  have hder_zero : deriv φ ((a + b) / 2) = 0 := by
    simpa using ((hasDerivAt_const ((a + b) / 2) (0 : ℝ)).congr_of_eventuallyEq hcon_lin).deriv
  exact hd_ne hder_zero

private lemma sign_change_not_of_ne_zero {G : ℝ → ℝ} {a b t D : ℝ} (hab : a < b)
    (ht : t ∈ Set.Ioo a b) (hG_cont : ContinuousOn G (Set.Ioo a b))
    (hG_ne : ∀ u ∈ Set.Ioo a b, G u ≠ 0) (hD_ne : D ≠ 0)
    (hGt : G t = D) (hGm : G ((a + b) / 2) = -D) : False := by
  have hc_mid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
  · rcases lt_trichotomy t ((a + b) / 2) with hlt | rfl | hgt
    · have hsub : Set.Icc t ((a + b) / 2) ⊆ Set.Ioo a b :=
        fun x hx ↦ ⟨by linarith [ht.1, hx.1], by linarith [hc_mid.2, hx.2]⟩
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hlt.le (hG_cont.mono hsub)
        (⟨by rw [hGt]; linarith, by rw [hGm]; linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hG_ne c (hsub hc_mem) hc0
    · linarith
    · have hsub : Set.Icc ((a + b) / 2) t ⊆ Set.Ioo a b :=
        fun x hx ↦ ⟨by linarith [hc_mid.1, hx.1], by linarith [ht.2, hx.2]⟩
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hgt.le (hG_cont.mono hsub)
        (⟨by rw [hGt]; linarith, by rw [hGm]; linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hG_ne c (hsub hc_mem) hc0
  · rcases lt_trichotomy t ((a + b) / 2) with hlt | rfl | hgt
    · have hsub : Set.Icc t ((a + b) / 2) ⊆ Set.Ioo a b :=
        fun x hx ↦ ⟨by linarith [ht.1, hx.1], by linarith [hc_mid.2, hx.2]⟩
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hlt.le (hG_cont.mono hsub)
        (⟨by rw [hGm]; linarith, by rw [hGt]; linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hG_ne c (hsub hc_mem) hc0
    · linarith
    · have hsub : Set.Icc ((a + b) / 2) t ⊆ Set.Ioo a b :=
        fun x hx ↦ ⟨by linarith [hc_mid.1, hx.1], by linarith [ht.2, hx.2]⟩
      obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hgt.le (hG_cont.mono hsub)
        (⟨by rw [hGm]; linarith, by rw [hGt]; linarith⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hG_ne c (hsub hc_mem) hc0

/-- **Corollary 4 (part 1)**: the weighted Gaussian curvature of a regular rotational surface
$\mathcal{S}_i$ with $f(u) = c_0$ ($c_0 \neq 0$) cannot be constant on any open interval
`(a, b)` (`a < b`). -/
theorem not_const_weightedGaussCurv_of_const_fst {k : RotType} {lam : Fin 4 → ℝ}
    {α β c₀ K₀ a b : ℝ} {g : ℝ → ℝ} (hab : a < b) (hc₀ : c₀ ≠ 0)
    (hreg : IsRotRegularOn k α β (fun _ ↦ c₀) g (Set.Ioo a b))
    (hconst : ∀ u ∈ Set.Ioo a b,
      weightedGaussCurv (densityExp lam)
        (rotSurface k α β (fun _ ↦ c₀) g)
        (rotNormal1 k α β (fun _ ↦ c₀) g) (rotNormal2 k α β (fun _ ↦ c₀) g) ![u, 0] = K₀) :
    False := by
  have hc_mid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hβ : β ≠ 0 := (hreg _ hc_mid).beta_pos.ne'
  have hg'_mid : deriv g ((a + b) / 2) ≠ 0 := by
    have hsp := (hreg _ hc_mid).speedFactor_pos
    simp only [speedFactor_def, deriv_const', sq, mul_zero, zero_add] at hsp
    intro h0; simp [h0] at hsp
  have hsq_const : ∀ t ∈ Set.Ioo a b, g t ^ 2 = g ((a + b) / 2) ^ 2 := by
    intro t ht
    obtain ⟨hpos_t, st, hst_pm, hst_eq⟩ :=
      weightedGaussCurv_const_fst_param_iff (lam := lam) (hreg t ht) (v := 0) hβ hc₀
    obtain ⟨_, sm, hsm_pm, hsm_eq⟩ :=
      weightedGaussCurv_const_fst_param_iff (lam := lam) (hreg _ hc_mid) (v := 0) hβ hc₀
    rw [hconst t ht] at hpos_t hst_eq
    rw [hconst _ hc_mid] at hsm_eq
    rcases hst_pm with rfl | rfl <;> rcases hsm_pm with rfl | rfl
    · rw [hst_eq, hsm_eq]
    · set D : ℝ := α * β * c₀ / Real.sqrt (K₀ + 2 * densityDelta lam)
      have hD_ne : D ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (hreg t ht).alpha_pos.ne' hβ) hc₀)
          (Real.sqrt_pos.mpr hpos_t).ne'
      set G : ℝ → ℝ := fun u ↦ (α * c₀) ^ 2 + k.sign * (β * g u) ^ 2
      have hG_cont : ContinuousOn G (Set.Ioo a b) := by
        refine ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
        refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const ?_) 2
        exact fun u hu ↦ ((hreg u hu).contDiffAt_snd.differentiableAt
          (by decide)).continuousAt.continuousWithinAt
      have hG_ne : ∀ u ∈ Set.Ioo a b, G u ≠ 0 := by
        intro u hu
        simpa [G, firstCoeffG_def, mul_pow] using (hreg u hu).firstCoeffG_ne_zero
      have hGt : G t = D := by
        dsimp only [G]
        have h1 : g t ^ 2 = (1 / β ^ 2) * (k.sign * (-(α * c₀) ^ 2 + 1 * D)) := hst_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hβ)] at h1
        cases k <;> (simp at h1 ⊢; linarith)
      have hGm : G ((a + b) / 2) = -D := by
        dsimp only [G]
        have h1 : g ((a + b) / 2) ^ 2 = (1 / β ^ 2) * (k.sign * (-(α * c₀) ^ 2 + -1 * D)) := hsm_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hβ)] at h1
        cases k <;> (simp at h1 ⊢; linarith)
      exact False.elim (sign_change_not_of_ne_zero hab ht hG_cont hG_ne hD_ne hGt hGm)
    · set D : ℝ := α * β * c₀ / Real.sqrt (K₀ + 2 * densityDelta lam)
      have hD_ne : D ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero (hreg t ht).alpha_pos.ne' hβ) hc₀)
          (Real.sqrt_pos.mpr hpos_t).ne'
      set G : ℝ → ℝ := fun u ↦ (α * c₀) ^ 2 + k.sign * (β * g u) ^ 2
      have hG_cont : ContinuousOn G (Set.Ioo a b) := by
        refine ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
        refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const ?_) 2
        exact fun u hu ↦ ((hreg u hu).contDiffAt_snd.differentiableAt
          (by decide)).continuousAt.continuousWithinAt
      have hG_ne : ∀ u ∈ Set.Ioo a b, G u ≠ 0 := by
        intro u hu
        simpa [G, firstCoeffG_def, mul_pow] using (hreg u hu).firstCoeffG_ne_zero
      have hGt : G t = -D := by
        dsimp only [G]
        have h1 : g t ^ 2 = (1 / β ^ 2) * (k.sign * (-(α * c₀) ^ 2 + -1 * D)) := hst_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hβ)] at h1
        cases k <;> (simp at h1 ⊢; linarith)
      have hGm : G ((a + b) / 2) = D := by
        dsimp only [G]
        have h1 : g ((a + b) / 2) ^ 2 = (1 / β ^ 2) * (k.sign * (-(α * c₀) ^ 2 + 1 * D)) := hsm_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hβ)] at h1
        cases k <;> (simp at h1 ⊢; linarith)
      exact False.elim (sign_change_not_of_ne_zero (D := -D) hab ht hG_cont hG_ne
        (neg_ne_zero.mpr hD_ne) hGt (by rw [hGm]; ring))
    · rw [hst_eq, hsm_eq]
  exact sq_const_not_of_deriv_ne_zero' hab (hreg _ hc_mid).contDiffAt_snd hg'_mid hsq_const

/-- **Corollary 4 (part 2)**: the weighted Gaussian curvature of a regular rotational surface
$\mathcal{S}_1$ with $g(u) = l$ ($l \neq 0$) cannot be constant on any open interval `(a, b)`
(`a < b`). -/
theorem not_const_weightedGaussCurv_of_const_snd {lam : Fin 4 → ℝ}
    {α β l K₀ a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hl : l ≠ 0)
    (hreg : IsRotRegularOn .first α β f (fun _ ↦ l) (Set.Ioo a b))
    (hconst : ∀ u ∈ Set.Ioo a b,
      weightedGaussCurv (densityExp lam)
        (rotSurface .first α β f (fun _ ↦ l))
        (rotNormal1 .first α β f (fun _ ↦ l)) (rotNormal2 .first α β f (fun _ ↦ l)) ![u, 0] = K₀) :
    False := by
  have hc_mid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hα : α ≠ 0 := (hreg _ hc_mid).alpha_pos.ne'
  have hβ : β ≠ 0 := (hreg _ hc_mid).beta_pos.ne'
  have hf'_mid : deriv f ((a + b) / 2) ≠ 0 := by
    have hsp := (hreg _ hc_mid).speedFactor_pos
    simp only [speedFactor_first, deriv_const', sq, mul_zero, add_zero] at hsp
    intro h0; simp [h0] at hsp
  have hsq_const : ∀ t ∈ Set.Ioo a b, f t ^ 2 = f ((a + b) / 2) ^ 2 := by
    intro t ht
    obtain ⟨hpos_t, st, hst_pm, hst_eq⟩ :=
      weightedGaussCurv_const_snd_param_iff (lam := lam) (hreg t ht) (v := 0) hβ hl
    obtain ⟨_, sm, hsm_pm, hsm_eq⟩ :=
      weightedGaussCurv_const_snd_param_iff (lam := lam) (hreg _ hc_mid) (v := 0) hβ hl
    rw [hconst t ht] at hpos_t hst_eq
    rw [hconst _ hc_mid] at hsm_eq
    rcases hst_pm with rfl | rfl <;> rcases hsm_pm with rfl | rfl
    · rw [hst_eq, hsm_eq]
    · set D : ℝ := α * β * l / Real.sqrt (K₀ + 2 * densityDelta lam)
      have hD_ne : D ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hl) (Real.sqrt_pos.mpr hpos_t).ne'
      set G : ℝ → ℝ := fun u ↦ (β * l) ^ 2 - (α * f u) ^ 2
      have hG_cont : ContinuousOn G (Set.Ioo a b) := by
        refine ContinuousOn.sub continuousOn_const ?_
        refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const ?_) 2
        exact fun u hu ↦ ((hreg u hu).contDiffAt_fst.differentiableAt
          (by decide)).continuousAt.continuousWithinAt
      have hG_ne : ∀ u ∈ Set.Ioo a b, G u ≠ 0 := by
        intro u hu
        simpa [G, radiusFactor_first, mul_pow, sub_eq_add_neg, add_comm] using
          (hreg u hu).radiusFactor_pos.ne'
      have hGt : G t = -D := by
        dsimp only [G]
        have h1 : f t ^ 2 = (1 / α ^ 2) * ((β * l) ^ 2 + 1 * D) := hst_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hα)] at h1
        linarith
      have hGm : G ((a + b) / 2) = D := by
        dsimp only [G]
        have h1 : f ((a + b) / 2) ^ 2 = (1 / α ^ 2) * ((β * l) ^ 2 + -1 * D) := hsm_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hα)] at h1
        linarith
      exact False.elim (sign_change_not_of_ne_zero (D := -D) hab ht hG_cont hG_ne
        (neg_ne_zero.mpr hD_ne) hGt (by rw [hGm]; ring))
    · set D : ℝ := α * β * l / Real.sqrt (K₀ + 2 * densityDelta lam)
      have hD_ne : D ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hl) (Real.sqrt_pos.mpr hpos_t).ne'
      set G : ℝ → ℝ := fun u ↦ (β * l) ^ 2 - (α * f u) ^ 2
      have hG_cont : ContinuousOn G (Set.Ioo a b) := by
        refine ContinuousOn.sub continuousOn_const ?_
        refine ContinuousOn.pow (ContinuousOn.mul continuousOn_const ?_) 2
        exact fun u hu ↦ ((hreg u hu).contDiffAt_fst.differentiableAt
          (by decide)).continuousAt.continuousWithinAt
      have hG_ne : ∀ u ∈ Set.Ioo a b, G u ≠ 0 := by
        intro u hu
        simpa [G, radiusFactor_first, mul_pow, sub_eq_add_neg, add_comm] using
          (hreg u hu).radiusFactor_pos.ne'
      have hGt : G t = D := by
        dsimp only [G]
        have h1 : f t ^ 2 = (1 / α ^ 2) * ((β * l) ^ 2 + -1 * D) := hst_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hα)] at h1
        linarith
      have hGm : G ((a + b) / 2) = -D := by
        dsimp only [G]
        have h1 : f ((a + b) / 2) ^ 2 = (1 / α ^ 2) * ((β * l) ^ 2 + 1 * D) := hsm_eq
        rw [one_div, inv_mul_eq_div, eq_div_iff (pow_ne_zero 2 hα)] at h1
        linarith
      exact False.elim (sign_change_not_of_ne_zero hab ht hG_cont hG_ne hD_ne hGt hGm)
    · rw [hst_eq, hsm_eq]
  exact sq_const_not_of_deriv_ne_zero' hab (hreg _ hc_mid).contDiffAt_fst hf'_mid hsq_const

/-! ### 2. Graph Parametrizations $f(u) = u$ and $g(u) = u$: Theorems 9 and 10 -/

/-- **Equation `(s49)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_i}$ when $f(u) = u$. -/
def rotWeightedGaussCurvIdFExpr (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (α ^ 2 * β ^ 2 * (g u - u * deriv g u) ^ 2 * (deriv g u ^ 2 - k.sign) -
      k.sign * deriv (deriv g) u * ((α * u) ^ 2 + k.sign * (β * g u) ^ 2) *
        (α ^ 2 * u * deriv g u + β ^ 2 * g u) -
      2 * densityDelta lam * (deriv g u ^ 2 - k.sign) ^ 2 *
        ((α * u) ^ 2 + k.sign * (β * g u) ^ 2) ^ 2) /
    ((deriv g u ^ 2 - k.sign) ^ 2 * ((α * u) ^ 2 + k.sign * (β * g u) ^ 2) ^ 2)

/-- **Equation `(s49)`**: weighted Gaussian curvature of `rotSurface` when $f(u) = u$. -/
theorem weightedGaussCurv_rotSurface_id_fst {k : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β id g u) :
    weightedGaussCurv (densityExp lam)
        (rotSurface k α β id g)
        (rotNormal1 k α β id g) (rotNormal2 k α β id g) ![u, v] =
      rotWeightedGaussCurvIdFExpr k lam α β g u := by
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def,
    rotWeightedGaussCurvIdFExpr]
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  simp only [id_eq, hid1, hid2]
  congr 1
  · cases k <;> (simp; ring)
  · cases k <;> (simp; ring)

/-- **Equation `(s52)`**: right-hand side coefficient $A_3$ for $f(u) = u$. -/
def rotFlatCoeffA3 (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (-2 * densityDelta lam * ((α * u) ^ 2 + k.sign * (β * g u) ^ 2) ^ 2 *
        (-k.sign + deriv g u ^ 2) +
      α ^ 2 * β ^ 2 * (g u - u * deriv g u) ^ 2) /
    ((k.sign * (α * u) ^ 2 + (β * g u) ^ 2) * (β ^ 2 * g u + α ^ 2 * u * deriv g u))

/-- **Theorem 9 (`(s50)`–`(s52)`)**: a regular rotational surface $\mathcal{S}_i$ with $f(u) = u$
(and $\beta^2 g(u) + \alpha^2 u g'(u) \neq 0$) is weighted flat at `![u, v]` iff $g$ satisfies
`(arctan (g'(u)))' = A₃` for $\mathcal{S}_1$ and `(log ((1 - g'(u)) / (1 + g'(u))))' = 2 A₃`
for $\mathcal{S}_2$. -/
theorem isWeightedFlatAt_rotSurface_id_fst_iff {k : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β id g u)
    (hnondeg : β ^ 2 * g u + α ^ 2 * u * deriv g u ≠ 0) :
    IsWeightedFlatAt (densityExp lam)
        (rotSurface k α β id g)
        (rotNormal1 k α β id g) (rotNormal2 k α β id g) ![u, v] ↔
      match k with
      | .first => deriv (fun t ↦ Real.arctan (deriv g t)) u = rotFlatCoeffA3 .first lam α β g u
      | .second =>
          deriv (fun t ↦ Real.log ((1 - deriv g t) / (1 + deriv g t))) u =
            2 * rotFlatCoeffA3 .second lam α β g u := by
  rw [isWeightedFlatAt_rotSurface_iff hreg, rotWeightedFlatODE_def]
  simp only [rotFlatCoeffA3]
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
    ((hreg.contDiffAt_snd.derivWithin (m := 1) (by decide)).differentiableAt
      (by decide)).hasDerivAt
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  have hR_ne : k.sign * (α * u) ^ 2 + (β * g u) ^ 2 ≠ 0 := by
    have := hreg.radiusFactor_pos
    simpa [radiusFactor_def, mul_pow] using this.ne'
  have hden_ne : (k.sign * (α * u) ^ 2 + (β * g u) ^ 2) *
      (β ^ 2 * g u + α ^ 2 * u * deriv g u) ≠ 0 := mul_ne_zero hR_ne hnondeg
  cases k
  · have hatan : deriv (fun t ↦ Real.arctan (deriv g t)) u =
        deriv (deriv g) u / (1 + deriv g u ^ 2) := by
      have hc := (Real.hasDerivAt_arctan (deriv g u)).comp u hg2
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hc.deriv
    rw [hatan]
    simp only [id_eq, hid1, hid2, RotType.sign_first] at hden_ne ⊢
    have hsp : 1 + deriv g u ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      rw [div_eq_iff hsp, div_mul_eq_mul_div, eq_div_iff hden_ne]
      linear_combination -h
    · intro h
      rw [div_eq_iff hsp, div_mul_eq_mul_div, eq_div_iff hden_ne] at h
      linear_combination -h
  · have hsp : deriv g u ^ 2 - 1 ≠ 0 := by
      have := hreg.speedFactor_pos
      simp only [speedFactor_second, hid1, one_pow] at this
      linarith
    have hne1 : 1 - deriv g u ≠ 0 := by
      intro h0; have : deriv g u = 1 := by linarith
      rw [this] at hsp; norm_num at hsp
    have hne2 : 1 + deriv g u ≠ 0 := by
      intro h0; have : deriv g u = -1 := by linarith
      rw [this] at hsp; norm_num at hsp
    have hquot : HasDerivAt (fun t ↦ (1 - deriv g t) / (1 + deriv g t))
        ((-deriv (deriv g) u * (1 + deriv g u) - (1 - deriv g u) * deriv (deriv g) u) /
          (1 + deriv g u) ^ 2) u :=
      (hg2.const_sub 1).div (hg2.const_add 1) hne2
    have hlog : deriv (fun t ↦ Real.log ((1 - deriv g t) / (1 + deriv g t))) u =
        2 * deriv (deriv g) u / (deriv g u ^ 2 - 1) := by
      have hc := (Real.hasDerivAt_log (div_ne_zero hne1 hne2)).comp u hquot
      have hcomp : (fun t ↦ Real.log ((1 - deriv g t) / (1 + deriv g t))) =
          Real.log ∘ fun t ↦ (1 - deriv g t) / (1 + deriv g t) := rfl
      rw [hcomp, hc.deriv]
      field_simp [hne1, hne2, hsp]
      ring
    rw [hlog]
    simp only [id_eq, hid1, hid2, RotType.sign_second] at hden_ne ⊢
    constructor
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hden_ne]
      linear_combination -2 * h
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hden_ne] at h
      linear_combination -(1 / 2 : ℝ) * h

/-- **Equation `(s53)`**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_i}$ when $g(u) = u$. -/
def rotWeightedGaussCurvIdGExpr (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (-k.sign * α ^ 2 * β ^ 2 * (f u - u * deriv f u) ^ 2 * (-k.sign + deriv f u ^ 2) +
      ((β * u) ^ 2 + k.sign * (α * f u) ^ 2) * (α ^ 2 * f u + u * β ^ 2 * deriv f u) *
        deriv (deriv f) u -
      2 * densityDelta lam * ((β * u) ^ 2 + k.sign * (α * f u) ^ 2) ^ 2 *
        (deriv f u ^ 2 - k.sign) ^ 2) /
    (((β * u) ^ 2 + k.sign * (α * f u) ^ 2) ^ 2 * (deriv f u ^ 2 - k.sign) ^ 2)

/-- **Equation `(s53)`**: weighted Gaussian curvature of `rotSurface` when $g(u) = u$. -/
theorem weightedGaussCurv_rotSurface_id_snd {k : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f id u) :
    weightedGaussCurv (densityExp lam)
        (rotSurface k α β f id)
        (rotNormal1 k α β f id) (rotNormal2 k α β f id) ![u, v] =
      rotWeightedGaussCurvIdGExpr k lam α β f u := by
  rw [weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr_def,
    rotWeightedGaussCurvIdGExpr]
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  simp only [id_eq, hid1, hid2]
  congr 1
  · cases k <;> (simp; ring)
  · congr 1
    · cases k <;> (simp; ring)
    · cases k <;> simp; ring

/-- **Equation `(s56)`**: right-hand side coefficient $A_4$ for $g(u) = u$. -/
def rotFlatCoeffA4 (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  -((-2 * densityDelta lam * ((β * u) ^ 2 + k.sign * (α * f u) ^ 2) ^ 2 *
          (-k.sign + deriv f u ^ 2) -
        k.sign * α ^ 2 * β ^ 2 * (f u - u * deriv f u) ^ 2) /
      (((β * u) ^ 2 + k.sign * (α * f u) ^ 2) * (α ^ 2 * f u + u * β ^ 2 * deriv f u)))

/-- **Theorem 10 (`(s54)`–`(s56)`)**: a regular rotational surface $\mathcal{S}_i$ with $g(u) = u$
(and $\alpha^2 f(u) + u \beta^2 f'(u) \neq 0$) is weighted flat at `![u, v]` iff $f$ satisfies
`(arctan (f'(u)))' = A₄` for $\mathcal{S}_1$ and `(log ((1 - f'(u)) / (1 + f'(u))))' = 2 A₄`
for $\mathcal{S}_2$. -/
theorem isWeightedFlatAt_rotSurface_id_snd_iff {k : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f id u)
    (hnondeg : α ^ 2 * f u + u * β ^ 2 * deriv f u ≠ 0) :
    IsWeightedFlatAt (densityExp lam)
        (rotSurface k α β f id)
        (rotNormal1 k α β f id) (rotNormal2 k α β f id) ![u, v] ↔
      match k with
      | .first => deriv (fun t ↦ Real.arctan (deriv f t)) u = rotFlatCoeffA4 .first lam α β f u
      | .second =>
          deriv (fun t ↦ Real.log ((1 - deriv f t) / (1 + deriv f t))) u =
            2 * rotFlatCoeffA4 .second lam α β f u := by
  rw [isWeightedFlatAt_rotSurface_iff hreg, rotWeightedFlatODE_def]
  simp only [rotFlatCoeffA4]
  have hf2 : HasDerivAt (deriv f) (deriv (deriv f) u) u :=
    ((hreg.contDiffAt_fst.derivWithin (m := 1) (by decide)).differentiableAt
      (by decide)).hasDerivAt
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  have hG_ne : (β * u) ^ 2 + k.sign * (α * f u) ^ 2 ≠ 0 := by
    have hne : k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * u ^ 2 ≠ 0 := hreg.radiusFactor_pos.ne'
    intro h0; apply hne; linear_combination h0
  have hden_ne : ((β * u) ^ 2 + k.sign * (α * f u) ^ 2) *
      (α ^ 2 * f u + u * β ^ 2 * deriv f u) ≠ 0 := mul_ne_zero hG_ne hnondeg
  cases k
  · have hatan : deriv (fun t ↦ Real.arctan (deriv f t)) u =
        deriv (deriv f) u / (1 + deriv f u ^ 2) := by
      have hc := (Real.hasDerivAt_arctan (deriv f u)).comp u hf2
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hc.deriv
    rw [hatan]
    simp only [id_eq, hid1, hid2, RotType.sign_first] at hden_ne ⊢
    have hsp : 1 + deriv f u ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      rw [div_eq_iff hsp, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hden_ne]
      linear_combination h
    · intro h
      rw [div_eq_iff hsp, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hden_ne] at h
      linear_combination h
  · have hsp : deriv f u ^ 2 - 1 ≠ 0 := by
      have := hreg.speedFactor_pos
      simp only [speedFactor_second, hid1, one_pow] at this
      linarith
    have hne1 : 1 - deriv f u ≠ 0 := by
      intro h0; have : deriv f u = 1 := by linarith
      rw [this] at hsp; norm_num at hsp
    have hne2 : 1 + deriv f u ≠ 0 := by
      intro h0; have : deriv f u = -1 := by linarith
      rw [this] at hsp; norm_num at hsp
    have hquot : HasDerivAt (fun t ↦ (1 - deriv f t) / (1 + deriv f t))
        ((-deriv (deriv f) u * (1 + deriv f u) - (1 - deriv f u) * deriv (deriv f) u) /
          (1 + deriv f u) ^ 2) u :=
      (hf2.const_sub 1).div (hf2.const_add 1) hne2
    have hlog : deriv (fun t ↦ Real.log ((1 - deriv f t) / (1 + deriv f t))) u =
        2 * deriv (deriv f) u / (deriv f u ^ 2 - 1) := by
      have hc := (Real.hasDerivAt_log (div_ne_zero hne1 hne2)).comp u hquot
      have hcomp : (fun t ↦ Real.log ((1 - deriv f t) / (1 + deriv f t))) =
          Real.log ∘ fun t ↦ (1 - deriv f t) / (1 + deriv f t) := rfl
      rw [hcomp, hc.deriv]
      field_simp [hne1, hne2, hsp]
      ring
    rw [hlog]
    simp only [id_eq, hid1, hid2, RotType.sign_second] at hden_ne ⊢
    constructor
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, neg_mul, div_mul_eq_mul_div, mul_neg, mul_div_assoc',
        ← neg_div, eq_div_iff hden_ne]
      linear_combination 2 * h
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, neg_mul, div_mul_eq_mul_div, mul_neg, mul_div_assoc',
        ← neg_div, eq_div_iff hden_ne] at h
      linear_combination (1 / 2 : ℝ) * h

end

end Papers.arxiv_2305_18237
