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
# Weighted Minimal Rotational Surfaces: Specializations and Characterizing ODEs

This module formalizes Section 3.1 of *Timelike General Rotational Surfaces in Minkowski 4-Space
with Density* (`arXiv:2305.18237v1`, Kazan, Altın, and Yoon, 2023), characterizing timelike general
rotational surfaces $\mathcal{S}_i$ with prescribed or zero weighted mean curvature in
$\mathbb{E}_1^4$ with density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$, under standard Lean axioms.

## Main declarations

- `rotSymmWeightedMeanCurvConstFExpr`, `weightedMeanCurv_rotSurface_const_fst`,
  `rotWeightedMeanCurvParamConstF`, `weightedMeanCurv_const_fst_param_iff`,
  `not_const_weightedMeanCurv_of_const_fst`: specialization $f(u) = c_0$ (`(s18)`–`(s19)`),
  repaired **Theorem 2** (`(s21)`–`(s24)`), and **Corollary 1**.
- `not_isRotRegularAt_second_const_snd`, `rotSymmWeightedMeanCurvConstGFirstExpr`,
  `weightedMeanCurv_rotSurface1_const_snd`, `rotWeightedMeanCurvParamConstG`,
  `weightedMeanCurv_const_snd_param_iff`, `not_const_weightedMeanCurv_of_const_snd`:
  impossibility of constant $g$ for $\mathcal{S}_2$, repaired specialization $g(u) = l$ for
  $\mathcal{S}_1$ (`(s25)`–`(s26)`), repaired **Theorem 3** (`(s28)`–`(s29)`), and **Corollary 2**.
- `rotSymmWeightedMeanCurvIdFExpr`, `weightedMeanCurv_rotSurface_id_fst`, `rotMinimalCoeffA1`,
  `isWeightedMinimalAt_rotSurface_id_fst_iff`: specialization $f(u) = u$ (`(s30)`) and repaired
  **Theorem 4** (`(s31)`–`(s33)`).
- `rotSymmWeightedMeanCurvIdGExpr`, `weightedMeanCurv_rotSurface_id_snd`, `rotMinimalCoeffA2`,
  `isWeightedMinimalAt_rotSurface_id_snd_iff`: specialization $g(u) = u$ (`(s34)`) and repaired
  **Theorem 5** (`(s35)`–`(s37)`).

## Formalization notes

- For $\mathcal{S}_1$ with $f(u) = c_0$, `((-1)^1)^2 = +1` multiplies $c_0^2 \lambda$ while
  `(-1)^1 = -1` multiplies $\beta^2 \lambda g(u)^2$, swapping the `(-1)^i` factor between those two
  terms in `(s18)`–`(s24)`. For $g(u) = l$ on $\mathcal{S}_1$, the $(-1)^1 = -1$ factor on
  $\beta^2 l f'(u)$ flips the sign of the $\beta^2$ term in `(s25)`–`(s29)`.
- For $f(u) = u$ and $g(u) = u$, the $\mathcal{S}_1$ mean-curvature sign error in `(s9)`–`(s10)`
  propagates into `(s30)`–`(s31)` (flipping the RHS of `(s31)` from `A₁` to `-A₁`) and into
  `(s34)`–`(s35)` (flipping the sign of the $\lambda$-term in `(s37)` for $\mathcal{S}_1$).
-/

@[expose] public section

open PseudoEuclidean Real Matrix

namespace Papers.arxiv_2305_18237

noncomputable section

/-! ### 1. Constant First Profile Function $f(u) = c_0$: Theorem 2 and Corollary 1 -/

/-- **Repaired equation `(s18)`**: weighted mean curvature $H_\phi^{\mathcal{S}_i}$ when
$f(u) = c_0$. -/
def rotSymmWeightedMeanCurvConstFExpr (k : RotType) (lam α β c₀ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  |c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)| /
    (2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2))

lemma rotSymmWeightedMeanCurvConstFExpr_def (k : RotType) (lam α β c₀ : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    rotSymmWeightedMeanCurvConstFExpr k lam α β c₀ g u =
      |c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)| /
        (2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)) := rfl

private lemma abs_rpow_three_halves_div (x : ℝ) (hx : x ≠ 0) :
    |x ^ 3| / (x ^ 2) ^ (3 / 2 : ℝ) = 1 := by
  have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hrpow : (x ^ 2) ^ (3 / 2 : ℝ) = |x| ^ 3 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, Real.rpow_mul hpos.le,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]; norm_cast
  rw [abs_pow, hrpow]
  exact div_self (pow_ne_zero 3 (abs_ne_zero.mpr hx))

/-- **Repaired equation `(s18)`**: weighted mean curvature of `rotSurface` when $f(u) = c_0$. -/
theorem weightedMeanCurv_rotSurface_const_fst {k : RotType} {lam mu α β c₀ : ℝ}
    {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β (fun _ ↦ c₀) g u) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface k α β (fun _ ↦ c₀) g)
        (rotNormal1 k α β (fun _ ↦ c₀) g) (rotNormal2 k α β (fun _ ↦ c₀) g) ![u, v] =
      rotSymmWeightedMeanCurvConstFExpr k lam α β c₀ g u := by
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def,
    rotSymmWeightedMeanCurvConstFExpr]
  have hg' : deriv g u ≠ 0 := by
    have hsp := hreg.speedFactor_pos
    simp only [speedFactor_def, deriv_const', sq, mul_zero, zero_add] at hsp
    intro h0; simp [h0] at hsp
  simp only [deriv_const']
  have hnum :
      |(k.sign * (α ^ 2 * c₀ * deriv g u + β ^ 2 * g u * 0) -
            2 * k.sign * mu * (α ^ 2 * c₀ ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) * 0 * g u) *
          (0 ^ 2 - k.sign * deriv g u ^ 2) +
        (α ^ 2 * c₀ ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          (2 * k.sign * lam * (0 ^ 2 - k.sign * deriv g u ^ 2) * c₀ * deriv g u +
            k.sign * (0 * deriv (deriv g) u - 0 * deriv g u))| =
      |c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)| *
        |deriv g u ^ 3| := by
    rw [← abs_neg, ← abs_mul]
    congr 1
    cases k <;> (simp; ring)
  have hden :
      2 * (k.sign * (α ^ 2 * c₀ ^ 2) + β ^ 2 * g u ^ 2) *
        (-k.sign * 0 ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
      2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2) * (deriv g u ^ 2) ^ (3 / 2 : ℝ) := by
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hnum, hden, mul_div_mul_comm, abs_rpow_three_halves_div (deriv g u) hg', mul_one]

/-- **Repaired equations `(s19)` and `(s21)`–`(s24)`**: parametrization of `rotSurface` in
terms of constant/prescribed weighted mean curvature $H$ when $f(u) = c_0$. -/
def rotWeightedMeanCurvParamConstF (k : RotType) (posBranch : Bool) (pm : ℝ)
    (lam α β c₀ H : ℝ) (v : ℝ) : Fin 4 → ℝ :=
  let gVal :=
    if posBranch then
      pm * (α / β) *
        (Real.sqrt (c₀ * (1 - 2 * k.sign * H * c₀ + 2 * c₀ ^ 2 * lam)) /
          Real.sqrt (2 * (H - k.sign * c₀ * lam)))
    else
      pm * (α / β) *
        (Real.sqrt (c₀ * (1 + 2 * k.sign * H * c₀ + 2 * c₀ ^ 2 * lam)) /
          Real.sqrt (-2 * (H + k.sign * c₀ * lam)))
  rotSurface k α β (fun _ ↦ c₀) (fun _ ↦ gVal) ![0, v]

lemma rotWeightedMeanCurvParamConstF_def (k : RotType) (posBranch : Bool) (pm : ℝ)
    (lam α β c₀ H : ℝ) (v : ℝ) :
    rotWeightedMeanCurvParamConstF k posBranch pm lam α β c₀ H v =
      rotSurface k α β (fun _ ↦ c₀)
        (fun _ ↦ if posBranch then
          pm * (α / β) *
            (Real.sqrt (c₀ * (1 - 2 * k.sign * H * c₀ + 2 * c₀ ^ 2 * lam)) /
              Real.sqrt (2 * (H - k.sign * c₀ * lam)))
        else
          pm * (α / β) *
            (Real.sqrt (c₀ * (1 + 2 * k.sign * H * c₀ + 2 * c₀ ^ 2 * lam)) /
              Real.sqrt (-2 * (H + k.sign * c₀ * lam)))) ![0, v] := rfl

/-- **Repaired Theorem 2 (`(s21)`–`(s24)`)**: for a regular rotational surface with $f(u) = c_0$
in $\mathbb{E}_1^4$ with density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ ($\alpha, \beta, c_0, \lambda
\neq 0$), the profile $g(u)$ satisfies the square of `(s19)` (determining `(s21)`–`(s24)` up to
sign `pm ∈ {-1, 1}`). -/
theorem weightedMeanCurv_const_fst_param_iff {k : RotType} {lam mu α β c₀ : ℝ}
    {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β (fun _ ↦ c₀) g u)
    (hβ : β ≠ 0) :
    let H := weightedMeanCurv (densityExp (symmDensityLam lam mu))
      (rotSurface k α β (fun _ ↦ c₀) g)
      (rotNormal1 k α β (fun _ ↦ c₀) g) (rotNormal2 k α β (fun _ ↦ c₀) g) ![u, v]
    let disc := c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)
    (0 < disc →
      H ≠ k.sign * c₀ * lam ∧
      g u ^ 2 = (α / β) ^ 2 *
        (c₀ * (1 - 2 * k.sign * H * c₀ + 2 * c₀ ^ 2 * lam) / (2 * (H - k.sign * c₀ * lam)))) ∧
    (disc < 0 →
      H ≠ -k.sign * c₀ * lam ∧
      g u ^ 2 = (α / β) ^ 2 *
        (c₀ * (1 + 2 * k.sign * H * c₀ + 2 * c₀ ^ 2 * lam) / (-2 * (H + k.sign * c₀ * lam)))) := by
  dsimp only
  rw [weightedMeanCurv_rotSurface_const_fst hreg, rotSymmWeightedMeanCurvConstFExpr]
  have hG_ne : k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2 ≠ 0 := by
    have := hreg.radiusFactor_pos
    simpa [radiusFactor_def, mul_pow] using this.ne'
  have hden_ne : 2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hG_ne
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [abs_of_pos hpos]
    have hH_ne :
        c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2) /
          (2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)) - k.sign * c₀ * lam ≠ 0 := by
      intro h0
      rw [sub_eq_zero, div_eq_iff hden_ne] at h0
      have hα0 : c₀ * α ^ 2 = 0 := by
        cases k <;> (simp at h0; linarith)
      have hc₀ : c₀ = 0 :=
        (mul_eq_zero.mp hα0).resolve_right (pow_ne_zero 2 hreg.1.ne')
      simp [hc₀] at hpos
    refine ⟨sub_ne_zero.mp hH_ne, ?_⟩
    have h2 : 2 * (c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2) /
          (2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)) - k.sign * c₀ * lam) ≠ 0 :=
      mul_ne_zero (by norm_num) hH_ne
    rw [div_pow, div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hβ) h2)]
    set D := 2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)
    set Hval :=
      c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2) / D
    have hHval : Hval * D =
        c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2) :=
      div_mul_cancel₀ _ hden_ne
    apply mul_right_cancel₀ hden_ne
    calc
      g u ^ 2 * (β ^ 2 * (2 * (Hval - k.sign * c₀ * lam))) * D
        = 2 * β ^ 2 * g u ^ 2 * (Hval * D) -
            2 * k.sign * c₀ * lam * β ^ 2 * g u ^ 2 * D := by ring
      _ = α ^ 2 * c₀ * (1 + 2 * c₀ ^ 2 * lam) * D -
            2 * k.sign * α ^ 2 * c₀ ^ 2 * (Hval * D) := by
          rw [hHval]; dsimp only [D]; cases k <;> (simp; ring)
      _ = α ^ 2 * (c₀ * (1 - 2 * k.sign * Hval * c₀ + 2 * c₀ ^ 2 * lam)) * D := by ring
  · rw [abs_of_neg hneg]
    have hH_ne :
        -(c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)) /
          (2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)) + k.sign * c₀ * lam ≠ 0 := by
      intro h0
      rw [add_eq_zero_iff_eq_neg, div_eq_iff hden_ne] at h0
      have hα0 : -c₀ * α ^ 2 = 0 := by
        cases k <;> (simp at h0; linarith)
      have hc₀ : c₀ = 0 :=
        (mul_eq_zero.mp hα0).resolve_right (pow_ne_zero 2 hreg.1.ne') |> neg_eq_zero.mp
      simp [hc₀] at hneg
    refine ⟨?_, ?_⟩
    · intro heq; apply hH_ne; rw [heq]; ring
    · have h2 :
          -2 * (-(c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)) /
            (2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)) + k.sign * c₀ * lam) ≠ 0 :=
        mul_ne_zero (by norm_num) hH_ne
      rw [div_pow, div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hβ) h2)]
      set D := 2 * (k.sign * (α * c₀) ^ 2 + (β * g u) ^ 2)
      set Hval :=
        -(c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)) / D
      have hHval : Hval * D =
          -(c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)) :=
        div_mul_cancel₀ _ hden_ne
      apply mul_right_cancel₀ hden_ne
      calc
        g u ^ 2 * (β ^ 2 * (-2 * (Hval + k.sign * c₀ * lam))) * D
          = -2 * β ^ 2 * g u ^ 2 * (Hval * D) -
              2 * k.sign * c₀ * lam * β ^ 2 * g u ^ 2 * D := by ring
        _ = α ^ 2 * c₀ * (1 + 2 * c₀ ^ 2 * lam) * D +
              2 * k.sign * α ^ 2 * c₀ ^ 2 * (Hval * D) := by
            rw [hHval]; dsimp only [D]; cases k <;> (simp; ring)
        _ = α ^ 2 * (c₀ * (1 + 2 * k.sign * Hval * c₀ + 2 * c₀ ^ 2 * lam)) * D := by ring

private lemma sq_const_not_of_deriv_ne_zero {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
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

/-- **Corollary 1**: the weighted mean curvature of a regular rotational surface $\mathcal{S}_i$
with $f(u) = c_0$ ($c_0 \neq 0$) in $\mathbb{E}_1^4$ with density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ ($\lambda \neq 0$) cannot be constant on any open interval
`(a, b)` (`a < b`). -/
theorem not_const_weightedMeanCurv_of_const_fst {k : RotType} {lam mu α β c₀ H₀ a b : ℝ}
    {g : ℝ → ℝ} (hab : a < b) (hc₀ : c₀ ≠ 0) (hlam : lam ≠ 0)
    (hreg : IsRotRegularOn k α β (fun _ ↦ c₀) g (Set.Ioo a b))
    (hconst : ∀ u ∈ Set.Ioo a b,
      weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface k α β (fun _ ↦ c₀) g)
        (rotNormal1 k α β (fun _ ↦ c₀) g) (rotNormal2 k α β (fun _ ↦ c₀) g) ![u, 0] = H₀) :
    False := by
  have hc_mid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hβ : β ≠ 0 := (hreg _ hc_mid).beta_pos.ne'
  have hg'_mid : deriv g ((a + b) / 2) ≠ 0 := by
    have hsp := (hreg _ hc_mid).speedFactor_pos
    simp only [speedFactor_def, deriv_const', sq, mul_zero, zero_add] at hsp
    intro h0; simp [h0] at hsp
  set disc : ℝ → ℝ := fun u ↦
    c₀ * (α ^ 2 * (1 + 2 * c₀ ^ 2 * lam) + 2 * k.sign * β ^ 2 * lam * g u ^ 2)
  have hdisc_cont : ContinuousOn disc (Set.Ioo a b) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add continuousOn_const ?_)
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.pow
      (fun u hu ↦ ((hreg u hu).contDiffAt_snd.differentiableAt
        (by decide)).continuousAt.continuousWithinAt) 2
  have hdisc_ne : ∀ u ∈ Set.Ioo a b, disc u ≠ 0 := by
    intro u hu hd0
    have hH0 : H₀ = 0 := by
      rw [← hconst u hu, weightedMeanCurv_rotSurface_const_fst (hreg u hu),
        rotSymmWeightedMeanCurvConstFExpr]
      dsimp only [disc] at hd0
      rw [hd0, abs_zero, zero_div]
    have hsq_const : ∀ t ∈ Set.Ioo a b, g t ^ 2 = g ((a + b) / 2) ^ 2 := by
      have h2 : ∀ t ∈ Set.Ioo a b, disc t = 0 := by
        intro t ht
        have htH := hconst t ht
        rw [hH0, weightedMeanCurv_rotSurface_const_fst (hreg t ht),
          rotSymmWeightedMeanCurvConstFExpr] at htH
        have hG_ne : k.sign * (α * c₀) ^ 2 + (β * g t) ^ 2 ≠ 0 := by
          simpa [radiusFactor_def, mul_pow] using (hreg t ht).radiusFactor_pos.ne'
        have hden_ne : 2 * (k.sign * (α * c₀) ^ 2 + (β * g t) ^ 2) ≠ 0 :=
          mul_ne_zero (by norm_num) hG_ne
        rw [div_eq_zero_iff, or_iff_left hden_ne, abs_eq_zero] at htH
        exact htH
      intro t ht
      have h1 := h2 t ht
      have h2m := h2 _ hc_mid
      dsimp only [disc] at h1 h2m
      have hdiff :
          2 * k.sign * c₀ * β ^ 2 * lam * (g t ^ 2 - g ((a + b) / 2) ^ 2) = 0 := by
        linarith
      have hcoeff : 2 * k.sign * c₀ * β ^ 2 * lam ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) k.sign_ne_zero) hc₀)
          (pow_ne_zero 2 hβ)) hlam
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff)
    exact sq_const_not_of_deriv_ne_zero hab (hreg _ hc_mid).contDiffAt_snd hg'_mid hsq_const
  have hsame_sign : ∀ t ∈ Set.Ioo a b,
      (0 < disc ((a + b) / 2) ∧ 0 < disc t) ∨ (disc ((a + b) / 2) < 0 ∧ disc t < 0) := by
    intro t ht
    rcases lt_or_gt_of_ne (hdisc_ne _ hc_mid) with hm_neg | hm_pos
    · right
      refine ⟨hm_neg, ?_⟩
      by_contra hge
      push Not at hge
      have ht_pos : 0 < disc t := lt_of_le_of_ne hge (hdisc_ne t ht).symm
      rcases lt_trichotomy t ((a + b) / 2) with hlt | rfl | hgt
      · have hsub : Set.Icc t ((a + b) / 2) ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [ht.1, hx.1], by linarith [hc_mid.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc' hlt.le (hdisc_cont.mono hsub) ⟨hm_neg.le, ht_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
      · linarith
      · have hsub : Set.Icc ((a + b) / 2) t ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [hc_mid.1, hx.1], by linarith [ht.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc hgt.le (hdisc_cont.mono hsub) ⟨hm_neg.le, ht_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
    · left
      refine ⟨hm_pos, ?_⟩
      by_contra hle
      push Not at hle
      have ht_neg : disc t < 0 := lt_of_le_of_ne hle (hdisc_ne t ht)
      rcases lt_trichotomy t ((a + b) / 2) with hlt | rfl | hgt
      · have hsub : Set.Icc t ((a + b) / 2) ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [ht.1, hx.1], by linarith [hc_mid.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc hlt.le (hdisc_cont.mono hsub) ⟨ht_neg.le, hm_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
      · linarith
      · have hsub : Set.Icc ((a + b) / 2) t ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [hc_mid.1, hx.1], by linarith [ht.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc' hgt.le (hdisc_cont.mono hsub) ⟨ht_neg.le, hm_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
  have hsq_const : ∀ t ∈ Set.Ioo a b, g t ^ 2 = g ((a + b) / 2) ^ 2 := by
    intro t ht
    have hst := weightedMeanCurv_const_fst_param_iff (lam := lam) (mu := mu) (hreg t ht) (v := 0) hβ
    have hsm :=
      weightedMeanCurv_const_fst_param_iff (lam := lam) (mu := mu) (hreg _ hc_mid) (v := 0) hβ
    dsimp only at hst hsm
    rw [hconst t ht] at hst
    rw [hconst _ hc_mid] at hsm
    rcases hsame_sign t ht with ⟨hm_pos, ht_pos⟩ | ⟨hm_neg, ht_neg⟩
    · rw [(hst.1 ht_pos).2, (hsm.1 hm_pos).2]
    · rw [(hst.2 ht_neg).2, (hsm.2 hm_neg).2]
  exact sq_const_not_of_deriv_ne_zero hab (hreg _ hc_mid).contDiffAt_snd hg'_mid hsq_const

/-! ### 2. Constant Second Profile Function $g(u) = l$: Theorem 3 and Corollary 2 -/

/-- For $\mathcal{S}_2$ (`RotType.second`), $g(u)$ cannot be constant on a regular surface
because $f'(u)^2 - g'(u)^2 = f'(u)^2 \ge 0$, violating `(s6)`. -/
theorem not_isRotRegularAt_second_const_snd (α β l u : ℝ) (f : ℝ → ℝ) :
    ¬ IsRotRegularAt .second α β f (fun _ ↦ l) u := by
  intro hreg
  have hlt := hreg.2.2.2.2.1
  simp only [deriv_const', sq, mul_zero, sub_zero] at hlt
  nlinarith [sq_nonneg (deriv f u)]

/-- **Repaired equation `(s25)`**: weighted mean curvature $H_\phi^{\mathcal{S}_1}$ when
$g(u) = l$. -/
def rotSymmWeightedMeanCurvConstGFirstExpr (mu α β l : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  |l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))| /
    (2 * (-(α * f u) ^ 2 + (β * l) ^ 2))

lemma rotSymmWeightedMeanCurvConstGFirstExpr_def (mu α β l : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    rotSymmWeightedMeanCurvConstGFirstExpr mu α β l f u =
      |l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))| /
        (2 * (-(α * f u) ^ 2 + (β * l) ^ 2)) := rfl

/-- **Repaired equation `(s25)`**: weighted mean curvature of $\mathcal{S}_1$ when $g(u) = l$. -/
theorem weightedMeanCurv_rotSurface1_const_snd {lam mu α β l : ℝ}
    {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt .first α β f (fun _ ↦ l) u) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .first α β f (fun _ ↦ l))
        (rotNormal1 .first α β f (fun _ ↦ l))
        (rotNormal2 .first α β f (fun _ ↦ l)) ![u, v] =
      rotSymmWeightedMeanCurvConstGFirstExpr mu α β l f u := by
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def,
    rotSymmWeightedMeanCurvConstGFirstExpr]
  have hf' : deriv f u ≠ 0 := by
    have hsp := hreg.speedFactor_pos
    simp only [speedFactor_first, deriv_const', sq, mul_zero, add_zero] at hsp
    intro h0; simp [h0] at hsp
  simp only [RotType.sign_first, deriv_const']
  have hnum :
      |((-1 * (α ^ 2 * f u * 0 + β ^ 2 * l * deriv f u) -
            2 * -1 * mu * (α ^ 2 * f u ^ 2 + -1 * (β ^ 2 * l ^ 2)) * deriv f u * l) *
          (deriv f u ^ 2 - -1 * 0 ^ 2) +
        (α ^ 2 * f u ^ 2 + -1 * (β ^ 2 * l ^ 2)) *
          (2 * -1 * lam * (deriv f u ^ 2 - -1 * 0 ^ 2) * f u * 0 +
            -1 * (deriv f u * 0 - deriv (deriv f) u * 0)))| =
      |l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))| * |deriv f u ^ 3| := by
    rw [← abs_mul]
    congr 1
    ring
  have hden :
      2 * (-1 * (α ^ 2 * f u ^ 2) + β ^ 2 * l ^ 2) *
        (- -1 * deriv f u ^ 2 + 0 ^ 2) ^ (3 / 2 : ℝ) =
      2 * (-(α * f u) ^ 2 + (β * l) ^ 2) * (deriv f u ^ 2) ^ (3 / 2 : ℝ) := by
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hnum, hden, mul_div_mul_comm, abs_rpow_three_halves_div (deriv f u) hf', mul_one]

/-- **Repaired equations `(s26)` and `(s28)`–`(s29)`**: parametrization of $\mathcal{S}_1$ in
terms of constant/prescribed weighted mean curvature $H$ when $g(u) = l$. -/
def rotWeightedMeanCurvParamConstG (posBranch : Bool) (pm : ℝ)
    (mu α β l H : ℝ) (v : ℝ) : Fin 4 → ℝ :=
  let fVal :=
    if posBranch then
      pm * (β / α) *
        (Real.sqrt (l * (1 + 2 * H * l + 2 * l ^ 2 * mu)) /
          Real.sqrt (2 * (H + l * mu)))
    else
      pm * (β / α) *
        (Real.sqrt (l * (1 - 2 * H * l + 2 * l ^ 2 * mu)) /
          Real.sqrt (2 * (-H + l * mu)))
  rotSurface .first α β (fun _ ↦ fVal) (fun _ ↦ l) ![0, v]

lemma rotWeightedMeanCurvParamConstG_def (posBranch : Bool) (pm : ℝ)
    (mu α β l H : ℝ) (v : ℝ) :
    rotWeightedMeanCurvParamConstG posBranch pm mu α β l H v =
      rotSurface .first α β
        (fun _ ↦ if posBranch then
          pm * (β / α) *
            (Real.sqrt (l * (1 + 2 * H * l + 2 * l ^ 2 * mu)) /
              Real.sqrt (2 * (H + l * mu)))
        else
          pm * (β / α) *
            (Real.sqrt (l * (1 - 2 * H * l + 2 * l ^ 2 * mu)) /
              Real.sqrt (2 * (-H + l * mu))))
        (fun _ ↦ l) ![0, v] := rfl

/-- **Repaired Theorem 3 (`(s28)`–`(s29)`)**: for a regular first-type rotational surface
$\mathcal{S}_1$ with $g(u) = l$ in $\mathbb{E}_1^4$ with density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ ($\alpha, \beta, l, \mu \neq 0$), the profile $f(u)$ satisfies
the square of `(s26)` (determining `(s28)`–`(s29)` up to sign `pm ∈ {-1, 1}`). -/
theorem weightedMeanCurv_const_snd_param_iff {lam mu α β l : ℝ}
    {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt .first α β f (fun _ ↦ l) u)
    (hα : α ≠ 0) :
    let H := weightedMeanCurv (densityExp (symmDensityLam lam mu))
      (rotSurface .first α β f (fun _ ↦ l))
      (rotNormal1 .first α β f (fun _ ↦ l))
      (rotNormal2 .first α β f (fun _ ↦ l)) ![u, v]
    let disc := l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))
    (0 < disc →
      H ≠ -l * mu ∧
      f u ^ 2 = (β / α) ^ 2 *
        (l * (1 + 2 * H * l + 2 * l ^ 2 * mu) / (2 * (H + l * mu)))) ∧
    (disc < 0 →
      H ≠ l * mu ∧
      f u ^ 2 = (β / α) ^ 2 *
        (l * (1 - 2 * H * l + 2 * l ^ 2 * mu) / (2 * (-H + l * mu)))) := by
  dsimp only
  rw [weightedMeanCurv_rotSurface1_const_snd hreg, rotSymmWeightedMeanCurvConstGFirstExpr]
  have hG_ne : -(α * f u) ^ 2 + (β * l) ^ 2 ≠ 0 := by
    have := hreg.radiusFactor_pos
    simpa [radiusFactor_first, mul_pow] using this.ne'
  have hden_ne : 2 * (-(α * f u) ^ 2 + (β * l) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) hG_ne
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [abs_of_pos hpos]
    have hH_ne :
        l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu)) /
          (2 * (-(α * f u) ^ 2 + (β * l) ^ 2)) + l * mu ≠ 0 := by
      intro h0
      rw [add_eq_zero_iff_eq_neg, div_eq_iff hden_ne] at h0
      have hβ0 : -l * β ^ 2 = 0 := by
        linarith [show -l * β ^ 2 =
          l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu)) +
            l * mu * (2 * (-(α * f u) ^ 2 + (β * l) ^ 2)) by ring]
      have hl : l = 0 :=
        (mul_eq_zero.mp hβ0).resolve_right (pow_ne_zero 2 hreg.2.1.ne') |> neg_eq_zero.mp
      simp [hl] at hpos
    refine ⟨?_, ?_⟩
    · intro heq; apply hH_ne; rw [heq]; ring
    · have h2 : 2 * (l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu)) /
          (2 * (-(α * f u) ^ 2 + (β * l) ^ 2)) + l * mu) ≠ 0 :=
        mul_ne_zero (by norm_num) hH_ne
      rw [div_pow, div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hα) h2)]
      set D := 2 * (-(α * f u) ^ 2 + (β * l) ^ 2)
      set Hval := l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu)) / D
      have hHval : Hval * D = l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu)) :=
        div_mul_cancel₀ _ hden_ne
      apply mul_right_cancel₀ hden_ne
      calc
        f u ^ 2 * (α ^ 2 * (2 * (Hval + l * mu))) * D
          = 2 * α ^ 2 * f u ^ 2 * (Hval * D) + 2 * α ^ 2 * f u ^ 2 * l * mu * D := by ring
        _ = β ^ 2 * l * (1 + 2 * l ^ 2 * mu) * D + 2 * β ^ 2 * l ^ 2 * (Hval * D) := by
            rw [hHval]; dsimp only [D]; ring
        _ = β ^ 2 * (l * (1 + 2 * Hval * l + 2 * l ^ 2 * mu)) * D := by ring
  · rw [abs_of_neg hneg]
    have hH_ne :
        -(l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))) /
          (2 * (-(α * f u) ^ 2 + (β * l) ^ 2)) - l * mu ≠ 0 := by
      intro h0
      rw [sub_eq_zero, div_eq_iff hden_ne] at h0
      have hβ0 : l * β ^ 2 = 0 := by
        linarith [show l * β ^ 2 =
          -(l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))) -
            l * mu * (2 * (-(α * f u) ^ 2 + (β * l) ^ 2)) by ring]
      have hl : l = 0 :=
        (mul_eq_zero.mp hβ0).resolve_right (pow_ne_zero 2 hreg.2.1.ne')
      simp [hl] at hneg
    refine ⟨?_, ?_⟩
    · intro heq; apply hH_ne; rw [heq]; ring
    · have h2 : 2 * (-(-(l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))) /
          (2 * (-(α * f u) ^ 2 + (β * l) ^ 2))) + l * mu) ≠ 0 :=
        mul_ne_zero (by norm_num) (by intro h; apply hH_ne; linarith)
      rw [div_pow, div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero 2 hα) h2)]
      set D := 2 * (-(α * f u) ^ 2 + (β * l) ^ 2)
      set Hval := -(l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))) / D
      have hHval : Hval * D =
          -(l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))) :=
        div_mul_cancel₀ _ hden_ne
      apply mul_right_cancel₀ hden_ne
      calc
        f u ^ 2 * (α ^ 2 * (2 * (-Hval + l * mu))) * D
          = -2 * α ^ 2 * f u ^ 2 * (Hval * D) + 2 * α ^ 2 * f u ^ 2 * l * mu * D := by ring
        _ = β ^ 2 * l * (1 + 2 * l ^ 2 * mu) * D - 2 * β ^ 2 * l ^ 2 * (Hval * D) := by
            rw [hHval]; dsimp only [D]; ring
        _ = β ^ 2 * (l * (1 - 2 * Hval * l + 2 * l ^ 2 * mu)) * D := by ring

/-- **Corollary 2**: the weighted mean curvature of a regular rotational surface $\mathcal{S}_1$
with $g(u) = l$ ($l \neq 0$) in $\mathbb{E}_1^4$ with density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ ($\mu \neq 0$) cannot be constant on any open interval
`(a, b)` (`a < b`). -/
theorem not_const_weightedMeanCurv_of_const_snd {lam mu α β l H₀ a b : ℝ}
    {f : ℝ → ℝ} (hab : a < b) (hl : l ≠ 0) (hmu : mu ≠ 0)
    (hreg : IsRotRegularOn .first α β f (fun _ ↦ l) (Set.Ioo a b))
    (hconst : ∀ u ∈ Set.Ioo a b,
      weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface .first α β f (fun _ ↦ l))
        (rotNormal1 .first α β f (fun _ ↦ l))
        (rotNormal2 .first α β f (fun _ ↦ l)) ![u, 0] = H₀) :
    False := by
  have hc_mid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hα : α ≠ 0 := (hreg _ hc_mid).alpha_pos.ne'
  have hf'_mid : deriv f ((a + b) / 2) ≠ 0 := by
    have hsp := (hreg _ hc_mid).speedFactor_pos
    simp only [speedFactor_first, deriv_const', sq, mul_zero, add_zero] at hsp
    intro h0; simp [h0] at hsp
  set disc : ℝ → ℝ := fun u ↦
    l * (2 * α ^ 2 * mu * f u ^ 2 - β ^ 2 * (1 + 2 * l ^ 2 * mu))
  have hdisc_cont : ContinuousOn disc (Set.Ioo a b) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ continuousOn_const)
    refine ContinuousOn.mul continuousOn_const ?_
    exact ContinuousOn.pow
      (fun u hu ↦ ((hreg u hu).contDiffAt_fst.differentiableAt
        (by decide)).continuousAt.continuousWithinAt) 2
  have hdisc_ne : ∀ u ∈ Set.Ioo a b, disc u ≠ 0 := by
    intro u hu hd0
    have hH0 : H₀ = 0 := by
      rw [← hconst u hu, weightedMeanCurv_rotSurface1_const_snd (hreg u hu),
        rotSymmWeightedMeanCurvConstGFirstExpr]
      dsimp only [disc] at hd0
      rw [hd0, abs_zero, zero_div]
    have hsq_const : ∀ t ∈ Set.Ioo a b, f t ^ 2 = f ((a + b) / 2) ^ 2 := by
      have h2 : ∀ t ∈ Set.Ioo a b, disc t = 0 := by
        intro t ht
        have htH := hconst t ht
        rw [hH0, weightedMeanCurv_rotSurface1_const_snd (hreg t ht),
          rotSymmWeightedMeanCurvConstGFirstExpr] at htH
        have hG_ne : -(α * f t) ^ 2 + (β * l) ^ 2 ≠ 0 := by
          simpa [radiusFactor_first, mul_pow] using (hreg t ht).radiusFactor_pos.ne'
        have hden_ne : 2 * (-(α * f t) ^ 2 + (β * l) ^ 2) ≠ 0 :=
          mul_ne_zero (by norm_num) hG_ne
        rw [div_eq_zero_iff, or_iff_left hden_ne, abs_eq_zero] at htH
        exact htH
      intro t ht
      have h1 := h2 t ht
      have h2m := h2 _ hc_mid
      dsimp only [disc] at h1 h2m
      have hdiff : 2 * α ^ 2 * l * mu * (f t ^ 2 - f ((a + b) / 2) ^ 2) = 0 := by linarith
      have hcoeff : 2 * α ^ 2 * l * mu ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)) hl) hmu
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff)
    exact sq_const_not_of_deriv_ne_zero hab (hreg _ hc_mid).contDiffAt_fst hf'_mid hsq_const
  have hsame_sign : ∀ t ∈ Set.Ioo a b,
      (0 < disc ((a + b) / 2) ∧ 0 < disc t) ∨ (disc ((a + b) / 2) < 0 ∧ disc t < 0) := by
    intro t ht
    rcases lt_or_gt_of_ne (hdisc_ne _ hc_mid) with hm_neg | hm_pos
    · right
      refine ⟨hm_neg, ?_⟩
      by_contra hge
      push Not at hge
      have ht_pos : 0 < disc t := lt_of_le_of_ne hge (hdisc_ne t ht).symm
      rcases lt_trichotomy t ((a + b) / 2) with hlt | rfl | hgt
      · have hsub : Set.Icc t ((a + b) / 2) ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [ht.1, hx.1], by linarith [hc_mid.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc' hlt.le (hdisc_cont.mono hsub) ⟨hm_neg.le, ht_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
      · linarith
      · have hsub : Set.Icc ((a + b) / 2) t ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [hc_mid.1, hx.1], by linarith [ht.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc hgt.le (hdisc_cont.mono hsub) ⟨hm_neg.le, ht_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
    · left
      refine ⟨hm_pos, ?_⟩
      by_contra hle
      push Not at hle
      have ht_neg : disc t < 0 := lt_of_le_of_ne hle (hdisc_ne t ht)
      rcases lt_trichotomy t ((a + b) / 2) with hlt | rfl | hgt
      · have hsub : Set.Icc t ((a + b) / 2) ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [ht.1, hx.1], by linarith [hc_mid.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc hlt.le (hdisc_cont.mono hsub) ⟨ht_neg.le, hm_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
      · linarith
      · have hsub : Set.Icc ((a + b) / 2) t ⊆ Set.Ioo a b :=
          fun x hx ↦ ⟨by linarith [hc_mid.1, hx.1], by linarith [ht.2, hx.2]⟩
        obtain ⟨c, hc_mem, hc0⟩ :=
          intermediate_value_Icc' hgt.le (hdisc_cont.mono hsub) ⟨ht_neg.le, hm_pos.le⟩
        exact hdisc_ne c (hsub hc_mem) hc0
  have hsq_const : ∀ t ∈ Set.Ioo a b, f t ^ 2 = f ((a + b) / 2) ^ 2 := by
    intro t ht
    have hst := weightedMeanCurv_const_snd_param_iff (lam := lam) (mu := mu) (hreg t ht) (v := 0) hα
    have hsm :=
      weightedMeanCurv_const_snd_param_iff (lam := lam) (mu := mu) (hreg _ hc_mid) (v := 0) hα
    dsimp only at hst hsm
    rw [hconst t ht] at hst
    rw [hconst _ hc_mid] at hsm
    rcases hsame_sign t ht with ⟨hm_pos, ht_pos⟩ | ⟨hm_neg, ht_neg⟩
    · rw [(hst.1 ht_pos).2, (hsm.1 hm_pos).2]
    · rw [(hst.2 ht_neg).2, (hsm.2 hm_neg).2]
  exact sq_const_not_of_deriv_ne_zero hab (hreg _ hc_mid).contDiffAt_fst hf'_mid hsq_const

/-! ### 3. Graph Parametrizations $f(u) = u$ and $g(u) = u$: Repaired Theorems 4 and 5 -/

/-- **Repaired equation `(s30)`**: weighted mean curvature $H_\phi^{\mathcal{S}_i}$ when
$f(u) = u$. -/
def rotSymmWeightedMeanCurvIdFExpr (k : RotType) (lam mu α β : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  |((k.sign * (β ^ 2 * g u + u * α ^ 2 * deriv g u) -
        2 * k.sign * mu * g u * ((α * u) ^ 2 + k.sign * (β * g u) ^ 2)) *
        (1 - k.sign * deriv g u ^ 2) +
      ((α * u) ^ 2 + k.sign * (β * g u) ^ 2) *
        (2 * k.sign * lam * u * deriv g u * (1 - k.sign * deriv g u ^ 2) +
          k.sign * deriv (deriv g) u))| /
    (2 * (k.sign * (α * u) ^ 2 + (β * g u) ^ 2) *
      (deriv g u ^ 2 - k.sign) ^ (3 / 2 : ℝ))

/-- **Repaired equation `(s30)`**: weighted mean curvature of `rotSurface` when $f(u) = u$. -/
theorem weightedMeanCurv_rotSurface_id_fst {k : RotType} {lam mu α β : ℝ}
    {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β id g u) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface k α β id g)
        (rotNormal1 k α β id g) (rotNormal2 k α β id g) ![u, v] =
      rotSymmWeightedMeanCurvIdFExpr k lam mu α β g u := by
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def,
    rotSymmWeightedMeanCurvIdFExpr]
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  simp only [id_eq, hid1, hid2]
  congr 1
  · congr 1; cases k <;> (simp; ring)
  · cases k <;> (simp; ring)

/-- **Equation `(s33)`**: right-hand side coefficient $A_1$ for $f(u) = u$. -/
def rotMinimalCoeffA1 (k : RotType) (lam mu α β : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (2 * (lam * u * deriv g u - mu * g u) * ((α * u) ^ 2 + k.sign * (β * g u) ^ 2) +
      (β ^ 2 * g u + α ^ 2 * u * deriv g u)) /
    ((α * u) ^ 2 + k.sign * (β * g u) ^ 2)

/-- **Repaired Theorem 4 (`(s31)`–`(s33)`)**: a regular rotational surface $\mathcal{S}_i$
with $f(u) = u$ in $\mathbb{E}_1^4$ with density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ is weighted
minimal at `![u, v]` iff $g$ satisfies `(arctan (g'(u)))' = -A₁` for $\mathcal{S}_1$ (repaired
sign) and `(log ((1 - g'(u)) / (1 + g'(u))))' = 2 A₁` for $\mathcal{S}_2$. -/
theorem isWeightedMinimalAt_rotSurface_id_fst_iff {k : RotType} {lam mu α β : ℝ}
    {g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β id g u) :
    IsWeightedMinimalAt (densityExp (symmDensityLam lam mu))
        (rotSurface k α β id g)
        (rotNormal1 k α β id g) (rotNormal2 k α β id g) ![u, v] ↔
      match k with
      | .first =>
          deriv (fun t ↦ Real.arctan (deriv g t)) u = -rotMinimalCoeffA1 .first lam mu α β g u
      | .second =>
          deriv (fun t ↦ Real.log ((1 - deriv g t) / (1 + deriv g t))) u =
            2 * rotMinimalCoeffA1 .second lam mu α β g u := by
  rw [isWeightedMinimalAt_rotSurface_iff hreg, rotWeightedMinimalODE_def]
  simp only [rotMinimalCoeffA1]
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
    ((hreg.contDiffAt_snd.derivWithin (m := 1) (by decide)).differentiableAt
      (by decide)).hasDerivAt
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  have hG_ne : (α * u) ^ 2 + k.sign * (β * g u) ^ 2 ≠ 0 := by
    have := hreg.firstCoeffG_ne_zero
    simpa [firstCoeffG_def, mul_pow] using this
  cases k
  · have hatan : deriv (fun t ↦ Real.arctan (deriv g t)) u =
        deriv (deriv g) u / (1 + deriv g u ^ 2) := by
      have hc := (Real.hasDerivAt_arctan (deriv g u)).comp u hg2
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hc.deriv
    rw [hatan]
    simp only [id_eq, hid1, hid2, RotType.sign_first] at hG_ne ⊢
    have hsp : 1 + deriv g u ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      rw [div_eq_iff hsp, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hG_ne]
      linear_combination -h
    · intro h
      rw [div_eq_iff hsp, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hG_ne] at h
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
    simp only [id_eq, hid1, hid2, RotType.sign_second] at hG_ne ⊢
    constructor
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hG_ne]
      linear_combination 2 * h
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hG_ne] at h
      linear_combination (1 / 2 : ℝ) * h

/-- **Repaired equation `(s34)`**: weighted mean curvature $H_\phi^{\mathcal{S}_i}$ when
$g(u) = u$. -/
def rotSymmWeightedMeanCurvIdGExpr (k : RotType) (lam mu α β : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  |((k.sign * (α ^ 2 * f u + u * β ^ 2 * deriv f u) -
        2 * k.sign * mu * u * (k.sign * (β * u) ^ 2 + (α * f u) ^ 2) * deriv f u) *
        (deriv f u ^ 2 - k.sign) +
      (k.sign * (β * u) ^ 2 + (α * f u) ^ 2) *
        (2 * k.sign * lam * f u * (deriv f u ^ 2 - k.sign) -
          k.sign * deriv (deriv f) u))| /
    (2 * ((β * u) ^ 2 + k.sign * (α * f u) ^ 2) *
      (1 - k.sign * deriv f u ^ 2) ^ (3 / 2 : ℝ))

/-- **Repaired equation `(s34)`**: weighted mean curvature of `rotSurface` when $g(u) = u$. -/
theorem weightedMeanCurv_rotSurface_id_snd {k : RotType} {lam mu α β : ℝ}
    {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f id u) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu))
        (rotSurface k α β f id)
        (rotNormal1 k α β f id) (rotNormal2 k α β f id) ![u, v] =
      rotSymmWeightedMeanCurvIdGExpr k lam mu α β f u := by
  rw [weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr_def,
    rotSymmWeightedMeanCurvIdGExpr]
  have hid1 : deriv (id : ℝ → ℝ) u = 1 := deriv_id u
  have hid2 : deriv (deriv (id : ℝ → ℝ)) u = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext deriv_id
    rw [this, deriv_const']
  simp only [id_eq, hid1, hid2]
  congr 1
  · congr 1; cases k <;> (simp; ring)
  · cases k <;> (simp; ring)

/-- **Repaired equation `(s37)`**: right-hand side coefficient $A_2$ for $g(u) = u$ (with the
exact factor `k.sign` on both the $\lambda$- and $\mu$-terms). -/
def rotMinimalCoeffA2 (k : RotType) (lam mu α β : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (f u * (α ^ 2 * k.sign +
        2 * k.sign * (α ^ 2 * lam * f u ^ 2 + β ^ 2 * k.sign * lam * u ^ 2)) +
      u * (k.sign * β ^ 2 * (1 - 2 * k.sign * mu * u ^ 2) - 2 * k.sign * α ^ 2 * mu * f u ^ 2) *
        deriv f u) /
    ((β * u) ^ 2 + k.sign * (α * f u) ^ 2)

/-- **Repaired Theorem 5 (`(s35)`–`(s37)`)**: a regular rotational surface $\mathcal{S}_i$
with $g(u) = u$ in $\mathbb{E}_1^4$ with density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ is weighted
minimal at `![u, v]` iff $f$ satisfies `(arctan (f'(u)))' = A₂` for $\mathcal{S}_1$ and
`(log ((1 - f'(u)) / (1 + f'(u))))' = 2 A₂` for $\mathcal{S}_2$. -/
theorem isWeightedMinimalAt_rotSurface_id_snd_iff {k : RotType} {lam mu α β : ℝ}
    {f : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f id u) :
    IsWeightedMinimalAt (densityExp (symmDensityLam lam mu))
        (rotSurface k α β f id)
        (rotNormal1 k α β f id) (rotNormal2 k α β f id) ![u, v] ↔
      match k with
      | .first =>
          deriv (fun t ↦ Real.arctan (deriv f t)) u = rotMinimalCoeffA2 .first lam mu α β f u
      | .second =>
          deriv (fun t ↦ Real.log ((1 - deriv f t) / (1 + deriv f t))) u =
            2 * rotMinimalCoeffA2 .second lam mu α β f u := by
  rw [isWeightedMinimalAt_rotSurface_iff hreg, rotWeightedMinimalODE_def]
  simp only [rotMinimalCoeffA2]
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
  cases k
  · have hatan : deriv (fun t ↦ Real.arctan (deriv f t)) u =
        deriv (deriv f) u / (1 + deriv f u ^ 2) := by
      have hc := (Real.hasDerivAt_arctan (deriv f u)).comp u hf2
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hc.deriv
    rw [hatan]
    simp only [id_eq, hid1, hid2, RotType.sign_first] at hG_ne ⊢
    have hsp : 1 + deriv f u ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      rw [div_eq_iff hsp, div_mul_eq_mul_div, eq_div_iff hG_ne]
      linear_combination -h
    · intro h
      rw [div_eq_iff hsp, div_mul_eq_mul_div, eq_div_iff hG_ne] at h
      linear_combination -h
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
    simp only [id_eq, hid1, hid2, RotType.sign_second] at hG_ne ⊢
    constructor
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hG_ne]
      linear_combination -2 * h
    · intro h
      rw [div_eq_iff hsp, mul_assoc 2, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hG_ne] at h
      linear_combination -(1 / 2 : ℝ) * h

end

end Papers.arxiv_2305_18237
