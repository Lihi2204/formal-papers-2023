module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.ZikvThresholds

/-!
# ZIKV Endemic Quadratic, Equilibria Classification, and Printed-Equilibrium Erratum

Endemic quadratic root regimes P1–P4, upper bound `R* < R_max` (Appendix A.4), equilibrium
existence and uniqueness inside `zikvOmega` for `1 < R_z*`, and formal refutation of the missing
`μ_m` factor in the printed fifth coordinate of `E_z*`.

## Main declarations

* **Quadratic regimes & Appendix A.4**: `zikvQuad_pos_of_RzStar_lt_one`,
  `zikvQuad_unique_pos_root_of_one_lt_RzStar`, `zikvQuad_pos_of_RzStar_eq_one`,
  `zikvQuadB_pos_of_RzStar_eq_one`, `not_zikvRzStar_eq_one_and_quadB_neg`,
  `zikvQuad_eval_zikvRmax`, `zikvRStar_pos_and_lt_zikvRmax`.
* **Equilibria & erratum counterexample**: `zikvDFE_mem_zikvOmega`, `zikvField_zikvDFE`,
  `zikvEndemic_pos`, `zikvEndemic_mem_zikvOmega`, `zikvField_zikvEndemic`,
  `zikvField_eq_zero_iff`, `exists_zikvEndemicPrinted_not_equilibrium`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* ZIKV submodel `\label{sec-zikv-only}`: `\label{equilibrium_zikv}`, `\label{endemic-zikv}`
  (`Template3.tex:567-636, 680-686`).
* Appendix `\label{appendix:A4}` (`Template3.tex:1387-1409`).

## Formalization Notes

* Case P4 of `\label{R-zikv}` (`Template3.tex:628`, assuming `R_z* = 1` and `b < 0`) is vacuous
  on the biological parameter domain (`0 ≤ Λ, β_m, β_z, μ_z, Λ_m, α_m`, `0 < μ, δ_z, μ_m`),
  which enforces `2 * R_{z_1} ≤ 1` and strictly `0 < zikvQuadB` (`zikvQuadB_pos_of_RzStar_eq_one`,
  `not_zikvRzStar_eq_one_and_quadB_neg`).
* In `\label{endemic-zikv}` (`Template3.tex:600, 683`), the printed fifth coordinate omits `μ_m`
  in the denominator; repaired in `zikvEndemic` (`zikvField_zikvEndemic`) and refuted on
  `zikvEndemicPrinted` in `exists_zikvEndemicPrinted_not_equilibrium`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Polynomial Set Topology

private lemma zikvRmax_pos {Λ μ μ_z δ_z : ℝ}
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z) :
    0 < zikvRmax Λ μ μ_z δ_z := by
  rw [zikvRmax_def]
  exact mul_pos (div_pos hΛ hμ) (div_pos hδ_z (by linarith))

private lemma zikvQuadA_pos {Λ β_z μ μ_z δ_z α_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hα_m : 0 < α_m) :
    0 < zikvQuadA Λ β_z μ μ_z δ_z α_m := by
  rw [zikvQuadA_def]
  exact div_pos (by positivity) (mul_pos hδ_z (zikvRmax_pos hΛ hμ hμ_z hδ_z))

/-- Quadratic regime P1 (`\label{R-zikv}`, `Template3.tex:621`): when `R_z* < 1`, the endemic
quadratic `a R^2 + b R + c` is strictly positive for all `R > 0` (hence has no positive roots). -/
theorem zikvQuad_pos_of_RzStar_lt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    ∀ R > 0, 0 < zikvQuadA Λ β_z μ μ_z δ_z α_m * R ^ 2 +
      zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * R +
      zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  intro R hR
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have h2r1 := (zikv_lemmaRStar_i hΛ hβ_m hμ hμ_z hδ_z.le hΛ_m hα_m hμ_m hStar).1
  have ha : 0 ≤ zikvQuadA Λ β_z μ μ_z δ_z α_m := by
    rw [zikvQuadA_def, zikvRmax_def]
    exact div_nonneg (by positivity) (mul_nonneg hδ_z.le (mul_nonneg (div_nonneg hΛ hμ.le)
      (div_nonneg hδ_z.le hκ.le)))
  have hb : 0 ≤ zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvQuadB_def]
    refine mul_nonneg (div_nonneg (mul_nonneg hμ.le hκ.le) hδ_z.le) ?_
    have h1 : 0 ≤ β_m * α_m * Λ_m / μ_m := div_nonneg (by positivity) hμ_m.le
    have h2 : 0 ≤ β_z * μ_m := mul_nonneg hβ_z hμ_m.le
    have h3 : 0 ≤ α_m * μ * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z) :=
      mul_nonneg (mul_nonneg hα_m hμ.le) (by linarith)
    linarith
  have hc : 0 < zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvQuadC_def]
    exact mul_pos (mul_pos (mul_pos hκ hμ) hμ_m) (by linarith)
  nlinarith [sq_nonneg R]

/-- Quadratic regime P2 (`\label{R*}`, `Template3.tex:623-626`): when `0 < β_z` and `1 < R_z*`,
`zikvRStar` is strictly positive and is the unique positive root of `a R^2 + b R + c = 0`. -/
theorem zikvQuad_unique_pos_root_of_one_lt_RzStar {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    0 < zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      ∀ R : ℝ, (0 < R ∧ zikvQuadA Λ β_z μ μ_z δ_z α_m * R ^ 2 +
        zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * R +
        zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0) ↔
        R = zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  let a := zikvQuadA Λ β_z μ μ_z δ_z α_m
  let b := zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let c := zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have ha : 0 < a := zikvQuadA_pos hΛ hβ_z hμ hμ_z hδ_z hα_m
  have hc : c < 0 := by
    dsimp [c]; rw [zikvQuadC_def]
    have hκ : 0 < μ_z + δ_z + μ := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hκ hμ) hμ_m) (by linarith)
  have hdisc : b ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  let s := Real.sqrt (b ^ 2 - 4 * a * c)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have hs_gt_abs : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) hdisc
  have hb_lt_s : b < s := (le_abs_self b).trans_lt hs_gt_abs
  have hnegb_lt_s : -b < s := (neg_le_abs b).trans_lt hs_gt_abs
  let r₁ := (-b + s) / (2 * a)
  let r₂ := (-b - s) / (2 * a)
  have hr₁_eq : zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = r₁ := by rw [zikvRStar_def]
  have hr₁_pos : 0 < r₁ := div_pos (by linarith) (by positivity)
  have hr₂_neg : r₂ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hfac (R : ℝ) : a * R ^ 2 + b * R + c = a * (R - r₁) * (R - r₂) := by
    dsimp [r₁, r₂]; field_simp [ha.ne']
    linear_combination hs_sq
  rw [hr₁_eq]
  refine ⟨hr₁_pos, fun R ↦ ?_⟩
  rw [hfac R, mul_assoc, mul_eq_zero, mul_eq_zero]
  refine ⟨fun ⟨hR, h0⟩ ↦ ?_, fun hEq ↦ ⟨hEq ▸ hr₁_pos, Or.inr (Or.inl (sub_eq_zero.mpr hEq))⟩⟩
  rcases h0.resolve_left ha.ne' with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso; linarith [sub_eq_zero.mp h2]

/-- Quadratic regime P3 (`\label{R-zikv}`, `Template3.tex:627`): when `R_z* = 1` and
`2 R_{z_1} < 1` (with `0 < β_z`), `c = 0` and `b > 0`, so `a R^2 + b R + c > 0` for all `R > 0`. -/
theorem zikvQuad_pos_of_RzStar_eq_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1)
    (h2r1 : 2 * zikvRz1 Λ β_z μ μ_z δ_z < 1) :
    zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0 ∧
      0 < zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      ∀ R > 0, 0 < zikvQuadA Λ β_z μ μ_z δ_z α_m * R ^ 2 +
        zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * R +
        zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  have hc : zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0 := by
    rw [zikvQuadC_def, hStar, sub_self, mul_zero]
  have ha : 0 < zikvQuadA Λ β_z μ μ_z δ_z α_m := zikvQuadA_pos hΛ hβ_z hμ hμ_z hδ_z hα_m
  have hb : 0 < zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvQuadB_def]
    have hκ : 0 < μ_z + δ_z + μ := by linarith
    refine mul_pos (div_pos (mul_pos hμ hκ) hδ_z) ?_
    have h1 : 0 ≤ β_m * α_m * Λ_m / μ_m := div_nonneg (by positivity) hμ_m.le
    have h2 : 0 < β_z * μ_m := mul_pos hβ_z hμ_m
    have h3 : 0 < α_m * μ * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z) :=
      mul_pos (mul_pos hα_m hμ) (by linarith)
    linarith
  exact ⟨hc, hb, fun R hR ↦ by rw [hc]; nlinarith⟩

/-- Under nonnegative biological parameters (`0 < μ, δ_z, μ_m`), `zikvRzStar = 1` enforces
`2 * zikvRz1 ≤ 1`, `c = 0`, strictly positive `b > 0`, and strict positivity of
`a * R^2 + b * R + c` for all `R > 0` (`\label{R-zikv}` case P3 boundary). -/
theorem zikvQuadB_pos_of_RzStar_eq_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1) :
    2 * zikvRz1 Λ β_z μ μ_z δ_z ≤ 1 ∧
      zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0 ∧
      0 < zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      ∀ R > 0, 0 < zikvQuadA Λ β_z μ μ_z δ_z α_m * R ^ 2 +
        zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * R +
        zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hr2b_nn : 0 ≤ zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def]; positivity
  have h2r1 : 2 * zikvRz1 Λ β_z μ μ_z δ_z ≤ 1 := by
    rw [zikvRzStar_def] at hStar; linarith
  have hc : zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0 := by
    rw [zikvQuadC_def, hStar, sub_self, mul_zero]
  have ha : 0 ≤ zikvQuadA Λ β_z μ μ_z δ_z α_m := by
    rw [zikvQuadA_def, zikvRmax_def]
    exact div_nonneg (by positivity) (mul_nonneg hδ_z.le (mul_nonneg (div_nonneg hΛ hμ.le)
      (div_nonneg hδ_z.le hκ.le)))
  have hterm : 0 < β_m * α_m * Λ_m / μ_m + β_z * μ_m +
      α_m * μ * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z) := by
    rcases hβ_z.eq_or_lt with rfl | hβ_z_pos
    · have hr1_0 : zikvRz1 Λ 0 μ μ_z δ_z = 0 := by rw [zikvRz1_def]; ring
      rw [zikvRzStar_def, hr1_0, mul_zero, zero_add] at hStar
      have hpos_prod : 0 < β_m * α_m * Λ_m * Λ := by
        by_contra hle
        push Not at hle
        have h0 : β_m * α_m * Λ_m * Λ = 0 := le_antisymm hle (by positivity)
        have hr2b_0 : zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m = 0 := by
          rw [zikvRz2Bar_def, h0, zero_div]
        linarith
      have hpos_bam : 0 < β_m * α_m * Λ_m := pos_of_mul_pos_left hpos_prod hΛ
      have h1 : 0 < β_m * α_m * Λ_m / μ_m := div_pos hpos_bam hμ_m
      have h3 : 0 ≤ α_m * μ * (1 - 2 * zikvRz1 Λ 0 μ μ_z δ_z) :=
        mul_nonneg (mul_nonneg hα_m hμ.le) (by linarith)
      linarith [mul_nonneg hβ_z hμ_m.le]
    · have h1 : 0 ≤ β_m * α_m * Λ_m / μ_m := div_nonneg (by positivity) hμ_m.le
      have h2 : 0 < β_z * μ_m := mul_pos hβ_z_pos hμ_m
      have h3 : 0 ≤ α_m * μ * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z) :=
        mul_nonneg (mul_nonneg hα_m hμ.le) (by linarith)
      linarith
  have hb : 0 < zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvQuadB_def]
    exact mul_pos (div_pos (mul_pos hμ hκ) hδ_z) hterm
  exact ⟨h2r1, hc, hb, fun R hR ↦ by rw [hc]; nlinarith⟩

/-- Formal refutation of quadratic case P4 (`\label{R-zikv}`, `Template3.tex:628`) on the
biological parameter domain: under `0 ≤ Λ, β_m, β_z, μ_z, Λ_m, α_m` and `0 < μ, δ_z, μ_m`,
`zikvRzStar = 1` and `zikvQuadB < 0` cannot hold simultaneously. -/
theorem not_zikvRzStar_eq_one_and_quadB_neg {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    ¬ (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1 ∧
      zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 0) := by
  rintro ⟨hStar, hb⟩
  exact hb.not_ge
    (zikvQuadB_pos_of_RzStar_eq_one hΛ hβ_m hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar).2.2.1.le

/-- Exact evaluation of the endemic quadratic `a R^2 + b R + c` at `R = R_max`
(Appendix `\label{appendix:A4}`, `Template3.tex:1392-1401`). -/
theorem zikvQuad_eval_zikvRmax {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z) (hμ_m : 0 < μ_m) :
    zikvQuadA Λ β_z μ μ_z δ_z α_m * (zikvRmax Λ μ μ_z δ_z) ^ 2 +
      zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * zikvRmax Λ μ μ_z δ_z +
      zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      α_m * Λ * μ + (μ_z + δ_z + μ) * μ * μ_m := by
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  have hrm : zikvRmax Λ μ μ_z δ_z ≠ 0 := (zikvRmax_pos hΛ hμ hμ_z hδ_z).ne'
  rw [zikvQuadA_def, zikvQuadB_def, zikvQuadC_def, zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def,
    zikvRmax_def]
  field_simp [hΛ.ne', hμ.ne', hδ_z.ne', hμ_m.ne', hκ]
  ring

/-- Whenever `0 < β_z` and `1 < R_z*`, the endemic recovered coordinate `zikvRStar` satisfies
`0 < R* < R_max` (Appendix `\label{appendix:A4}`). -/
theorem zikvRStar_pos_and_lt_zikvRmax {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    0 < zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < zikvRmax Λ μ μ_z δ_z := by
  obtain ⟨hr_pos, _⟩ := zikvQuad_unique_pos_root_of_one_lt_RzStar
    hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  refine ⟨hr_pos, ?_⟩
  let a := zikvQuadA Λ β_z μ μ_z δ_z α_m
  let b := zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let c := zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let s := Real.sqrt (b ^ 2 - 4 * a * c)
  let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let r₂ := (-b - s) / (2 * a)
  let rMax := zikvRmax Λ μ μ_z δ_z
  have ha : 0 < a := zikvQuadA_pos hΛ hβ_z hμ hμ_z hδ_z hα_m
  have hc : c < 0 := by
    dsimp [c]; rw [zikvQuadC_def]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (show 0 < μ_z + δ_z + μ by linarith) hμ) hμ_m) (by linarith)
  have hs_sq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  have hnegb_lt_s : -b < s := (neg_le_abs b).trans_lt <| by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  have hr₂_neg : r₂ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hrm_pos : 0 < rMax := zikvRmax_pos hΛ hμ hμ_z hδ_z
  have hrm_val : 0 < a * rMax ^ 2 + b * rMax + c := by
    dsimp [a, b, c, rMax]
    rw [zikvQuad_eval_zikvRmax hΛ hμ hμ_z hδ_z hμ_m]
    have hκ : 0 < μ_z + δ_z + μ := by linarith
    positivity
  have hfac : a * rMax ^ 2 + b * rMax + c = a * (rMax - r₂) * (rMax - rStar) := by
    dsimp [rStar, r₂]; rw [zikvRStar_def]
    dsimp [a, b, c, s] at ha hs_sq ⊢
    field_simp [ha.ne']
    have hs_sq' : Real.sqrt (zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ^ 2 -
        zikvQuadA Λ β_z μ μ_z δ_z α_m * zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * 4) ^ 2 =
        zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ^ 2 -
        zikvQuadA Λ β_z μ μ_z δ_z α_m * zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * 4 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hs_sq
    linear_combination hs_sq'
  rw [hfac] at hrm_val
  have hleft_pos : 0 < a * (rMax - r₂) := mul_pos ha (by linarith)
  have hsub_pos : 0 < rMax - rStar := pos_of_mul_pos_right hrm_val hleft_pos.le
  linarith

/-- The ZIKV disease-free equilibrium `zikvDFE` lies in `zikvOmega`. -/
theorem zikvDFE_mem_zikvOmega {Λ μ Λ_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hμ : 0 < μ) (hΛ_m : 0 ≤ Λ_m) (hμ_m : 0 < μ_m) :
    zikvDFE Λ μ Λ_m μ_m ∈ zikvOmega Λ μ Λ_m μ_m := by
  rw [mem_zikvOmega_iff]
  refine ⟨fun i ↦ ?_, by simp, by simp⟩
  fin_cases i <;> simp [div_nonneg hΛ hμ.le, div_nonneg hΛ_m hμ_m.le]

/-- The ZIKV vector field vanishes at the disease-free equilibrium `zikvDFE`. -/
@[simp] theorem zikvField_zikvDFE {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hμ : μ ≠ 0) (hμ_m : μ_m ≠ 0) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (zikvDFE Λ μ Λ_m μ_m) = 0 := by
  ext i
  fin_cases i
  · simp [mul_div_cancel₀ _ hμ]
  · simp
  · simp
  · simp [mul_div_cancel₀ _ hμ_m]
  · simp

private lemma zikv_eq2_quad_identity (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m r : ℝ)
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z) (hμ_m : 0 < μ_m)
    (hD : μ_m * δ_z + α_m * μ * r ≠ 0) :
    -(μ_m * δ_z + α_m * μ * r) *
      ((β_m * ((α_m * Λ_m * μ / (μ_m * (μ_m * δ_z + α_m * μ * r))) * r) +
        β_z * ((μ / δ_z) * r)) * ((Λ / μ) * (1 - r / zikvRmax Λ μ μ_z δ_z)) -
        (μ_z + δ_z + μ) * ((μ / δ_z) * r)) =
      r * (zikvQuadA Λ β_z μ μ_z δ_z α_m * r ^ 2 +
        zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * r +
        zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  have hκ : μ_z + δ_z + μ ≠ 0 := by linarith
  rw [zikvQuadA_def, zikvQuadB_def, zikvQuadC_def, zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def,
    zikvRmax_def]
  field_simp [hΛ.ne', hμ.ne', hδ_z.ne', hμ_m.ne', hκ, hD]
  ring

/-- Every coordinate of the repaired endemic equilibrium `zikvEndemic` is strictly positive when
`0 < β_z` and `1 < R_z*`. -/
theorem zikvEndemic_pos {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hΛ_m : 0 < Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    ∀ i : Fin 5, 0 < zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m i := by
  obtain ⟨hr_pos, hr_lt⟩ := zikvRStar_pos_and_lt_zikvRmax hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have hrm_pos := zikvRmax_pos hΛ hμ hμ_z hδ_z
  let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hD : 0 < μ_m * δ_z + α_m * μ * rStar := by dsimp [rStar]; positivity
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, zikvEndemic_apply_zero]
    exact mul_pos (div_pos hΛ hμ) (sub_pos.mpr ((div_lt_one hrm_pos).mpr hr_lt))
  · simp only [Fin.mk_one, zikvEndemic_apply_one]; positivity
  · simp only [Fin.reduceFinMk, zikvEndemic_apply_two]; exact hr_pos
  · simp only [Fin.reduceFinMk, zikvEndemic_apply_three]
    have hsub : 1 - α_m * μ * rStar / (μ_m * δ_z + α_m * μ * rStar) =
        μ_m * δ_z / (μ_m * δ_z + α_m * μ * rStar) := by
      dsimp [rStar] at hD ⊢; field_simp [hD.ne']; ring
    rw [hsub]; dsimp [rStar] at hD; positivity
  · simp only [Fin.reduceFinMk, zikvEndemic_apply_four]; dsimp [rStar] at hD; positivity

/-- The repaired endemic equilibrium `zikvEndemic` lies in `zikvOmega` whenever `0 < β_z` and
`1 < R_z*`. -/
theorem zikvEndemic_mem_zikvOmega {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hΛ_m : 0 < Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∈ zikvOmega Λ μ Λ_m μ_m := by
  have hpos := zikvEndemic_pos hΛ hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar
  obtain ⟨hr_pos, _⟩ := zikvRStar_pos_and_lt_zikvRmax hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hD : 0 < μ_m * δ_z + α_m * μ * rStar := by dsimp [rStar]; positivity
  rw [mem_zikvOmega_iff]
  refine ⟨fun i ↦ (hpos i).le, ?_, ?_⟩
  · simp only [zikvEndemic_apply_zero, zikvEndemic_apply_one, zikvEndemic_apply_two, zikvRmax_def]
    have hid : Λ / μ * (1 - rStar / (Λ / μ * (δ_z / (μ_z + δ_z + μ)))) +
        μ / δ_z * rStar + rStar = Λ / μ - (μ_z / δ_z) * rStar := by
      dsimp [rStar]; field_simp [hΛ.ne', hμ.ne', hδ_z.ne', hκ.ne']; ring
    have hnn : 0 ≤ (μ_z / δ_z) * rStar := mul_nonneg (div_nonneg hμ_z hδ_z.le) hr_pos.le
    linarith
  · simp only [zikvEndemic_apply_three, zikvEndemic_apply_four]
    have hid : Λ_m / μ_m * (1 - α_m * μ * rStar / (μ_m * δ_z + α_m * μ * rStar)) +
        α_m * Λ_m * μ / (μ_m * (μ_m * δ_z + α_m * μ * rStar)) * rStar = Λ_m / μ_m := by
      dsimp [rStar] at hD ⊢; field_simp [hμ_m.ne', hD.ne']; ring
    linarith

/-- The ZIKV vector field vanishes at the repaired endemic equilibrium `zikvEndemic` when `0 < β_z`
and `1 < R_z*`. -/
theorem zikvField_zikvEndemic {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
      (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) = 0 := by
  obtain ⟨hr_pos, huniq⟩ := zikvQuad_unique_pos_root_of_one_lt_RzStar
    hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hr_root : zikvQuadA Λ β_z μ μ_z δ_z α_m * rStar ^ 2 +
      zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * rStar +
      zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0 := (huniq rStar).mpr rfl |>.2
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hD : 0 < μ_m * δ_z + α_m * μ * rStar := by dsimp [rStar]; positivity
  have heq2 : (β_m * zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 4 +
      β_z * zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 1) *
      zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 0 -
      (μ_z + δ_z + μ) * zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 1 = 0 := by
    have hid := zikv_eq2_quad_identity Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m rStar
      hΛ hμ hμ_z hδ_z hμ_m hD.ne'
    simp only [zikvEndemic_apply_zero, zikvEndemic_apply_one, zikvEndemic_apply_four]
    dsimp [rStar] at hid hr_root hD
    rw [hr_root, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (neg_ne_zero.mpr hD.ne')
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, zikvField_apply_zero, PiLp.zero_apply]
    have hsum : Λ - (μ_z + δ_z + μ) * zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 1 -
        μ * zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 0 = 0 := by
      simp only [zikvEndemic_apply_zero, zikvEndemic_apply_one, zikvRmax_def]
      field_simp [hΛ.ne', hμ.ne', hδ_z.ne', hκ.ne']; ring
    linarith [heq2]
  · simp only [Fin.mk_one, zikvField_apply_one, PiLp.zero_apply]; exact heq2
  · simp only [Fin.reduceFinMk, zikvField_apply_two, zikvEndemic_apply_one, zikvEndemic_apply_two,
      PiLp.zero_apply]
    field_simp [hδ_z.ne']; ring
  · simp only [Fin.reduceFinMk, zikvField_apply_three, zikvEndemic_apply_one,
      zikvEndemic_apply_three, PiLp.zero_apply]
    dsimp [rStar] at hD; field_simp [hδ_z.ne', hμ_m.ne', hD.ne']; ring
  · simp only [Fin.reduceFinMk, zikvField_apply_four, zikvEndemic_apply_one,
      zikvEndemic_apply_three, zikvEndemic_apply_four, PiLp.zero_apply]
    dsimp [rStar] at hD; field_simp [hδ_z.ne', hμ_m.ne', hD.ne']; ring

/-- Complete classification and uniqueness of equilibria with `0 ≤ I_z` when `0 < β_z` and
`1 < R_z*`: `zikvField ... x = 0` iff `x = zikvDFE ...` or `x = zikvEndemic ...`, and `zikvEndemic`
is the unique equilibrium with `0 < x 1`. -/
theorem zikvField_eq_zero_iff {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) (hx1 : 0 ≤ x 1) :
    (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x = 0 ↔
      x = zikvDFE Λ μ Λ_m μ_m ∨ x = zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ∧
    ((0 < x 1 ∧ zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x = 0) ↔
      x = zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  obtain ⟨hr_pos, huniq⟩ := zikvQuad_unique_pos_root_of_one_lt_RzStar
    hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hfwd : zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x = 0 →
      (x 1 = 0 → x = zikvDFE Λ μ Λ_m μ_m) ∧
      (0 < x 1 → x = zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
    intro hf
    have hf0 : Λ - (β_m * x 4 + β_z * x 1) * x 0 - μ * x 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) hf
    have hf1 : (β_m * x 4 + β_z * x 1) * x 0 - (μ_z + δ_z + μ) * x 1 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) hf
    have hf2 : δ_z * x 1 - μ * x 2 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) hf
    have hf3 : Λ_m - α_m * x 1 * x 3 - μ_m * x 3 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 3) hf
    have hf4 : α_m * x 1 * x 3 - μ_m * x 4 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 4) hf
    refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_⟩
    · rw [h0] at hf0 hf2 hf3 hf4
      have hx2 : x 2 = 0 := by nlinarith
      have hx4 : x 4 = 0 := by nlinarith
      have hx3 : x 3 = Λ_m / μ_m := by
        rw [eq_div_iff hμ_m.ne']; linear_combination -hf3
      have hx0 : x 0 = Λ / μ := by
        rw [hx4] at hf0; rw [eq_div_iff hμ.ne']; linear_combination -hf0
      ext i
      fin_cases i <;> simp [h0, hx0, hx2, hx3, hx4]
    · let r : ℝ := x 2
      have hx1_eq : x 1 = (μ / δ_z) * r := by dsimp [r]; field_simp [hδ_z.ne']; linarith
      have hr_pos' : 0 < r := by
        have : 0 < (μ / δ_z) * r := hx1_eq ▸ hpos
        exact pos_of_mul_pos_right this (div_pos hμ hδ_z).le
      have hD : 0 < μ_m * δ_z + α_m * μ * r := by dsimp [r]; positivity
      have hD' : δ_z * μ_m + α_m * μ * x 2 ≠ 0 := by dsimp [r] at hD; linarith
      have hx0_eq : x 0 = (Λ / μ) * (1 - r / zikvRmax Λ μ μ_z δ_z) := by
        rw [zikvRmax_def]
        have hsum : Λ - μ * x 0 = (μ_z + δ_z + μ) * ((μ / δ_z) * r) := by
          rw [← hx1_eq]; linarith
        field_simp [hΛ.ne', hμ.ne', hδ_z.ne', hκ.ne'] at hsum ⊢; linarith
      have hx3_eq : x 3 = (Λ_m / μ_m) * (1 - α_m * μ * r / (μ_m * δ_z + α_m * μ * r)) := by
        rw [hx1_eq] at hf3
        dsimp [r] at hD hf3 ⊢
        field_simp [hδ_z.ne', hμ_m.ne', hD.ne', hD'] at hf3 ⊢
        nlinarith
      have hx4_eq : x 4 = (α_m * Λ_m * μ / (μ_m * (μ_m * δ_z + α_m * μ * r))) * r := by
        rw [hx1_eq, hx3_eq] at hf4
        dsimp [r] at hD hf4 ⊢
        field_simp [hδ_z.ne', hμ_m.ne', hD.ne', hD'] at hf4 ⊢
        exact mul_left_cancel₀ (mul_ne_zero hδ_z.ne' hμ_m.ne') (by linear_combination -hf4)
      have hid := zikv_eq2_quad_identity Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m r
        hΛ hμ hμ_z hδ_z hμ_m hD.ne'
      rw [← hx0_eq, ← hx1_eq, ← hx4_eq, hf1, mul_zero] at hid
      have hq0 : zikvQuadA Λ β_z μ μ_z δ_z α_m * r ^ 2 +
          zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m * r +
          zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 0 :=
        (mul_eq_zero.mp hid.symm).resolve_left hr_pos'.ne'
      have hr_eq : r = zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m :=
        (huniq r).mp ⟨hr_pos', hq0⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, zikvEndemic_apply_zero, ← hr_eq, hx0_eq]
      · simp only [Fin.mk_one, zikvEndemic_apply_one, ← hr_eq, hx1_eq]
      · simp only [Fin.reduceFinMk, zikvEndemic_apply_two, ← hr_eq]; rfl
      · simp only [Fin.reduceFinMk, zikvEndemic_apply_three, ← hr_eq, hx3_eq]
      · simp only [Fin.reduceFinMk, zikvEndemic_apply_four, ← hr_eq, hx4_eq]
  have hend_eq := zikvField_zikvEndemic (β_m := β_m) (Λ_m := Λ_m)
    hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have hend_x1 : 0 < zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 1 := by
    rw [zikvEndemic_apply_one]; positivity
  refine ⟨⟨fun hf ↦ ?_, fun h ↦ ?_⟩, ⟨fun ⟨hp, hf⟩ ↦ (hfwd hf).2 hp,
      fun h ↦ ⟨h ▸ hend_x1, h ▸ hend_eq⟩⟩⟩
  · exact hx1.eq_or_lt.elim (fun h0 ↦ Or.inl ((hfwd hf).1 h0.symm))
      (fun hp ↦ Or.inr ((hfwd hf).2 hp))
  · exact h.elim (fun h0 ↦ h0 ▸ zikvField_zikvDFE hμ.ne' hμ_m.ne') (fun he ↦ he ▸ hend_eq)

/-- Strictly positive parameter counterexample (`μ_m = 2`) with `1 < R_z*` showing that the printed
tuple `zikvEndemicPrinted` in `\label{endemic-zikv}` (`Template3.tex:600, 683`) is neither an
equilibrium of `zikvField` nor a member of `zikvOmega`. -/
theorem exists_zikvEndemicPrinted_not_equilibrium :
    ∃ Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ,
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < μ ∧ 0 < μ_z ∧ 0 < δ_z ∧ 0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
        (zikvEndemicPrinted Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ≠ 0 ∧
      zikvEndemicPrinted Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∉ zikvOmega Λ μ Λ_m μ_m := by
  have hStar : (1 : ℝ) < zikvRzStar 3 4 2 1 1 1 3 1 2 := by
    rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num
  obtain ⟨hr_pos, _⟩ := zikvQuad_unique_pos_root_of_one_lt_RzStar
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hStar
  let rStar := zikvRStar 3 4 2 1 1 1 3 1 2
  have hD : 0 < 2 * 1 + 1 * 1 * rStar := by dsimp [rStar]; positivity
  refine ⟨3, 4, 2, 1, 1, 1, 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hStar, ?_, ?_⟩
  · intro hzero
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 4) hzero
    simp only [zikvField_apply_four, zikvEndemicPrinted_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h4
    change 1 * (1 / 1 * rStar) * (3 / 2 * (1 - 1 * 1 * rStar / (2 * 1 + 1 * 1 * rStar))) -
        2 * (1 * 3 * 1 / (2 * 1 + 1 * 1 * rStar) * rStar) = 0 at h4
    dsimp [rStar] at hD hr_pos h4
    field_simp [hD.ne'] at h4
    linarith
  · rw [mem_zikvOmega_iff]
    rintro ⟨_, _, hmos⟩
    simp only [zikvEndemicPrinted_def, WithLp.ofLp_toLp] at hmos
    change 3 / 2 * (1 - 1 * 1 * rStar / (2 * 1 + 1 * 1 * rStar)) +
        1 * 3 * 1 / (2 * 1 + 1 * 1 * rStar) * rStar ≤ 3 / 2 at hmos
    dsimp [rStar] at hD hr_pos hmos
    field_simp [hD.ne'] at hmos
    linarith

end Papers.arxiv_2309_12385
