module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2304_02305.AlgebraicLemmas
public import Papers.arxiv_2304_02305.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02305.ModelBasic
import Papers.arxiv_2304_02305.WavefrontTheory

/-!
# Biased-Movement Model: Inflection-Point Convection Regimes

Formalizes the parameter characterizations and wavefront existence results for convective fluxes
`f = modelF Ci Cg Di Dg` that change convexity/concavity on `[0, 1]` at the Allee threshold
`γ = modelGamma (modelRi kI lamI) lamG`.

## Main declarations

- `modelInflectionPoint`, `modelInflectionPoint_def`: inflection point `u₀ = 2/3 + q / (3 p)` of
  the cubic flux `modelF`.
- `modelF_convex_concave_unique_inflection`, `modelF_concave_convex_unique_inflection`:
  uniqueness and automatic strictness of convex-concave and concave-convex splittings on `[0, 1]`.
- `lemma_convconc_part1`, `lemma_convconc_part1_strict`, `lemma_convconc_part2`,
  `lemma_convconc_part2_strict`: characterizations `3/2 < s * d` and `s < 0` for convex-concave
  and concave-convex fluxes with interior inflection point.
- `modelInflectionPoint_eq_sd`, `modelRi_eq_of_gamma_eq_inflection`: dimensionless inflection
  equations relating `γ`, `s d`, `r_i`, and `λ_g`.
- `sInf_diffQuot_eq_zero_of_convexOn`, `sSup_diffQuot_eq_gamma_of_concaveOn`,
  `convConc_sd_gamma_bounds`, `convConc_diffQuot_gap_eq`, `prop_signinfsup1`, `theorem_convconc`,
  `exists_admissible_convconc_wavefronts`: convex-concave gap identity, sign proposition on
  `setS`, wavefront existence theorem, and concrete admissible parameter witness.
- `sInf_diffQuot_eq_gamma_of_concaveOn`, `sSup_diffQuot_eq_one_of_convexOn`,
  `concConv_sd_gamma_bounds`, `concConv_diffQuot_gap_eq`, `prop_signinfsup3`, `theorem_concconv`,
  `exists_admissible_concconv_wavefronts`: concave-convex gap identity, sign proposition on
  `setStilde`, wavefront existence theorem, and concrete admissible parameter witness.
- `convConc_intermediate_sign_counterexample`, `concConv_intermediate_sign_counterexample`,
  `H2_strict_counterexample`, `Htilde2_strict_counterexample`: counterexamples to literal
  intermediate signs in `\eqref{e:infsup2}`/`\eqref{e:infsup3-1}` and strictness in
  `\eqref{e:estH12}`/`\eqref{e:sign}`.

## Source correspondence

Formalizes Section 1 (`\eqref{e:setS}`, `\eqref{e:setStilde}`) and Section 4.2
(`\label{ssec:change-conv}`) of `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305`):
- `\label{l:convconc}`, `\eqref{e:inflection}`, `\eqref{e:rilambdag}`:
  `modelInflectionPoint`, `modelF_convex_concave_unique_inflection`,
  `modelF_concave_convex_unique_inflection`, `lemma_convconc_part1`,
  `lemma_convconc_part1_strict`, `lemma_convconc_part2`, `lemma_convconc_part2_strict`,
  `modelInflectionPoint_eq_sd`, `modelRi_eq_of_gamma_eq_inflection`.
- Section 4.2.1 (`\eqref{e:cd}`, `\eqref{e:infsup2}`, `\label{p:signinfsup1}`,
  `\label{t:convconc-e}`, `\eqref{e:formula}`):
  `sInf_diffQuot_eq_zero_of_convexOn`, `sSup_diffQuot_eq_gamma_of_concaveOn`,
  `convConc_sd_gamma_bounds`, `convConc_diffQuot_gap_eq`, `prop_signinfsup1`, `theorem_convconc`,
  `exists_admissible_convconc_wavefronts`, `convConc_intermediate_sign_counterexample`,
  `H2_strict_counterexample`.
- Section 4.2.2 (`\eqref{e:cd2}`, `\eqref{e:infsup3-1}`, `\label{l:signinfsup3}`,
  `\eqref{e:formula2.2}`, final concave-convex existence theorem):
  `sInf_diffQuot_eq_gamma_of_concaveOn`, `sSup_diffQuot_eq_one_of_convexOn`,
  `concConv_sd_gamma_bounds`, `concConv_diffQuot_gap_eq`, `prop_signinfsup3`, `theorem_concconv`,
  `exists_admissible_concconv_wavefronts`, `concConv_intermediate_sign_counterexample`,
  `Htilde2_strict_counterexample`.

## Formalization notes

- In intermediate lines of `\eqref{e:infsup2}` and `\eqref{e:infsup3-1}`, the printed sign in
  front of `C_g D_g H_1` and `C_g D_g \tilde{H}_1` is `+` instead of `-`
  (`convConc_intermediate_sign_counterexample`, `concConv_intermediate_sign_counterexample`); the
  final factored identities with `|C_g| D_g` proved in `convConc_diffQuot_gap_eq` and
  `concConv_diffQuot_gap_eq` are exact.
- In Proposition `\ref{p:signinfsup1}` (`\eqref{e:estH12}`) and Proposition `\ref{l:signinfsup3}`
  (`\eqref{e:sign}`), the bounds on `H_2` and `\tilde{H}_2` are non-strict (`≥` and `≤`,
  disproved strictly in `H2_strict_counterexample` and `Htilde2_strict_counterexample`), though
  positivity of `H_1 + sd H_2` and `\tilde{H}_1 + sd \tilde{H}_2` remains strict because the
  bounds on `H_1` and `\tilde{H}_1` are strict.
- In Theorem `\ref{t:convconc-e}` and the final concave-convex theorem, the proof uses the
  corrected prefactor `√(D_g λ_g)` from `lemma_stimaDx` rather than the misprinted `√(D_g / λ_g)`
  in Lemma `\ref{l:stimaDx}`; the main theorems remain valid as stated.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2304_02305

/-! ## Section 1: Inflection Point and Convexity/Concavity Characterizations -/

/-- Inflection point `u₀ = 2 / 3 + q / (3 p)` of the cubic convective flux `modelF Ci Cg Di Dg`. -/
def modelInflectionPoint (Ci Cg Di Dg : ℝ) : ℝ :=
  2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg)

/-- Definitional unfolding of `modelInflectionPoint`. -/
lemma modelInflectionPoint_def (Ci Cg Di Dg : ℝ) :
    modelInflectionPoint Ci Cg Di Dg = 2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg) := by
  rfl

private lemma modelF_convex_comb_sub (Ci Cg Di Dg x y a b : ℝ) (hab : a + b = 1) :
    modelF Ci Cg Di Dg (a * x + b * y) -
        (a * modelF Ci Cg Di Dg x + b * modelF Ci Cg Di Dg y) =
      a * b * (x - y) ^ 2 *
        (-(-3 * modelP Ci Cg Di Dg * (((a + 1) * x + (b + 1) * y) / 3) +
          2 * modelP Ci Cg Di Dg + modelQ Cg Dg)) := by
  rw [modelF_def, modelF_def, modelF_def, modelP_def, modelQ_def]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

private lemma ustar_mem_Ioo {A B x y a b : ℝ} (hx : x ∈ Icc A B) (hy : y ∈ Icc A B)
    (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ((a + 1) * x + (b + 1) * y) / 3 ∈ Ioo A B := by
  have hA : (a + 1) * A + (b + 1) * A = 3 * A := by linear_combination hab * A
  have hB : (a + 1) * B + (b + 1) * B = 3 * B := by linear_combination hab * B
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hlo : 3 * A < (a + 1) * x + (b + 1) * y := by
      nlinarith [hx.1, hy.1, mul_lt_mul_of_pos_left (lt_of_le_of_lt hx.1 hlt) hb1]
    have hhi : (a + 1) * x + (b + 1) * y < 3 * B := by
      nlinarith [hx.2, hy.2, mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hy.2) ha1]
    exact ⟨by linarith, by linarith⟩
  · have hlo : 3 * A < (a + 1) * x + (b + 1) * y := by
      nlinarith [hx.1, hy.1, mul_lt_mul_of_pos_left (lt_of_le_of_lt hy.1 hgt) ha1]
    have hhi : (a + 1) * x + (b + 1) * y < 3 * B := by
      nlinarith [hx.2, hy.2, mul_lt_mul_of_pos_left (lt_of_lt_of_le hgt hx.2) hb1]
    exact ⟨by linarith, by linarith⟩

private lemma affine_sign_of_midpoint_ineq {Ci Cg Di Dg A B u : ℝ} (hu : u ∈ Ioo A B)
    (hmid_ineq : ∀ ε : ℝ, 0 < ε → u - ε ∈ Icc A B → u + ε ∈ Icc A B →
      modelF Ci Cg Di Dg ((1 / 2 : ℝ) * (u - ε) + (1 / 2) * (u + ε)) ≤
        (1 / 2 : ℝ) * modelF Ci Cg Di Dg (u - ε) + (1 / 2) * modelF Ci Cg Di Dg (u + ε)) :
    0 ≤ -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
  set ε : ℝ := min (u - A) (B - u) / 2
  have h1 : 0 < u - A := sub_pos.mpr hu.1
  have h2 : 0 < B - u := sub_pos.mpr hu.2
  have hmin : 0 < min (u - A) (B - u) := lt_min h1 h2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hle1 : ε ≤ (u - A) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hle2 : ε ≤ (B - u) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hineq := hmid_ineq ε hε ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hsub := modelF_convex_comb_sub Ci Cg Di Dg (u - ε) (u + ε) (1 / 2) (1 / 2) (by norm_num)
  have hmid : ((1 / 2 + 1) * (u - ε) + (1 / 2 + 1) * (u + ε)) / 3 = u := by ring
  have hxy : u - ε - (u + ε) = -(2 * ε) := by ring
  rw [hmid, hxy] at hsub
  have hsq : 0 < (-(2 * ε)) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hfac : 0 < (1 / 2 : ℝ) * (1 / 2) * (-(2 * ε)) ^ 2 := by positivity
  nlinarith

private lemma convexOn_Icc_iff_affine_nonneg {Ci Cg Di Dg A B : ℝ} :
    ConvexOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ∀ u ∈ Ioo A B, 0 ≤ -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
  constructor
  · intro hconv u hu
    refine affine_sign_of_midpoint_ineq hu fun ε _ hx hy ↦ ?_
    simpa [smul_eq_mul] using
      hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num)
  · intro hpos
    refine ⟨convex_Icc A B, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    rcases eq_or_ne x y with rfl | hxy
    · have h1 : a * x + b * x = x := by linear_combination hab * x
      have h2 : a * modelF Ci Cg Di Dg x + b * modelF Ci Cg Di Dg x = modelF Ci Cg Di Dg x := by
        linear_combination hab * modelF Ci Cg Di Dg x
      rw [h1, h2]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simp
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simp
        · have hsub := modelF_convex_comb_sub Ci Cg Di Dg x y a b hab
          have hnonneg := hpos _ (ustar_mem_Ioo hx hy hxy ha_pos hb_pos hab)
          have hfac : 0 ≤ a * b * (x - y) ^ 2 := by positivity
          nlinarith

private lemma concaveOn_Icc_iff_affine_nonpos {Ci Cg Di Dg A B : ℝ} :
    ConcaveOn ℝ (Icc A B) (modelF Ci Cg Di Dg) ↔
      ∀ u ∈ Ioo A B, -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg ≤ 0 := by
  have heq : (-modelF Ci Cg Di Dg) = modelF (-Ci) (-Cg) Di Dg := by
    ext u; simp only [Pi.neg_apply, modelF_def]; ring
  rw [← neg_convexOn_iff, heq, convexOn_Icc_iff_affine_nonneg]
  simp only [modelP_def, modelQ_def]
  constructor <;> intro h u hu <;> linarith [h u hu]

private lemma strictConvexOn_Icc_of_affine_pos {Ci Cg Di Dg A B : ℝ}
    (hpos : ∀ u ∈ Ioo A B,
      0 < -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg) :
    StrictConvexOn ℝ (Icc A B) (modelF Ci Cg Di Dg) := by
  refine ⟨convex_Icc A B, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub := modelF_convex_comb_sub Ci Cg Di Dg x y a b hab
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hfac : 0 < a * b * (x - y) ^ 2 := by positivity
  have hlt := hpos _ (ustar_mem_Ioo hx hy hxy ha hb hab)
  nlinarith

private lemma strictConcaveOn_Icc_of_affine_neg {Ci Cg Di Dg A B : ℝ}
    (hneg : ∀ u ∈ Ioo A B,
      -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg < 0) :
    StrictConcaveOn ℝ (Icc A B) (modelF Ci Cg Di Dg) := by
  have heq : modelF Ci Cg Di Dg = fun u ↦ -modelF (-Ci) (-Cg) Di Dg u := by
    funext u; simp only [modelF_def]; ring
  rw [heq]
  refine StrictConvexOn.neg (strictConvexOn_Icc_of_affine_pos fun u hu ↦ ?_)
  have h := hneg u hu
  rw [modelP_def, modelQ_def] at h ⊢
  linarith

private lemma affine_root_of_nonneg_left_nonpos_right {p q u₀ : ℝ}
    (hu0_lo : 0 < u₀) (hu0_hi : u₀ < 1)
    (hleft : ∀ u ∈ Ioo 0 u₀, 0 ≤ -3 * p * u + 2 * p + q)
    (hright : ∀ u ∈ Ioo u₀ 1, -3 * p * u + 2 * p + q ≤ 0) :
    -3 * p * u₀ + 2 * p + q = 0 := by
  have hcont : Continuous (fun u : ℝ ↦ -3 * p * u + 2 * p + q) := by continuity
  have hge : 0 ≤ -3 * p * u₀ + 2 * p + q :=
    ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hu0_lo) hleft)
  have hle : -3 * p * u₀ + 2 * p + q ≤ 0 :=
    le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hu0_hi) hright)
  exact le_antisymm hle hge

/-- If `modelF Ci Cg Di Dg` is convex on `[0, u₀]` and concave on `[u₀, 1]` for some
`u₀ ∈ (0, 1)` under `C_g < 0` and `0 < D_g`, then `0 < p`, `u₀` equals
`modelInflectionPoint Ci Cg Di Dg`, and both convexities are strict. -/
theorem modelF_convex_concave_unique_inflection {Ci Cg Di Dg u₀ : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hu0 : u₀ ∈ Ioo 0 1)
    (hconv : ConvexOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg))
    (hconc : ConcaveOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg)) :
    0 < modelP Ci Cg Di Dg ∧
    u₀ = modelInflectionPoint Ci Cg Di Dg ∧
    StrictConvexOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg) ∧
    StrictConcaveOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg) := by
  have hq : modelQ Cg Dg < 0 := by rw [modelQ_def]; exact mul_neg_of_neg_of_pos hCg hDg
  have hleft := convexOn_Icc_iff_affine_nonneg.mp hconv
  have hright := concaveOn_Icc_iff_affine_nonpos.mp hconc
  have hroot := affine_root_of_nonneg_left_nonpos_right hu0.1 hu0.2 hleft hright
  have hp : 0 < modelP Ci Cg Di Dg := by
    rcases lt_trichotomy (modelP Ci Cg Di Dg) 0 with hp_neg | hp0 | hp_pos
    · have h1 := hleft (u₀ / 2) ⟨by linarith [hu0.1], by linarith [hu0.1]⟩
      have h2 := hright ((u₀ + 1) / 2) ⟨by linarith [hu0.2], by linarith [hu0.2]⟩
      nlinarith [hu0.1, hu0.2]
    · rw [hp0] at hroot; linarith
    · exact hp_pos
  have hu0_eq : u₀ = modelInflectionPoint Ci Cg Di Dg := by
    rw [modelInflectionPoint_def]; field_simp [hp.ne']; linarith
  refine ⟨hp, hu0_eq, strictConvexOn_Icc_of_affine_pos fun u hu ↦ ?_,
      strictConcaveOn_Icc_of_affine_neg fun u hu ↦ ?_⟩
  · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
        3 * modelP Ci Cg Di Dg * (u₀ - u) := by linarith
    rw [hdiff]; exact mul_pos (by positivity) (by linarith [hu.2])
  · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
        -(3 * modelP Ci Cg Di Dg * (u - u₀)) := by linarith
    rw [hdiff]; nlinarith [hu.1]

/-- If `modelF Ci Cg Di Dg` is concave on `[0, u₀]` and convex on `[u₀, 1]` for some
`u₀ ∈ (0, 1)` under `C_g < 0` and `0 < D_g`, then `p < 0`, `u₀` equals
`modelInflectionPoint Ci Cg Di Dg`, and both convexities are strict. -/
theorem modelF_concave_convex_unique_inflection {Ci Cg Di Dg u₀ : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hu0 : u₀ ∈ Ioo 0 1)
    (hconc : ConcaveOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg))
    (hconv : ConvexOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg)) :
    modelP Ci Cg Di Dg < 0 ∧
    u₀ = modelInflectionPoint Ci Cg Di Dg ∧
    StrictConcaveOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg) ∧
    StrictConvexOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg) := by
  have hq : modelQ Cg Dg < 0 := by rw [modelQ_def]; exact mul_neg_of_neg_of_pos hCg hDg
  have hleft := concaveOn_Icc_iff_affine_nonpos.mp hconc
  have hright := convexOn_Icc_iff_affine_nonneg.mp hconv
  have hroot : -3 * modelP Ci Cg Di Dg * u₀ + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg = 0 := by
    have h0 := affine_root_of_nonneg_left_nonpos_right hu0.1 hu0.2
      (p := -modelP Ci Cg Di Dg) (q := -modelQ Cg Dg)
      (fun u hu ↦ by linarith [hleft u hu]) (fun u hu ↦ by linarith [hright u hu])
    linarith
  have hp : modelP Ci Cg Di Dg < 0 := by
    rcases lt_trichotomy (modelP Ci Cg Di Dg) 0 with hp_neg | hp0 | hp_pos
    · exact hp_neg
    · rw [hp0] at hroot; linarith
    · have h1 := hleft (u₀ / 2) ⟨by linarith [hu0.1], by linarith [hu0.1]⟩
      have h2 := hright ((u₀ + 1) / 2) ⟨by linarith [hu0.2], by linarith [hu0.2]⟩
      nlinarith [hu0.1, hu0.2]
  have hu0_eq : u₀ = modelInflectionPoint Ci Cg Di Dg := by
    rw [modelInflectionPoint_def]; field_simp [hp.ne]; linarith
  refine ⟨hp, hu0_eq, strictConcaveOn_Icc_of_affine_neg fun u hu ↦ ?_,
      strictConvexOn_Icc_of_affine_pos fun u hu ↦ ?_⟩
  · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
        3 * (-modelP Ci Cg Di Dg) * (u - u₀) := by linarith
    rw [hdiff]; nlinarith [hu.2]
  · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
        3 * (-modelP Ci Cg Di Dg) * (u - u₀) := by linarith
    rw [hdiff]; nlinarith [hu.1]

private lemma modelP_eq_of_s_d {Ci Cg Di Dg : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg) :
    modelP Ci Cg Di Dg = |Cg| * Dg * (modelS Ci Cg * modelRatioD Di Dg - 1) := by
  rw [modelP_def, modelS_def, modelRatioD_def, abs_of_neg hCg]; field_simp [hCg.ne, hDg.ne']; ring

private lemma modelQ_eq_neg_abs {Cg Dg : ℝ} (hCg : Cg < 0) :
    modelQ Cg Dg = -(|Cg| * Dg) := by
  rw [modelQ_def, abs_of_neg hCg]; ring

private lemma modelCi_mul_Di_eq_abs_sd {Ci Cg Di Dg : ℝ} (hCg : Cg < 0) (hDg : 0 < Dg) :
    Ci * Di = (modelS Ci Cg * modelRatioD Di Dg) * |Cg| * Dg := by
  rw [modelS_def, modelRatioD_def]; field_simp [hCg.ne, hDg.ne']

/-- Convex-concave inflection characterization: under `C_g < 0` and `4 D_g < D_i` (`D_g > 0`),
`modelF Ci Cg Di Dg` has an interior inflection point `u₀ ∈ (0, 1)` where it is first convex and
then concave if and only if `3 / 2 < s * d`. -/
theorem lemma_convconc_part1 {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (_hDi : 4 * Dg < Di) :
    (∃ u₀ ∈ Ioo 0 1,
      ConvexOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg) ∧
      ConcaveOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg)) ↔
    3 / 2 < modelS Ci Cg * modelRatioD Di Dg := by
  have habs : 0 < |Cg| * Dg := mul_pos (abs_pos.mpr hCg.ne) hDg
  have hp_eq := modelP_eq_of_s_d (Ci := Ci) (Di := Di) hCg hDg
  have hq_eq := modelQ_eq_neg_abs hCg (Dg := Dg)
  constructor
  · rintro ⟨u₀, hu0, hconv, hconc⟩
    obtain ⟨hp, rfl, _, _⟩ := modelF_convex_concave_unique_inflection hCg hDg hu0 hconv hconc
    have hinf_pos : 0 < modelInflectionPoint Ci Cg Di Dg := hu0.1
    rw [modelInflectionPoint_def] at hinf_pos
    have hsum : 0 < 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
      have hmul := mul_pos hinf_pos (by linarith : 0 < 3 * modelP Ci Cg Di Dg)
      have heq : (2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg)) *
          (3 * modelP Ci Cg Di Dg) = 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
        field_simp [hp.ne']
      linarith
    rw [hp_eq, hq_eq] at hsum; nlinarith
  · intro hsd
    have hp : 0 < modelP Ci Cg Di Dg := by rw [hp_eq]; nlinarith
    have hq : modelQ Cg Dg < 0 := by rw [hq_eq]; linarith
    have h2pq : 0 < 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by rw [hp_eq, hq_eq]; nlinarith
    have h3p : 0 < 3 * modelP Ci Cg Di Dg := by linarith
    set u₀ : ℝ := modelInflectionPoint Ci Cg Di Dg
    have hu0 : u₀ ∈ Ioo 0 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [u₀]; rw [modelInflectionPoint_def]
        have hsum : 2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg) =
            (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) / (3 * modelP Ci Cg Di Dg) := by
          field_simp [hp.ne']
        rw [hsum]; exact div_pos h2pq h3p
      · dsimp only [u₀]; rw [modelInflectionPoint_def]
        linarith [div_neg_of_neg_of_pos hq h3p]
    have hroot : -3 * modelP Ci Cg Di Dg * u₀ + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg = 0 := by
      dsimp only [u₀]; rw [modelInflectionPoint_def]; field_simp [hp.ne']; ring
    refine ⟨u₀, hu0, convexOn_Icc_iff_affine_nonneg.mpr fun u hu ↦ ?_,
        concaveOn_Icc_iff_affine_nonpos.mpr fun u hu ↦ ?_⟩
    · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
          3 * modelP Ci Cg Di Dg * (u₀ - u) := by linarith
      rw [hdiff]; nlinarith [hu.2]
    · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
          -(3 * modelP Ci Cg Di Dg * (u - u₀)) := by linarith
      rw [hdiff]; nlinarith [hu.1]

/-- Strict fixed-inflection version of the convex-concave characterization: under `C_g < 0` and
`4 D_g < D_i`, `modelInflectionPoint Ci Cg Di Dg ∈ (0, 1)` with strict convexity on `[0, u₀]`
and strict concavity on `[u₀, 1]` holds if and only if `3 / 2 < s * d`. -/
theorem lemma_convconc_part1_strict {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) :
    (modelInflectionPoint Ci Cg Di Dg ∈ Ioo 0 1 ∧
      StrictConvexOn ℝ (Icc 0 (modelInflectionPoint Ci Cg Di Dg)) (modelF Ci Cg Di Dg) ∧
      StrictConcaveOn ℝ (Icc (modelInflectionPoint Ci Cg Di Dg) 1) (modelF Ci Cg Di Dg)) ↔
    3 / 2 < modelS Ci Cg * modelRatioD Di Dg := by
  constructor
  · rintro ⟨hu0, hsc, hsk⟩
    exact (lemma_convconc_part1 hCg hDg hDi).mp
      ⟨modelInflectionPoint Ci Cg Di Dg, hu0, hsc.convexOn, hsk.concaveOn⟩
  · intro hsd
    obtain ⟨u₀, hu0, hconv, hconc⟩ := (lemma_convconc_part1 hCg hDg hDi).mpr hsd
    obtain ⟨_, rfl, hsc, hsk⟩ := modelF_convex_concave_unique_inflection hCg hDg hu0 hconv hconc
    exact ⟨hu0, hsc, hsk⟩

/-- Concave-convex inflection characterization: under `C_g < 0` and `4 D_g < D_i` (`D_g > 0`),
`modelF Ci Cg Di Dg` has an interior inflection point `u₀ ∈ (0, 1)` where it is first concave and
then convex if and only if `s < 0`. -/
theorem lemma_convconc_part2 {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) :
    (∃ u₀ ∈ Ioo 0 1,
      ConcaveOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg) ∧
      ConvexOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg)) ↔
    modelS Ci Cg < 0 := by
  have habs : 0 < |Cg| * Dg := mul_pos (abs_pos.mpr hCg.ne) hDg
  have hd_pos : 0 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact div_pos (by linarith) hDg
  have hp_eq := modelP_eq_of_s_d (Ci := Ci) (Di := Di) hCg hDg
  have hq_eq := modelQ_eq_neg_abs hCg (Dg := Dg)
  constructor
  · rintro ⟨u₀, hu0, hconc, hconv⟩
    obtain ⟨hp, rfl, _, _⟩ := modelF_concave_convex_unique_inflection hCg hDg hu0 hconc hconv
    have hinf_lt : modelInflectionPoint Ci Cg Di Dg < 1 := hu0.2
    rw [modelInflectionPoint_def] at hinf_lt
    have h3p : 3 * modelP Ci Cg Di Dg < 0 := by linarith
    have hmul := mul_lt_mul_of_neg_right (show modelQ Cg Dg / (3 * modelP Ci Cg Di Dg) < 1 / 3 by
      linarith) h3p
    have heq : modelQ Cg Dg / (3 * modelP Ci Cg Di Dg) * (3 * modelP Ci Cg Di Dg) =
        modelQ Cg Dg := by field_simp [hp.ne]
    have hp_lt_q : modelP Ci Cg Di Dg < modelQ Cg Dg := by linarith
    rw [hp_eq, hq_eq] at hp_lt_q
    have hsd_neg : modelS Ci Cg * modelRatioD Di Dg < 0 := by nlinarith
    rcases mul_neg_iff.mp hsd_neg with ⟨_, hd⟩ | ⟨hs, _⟩
    · exact False.elim (not_lt.mpr hd_pos.le hd)
    · exact hs
  · intro hs
    have hsd_neg : modelS Ci Cg * modelRatioD Di Dg < 0 := mul_neg_of_neg_of_pos hs hd_pos
    have hp : modelP Ci Cg Di Dg < 0 := by rw [hp_eq]; nlinarith
    have hq : modelQ Cg Dg < 0 := by rw [hq_eq]; linarith
    have hp_lt_q : modelP Ci Cg Di Dg < modelQ Cg Dg := by rw [hp_eq, hq_eq]; nlinarith
    have h3p : 3 * modelP Ci Cg Di Dg < 0 := by linarith
    set u₀ : ℝ := modelInflectionPoint Ci Cg Di Dg
    have hu0 : u₀ ∈ Ioo 0 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [u₀]; rw [modelInflectionPoint_def]
        linarith [div_pos_of_neg_of_neg hq h3p]
      · dsimp only [u₀]; rw [modelInflectionPoint_def]
        have hdiff : 1 - (2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg)) =
            (modelP Ci Cg Di Dg - modelQ Cg Dg) / (3 * modelP Ci Cg Di Dg) := by
          field_simp [hp.ne]; ring
        have hpos : 0 < (modelP Ci Cg Di Dg - modelQ Cg Dg) / (3 * modelP Ci Cg Di Dg) :=
          div_pos_of_neg_of_neg (by linarith) h3p
        linarith
    have hroot : -3 * modelP Ci Cg Di Dg * u₀ + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg = 0 := by
      dsimp only [u₀]; rw [modelInflectionPoint_def]; field_simp [hp.ne]; ring
    refine ⟨u₀, hu0, concaveOn_Icc_iff_affine_nonpos.mpr fun u hu ↦ ?_,
        convexOn_Icc_iff_affine_nonneg.mpr fun u hu ↦ ?_⟩
    · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
          3 * (-modelP Ci Cg Di Dg) * (u - u₀) := by linarith
      rw [hdiff]; nlinarith [hu.2]
    · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
          3 * (-modelP Ci Cg Di Dg) * (u - u₀) := by linarith
      rw [hdiff]; nlinarith [hu.1]

/-- Strict fixed-inflection version of the concave-convex characterization: under `C_g < 0` and
`4 D_g < D_i`, `modelInflectionPoint Ci Cg Di Dg ∈ (0, 1)` with strict concavity on `[0, u₀]`
and strict convexity on `[u₀, 1]` holds if and only if `s < 0`. -/
theorem lemma_convconc_part2_strict {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hDi : 4 * Dg < Di) :
    (modelInflectionPoint Ci Cg Di Dg ∈ Ioo 0 1 ∧
      StrictConcaveOn ℝ (Icc 0 (modelInflectionPoint Ci Cg Di Dg)) (modelF Ci Cg Di Dg) ∧
      StrictConvexOn ℝ (Icc (modelInflectionPoint Ci Cg Di Dg) 1) (modelF Ci Cg Di Dg)) ↔
    modelS Ci Cg < 0 := by
  constructor
  · rintro ⟨hu0, hsk, hsc⟩
    exact (lemma_convconc_part2 hCg hDg hDi).mp
      ⟨modelInflectionPoint Ci Cg Di Dg, hu0, hsk.concaveOn, hsc.convexOn⟩
  · intro hs
    obtain ⟨u₀, hu0, hconc, hconv⟩ := (lemma_convconc_part2 hCg hDg hDi).mpr hs
    obtain ⟨_, rfl, hsk, hsc⟩ := modelF_concave_convex_unique_inflection hCg hDg hu0 hconc hconv
    exact ⟨hu0, hsk, hsc⟩

/-- Dimensionless inflection-point identity: under `C_g < 0`, `0 < D_g`, and `s d ≠ 1`,
`modelInflectionPoint Ci Cg Di Dg = (3 - 2 s d) / (3 (1 - s d))`. -/
theorem modelInflectionPoint_eq_sd {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hsd : modelS Ci Cg * modelRatioD Di Dg ≠ 1) :
    modelInflectionPoint Ci Cg Di Dg =
      (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
        (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) := by
  rw [modelInflectionPoint_def, modelQ_def, modelP_def, add_comm (Ci * Di) (Cg * Dg)]
  have hsd_eq : Ci * Di = (modelS Ci Cg * modelRatioD Di Dg) * (-Cg) * Dg := by
    rw [modelS_def, modelRatioD_def, abs_of_neg hCg]; field_simp [hCg.ne, hDg.ne']
  exact inflection_gamma_eq_iff hCg hDg hsd_eq hsd

/-- Decay-rate relation `r_i = (2 - 3 / (s d)) λ_g` when `γ = modelInflectionPoint Ci Cg Di Dg`
under `C_g < 0`, `0 < D_g`, `r_i + λ_g ≠ 0`, `s d ≠ 0`, and `s d ≠ 1`. -/
theorem modelRi_eq_of_gamma_eq_inflection {Ci Cg Di Dg rI lamG : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (hsum : rI + lamG ≠ 0)
    (hsd0 : modelS Ci Cg * modelRatioD Di Dg ≠ 0)
    (hsd1 : modelS Ci Cg * modelRatioD Di Dg ≠ 1)
    (hγ : modelGamma rI lamG = modelInflectionPoint Ci Cg Di Dg) :
    rI = (2 - 3 / (modelS Ci Cg * modelRatioD Di Dg)) * lamG := by
  rw [modelInflectionPoint_eq_sd hCg hDg hsd1, modelGamma_def] at hγ
  exact inflection_rI_eq hsum hsd0 hsd1 hγ

/-! ## Section 2: Difference-Quotient Extrema on Convex and Concave Subintervals -/

private lemma deriv_le_slope_of_convexOn {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hconv : ConvexOn ℝ (Icc a b) f)
    (hx : x ∈ Ioo a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    deriv f x ≤ (f y - f x) / (y - x) := by
  have hd : HasDerivAt f (deriv f x) x :=
    ((hf.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono x fun u hu ↦ ne_of_gt hu)
  refine le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hxy) fun u hu ↦ ?_)
  rw [slope_def_field]
  have hu_mem : u ∈ Icc a b := ⟨le_of_lt (hx.1.trans hu.1), (hu.2.le).trans hy.2⟩
  exact hconv.secant_mono (Ioo_subset_Icc_self hx) hu_mem hy (ne_of_gt hu.1) (ne_of_gt hxy) hu.2.le

private lemma slope_le_deriv_of_convexOn {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hconv : ConvexOn ℝ (Icc a b) f)
    (hx : x ∈ Icc a b) (hy : y ∈ Ioo a b) (hxy : x < y) :
    (f y - f x) / (y - x) ≤ deriv f y := by
  have hd : HasDerivAt f (deriv f y) y :=
    ((hf.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
  have htend : Tendsto (slope f y) (𝓝[<] y) (𝓝 (deriv f y)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono y fun u hu ↦ ne_of_lt hu)
  refine ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hxy) fun u hu ↦ ?_)
  rw [slope_def_field]
  have hu_mem : u ∈ Icc a b := ⟨hx.1.trans hu.1.le, (hu.2.trans hy.2).le⟩
  have hsec := hconv.secant_mono (Ioo_subset_Icc_self hy) hx hu_mem
    (ne_of_lt hxy) (ne_of_lt hu.2) hu.1.le
  have h1 : (f x - f y) / (x - y) = (f y - f x) / (y - x) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  linarith

/-- If `f` is `C¹` on `[0, 1]`, convex on `[0, γ]`, and `f 0 = 0`, then for `0 < α < γ ≤ 1`
the infimum of `δ(f, α)` on `[0, γ]` is attained at `0` and equals `f α / α`. -/
theorem sInf_diffQuot_eq_zero_of_convexOn {α γ : ℝ} {f : ℝ → ℝ}
    (h0α : 0 < α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconv : ConvexOn ℝ (Icc 0 γ) f) (hf0 : f 0 = 0) :
    sInf (diffQuot f α '' Icc 0 γ) = f α / α := by
  have hf' : ContDiffOn ℝ 1 f (Icc 0 γ) := hf.mono (Icc_subset_Icc_right hγ1)
  have hne : (diffQuot f α '' Icc 0 γ).Nonempty := ⟨diffQuot f α 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩
  have h0eq : diffQuot f α 0 = f α / α := by
    rw [diffQuot_of_ne f (ne_comm.mp h0α.ne'), hf0, zero_sub, zero_sub, neg_div_neg_eq]
  have hle : ∀ φ ∈ Icc 0 γ, diffQuot f α 0 ≤ diffQuot f α φ := by
    intro φ hφ
    by_cases hφ0 : φ = 0
    · subst hφ0; exact le_rfl
    · have h0φ : 0 < φ := lt_of_le_of_ne hφ.1 (Ne.symm hφ0)
      by_cases hφα : φ = α
      · subst hφα
        rw [diffQuot_self, h0eq]
        have h := slope_le_deriv_of_convexOn hf' hconv ⟨le_rfl, by linarith⟩ ⟨h0α, hαγ⟩ h0α
        rwa [hf0, sub_zero, sub_zero] at h
      · rw [diffQuot_of_ne f hφα, h0eq]
        have h := hconv.secant_mono ⟨h0α.le, hαγ.le⟩ ⟨le_rfl, by linarith⟩ hφ
          (ne_of_lt h0α) hφα h0φ.le
        have hid : (f 0 - f α) / (0 - α) = f α / α := by
          rw [hf0, zero_sub, zero_sub, neg_div_neg_eq]
        linarith
  refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨φ, hφ, rfl⟩; exact h0eq ▸ hle φ hφ))
  rw [← h0eq]
  exact csInf_le ⟨diffQuot f α 0, by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ⟩
    ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩

/-- If `f` is `C¹` on `[0, 1]` and convex on `[γ, 1]`, then for `0 ≤ γ < β < 1`
the supremum of `δ(f, β)` on `[γ, 1]` is attained at `1` and equals `(f 1 - f β) / (1 - β)`. -/
theorem sSup_diffQuot_eq_one_of_convexOn {γ β : ℝ} {f : ℝ → ℝ}
    (h0γ : 0 ≤ γ) (hγβ : γ < β) (hβ1 : β < 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconv : ConvexOn ℝ (Icc γ 1) f) :
    sSup (diffQuot f β '' Icc γ 1) = (f 1 - f β) / (1 - β) := by
  have hf' : ContDiffOn ℝ 1 f (Icc γ 1) := hf.mono (Icc_subset_Icc_left h0γ)
  have hne : (diffQuot f β '' Icc γ 1).Nonempty := ⟨diffQuot f β 1, 1, ⟨by linarith, le_rfl⟩, rfl⟩
  have h1eq : diffQuot f β 1 = (f 1 - f β) / (1 - β) := diffQuot_of_ne f (ne_of_gt hβ1)
  have hle : ∀ φ ∈ Icc γ 1, diffQuot f β φ ≤ diffQuot f β 1 := by
    intro φ hφ
    by_cases hφ1 : φ = 1
    · subst hφ1; exact le_rfl
    · have hφ1_lt : φ < 1 := lt_of_le_of_ne hφ.2 hφ1
      by_cases hφβ : φ = β
      · subst hφβ
        rw [diffQuot_self, h1eq]
        exact deriv_le_slope_of_convexOn hf' hconv ⟨hγβ, hβ1⟩ ⟨by linarith, le_rfl⟩ hβ1
      · rw [diffQuot_of_ne f hφβ, h1eq]
        exact hconv.secant_mono ⟨hγβ.le, hβ1.le⟩ hφ ⟨by linarith, le_rfl⟩ hφβ (ne_of_gt hβ1)
          hφ1_lt.le
  refine le_antisymm (csSup_le hne (by rintro _ ⟨φ, hφ, rfl⟩; exact h1eq ▸ hle φ hφ)) ?_
  rw [← h1eq]
  exact le_csSup ⟨diffQuot f β 1, by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ⟩
    ⟨1, ⟨by linarith, le_rfl⟩, rfl⟩

/-- If `f` is `C¹` on `[0, 1]` and concave on `[γ, 1]`, then for `0 ≤ γ < β < 1`
the supremum of `δ(f, β)` on `[γ, 1]` is attained at `γ` and equals `(f γ - f β) / (γ - β)`. -/
theorem sSup_diffQuot_eq_gamma_of_concaveOn {γ β : ℝ} {f : ℝ → ℝ}
    (h0γ : 0 ≤ γ) (hγβ : γ < β) (hβ1 : β < 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc γ 1) f) :
    sSup (diffQuot f β '' Icc γ 1) = (f γ - f β) / (γ - β) := by
  have hf' : ContDiffOn ℝ 1 f (Icc γ 1) := hf.mono (Icc_subset_Icc_left h0γ)
  have hne : (diffQuot f β '' Icc γ 1).Nonempty := ⟨diffQuot f β γ, γ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hγeq : diffQuot f β γ = (f γ - f β) / (γ - β) := diffQuot_of_ne f (ne_of_lt hγβ)
  have hle : ∀ φ ∈ Icc γ 1, diffQuot f β φ ≤ diffQuot f β γ := by
    intro φ hφ
    by_cases hφγ : φ = γ
    · subst hφγ; exact le_rfl
    · have hγφ : γ < φ := lt_of_le_of_ne hφ.1 (Ne.symm hφγ)
      by_cases hφβ : φ = β
      · rw [hφβ, diffQuot_self, hγeq]
        have h1 := slope_le_deriv_of_convexOn hf'.neg hconc.neg ⟨le_rfl, by linarith⟩
          ⟨hγβ, hβ1⟩ hγβ
        have hneg : deriv (fun t ↦ -f t) β = -deriv f β := by
          change deriv (-f) β = -deriv f β; exact deriv.neg
        have hid : (-f β - -f γ) / (β - γ) = (f γ - f β) / (β - γ) := by ring
        rw [hneg, hid] at h1
        have hflip : (f γ - f β) / (γ - β) = -((f γ - f β) / (β - γ)) := by
          rw [← div_neg, neg_sub]
        linarith
      · rw [diffQuot_of_ne f hφβ, hγeq]
        have h := hconc.neg.secant_mono ⟨hγβ.le, hβ1.le⟩ ⟨le_rfl, by linarith⟩ hφ
          (ne_of_lt hγβ) hφβ hγφ.le
        simp only [Pi.neg_apply] at h
        have hid1 : (-f γ - -f β) / (γ - β) = -((f γ - f β) / (γ - β)) := by ring
        have hid2 : (-f φ - -f β) / (φ - β) = -((f φ - f β) / (φ - β)) := by ring
        linarith
  refine le_antisymm (csSup_le hne (by rintro _ ⟨φ, hφ, rfl⟩; exact hγeq ▸ hle φ hφ)) ?_
  rw [← hγeq]
  exact le_csSup ⟨diffQuot f β γ, by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ⟩
    ⟨γ, ⟨le_rfl, by linarith⟩, rfl⟩

/-- If `f` is `C¹` on `[0, 1]` and concave on `[0, γ]`, then for `0 < α < γ ≤ 1`
the infimum of `δ(f, α)` on `[0, γ]` is attained at `γ` and equals `(f γ - f α) / (γ - α)`. -/
theorem sInf_diffQuot_eq_gamma_of_concaveOn {α γ : ℝ} {f : ℝ → ℝ}
    (h0α : 0 < α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hconc : ConcaveOn ℝ (Icc 0 γ) f) :
    sInf (diffQuot f α '' Icc 0 γ) = (f γ - f α) / (γ - α) := by
  have hf' : ContDiffOn ℝ 1 f (Icc 0 γ) := hf.mono (Icc_subset_Icc_right hγ1)
  have hne : (diffQuot f α '' Icc 0 γ).Nonempty := ⟨diffQuot f α γ, γ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hγeq : diffQuot f α γ = (f γ - f α) / (γ - α) := diffQuot_of_ne f (ne_of_gt hαγ)
  have hle : ∀ φ ∈ Icc 0 γ, diffQuot f α γ ≤ diffQuot f α φ := by
    intro φ hφ
    by_cases hφγ : φ = γ
    · subst hφγ; exact le_rfl
    · have hφγ_lt : φ < γ := lt_of_le_of_ne hφ.2 hφγ
      by_cases hφα : φ = α
      · rw [hφα, diffQuot_self, hγeq]
        have h1 := deriv_le_slope_of_convexOn hf'.neg hconc.neg ⟨h0α, hαγ⟩
          ⟨by linarith, le_rfl⟩ hαγ
        have hneg : deriv (fun t ↦ -f t) α = -deriv f α := by
          change deriv (-f) α = -deriv f α; exact deriv.neg
        have hid : (-f γ - -f α) / (γ - α) = -((f γ - f α) / (γ - α)) := by ring
        rw [hneg, hid] at h1
        linarith
      · rw [diffQuot_of_ne f hφα, hγeq]
        have h := hconc.neg.secant_mono ⟨h0α.le, hαγ.le⟩ hφ ⟨by linarith, le_rfl⟩ hφα
          (ne_of_gt hαγ) hφγ_lt.le
        simp only [Pi.neg_apply] at h
        have hid1 : (-f φ - -f α) / (φ - α) = -((f φ - f α) / (φ - α)) := by ring
        have hid2 : (-f γ - -f α) / (γ - α) = -((f γ - f α) / (γ - α)) := by ring
        linarith
  refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨φ, hφ, rfl⟩; exact hγeq ▸ hle φ hφ))
  rw [← hγeq]
  exact csInf_le ⟨diffQuot f α γ, by rintro _ ⟨φ, hφ, rfl⟩; exact hle φ hφ⟩
    ⟨γ, ⟨by linarith, le_rfl⟩, rfl⟩

/-! ## Section 3: Convex-Concave Case -/

/-- Under admissibility and convex-concave splitting at `γ = modelGamma (modelRi kI lamI) lamG`,
we have `γ = modelInflectionPoint Ci Cg Di Dg`, `1 + 1 / ω < s * d`, and `γ ∈ (1/3, 2/3)`. -/
theorem convConc_sd_gamma_bounds {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconv : ConvexOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg))
    (hconc : ConcaveOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg)) :
    let γ := modelGamma (modelRi kI lamI) lamG
    γ = modelInflectionPoint Ci Cg Di Dg ∧
    1 + 1 / modelOmega Di Dg < modelS Ci Cg * modelRatioD Di Dg ∧
    γ ∈ Ioo (1 / 3) (2 / 3) := by
  dsimp only
  have hfb := isForwardBackwardBistable_iff.mp hadm.isForwardBackwardBistable
  have h0γ : 0 < modelGamma (modelRi kI lamI) lamG := hfb.1.trans hfb.2.1
  have hγ1 : modelGamma (modelRi kI lamI) lamG < 1 := hfb.2.2.1.trans hfb.2.2.2.1
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, _, hlamG, hγ_lo, hγ_hi⟩
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  obtain ⟨_, hγ_eq, _, _⟩ :=
    modelF_convex_concave_unique_inflection hCg hDg ⟨h0γ, hγ1⟩ hconv hconc
  have hsd_gt : 3 / 2 < modelS Ci Cg * modelRatioD Di Dg :=
    (lemma_convconc_part1 hCg hDg hDi).mp
      ⟨modelGamma (modelRi kI lamI) lamG, ⟨h0γ, hγ1⟩, hconv, hconc⟩
  have hγ_sd : modelGamma (modelRi kI lamI) lamG =
      (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
        (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) := by
    rw [hγ_eq, modelInflectionPoint_eq_sd hCg hDg (by linarith)]
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  rw [modelAlpha_def, modelBeta_def] at hγ_mem
  have hγ_mem' :
      (2 - modelOmega Di Dg) / 3 <
          (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
            (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) ∧
        (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
            (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) <
          (2 + modelOmega Di Dg) / 3 := by
    rw [← hγ_sd]; exact ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
  have hbounds := inflection_convConc_bounds hω0 hω1 hsd_gt
  have hsd_ω : 1 + 1 / modelOmega Di Dg < modelS Ci Cg * modelRatioD Di Dg := hbounds.1.mp hγ_mem'
  have hγ_thirds := hbounds.2 hsd_ω
  rw [← hγ_sd] at hγ_thirds
  exact ⟨hγ_eq, hsd_ω, hγ_thirds⟩

/-- Difference-quotient gap identity in the convex-concave case:
`inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β) = |C_g| D_g (H₁(ω, γ) + s d H₂(ω, γ))`. -/
theorem convConc_diffQuot_gap_eq {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconv : ConvexOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg))
    (hconc : ConcaveOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg)) :
    let f := modelF Ci Cg Di Dg
    let α := modelAlpha Di Dg
    let β := modelBeta Di Dg
    let γ := modelGamma (modelRi kI lamI) lamG
    sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1) =
      |Cg| * Dg *
        (H1 (modelOmega Di Dg) γ + modelS Ci Cg * modelRatioD Di Dg * H2 (modelOmega Di Dg) γ) := by
  dsimp only
  have hfb := isForwardBackwardBistable_iff.mp hadm.isForwardBackwardBistable
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _, _, _, _, _, _⟩
  have h0α : 0 < modelAlpha Di Dg := hfb.1
  have hαγ : modelAlpha Di Dg < modelGamma (modelRi kI lamI) lamG := hfb.2.1
  have hγβ : modelGamma (modelRi kI lamI) lamG < modelBeta Di Dg := hfb.2.2.1
  have hβ1 : modelBeta Di Dg < 1 := hfb.2.2.2.1
  have hf_cd : ContDiffOn ℝ 1 (modelF Ci Cg Di Dg) (Icc 0 1) := hfb.2.2.2.2.1
  have hf0 : modelF Ci Cg Di Dg 0 = 0 := by rw [modelF_def]; ring
  rw [sInf_diffQuot_eq_zero_of_convexOn h0α hαγ (hγβ.trans hβ1).le hf_cd hconv hf0,
    sSup_diffQuot_eq_gamma_of_concaveOn (h0α.trans hαγ).le hγβ hβ1 hf_cd hconc]
  have hα_val : modelF Ci Cg Di Dg (modelAlpha Di Dg) / modelAlpha Di Dg =
      -(modelP Ci Cg Di Dg + modelQ Cg Dg) +
        (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) * modelAlpha Di Dg -
        modelP Ci Cg Di Dg * modelAlpha Di Dg ^ 2 := by
    have h1 := diffQuot_modelF_eq Ci Cg Di Dg (modelAlpha Di Dg) 0
    rw [diffQuot_of_ne _ (ne_comm.mp h0α.ne'), hf0, zero_sub, zero_sub, neg_div_neg_eq] at h1
    linarith
  have hγβ_val : (modelF Ci Cg Di Dg (modelGamma (modelRi kI lamI) lamG) -
        modelF Ci Cg Di Dg (modelBeta Di Dg)) /
        (modelGamma (modelRi kI lamI) lamG - modelBeta Di Dg) =
      -(modelP Ci Cg Di Dg + modelQ Cg Dg) +
        (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) *
          (modelBeta Di Dg + modelGamma (modelRi kI lamI) lamG) -
        modelP Ci Cg Di Dg *
          (modelBeta Di Dg ^ 2 + modelBeta Di Dg * modelGamma (modelRi kI lamI) lamG +
            modelGamma (modelRi kI lamI) lamG ^ 2) := by
    rw [← diffQuot_of_ne (modelF Ci Cg Di Dg) (ne_of_lt hγβ), diffQuot_modelF_eq]
  rw [hα_val, hγβ_val, modelAlpha_def, modelBeta_def, modelP_def, modelQ_def]
  have hfac := convConc_lhs_eq hCg (modelCi_mul_Di_eq_abs_sd (Ci := Ci) (Di := Di) hCg hDg)
    (ω := modelOmega Di Dg) (γ := modelGamma (modelRi kI lamI) lamG)
  dsimp only at hfac
  convert hfac using 2 <;> ring

/-- Sign proposition for the convex-concave case: on `setS`, `H₁(ω, γ) + s d H₂(ω, γ) > 0`
at `γ = (3 - 2 s d) / (3 (1 - s d))`, and in the model
`inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β) > 0`. -/
theorem prop_signinfsup1 :
    (∀ ω sd : ℝ, (ω, sd) ∈ setS →
      let γ := (3 - 2 * sd) / (3 * (1 - sd))
      0 < H1 ω γ + sd * H2 ω γ) ∧
    (∀ {Ci Cg Di Dg lamI lamG kI kG : ℝ},
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG →
      ConvexOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) →
      ConcaveOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) →
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setS →
      0 < sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
            Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
          sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
            Icc (modelGamma (modelRi kI lamI) lamG) 1)) := by
  constructor
  · intro ω sd hmem
    dsimp only
    rcases mem_setS_def.mp hmem with ⟨hω0, hω1, hsd_lo, hsd_hi⟩
    have h1ω : 1 < 1 / ω := (one_lt_div hω0).mpr hω1
    have hγ := (inflection_convConc_bounds hω0 hω1 (by linarith)).2 hsd_lo
    exact H1_add_mul_H2_pos hmem hγ.1 hγ.2
  · intro Ci Cg Di Dg lamI lamG kI kG hadm hconv hconc hmem
    have hbounds := convConc_sd_gamma_bounds hadm hconv hconc
    rw [convConc_diffQuot_gap_eq hadm hconv hconc]
    rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _, _, _, _, _, _⟩
    exact mul_pos (mul_pos (abs_pos.mpr hCg.ne) hDg)
      (H1_add_mul_H2_pos hmem hbounds.2.2.1 hbounds.2.2.2)

private lemma sqrt_Dg_lamG_mul_modelEg {Cg Dg lamG : ℝ} (hDg : 0 < Dg) (hlamG : 0 < lamG) :
    Real.sqrt (Dg * lamG) * modelEg Cg Dg lamG = |Cg| * Dg := by
  rw [modelEg_def, mul_left_comm, ← Real.sqrt_mul (mul_pos hDg hlamG).le]
  have hid : Dg * lamG * (Dg / lamG) = Dg ^ 2 := by field_simp [hlamG.ne']
  rw [hid, Real.sqrt_sq hDg.le]

/-- Convex-concave wavefront existence theorem: when `f` is convex on `[0, γ]` and concave on
`[γ, 1]`, `(ω, s d) ∈ setS`, and `√(d - 1) / (H₁(ω, γ) + s d H₂(ω, γ)) < E_g / 4`, the
biased-movement model admits decreasing wavefront solutions. -/
theorem theorem_convconc {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconv : ConvexOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg))
    (hconc : ConcaveOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg))
    (hmem : (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setS)
    (hformula :
      Real.sqrt (modelRatioD Di Dg - 1) /
          (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) <
        modelEg Cg Dg lamG / 4) :
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty := by
  have hfb := hadm.isForwardBackwardBistable
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have hbounds := convConc_sd_gamma_bounds hadm hconv hconc
  have hsd_gt : 3 / 2 < modelS Ci Cg * modelRatioD Di Dg := by
    have h1ω : 1 < 1 / modelOmega Di Dg := (one_lt_div hω0).mpr hω1
    linarith [hbounds.2.1]
  have hrI_eq := modelRi_eq_of_gamma_eq_inflection hCg hDg
    (by linarith : modelRi kI lamI + lamG ≠ 0) (by linarith) (by linarith) hbounds.1
  have hHpos := H1_add_mul_H2_pos hmem hbounds.2.2.1 hbounds.2.2.2
  have hEg_mul :
      4 * Real.sqrt (modelRatioD Di Dg - 1) <
        modelEg Cg Dg lamG *
          (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
    linarith [(div_lt_iff₀ hHpos).mp hformula]
  have hdx := lemma_stimaDx hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have hmu_eq : modelMu (modelRi kI lamI) lamG =
      2 - 3 / (modelS Ci Cg * modelRatioD Di Dg) := by
    rw [modelMu_def, hrI_eq]; field_simp [hlamG.ne']
  have hrad_le := convConc_rhs_factor_le hω0 hω1 hsd_gt
  rw [← hmu_eq] at hrad_le
  have hd1_nonneg : 0 ≤ modelRatioD Di Dg - 1 := by
    rw [modelRatioD_def]
    linarith [(lt_div_iff₀ hDg).mpr (by linarith : 4 * Dg < Di)]
  have hpref_nonneg :
      0 ≤ Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) := by positivity
  have hrhs_le :
      Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
          (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
            Real.sqrt (1 + modelOmega Di Dg)) ≤
        4 * Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hrad_le hpref_nonneg
    linarith
  have hEg_scale :
      4 * Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) <
        |Cg| * Dg *
          (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
    have hmul := mul_lt_mul_of_pos_left hEg_mul (Real.sqrt_pos.mpr (mul_pos hDg hlamG))
    have hrt := sqrt_Dg_lamG_mul_modelEg (Cg := Cg) hDg hlamG
    calc
      4 * Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1)
        = Real.sqrt (Dg * lamG) * (4 * Real.sqrt (modelRatioD Di Dg - 1)) := by ring
      _ < Real.sqrt (Dg * lamG) * (modelEg Cg Dg lamG *
            (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG))) := hmul
      _ = |Cg| * Dg *
            (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
          rw [← mul_assoc, hrt]
  have hgap := convConc_diffQuot_gap_eq hadm hconv hconc
  dsimp only at hgap
  exact (sufficient_condition_wavefronts hfb (by linarith [hdx, hrhs_le, hEg_scale, hgap])).1

/-- Joint non-vacuity witness for the convex-concave wavefront existence theorem: exhibits a
concrete rational 8-tuple satisfying every hypothesis of `theorem_convconc` simultaneously. -/
theorem exists_admissible_convconc_wavefronts :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      ConvexOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) ∧
      ConcaveOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) ∧
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setS ∧
      Real.sqrt (modelRatioD Di Dg - 1) /
          (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) <
        modelEg Cg Dg lamG / 4 ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty := by
  refine ⟨190000 / 145, -10000, 319 / 19, 1, 0, 1, 7 / 11, 0, ?_⟩
  have hω : modelOmega (319 / 19) 1 = 9 / 10 := by
    rw [modelOmega_def, show ((319 : ℝ) / 19 - 4 * 1) / (319 / 19 - 1) = (9 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrI : modelRi (7 / 11) 0 = 7 / 11 := by rw [modelRi_def]; norm_num
  have hadm : IsModelAdmissible (190000 / 145) (-10000) (319 / 19) 1 0 1 (7 / 11) 0 := by
    rw [isModelAdmissible_iff, hω, hrI]; norm_num
  have hsd : modelS (190000 / 145) (-10000) * modelRatioD (319 / 19) 1 = 11 / 5 := by
    rw [modelS_def, modelRatioD_def]; norm_num
  have hmem : (modelOmega (319 / 19) 1,
      modelS (190000 / 145) (-10000) * modelRatioD (319 / 19) 1) ∈ setS := by
    rw [hω, hsd, mem_setS_def]; norm_num
  have hγ : modelGamma (modelRi (7 / 11) 0) 1 = 7 / 18 := by rw [hrI, modelGamma_def]; norm_num
  have hinf : modelInflectionPoint (190000 / 145) (-10000) (319 / 19) 1 = 7 / 18 := by
    rw [modelInflectionPoint_eq_sd (by norm_num) (by norm_num) (by rw [hsd]; norm_num), hsd]
    norm_num
  have hstrict := (lemma_convconc_part1_strict (Ci := 190000 / 145) (Cg := -10000)
      (Di := 319 / 19) (Dg := 1) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by rw [hsd]; norm_num)
  have hconv : ConvexOn ℝ (Icc 0 (modelGamma (modelRi (7 / 11) 0) 1))
      (modelF (190000 / 145) (-10000) (319 / 19) 1) := by
    rw [hγ, ← hinf]; exact hstrict.2.1.convexOn
  have hconc : ConcaveOn ℝ (Icc (modelGamma (modelRi (7 / 11) 0) 1) 1)
      (modelF (190000 / 145) (-10000) (319 / 19) 1) := by
    rw [hγ, ← hinf]; exact hstrict.2.2.concaveOn
  have hformula :
      Real.sqrt (modelRatioD (319 / 19) 1 - 1) /
          (H1 (modelOmega (319 / 19) 1) (modelGamma (modelRi (7 / 11) 0) 1) +
            modelS (190000 / 145) (-10000) * modelRatioD (319 / 19) 1 *
              H2 (modelOmega (319 / 19) 1) (modelGamma (modelRi (7 / 11) 0) 1)) <
        modelEg (-10000) 1 1 / 4 := by
    rw [hω, hsd, hγ, modelRatioD_def, modelEg_def, H1_def, H2_def]
    have hsqrt_d : Real.sqrt ((319 : ℝ) / 19 / 1 - 1) < 4 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt_eg : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
    rw [hsqrt_eg]
    norm_num at hsqrt_d ⊢
    linarith
  exact ⟨hadm, hconv, hconc, hmem, hformula, theorem_convconc hadm hconv hconc hmem hformula⟩

/-! ## Section 4: Concave-Convex Case -/

/-- Under admissibility and concave-convex splitting at `γ = modelGamma (modelRi kI lamI) lamG`,
we have `γ = modelInflectionPoint Ci Cg Di Dg`, `s * d < 1 - 1 / ω`, and `γ ∈ (2/3, 1)`. -/
theorem concConv_sd_gamma_bounds {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg))
    (hconv : ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg)) :
    let γ := modelGamma (modelRi kI lamI) lamG
    γ = modelInflectionPoint Ci Cg Di Dg ∧
    modelS Ci Cg * modelRatioD Di Dg < 1 - 1 / modelOmega Di Dg ∧
    γ ∈ Ioo (2 / 3) 1 := by
  dsimp only
  have hfb := isForwardBackwardBistable_iff.mp hadm.isForwardBackwardBistable
  have h0γ : 0 < modelGamma (modelRi kI lamI) lamG := hfb.1.trans hfb.2.1
  have hγ1 : modelGamma (modelRi kI lamI) lamG < 1 := hfb.2.2.1.trans hfb.2.2.2.1
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, _, hlamG, hγ_lo, hγ_hi⟩
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  obtain ⟨_, hγ_eq, _, _⟩ :=
    modelF_concave_convex_unique_inflection hCg hDg ⟨h0γ, hγ1⟩ hconc hconv
  have hs_neg : modelS Ci Cg < 0 :=
    (lemma_convconc_part2 hCg hDg hDi).mp
      ⟨modelGamma (modelRi kI lamI) lamG, ⟨h0γ, hγ1⟩, hconc, hconv⟩
  have hd_pos : 0 < modelRatioD Di Dg := by rw [modelRatioD_def]; exact div_pos (by linarith) hDg
  have hsd_neg : modelS Ci Cg * modelRatioD Di Dg < 0 := mul_neg_of_neg_of_pos hs_neg hd_pos
  have hγ_sd : modelGamma (modelRi kI lamI) lamG =
      (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
        (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) := by
    rw [hγ_eq, modelInflectionPoint_eq_sd hCg hDg (by linarith)]
  have hγ_mem := (modelGamma_mem_Ioo_iff hDg hDi hrI hlamG).mpr ⟨hγ_lo, hγ_hi⟩
  rw [modelAlpha_def, modelBeta_def] at hγ_mem
  have hγ_mem' :
      (2 - modelOmega Di Dg) / 3 <
          (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
            (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) ∧
        (3 - 2 * (modelS Ci Cg * modelRatioD Di Dg)) /
            (3 * (1 - modelS Ci Cg * modelRatioD Di Dg)) <
          (2 + modelOmega Di Dg) / 3 := by
    rw [← hγ_sd]; exact ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
  have hbounds := inflection_concConv_bounds hω0 hω1 hsd_neg
  have hsd_ω : modelS Ci Cg * modelRatioD Di Dg < 1 - 1 / modelOmega Di Dg := hbounds.1.mp hγ_mem'
  have hγ_thirds := hbounds.2 hsd_ω
  rw [← hγ_sd] at hγ_thirds
  exact ⟨hγ_eq, hsd_ω, hγ_thirds⟩

/-- Difference-quotient gap identity in the concave-convex case:
`inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β) =`
`|C_g| D_g (\tilde{H}₁(ω, γ) + s d \tilde{H}₂(ω, γ))`. -/
theorem concConv_diffQuot_gap_eq {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg))
    (hconv : ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg)) :
    let f := modelF Ci Cg Di Dg
    let α := modelAlpha Di Dg
    let β := modelBeta Di Dg
    let γ := modelGamma (modelRi kI lamI) lamG
    sInf (diffQuot f α '' Icc 0 γ) - sSup (diffQuot f β '' Icc γ 1) =
      |Cg| * Dg *
        (Htilde1 (modelOmega Di Dg) γ +
          modelS Ci Cg * modelRatioD Di Dg * Htilde2 (modelOmega Di Dg) γ) := by
  dsimp only
  have hfb := isForwardBackwardBistable_iff.mp hadm.isForwardBackwardBistable
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _, _, _, _, _, _⟩
  have h0α : 0 < modelAlpha Di Dg := hfb.1
  have hαγ : modelAlpha Di Dg < modelGamma (modelRi kI lamI) lamG := hfb.2.1
  have hγβ : modelGamma (modelRi kI lamI) lamG < modelBeta Di Dg := hfb.2.2.1
  have hβ1 : modelBeta Di Dg < 1 := hfb.2.2.2.1
  have hf_cd : ContDiffOn ℝ 1 (modelF Ci Cg Di Dg) (Icc 0 1) := hfb.2.2.2.2.1
  rw [sInf_diffQuot_eq_gamma_of_concaveOn h0α hαγ (hγβ.trans hβ1).le hf_cd hconc,
    sSup_diffQuot_eq_one_of_convexOn (h0α.trans hαγ).le hγβ hβ1 hf_cd hconv]
  have hγα_val : (modelF Ci Cg Di Dg (modelGamma (modelRi kI lamI) lamG) -
        modelF Ci Cg Di Dg (modelAlpha Di Dg)) /
        (modelGamma (modelRi kI lamI) lamG - modelAlpha Di Dg) =
      -(modelP Ci Cg Di Dg + modelQ Cg Dg) +
        (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) *
          (modelAlpha Di Dg + modelGamma (modelRi kI lamI) lamG) -
        modelP Ci Cg Di Dg *
          (modelAlpha Di Dg ^ 2 + modelAlpha Di Dg * modelGamma (modelRi kI lamI) lamG +
            modelGamma (modelRi kI lamI) lamG ^ 2) := by
    rw [← diffQuot_of_ne (modelF Ci Cg Di Dg) (ne_of_gt hαγ), diffQuot_modelF_eq]
  have h1β_val : (modelF Ci Cg Di Dg 1 - modelF Ci Cg Di Dg (modelBeta Di Dg)) /
        (1 - modelBeta Di Dg) =
      -(modelP Ci Cg Di Dg + modelQ Cg Dg) +
        (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) * (modelBeta Di Dg + 1) -
        modelP Ci Cg Di Dg * (modelBeta Di Dg ^ 2 + modelBeta Di Dg + 1) := by
    have h1 := diffQuot_modelF_eq Ci Cg Di Dg (modelBeta Di Dg) 1
    rw [diffQuot_of_ne _ (ne_of_gt hβ1)] at h1
    linarith
  rw [hγα_val, h1β_val, modelAlpha_def, modelBeta_def, modelP_def, modelQ_def]
  have hfac := concConv_lhs_eq hCg (modelCi_mul_Di_eq_abs_sd (Ci := Ci) (Di := Di) hCg hDg)
    (ω := modelOmega Di Dg) (γ := modelGamma (modelRi kI lamI) lamG)
  dsimp only at hfac
  convert hfac using 2 <;> ring

/-- Sign proposition for the concave-convex case: on `setStilde`,
`\tilde{H}₁(ω, γ) + s d \tilde{H}₂(ω, γ) > 0` at `γ = (3 - 2 s d) / (3 (1 - s d))`, and in the
model `inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β) > 0`. -/
theorem prop_signinfsup3 :
    (∀ ω sd : ℝ, (ω, sd) ∈ setStilde →
      let γ := (3 - 2 * sd) / (3 * (1 - sd))
      0 < Htilde1 ω γ + sd * Htilde2 ω γ) ∧
    (∀ {Ci Cg Di Dg lamI lamG kI kG : ℝ},
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG →
      ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) →
      ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) →
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setStilde →
      0 < sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
            Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
          sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
            Icc (modelGamma (modelRi kI lamI) lamG) 1)) := by
  constructor
  · intro ω sd hmem
    dsimp only
    rcases mem_setStilde_def.mp hmem with ⟨hω0, hω1, _, hsd_hi⟩
    have h1ω : 1 < 1 / ω := (one_lt_div hω0).mpr hω1
    have hγ := (inflection_concConv_bounds hω0 hω1 (by linarith)).2 hsd_hi
    exact Htilde1_add_mul_Htilde2_pos hmem hγ.2
  · intro Ci Cg Di Dg lamI lamG kI kG hadm hconc hconv hmem
    have hbounds := concConv_sd_gamma_bounds hadm hconc hconv
    rw [concConv_diffQuot_gap_eq hadm hconc hconv]
    rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _, _, _, _, _, _⟩
    exact mul_pos (mul_pos (abs_pos.mpr hCg.ne) hDg)
      (Htilde1_add_mul_Htilde2_pos hmem hbounds.2.2.2)

/-- Concave-convex wavefront existence theorem: when `f` is concave on `[0, γ]` and convex on
`[γ, 1]`, `(ω, s d) ∈ setStilde`, and
`5 √(d - 1) / ((1 - ω) (\tilde{H}₁(ω, γ) + s d \tilde{H}₂(ω, γ))) < E_g`, the biased-movement
model admits decreasing wavefront solutions. -/
theorem theorem_concconv {Ci Cg Di Dg lamI lamG kI kG : ℝ}
    (hadm : IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG)
    (hconc : ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg))
    (hconv : ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg))
    (hmem : (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setStilde)
    (hformula :
      5 * Real.sqrt (modelRatioD Di Dg - 1) /
          ((1 - modelOmega Di Dg) *
            (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG))) <
        modelEg Cg Dg lamG) :
    (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty := by
  have hfb := hadm.isForwardBackwardBistable
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, hDi, hrI, hkG, hlamG, hγ_lo, hγ_hi⟩
  have hω0 : 0 < modelOmega Di Dg := modelOmega_pos hDg hDi
  have hω1 : modelOmega Di Dg < 1 := modelOmega_lt_one hDg hDi
  have h1ω : 0 < 1 - modelOmega Di Dg := by linarith
  have hbounds := concConv_sd_gamma_bounds hadm hconc hconv
  have hsd_lt : modelS Ci Cg * modelRatioD Di Dg < 1 - 1 / modelOmega Di Dg := hbounds.2.1
  have hsd_neg : modelS Ci Cg * modelRatioD Di Dg < 0 := by
    have h1 : 1 < 1 / modelOmega Di Dg := (one_lt_div hω0).mpr hω1
    linarith
  have hrI_eq := modelRi_eq_of_gamma_eq_inflection hCg hDg
    (by linarith : modelRi kI lamI + lamG ≠ 0) hsd_neg.ne (by linarith) hbounds.1
  have hHpos := Htilde1_add_mul_Htilde2_pos hmem hbounds.2.2.2
  have hEg_mul :
      5 / (1 - modelOmega Di Dg) * Real.sqrt (modelRatioD Di Dg - 1) <
        modelEg Cg Dg lamG *
          (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
    have h1 := (div_lt_iff₀ (mul_pos h1ω hHpos)).mp hformula
    have hmul := div_lt_div_of_pos_right h1 h1ω
    have hL : 5 * Real.sqrt (modelRatioD Di Dg - 1) / (1 - modelOmega Di Dg) =
        5 / (1 - modelOmega Di Dg) * Real.sqrt (modelRatioD Di Dg - 1) := by ring
    have hR :
        modelEg Cg Dg lamG * ((1 - modelOmega Di Dg) *
            (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG))) /
            (1 - modelOmega Di Dg) =
          modelEg Cg Dg lamG *
            (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
      field_simp [h1ω.ne']
    linarith
  have hdx := lemma_stimaDx hDg hDi hrI hkG hlamG hγ_lo hγ_hi
  have hmu_eq : modelMu (modelRi kI lamI) lamG =
      2 - 3 / (modelS Ci Cg * modelRatioD Di Dg) := by
    rw [modelMu_def, hrI_eq]; field_simp [hlamG.ne']
  have hrad_le := concConv_rhs_factor_le hω0 hω1 hsd_lt
  rw [← hmu_eq] at hrad_le
  have hd1_nonneg : 0 ≤ modelRatioD Di Dg - 1 := by
    rw [modelRatioD_def]
    linarith [(lt_div_iff₀ hDg).mpr (by linarith : 4 * Dg < Di)]
  have hpref_nonneg :
      0 ≤ Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) := by positivity
  have hrhs_le :
      Real.sqrt (Dg * lamG) * Real.sqrt (modelRatioD Di Dg - 1) *
          (Real.sqrt (modelMu (modelRi kI lamI) lamG * (2 + modelOmega Di Dg)) +
            Real.sqrt (1 + modelOmega Di Dg)) ≤
        Real.sqrt (Dg * lamG) *
          (5 / (1 - modelOmega Di Dg) * Real.sqrt (modelRatioD Di Dg - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hrad_le hpref_nonneg
    linarith
  have hEg_scale :
      Real.sqrt (Dg * lamG) *
          (5 / (1 - modelOmega Di Dg) * Real.sqrt (modelRatioD Di Dg - 1)) <
        |Cg| * Dg *
          (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
    have hmul := mul_lt_mul_of_pos_left hEg_mul (Real.sqrt_pos.mpr (mul_pos hDg hlamG))
    have hrt := sqrt_Dg_lamG_mul_modelEg (Cg := Cg) hDg hlamG
    calc
      Real.sqrt (Dg * lamG) * (5 / (1 - modelOmega Di Dg) * Real.sqrt (modelRatioD Di Dg - 1))
        < Real.sqrt (Dg * lamG) * (modelEg Cg Dg lamG *
            (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG))) := hmul
      _ = |Cg| * Dg *
            (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) := by
          rw [← mul_assoc, hrt]
  have hgap := concConv_diffQuot_gap_eq hadm hconc hconv
  dsimp only at hgap
  exact (sufficient_condition_wavefronts hfb (by linarith [hdx, hrhs_le, hEg_scale, hgap])).1

/-- Joint non-vacuity witness for the concave-convex wavefront existence theorem: exhibits a
concrete rational 8-tuple satisfying every hypothesis of `theorem_concconv` simultaneously. -/
theorem exists_admissible_concconv_wavefronts :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) ∧
      ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) ∧
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setStilde ∧
      5 * Real.sqrt (modelRatioD Di Dg - 1) /
          ((1 - modelOmega Di Dg) *
            (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
              modelS Ci Cg * modelRatioD Di Dg *
                Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG))) <
        modelEg Cg Dg lamG ∧
      (admissibleSpeeds (modelF Ci Cg Di Dg) (modelD Di Dg) (modelG lamI lamG kI kG)).Nonempty := by
  refine ⟨-220, -1000, 5, 1, 0, 1, 52 / 11, 0, ?_⟩
  have hω : modelOmega 5 1 = 1 / 2 := by
    rw [modelOmega_def, show ((5 : ℝ) - 4 * 1) / (5 - 1) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrI : modelRi (52 / 11) 0 = 52 / 11 := by rw [modelRi_def]; norm_num
  have hadm : IsModelAdmissible (-220) (-1000) 5 1 0 1 (52 / 11) 0 := by
    rw [isModelAdmissible_iff, hω, hrI]; norm_num
  have hs : modelS (-220) (-1000) < 0 := by rw [modelS_def]; norm_num
  have hsd : modelS (-220) (-1000) * modelRatioD 5 1 = -11 / 10 := by
    rw [modelS_def, modelRatioD_def]; norm_num
  have hmem : (modelOmega 5 1, modelS (-220) (-1000) * modelRatioD 5 1) ∈ setStilde := by
    rw [hω, hsd, mem_setStilde_def]; norm_num
  have hγ : modelGamma (modelRi (52 / 11) 0) 1 = 52 / 63 := by rw [hrI, modelGamma_def]; norm_num
  have hinf : modelInflectionPoint (-220) (-1000) 5 1 = 52 / 63 := by
    rw [modelInflectionPoint_eq_sd (by norm_num) (by norm_num) (by rw [hsd]; norm_num), hsd]
    norm_num
  have hstrict := (lemma_convconc_part2_strict (Ci := -220) (Cg := -1000) (Di := 5) (Dg := 1)
      (by norm_num) (by norm_num) (by norm_num)).mpr hs
  have hconc : ConcaveOn ℝ (Icc 0 (modelGamma (modelRi (52 / 11) 0) 1))
      (modelF (-220) (-1000) 5 1) := by
    rw [hγ, ← hinf]; exact hstrict.2.1.concaveOn
  have hconv : ConvexOn ℝ (Icc (modelGamma (modelRi (52 / 11) 0) 1) 1)
      (modelF (-220) (-1000) 5 1) := by
    rw [hγ, ← hinf]; exact hstrict.2.2.convexOn
  have hformula :
      5 * Real.sqrt (modelRatioD 5 1 - 1) /
          ((1 - modelOmega 5 1) *
            (Htilde1 (modelOmega 5 1) (modelGamma (modelRi (52 / 11) 0) 1) +
              modelS (-220) (-1000) * modelRatioD 5 1 *
                Htilde2 (modelOmega 5 1) (modelGamma (modelRi (52 / 11) 0) 1))) <
        modelEg (-1000) 1 1 := by
    rw [hω, hsd, hγ, modelRatioD_def, modelEg_def, Htilde1_def, Htilde2_def]
    have hsqrt_d : Real.sqrt ((5 : ℝ) / 1 - 1) = 2 := by
      rw [show (5 : ℝ) / 1 - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_eg : Real.sqrt ((1 : ℝ) / 1) = 1 := by norm_num
    rw [hsqrt_d, hsqrt_eg]
    norm_num
  exact ⟨hadm, hconc, hconv, hmem, hformula, theorem_concconv hadm hconc hconv hmem hformula⟩

/-! ## Section 5: Counterexamples to Literal Intermediate Display Inequalities and Signs -/

/-- Counterexample on an admissible convex-concave 8-tuple in `setS` showing that the literal
intermediate expression `C_g D_g H_1(ω, γ) + C_i D_i H_2(ω, γ)` in `\eqref{e:infsup2}` has the
opposite sign on its first term and differs strictly from
`inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β)`. -/
theorem convConc_intermediate_sign_counterexample :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      ConvexOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) ∧
      ConcaveOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) ∧
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setS ∧
      Cg * Dg * H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
          Ci * Di * H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) ≠
        sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
            Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
          sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
            Icc (modelGamma (modelRi kI lamI) lamG) 1) := by
  obtain ⟨Ci, Cg, Di, Dg, lamI, lamG, kI, kG, hadm, hconv, hconc, hmem, _, _⟩ :=
    exists_admissible_convconc_wavefronts
  refine ⟨Ci, Cg, Di, Dg, lamI, lamG, kI, kG, hadm, hconv, hconc, hmem, ?_⟩
  have hgap := convConc_diffQuot_gap_eq hadm hconv hconc
  dsimp only at hgap
  rw [hgap]
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _⟩
  have hbounds := convConc_sd_gamma_bounds hadm hconv hconc
  have hω1 : modelOmega Di Dg < 1 := (mem_setS_def.mp hmem).2.1
  have hH1_pos : 0 < H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) := by
    have hω0 : 0 < modelOmega Di Dg := (mem_setS_def.mp hmem).1
    have hgt := H1_gt hω1 hbounds.2.2.1 hbounds.2.2.2
    linarith
  have hCiDi :
      |Cg| * Dg * (modelS Ci Cg * modelRatioD Di Dg) = Ci * Di := by
    rw [modelS_def, modelRatioD_def]
    field_simp [hCg.ne, hDg.ne']
  have hrhs :
      |Cg| * Dg *
          (H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) =
        -(Cg * Dg * H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) +
          Ci * Di * H2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) := by
    rw [← hCiDi, abs_of_neg hCg]
    ring
  rw [hrhs]
  have hneg : Cg * Dg * H1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hCg hDg) hH1_pos
  intro heq
  linarith

/-- Counterexample on an admissible concave-convex 8-tuple in `setStilde` showing that the literal
intermediate expression `C_g D_g \tilde{H}_1(ω, γ) + C_i D_i \tilde{H}_2(ω, γ)` in
`\eqref{e:infsup3-1}` has the opposite sign on its first term and differs strictly from
`inf_{[0, γ]} δ(f, α) - sup_{[γ, 1]} δ(f, β)`. -/
theorem concConv_intermediate_sign_counterexample :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) ∧
      ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) ∧
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setStilde ∧
      Cg * Dg * Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
          Ci * Di * Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) ≠
        sInf (diffQuot (modelF Ci Cg Di Dg) (modelAlpha Di Dg) ''
            Icc 0 (modelGamma (modelRi kI lamI) lamG)) -
          sSup (diffQuot (modelF Ci Cg Di Dg) (modelBeta Di Dg) ''
            Icc (modelGamma (modelRi kI lamI) lamG) 1) := by
  obtain ⟨Ci, Cg, Di, Dg, lamI, lamG, kI, kG, hadm, hconc, hconv, hmem, _, _⟩ :=
    exists_admissible_concconv_wavefronts
  refine ⟨Ci, Cg, Di, Dg, lamI, lamG, kI, kG, hadm, hconc, hconv, hmem, ?_⟩
  have hgap := concConv_diffQuot_gap_eq hadm hconc hconv
  dsimp only at hgap
  rw [hgap]
  rcases isModelAdmissible_iff.mp hadm with ⟨hCg, hDg, _⟩
  have hbounds := concConv_sd_gamma_bounds hadm hconc hconv
  have hω0 : 0 < modelOmega Di Dg := (mem_setStilde_def.mp hmem).1
  have hH1_pos : 0 < Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) := by
    have hgt := Htilde1_gt hω0 hbounds.2.2.2
    linarith
  have hCiDi :
      |Cg| * Dg * (modelS Ci Cg * modelRatioD Di Dg) = Ci * Di := by
    rw [modelS_def, modelRatioD_def]
    field_simp [hCg.ne, hDg.ne']
  have hrhs :
      |Cg| * Dg *
          (Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) +
            modelS Ci Cg * modelRatioD Di Dg *
              Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) =
        -(Cg * Dg * Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG)) +
          Ci * Di * Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) := by
    rw [← hCiDi, abs_of_neg hCg]
    ring
  rw [hrhs]
  have hneg : Cg * Dg * Htilde1 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hCg hDg) hH1_pos
  intro heq
  linarith

/-- Counterexample showing that the strict lower bound `H₂(ω, γ) > -((4 + ω) / 6)^2` printed in
`\eqref{e:estH12}` fails for `ω ∈ (0, 1)` and `γ ∈ (1/3, 2/3)`: equality is attained at
`γ = (4 - ω) / 6`. -/
theorem H2_strict_counterexample :
    ∃ ω γ : ℝ, ω ∈ Ioo 0 1 ∧ γ ∈ Ioo (1 / 3) (2 / 3) ∧ ¬ (-((4 + ω) / 6) ^ 2 < H2 ω γ) := by
  refine ⟨1 / 2, 7 / 12, by norm_num, by norm_num, ?_⟩
  rw [H2_def]
  norm_num

/-- Counterexample on an admissible concave-convex 8-tuple in `setStilde` showing that the strict
upper bound `\tilde{H}₂(ω, γ) < ((ω + 2) / 6)^2` printed in `\eqref{e:sign}` fails even when `γ`
is coupled to the inflection point of `modelF`. -/
theorem Htilde2_strict_counterexample :
    ∃ Ci Cg Di Dg lamI lamG kI kG : ℝ,
      IsModelAdmissible Ci Cg Di Dg lamI lamG kI kG ∧
      ConcaveOn ℝ (Icc 0 (modelGamma (modelRi kI lamI) lamG)) (modelF Ci Cg Di Dg) ∧
      ConvexOn ℝ (Icc (modelGamma (modelRi kI lamI) lamG) 1) (modelF Ci Cg Di Dg) ∧
      (modelOmega Di Dg, modelS Ci Cg * modelRatioD Di Dg) ∈ setStilde ∧
      ¬ (Htilde2 (modelOmega Di Dg) (modelGamma (modelRi kI lamI) lamG) <
          ((modelOmega Di Dg + 2) / 6) ^ 2) := by
  refine ⟨-20900 / 2871, -100, 319 / 19, 1, 0, 1, 49 / 11, 0, ?_⟩
  have hω : modelOmega (319 / 19) 1 = 9 / 10 := by
    rw [modelOmega_def,
      show ((319 : ℝ) / 19 - 4 * 1) / (319 / 19 - 1) = (9 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrI : modelRi (49 / 11) 0 = 49 / 11 := by rw [modelRi_def]; norm_num
  have hadm : IsModelAdmissible (-20900 / 2871) (-100) (319 / 19) 1 0 1 (49 / 11) 0 := by
    rw [isModelAdmissible_iff, hω, hrI]
    norm_num
  have hs : modelS (-20900 / 2871) (-100) < 0 := by rw [modelS_def]; norm_num
  have hsd : modelS (-20900 / 2871) (-100) * modelRatioD (319 / 19) 1 = -11 / 9 := by
    rw [modelS_def, modelRatioD_def]
    norm_num
  have hmem :
      (modelOmega (319 / 19) 1,
        modelS (-20900 / 2871) (-100) * modelRatioD (319 / 19) 1) ∈ setStilde := by
    rw [hω, hsd, mem_setStilde_def]
    norm_num
  have hγ : modelGamma (modelRi (49 / 11) 0) 1 = 49 / 60 := by
    rw [hrI, modelGamma_def]
    norm_num
  have hinf : modelInflectionPoint (-20900 / 2871) (-100) (319 / 19) 1 = 49 / 60 := by
    rw [modelInflectionPoint_eq_sd (by norm_num) (by norm_num) (by rw [hsd]; norm_num), hsd]
    norm_num
  have hstrict := (lemma_convconc_part2_strict (Ci := -20900 / 2871) (Cg := -100)
      (Di := 319 / 19) (Dg := 1) (by norm_num) (by norm_num) (by norm_num)).mpr hs
  have hconc : ConcaveOn ℝ (Icc 0 (modelGamma (modelRi (49 / 11) 0) 1))
      (modelF (-20900 / 2871) (-100) (319 / 19) 1) := by
    rw [hγ, ← hinf]
    exact hstrict.2.1.concaveOn
  have hconv : ConvexOn ℝ (Icc (modelGamma (modelRi (49 / 11) 0) 1) 1)
      (modelF (-20900 / 2871) (-100) (319 / 19) 1) := by
    rw [hγ, ← hinf]
    exact hstrict.2.2.convexOn
  refine ⟨hadm, hconc, hconv, hmem, ?_⟩
  rw [hω, hγ, Htilde2_def]
  norm_num

end Papers.arxiv_2304_02305

end
