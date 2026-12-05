module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. M Rashid, Feras Bani-Ahmad, "An
   estimate for the numerical radius of the Hilbert space operators and a numerical radius
   inequality", arXiv:2307.11135 (v1), https://arxiv.org/abs/2307.11135. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11135.Defs

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.InnerProductSpace.KatoInequality
import PaperLib.Analysis.PositiveOperator.JensenCFC
import PaperLib.Analysis.PositiveOperator.OperatorConvexity

/-!
# Convex and Superquadratic Numerical-Radius Bounds for `arXiv:2307.11135v1`

This module formalizes the convex, Kubo–Ando / Furuichi separated-spectrum, midpoint-convexity,
and superquadratic numerical-radius inequalities from Section 2 (items 2.16–2.23) of
M. H. M. Rashid and Feras Bani-Ahmad, *An estimate for the numerical radius of the Hilbert space
operators and a numerical radius inequality* (`arXiv:2307.11135v1`, `MOHD-1.tex:457-640`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.11135».thm_Boshra22`: Furuichi midpoint Kantorovich-type refinement of the
  four-operator convex numerical-radius inequality under separated modulus-square bounds and
  `ψ 0 = 0`.
* `Papers.«arxiv-2307.11135».cor_Boshra33`: two-sided Furuichi `expR` bounds comparing the
  Kubo–Ando weighted operator geometric and arithmetic means under separated spectral intervals.
* `Papers.«arxiv-2307.11135».thm_mohmmm`: midpoint-convexity remainder refinement of the weighted
  four-operator convex numerical-radius inequality via `midpointConvexityGapInf`.
* `Papers.«arxiv-2307.11135».cor_maka1_polar`, `Papers.«arxiv-2307.11135».cor_maka1`: polar-factor
  and invertible-operator specializations of the midpoint-convexity numerical-radius refinement.
* `Papers.«arxiv-2307.11135».cor_maka2`: symmetric modulus-power specialization for
  `T† ∘L ((T†).modulus ^ (α + β - 2)) ∘L T` when `2 ≤ α + β`.
* `Papers.«arxiv-2307.11135».cor_maka3`: two-sided modulus-power specialization for
  `(T.modulus ^ α) ∘L (T ^ 2) ∘L (T.modulus ^ β)`.
* `Papers.«arxiv-2307.11135».thm_supqad`: superquadratic numerical-radius refinement subtracting
  `superquadraticModulusDispersionInf`.
* `Papers.«arxiv-2307.11135».cor_supqad_rpow`, `Papers.«arxiv-2307.11135».cor_supqad_two`: power
  (`2 ≤ r`) and quadratic (`r = 2`) specializations of the superquadratic numerical-radius bound.

## Source correspondence

`MOHD-1.tex`:
- Theorem 2.16 (`\label{Boshra22}`, `MOHD-1.tex:457-465, 476-485`) → `thm_Boshra22`.
- Corollary 2.17 (`\label{Boshra33}`, `MOHD-1.tex:468-474`) → `cor_Boshra33`.
- Theorem 2.18 (`\label{mohmmm}`, `\label{mohm1}`, `\label{mohm2}`, `MOHD-1.tex:487-547`) →
  `thm_mohmmm`.
- Corollary 2.19 (`\label{maka1}`, `\label{result1}`, `MOHD-1.tex:550-561`) → `cor_maka1_polar`,
  `cor_maka1`.
- Corollary 2.20 (`\label{maka2}`, `\label{result2}`, `MOHD-1.tex:563-576`) → `cor_maka2`.
- Corollary 2.21 (`\label{maka3}`, `MOHD-1.tex:578-595`) → `cor_maka3`.
- Theorem 2.22 (`\label{supqad}`, `\label{sq2}`, `MOHD-1.tex:607-631`) → `thm_supqad`.
- Corollary 2.23 (`MOHD-1.tex:635-640`) → `cor_supqad_rpow`, `cor_supqad_two`.

## Formalization notes

* In `\label{Boshra22}` (`MOHD-1.tex:457-465, 482-483`), the statement mixes function symbols
  `f`, `h`, and `ψ`, omits `ψ 0 = 0`, and writes an outer sandwich
  `0 < m' ≤ |BA|^2 ≤ |(DC)*|^2 ≤ M'` instead of the separated spectrum condition of
  `\label{Boshra33}`; `thm_Boshra22` uses a unified `ψ` with `ψ 0 = 0` and separated modulus
  squares `|BA|^2 ≤ m' ≤ M' ≤ |(DC)*|^2` (or swapped).
* In `\label{Boshra33}` (`MOHD-1.tex:453-456, 468-474`), the preliminary formula writes
  `A ∇_ν B = ν A + (1 - ν) B` while `A ♯_ν B` weights `B` by `ν`, and the displayed inequality
  interchanges the inner separation ratio `h' = M' / m'` (used in `MOHD-1.tex:477` for the lower
  bound) with the outer ratio `h = M / m` (needed for the upper bound); `cor_Boshra33` uses
  `CStarAlgebra.weightedArithMean ν T S = (1 - ν) • T + ν • S` with `M' / m'` in the lower bound
  and `M / m` in the upper bound.
* In `\label{maka1}` (`MOHD-1.tex:550-556`), negative powers `|T|^{α - 1}` and `|T|^{β - 1}`
  require invertibility unless written in polar form `U |T|^β U |T|^α`; both `cor_maka1_polar`
  (for arbitrary `T` and `0 ≤ α, 0 ≤ β`) and `cor_maka1` (under `IsUnit T` and `0 ≤ α, 0 ≤ β`)
  are proved, generalizing away the redundant hypothesis `1 ≤ α + β`.
* In `\label{maka3}` (`MOHD-1.tex:578-585`), the left-hand side prints an unbound operator `|S|^β`
  where the proof (`MOHD-1.tex:587`) sets `A = |T|^β`; `cor_maka3` uses `T.modulus ^ β`.
* In `\label{supqad}` and its power corollary (`MOHD-1.tex:607-612, 635-640`), the unit-vector
  argument `ξ` inside the infimum norm (present in `MOHD-1.tex:626`) was omitted in the displayed
  statements; `thm_supqad`, `cor_supqad_rpow`, and `cor_supqad_two` use
  `superquadraticModulusDispersionInf` and `rpowModulusDispersionInf`.
-/

public section

namespace Papers.arxiv_2307_11135

open Filter Topology
open scoped InnerProductSpace InnerProduct

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma re_inner_nonneg_of_le_zero {P : H →L[ℂ] H} (hP : 0 ≤ P) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  simpa using (ContinuousLinearMap.le_def.mp hP).re_inner_nonneg_right ξ

omit [CompleteSpace H] in
private lemma re_inner_le_of_op_le {P Q : H →L[ℂ] H} (hPQ : P ≤ Q) (ξ : H) :
    RCLike.re ⟪ξ, P ξ⟫_ℂ ≤ RCLike.re ⟪ξ, Q ξ⟫_ℂ := by
  have h := (ContinuousLinearMap.le_def.mp hPQ).re_inner_nonneg_right ξ
  rw [sub_apply, inner_sub_right, map_sub] at h
  linarith

omit [CompleteSpace H] in
private lemma re_inner_real_smul (c : ℝ) (P : H →L[ℂ] H) (ξ : H) :
    RCLike.re ⟪ξ, (c • P) ξ⟫_ℂ = c * RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  rw [← IsScalarTower.algebraMap_smul ℂ c P, RCLike.algebraMap_eq_ofReal, smul_apply,
    inner_smul_right, RCLike.re_ofReal_mul]

private lemma modulus_sq_eq_adjoint_comp_self (X : H →L[ℂ] H) :
    X.modulus ^ 2 = X† ∘L X := by
  rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus]

private lemma modulus_sq_eq_rpow_two (X : H →L[ℂ] H) :
    X.modulus ^ 2 = X.modulus ^ (2 : ℝ) := by
  rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast X.modulus 2 X.modulus_nonneg]

private lemma modulus_sq_nonneg (X : H →L[ℂ] H) :
    0 ≤ X.modulus ^ 2 := by
  rw [modulus_sq_eq_rpow_two]
  exact CFC.rpow_nonneg

private lemma re_inner_modulus_sq (X : H →L[ℂ] H) (ξ : H) :
    RCLike.re ⟪ξ, (X.modulus ^ 2) ξ⟫_ℂ = ‖X ξ‖ ^ 2 := by
  rw [modulus_sq_eq_adjoint_comp_self, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Dragomir's four-operator Cauchy–Schwarz inequality on quadratic forms:
`‖⟪ξ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ^ 2 ≤ re ⟪ξ, |B A|^2 ξ⟫ * re ⟪ξ, |(D C)*|^2 ξ⟫`. -/
private lemma norm_inner_four_comp_sq_le (A B C D : H →L[ℂ] H) (ξ : H) :
    ‖⟪ξ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪ξ, ((B ∘L A).modulus ^ 2) ξ⟫_ℂ *
        RCLike.re ⟪ξ, (((D ∘L C)†).modulus ^ 2) ξ⟫_ℂ := by
  have hassoc : D ∘L C ∘L B ∘L A = (D ∘L C) ∘L (B ∘L A) := by
    ext x
    simp [ContinuousLinearMap.comp_apply]
  rw [hassoc, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    re_inner_modulus_sq, re_inner_modulus_sq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (((D ∘L C)†) ξ) ((B ∘L A) ξ)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  rw [mul_pow, mul_comm (‖((D ∘L C)†) ξ‖ ^ 2)] at hsq
  exact hsq

private lemma norm_inner_four_comp_le_sqrt (A B C D : H →L[ℂ] H) (ξ : H) :
    ‖⟪ξ, (D ∘L C ∘L B ∘L A) ξ⟫_ℂ‖ ≤
      √(RCLike.re ⟪ξ, ((B ∘L A).modulus ^ 2) ξ⟫_ℂ *
        RCLike.re ⟪ξ, (((D ∘L C)†).modulus ^ 2) ξ⟫_ℂ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_inner_four_comp_sq_le A B C D ξ)

/-- Scalar subhomogeneity on `[0, 1]` for convex functions vanishing at `0`. -/
private lemma map_mul_le_of_convexOn_zero {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ0 : ψ 0 = 0) {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    ψ (α * t) ≤ α * ψ t := by
  have h := hψ_conv.2 (Set.mem_Ici.mpr le_rfl) ht (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
  simp only [smul_eq_mul, mul_zero, zero_add, hψ0] at h
  exact h

/-- Scalar midpoint-convexity refinement on `[0, ∞)` for `ν ∈ [0, 1]`. -/
private lemma map_weighted_add_midpoint_le {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ψ ((1 - ν) * a + ν * b) + min ν (1 - ν) * (ψ a + ψ b - 2 * ψ ((a + b) / 2)) ≤
      (1 - ν) * ψ a + ν * ψ b := by
  have hhalf : (a + b) / 2 ∈ Set.Ici (0 : ℝ) := by dsimp [Set.Ici]; linarith
  rcases le_total ν (1 / 2) with hle | hge
  · rw [min_eq_left (by linarith)]
    have h1 : 0 ≤ 1 - 2 * ν := by linarith
    have h2 : 0 ≤ 2 * ν := by linarith
    have hcomb : (1 - 2 * ν) * a + (2 * ν) * ((a + b) / 2) = (1 - ν) * a + ν * b := by ring
    have hconv := hψ_conv.2 ha hhalf h1 h2 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    linarith
  · rw [min_eq_right (by linarith)]
    have h1 : 0 ≤ 2 * ν - 1 := by linarith
    have h2 : 0 ≤ 2 * (1 - ν) := by linarith
    have hcomb : (2 * ν - 1) * b + (2 * (1 - ν)) * ((a + b) / 2) = (1 - ν) * a + ν * b := by
      ring
    have hconv := hψ_conv.2 hb hhalf h1 h2 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [hcomb] at hconv
    linarith

/-- Positive-operator norm refinement subtracting the unit-sphere midpoint convexity gap. -/
private lemma map_norm_weightedAdd_le_sub_midpointConvexityGapInf [Nontrivial H]
    {X Y : H →L[ℂ] H} (hX : 0 ≤ X) (hY : 0 ≤ Y) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ ‖(1 - ν) • X + ν • Y‖ ≤
      ‖(1 - ν) • cfc ψ X + ν • cfc ψ Y‖ -
        min ν (1 - ν) * midpointConvexityGapInf ψ X Y := by
  have hν0 : 0 ≤ ν := hν.1.le
  have hν1 : ν ≤ 1 := hν.2.le
  have h1ν0 : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
  have hmin_nn : 0 ≤ min ν (1 - ν) := le_min hν0 h1ν0
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    Real.continuousOn_Ici_of_monotoneOn_convexOn hψ_mono hψ_conv
  have hψ_cont0 : ContinuousWithinAt ψ (Set.Ici 0) 0 := hψ_cont 0 (Set.mem_Ici.mpr le_rfl)
  set P : H →L[ℂ] H := (1 - ν) • X + ν • Y
  set Q : H →L[ℂ] H := (1 - ν) • cfc ψ X + ν • cfc ψ Y
  have hP_nn : 0 ≤ P := add_nonneg (smul_nonneg h1ν0 hX) (smul_nonneg hν0 hY)
  have hcfcX_nn : 0 ≤ cfc ψ X :=
    cfc_nonneg fun t ht ↦ hψ_nn t (spectrum_nonneg_of_nonneg hX ht)
  have hcfcY_nn : 0 ≤ cfc ψ Y :=
    cfc_nonneg fun t ht ↦ hψ_nn t (spectrum_nonneg_of_nonneg hY ht)
  have hQ_nn : 0 ≤ Q := add_nonneg (smul_nonneg h1ν0 hcfcX_nn) (smul_nonneg hν0 hcfcY_nn)
  have hQ_sa : IsSelfAdjoint Q :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hQ_nn).isSelfAdjoint
  have hP_sa : IsSelfAdjoint P :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hP_nn).isSelfAdjoint
  have hunit : ∀ ξ : H, ‖ξ‖ = 1 →
      ψ (RCLike.re ⟪ξ, P ξ⟫_ℂ) ≤ ‖Q‖ - min ν (1 - ν) * midpointConvexityGapInf ψ X Y := by
    intro ξ hξ
    have ha : 0 ≤ RCLike.re ⟪ξ, X ξ⟫_ℂ := re_inner_nonneg_of_le_zero hX ξ
    have hb : 0 ≤ RCLike.re ⟪ξ, Y ξ⟫_ℂ := re_inner_nonneg_of_le_zero hY ξ
    have hP_re : RCLike.re ⟪ξ, P ξ⟫_ℂ =
        (1 - ν) * RCLike.re ⟪ξ, X ξ⟫_ℂ + ν * RCLike.re ⟪ξ, Y ξ⟫_ℂ := by
      dsimp only [P]
      rw [add_apply, inner_add_right, map_add, re_inner_real_smul, re_inner_real_smul]
    have hsc := map_weighted_add_midpoint_le hψ_conv ha hb hν0 hν1
    rw [← hP_re, ← midpointConvexityGap_apply] at hsc
    have hgap : min ν (1 - ν) * midpointConvexityGapInf ψ X Y ≤
        min ν (1 - ν) * midpointConvexityGap ψ X Y ξ :=
      mul_le_mul_of_nonneg_left (midpointConvexityGapInf_le hX hY hψ_conv hξ) hmin_nn
    have hmpX := ContinuousLinearMap.map_re_inner_le_re_inner_cfc_of_nonneg hX hψ_conv hψ_cont0 hξ
    have hmpY := ContinuousLinearMap.map_re_inner_le_re_inner_cfc_of_nonneg hY hψ_conv hψ_cont0 hξ
    have hQ_re : (1 - ν) * RCLike.re ⟪ξ, cfc ψ X ξ⟫_ℂ + ν * RCLike.re ⟪ξ, cfc ψ Y ξ⟫_ℂ =
        RCLike.re ⟪ξ, Q ξ⟫_ℂ := by
      dsimp only [Q]
      rw [add_apply, inner_add_right, map_add, re_inner_real_smul, re_inner_real_smul]
    have hQ_le : RCLike.re ⟪ξ, Q ξ⟫_ℂ ≤ ‖Q‖ := by
      have hn := Q.norm_inner_apply_self_le_numericalRadius ξ
      rw [hξ, one_pow, mul_one, hQ_sa.numericalRadius_eq_opNorm] at hn
      exact (RCLike.re_le_norm _).trans hn
    linarith [mul_le_mul_of_nonneg_left hmpX h1ν0, mul_le_mul_of_nonneg_left hmpY hν0]
  obtain ⟨ξ, hξ_norm, hξ_tend⟩ := P.exists_norm_eq_one_tendsto_numericalRadius
  rw [hP_sa.numericalRadius_eq_opNorm] at hξ_tend
  have hnorm_eq : (fun n ↦ ‖⟪P (ξ n), ξ n⟫_ℂ‖) = fun n ↦ RCLike.re ⟪ξ n, P (ξ n)⟫_ℂ := by
    ext n
    have hsym := hP_sa.isSymmetric.apply_clm (ξ n) (ξ n)
    have hmem := P.inner_apply_self_mem_numericalRange (hξ_norm n)
    obtain ⟨him, hre⟩ := (ContinuousLinearMap.isPositive_iff_numericalRange P).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hP_nn) _ hmem
    rw [hsym]
    have hreal : (⟪ξ n, P (ξ n)⟫_ℂ : ℂ) = ((⟪ξ n, P (ξ n)⟫_ℂ).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hre]
    rfl
  rw [hnorm_eq] at hξ_tend
  have hmem_Ici : ∀ n, RCLike.re ⟪ξ n, P (ξ n)⟫_ℂ ∈ Set.Ici (0 : ℝ) :=
    fun n ↦ re_inner_nonneg_of_le_zero hP_nn (ξ n)
  have hψ_tend : Tendsto (fun n ↦ ψ (RCLike.re ⟪ξ n, P (ξ n)⟫_ℂ)) atTop (𝓝 (ψ ‖P‖)) :=
    (hψ_cont ‖P‖ (norm_nonneg P)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hξ_tend
        (Filter.Eventually.of_forall hmem_Ici))
  exact le_of_tendsto' hψ_tend fun n ↦ hunit (ξ n) (hξ_norm n)

/-- Weighted four-operator numerical-radius square bound via Dragomir Cauchy–Schwarz,
Hölder–McCarthy, and the scalar arithmetic-geometric mean inequality. -/
private lemma numericalRadius_four_comp_sq_le_norm_weightedAdd (A B C D : H →L[ℂ] H)
    {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    (D ∘L C ∘L B ∘L A).numericalRadius ^ 2 ≤
      ‖(1 - ν) • ((B ∘L A).modulus ^ (2 / (1 - ν))) +
          ν • (((D ∘L C)†).modulus ^ (2 / ν))‖ := by
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν.2
  set X : H →L[ℂ] H := (B ∘L A).modulus ^ (2 / (1 - ν))
  set Y : H →L[ℂ] H := ((D ∘L C)†).modulus ^ (2 / ν)
  set P : H →L[ℂ] H := (1 - ν) • X + ν • Y
  have hX_nn : 0 ≤ X := CFC.rpow_nonneg
  have hY_nn : 0 ≤ Y := CFC.rpow_nonneg
  have hX_pow : X ^ (1 - ν) = (B ∘L A).modulus ^ 2 := by
    dsimp only [X]
    rw [CFC.rpow_rpow_of_exponent_nonneg (B ∘L A).modulus (2 / (1 - ν)) (1 - ν)
        (div_nonneg zero_le_two h1ν_pos.le) h1ν_pos.le (B ∘L A).modulus_nonneg,
      div_mul_cancel₀ 2 h1ν_pos.ne', ← modulus_sq_eq_rpow_two]
  have hY_pow : Y ^ ν = ((D ∘L C)†).modulus ^ 2 := by
    dsimp only [Y]
    rw [CFC.rpow_rpow_of_exponent_nonneg ((D ∘L C)†).modulus (2 / ν) ν
        (div_nonneg zero_le_two hν.1.le) hν.1.le ((D ∘L C)†).modulus_nonneg,
      div_mul_cancel₀ 2 hν.1.ne', ← modulus_sq_eq_rpow_two]
  have hw_le : (D ∘L C ∘L B ∘L A).numericalRadius ≤ √‖P‖ := by
    rw [ContinuousLinearMap.numericalRadius_le_iff (Real.sqrt_nonneg _)]
    intro ξ hξ
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hdrag := norm_inner_four_comp_sq_le A B C D ξ
    rw [← hX_pow, ← hY_pow] at hdrag
    have hhmX := ContinuousLinearMap.re_inner_le_rpow hX_nn h1ν_pos (sub_le_self 1 hν.1.le) hξ
    have hhmY := ContinuousLinearMap.re_inner_le_rpow hY_nn hν.1 hν.2.le hξ
    have ha_nn : 0 ≤ RCLike.re ⟪ξ, X ξ⟫_ℂ := re_inner_nonneg_of_le_zero hX_nn ξ
    have hb_nn : 0 ≤ RCLike.re ⟪ξ, Y ξ⟫_ℂ := re_inner_nonneg_of_le_zero hY_nn ξ
    have hYpow_nn : 0 ≤ Y ^ ν := CFC.rpow_nonneg
    have hprod_le : RCLike.re ⟪ξ, (X ^ (1 - ν)) ξ⟫_ℂ * RCLike.re ⟪ξ, (Y ^ ν) ξ⟫_ℂ ≤
        (RCLike.re ⟪ξ, X ξ⟫_ℂ) ^ (1 - ν) * (RCLike.re ⟪ξ, Y ξ⟫_ℂ) ^ ν :=
      mul_le_mul hhmX hhmY (re_inner_nonneg_of_le_zero hYpow_nn ξ) (Real.rpow_nonneg ha_nn _)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1ν_pos.le hν.1.le ha_nn hb_nn
      (sub_add_cancel 1 ν)
    have hP_re : (1 - ν) * RCLike.re ⟪ξ, X ξ⟫_ℂ + ν * RCLike.re ⟪ξ, Y ξ⟫_ℂ =
        RCLike.re ⟪ξ, P ξ⟫_ℂ := by
      dsimp only [P]
      rw [add_apply, inner_add_right, map_add, re_inner_real_smul, re_inner_real_smul]
    have hP_norm : RCLike.re ⟪ξ, P ξ⟫_ℂ ≤ ‖P‖ := by
      calc RCLike.re ⟪ξ, P ξ⟫_ℂ ≤ ‖⟪ξ, P ξ⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖ξ‖ * ‖P ξ‖ := norm_inner_le_norm (𝕜 := ℂ) ξ (P ξ)
        _ ≤ 1 * (‖P‖ * 1) := by
          rw [hξ, one_mul]
          simpa [hξ] using P.le_opNorm ξ
        _ = ‖P‖ := by ring
    exact hdrag.trans (hprod_le.trans (hamgm.trans (hP_re.le.trans hP_norm)))
  calc (D ∘L C ∘L B ∘L A).numericalRadius ^ 2
      ≤ (√‖P‖) ^ 2 := pow_le_pow_left₀ (ContinuousLinearMap.numericalRadius_nonneg _) hw_le 2
    _ = ‖P‖ := Real.sq_sqrt (norm_nonneg P)

end Helpers

/-! ### Separated-Spectrum Furuichi Refinements -/

/-- Separated-spectrum Furuichi midpoint Kantorovich-type refinement for the numerical radius of a
four-operator product under a nonnegative nondecreasing convex function vanishing at `0`. -/
theorem thm_Boshra22 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B C D : H →L[ℂ] H) {m' M' : ℝ} (hm' : 0 < m') (hM' : m' ≤ M')
    (hsep :
      ((B ∘L A).modulus ^ 2 ≤ m' • (1 : H →L[ℂ] H) ∧
        M' • (1 : H →L[ℂ] H) ≤ ((D ∘L C)†).modulus ^ 2) ∨
      (((D ∘L C)†).modulus ^ 2 ≤ m' • (1 : H →L[ℂ] H) ∧
        M' • (1 : H →L[ℂ] H) ≤ (B ∘L A).modulus ^ 2))
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t)
    (hψ0 : ψ 0 = 0) :
    ψ (D ∘L C ∘L B ∘L A).numericalRadius ≤
      (1 / (2 * furuichiGamma m' M')) *
        ‖cfc ψ ((B ∘L A).modulus ^ 2) + cfc ψ (((D ∘L C)†).modulus ^ 2)‖ := by
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton, hψ0,
      Subsingleton.elim (cfc ψ ((B ∘L A).modulus ^ 2) + cfc ψ (((D ∘L C)†).modulus ^ 2)) 0,
      norm_zero, mul_zero]
  · set X : H →L[ℂ] H := (B ∘L A).modulus ^ 2
    set Y : H →L[ℂ] H := ((D ∘L C)†).modulus ^ 2
    have hX_nn : 0 ≤ X := modulus_sq_nonneg (B ∘L A)
    have hY_nn : 0 ≤ Y := modulus_sq_nonneg ((D ∘L C)†)
    have hγ_ge : 1 ≤ furuichiGamma m' M' := one_le_furuichiGamma hm' hM'
    have hγ_pos : 0 < furuichiGamma m' M' := furuichiGamma_pos hm' hM'
    have hα0 : 0 ≤ 1 / furuichiGamma m' M' := div_nonneg zero_le_one hγ_pos.le
    set Mmid : H →L[ℂ] H := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y
    have hMmid_nn : 0 ≤ Mmid :=
      add_nonneg (smul_nonneg (by norm_num) hX_nn) (smul_nonneg (by norm_num) hY_nn)
    have hw_le : (D ∘L C ∘L B ∘L A).numericalRadius ≤ (1 / furuichiGamma m' M') * ‖Mmid‖ := by
      rw [ContinuousLinearMap.numericalRadius_le_iff (mul_nonneg hα0 (norm_nonneg Mmid))]
      intro ξ hξ
      set σ : ℝ := RCLike.re ⟪ξ, X ξ⟫_ℂ
      set τ : ℝ := RCLike.re ⟪ξ, Y ξ⟫_ℂ
      have hσ_nn : 0 ≤ σ := re_inner_nonneg_of_le_zero hX_nn ξ
      have hτ_nn : 0 ≤ τ := re_inner_nonneg_of_le_zero hY_nn ξ
      have hmin_nn : 0 ≤ min σ τ := le_min hσ_nn hτ_nn
      have hbounds : min σ τ ≤ m' ∧ M' ≤ max σ τ := by
        rcases hsep with ⟨hXm', hM'Y⟩ | ⟨hYm', hM'X⟩
        · have h1 : σ ≤ m' :=
            (re_inner_le_of_op_le hXm' ξ).trans_eq (re_inner_real_smul_one m' hξ)
          have h2 : M' ≤ τ :=
            (re_inner_real_smul_one M' hξ).symm.trans_le (re_inner_le_of_op_le hM'Y ξ)
          exact ⟨(min_le_left σ τ).trans h1, h2.trans (le_max_right σ τ)⟩
        · have h1 : τ ≤ m' :=
            (re_inner_le_of_op_le hYm' ξ).trans_eq (re_inner_real_smul_one m' hξ)
          have h2 : M' ≤ σ :=
            (re_inner_real_smul_one M' hξ).symm.trans_le (re_inner_le_of_op_le hM'X ξ)
          exact ⟨(min_le_right σ τ).trans h1, h2.trans (le_max_left σ τ)⟩
      have hfuru := furuichiGamma_mul_sqrt_le_arithMean hm' hM' hmin_nn hbounds.1 hbounds.2
      have hsqrt_le : √(σ * τ) ≤ (1 / furuichiGamma m' M') * ((σ + τ) / 2) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hγ_pos]
        exact hfuru
      have hmid_re : (σ + τ) / 2 = RCLike.re ⟪ξ, Mmid ξ⟫_ℂ := by
        dsimp only [Mmid, σ, τ]
        rw [add_apply, inner_add_right, map_add, re_inner_real_smul, re_inner_real_smul]
        ring
      have hmid_norm : RCLike.re ⟪ξ, Mmid ξ⟫_ℂ ≤ ‖Mmid‖ := by
        calc RCLike.re ⟪ξ, Mmid ξ⟫_ℂ ≤ ‖⟪ξ, Mmid ξ⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖ξ‖ * ‖Mmid ξ‖ := norm_inner_le_norm (𝕜 := ℂ) ξ (Mmid ξ)
          _ ≤ 1 * (‖Mmid‖ * 1) := by
            rw [hξ, one_mul]
            simpa [hξ] using Mmid.le_opNorm ξ
          _ = ‖Mmid‖ := by ring
      exact (norm_inner_four_comp_le_sqrt A B C D ξ).trans
        (hsqrt_le.trans (mul_le_mul_of_nonneg_left (hmid_re.le.trans hmid_norm) hα0))
    have hα1 : 1 / furuichiGamma m' M' ≤ 1 := (div_le_one hγ_pos).mpr hγ_ge
    have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
      Real.continuousOn_Ici_of_monotoneOn_convexOn hψ_mono hψ_conv
    have hMmid_eq : Mmid = (1 - (1 / 2 : ℝ)) • X + (1 / 2 : ℝ) • Y := by
      dsimp only [Mmid]
      norm_num
    have hcfc_le := ContinuousLinearMap.norm_cfc_weightedAdd_le hX_nn hY_nn
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩ hψ_conv hψ_mono hψ_nn
    rw [← hMmid_eq] at hcfc_le
    have hnorm_half : ‖(1 - (1 / 2 : ℝ)) • cfc ψ X + (1 / 2 : ℝ) • cfc ψ Y‖ =
        (1 / 2 : ℝ) * ‖cfc ψ X + cfc ψ Y‖ := by
      rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← smul_add, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
    calc ψ (D ∘L C ∘L B ∘L A).numericalRadius
        ≤ ψ ((1 / furuichiGamma m' M') * ‖Mmid‖) :=
          hψ_mono (ContinuousLinearMap.numericalRadius_nonneg _)
            (mul_nonneg hα0 (norm_nonneg Mmid)) hw_le
      _ ≤ (1 / furuichiGamma m' M') * ψ ‖Mmid‖ :=
          map_mul_le_of_convexOn_zero hψ_conv hψ0 hα0 hα1 (norm_nonneg Mmid)
      _ = (1 / furuichiGamma m' M') * ‖cfc ψ Mmid‖ := by
          rw [ContinuousLinearMap.norm_cfc_of_monotoneOn hMmid_nn hψ_cont hψ_mono hψ_nn]
      _ ≤ (1 / furuichiGamma m' M') * ((1 / 2 : ℝ) * ‖cfc ψ X + cfc ψ Y‖) :=
          mul_le_mul_of_nonneg_left (hcfc_le.trans_eq hnorm_half) hα0
      _ = (1 / (2 * furuichiGamma m' M')) * ‖cfc ψ X + cfc ψ Y‖ := by ring

/-- Two-sided Furuichi `expR` bounds comparing the Kubo–Ando weighted geometric mean and weighted
arithmetic mean of separated strictly positive operators on a complex Hilbert space. -/
theorem cor_Boshra33 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T S : H →L[ℂ] H} {ν r₁ r₂ m m' M' M : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (hr₁ : r₁ ∈ Set.Ico (-1 : ℝ) 0)
    (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1) (hm : 0 < m) (hmm' : m ≤ m')
    (hm'M' : m' < M') (hM'M : M' ≤ M)
    (hsep :
      (m • (1 : H →L[ℂ] H) ≤ T ∧ T ≤ m' • (1 : H →L[ℂ] H) ∧
        M' • (1 : H →L[ℂ] H) ≤ S ∧ S ≤ M • (1 : H →L[ℂ] H)) ∨
      (m • (1 : H →L[ℂ] H) ≤ S ∧ S ≤ m' • (1 : H →L[ℂ] H) ∧
        M' • (1 : H →L[ℂ] H) ≤ T ∧ T ≤ M • (1 : H →L[ℂ] H))) :
    CStarAlgebra.expR r₁ (ν * (1 - ν) / 2 * ((M' / m' - 1) / (M' / m')) ^ 2) •
        CStarAlgebra.weightedGeomMean ν T S ≤
      CStarAlgebra.weightedArithMean ν T S ∧
    CStarAlgebra.weightedArithMean ν T S ≤
      CStarAlgebra.expR r₂ (ν * (1 - ν) / 2 * (M / m - 1) ^ 2) •
        CStarAlgebra.weightedGeomMean ν T S := by
  have hM'_pos : 0 < M' := (hm.trans_le hmm').trans hm'M'
  have halg : ∀ c : ℝ, c • (1 : H →L[ℂ] H) = algebraMap ℝ (H →L[ℂ] H) c :=
    fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
  have hsep_alg :
      (algebraMap ℝ (H →L[ℂ] H) m ≤ T ∧ T ≤ algebraMap ℝ (H →L[ℂ] H) m' ∧
        algebraMap ℝ (H →L[ℂ] H) M' ≤ S ∧ S ≤ algebraMap ℝ (H →L[ℂ] H) M) ∨
      (algebraMap ℝ (H →L[ℂ] H) m ≤ S ∧ S ≤ algebraMap ℝ (H →L[ℂ] H) m' ∧
        algebraMap ℝ (H →L[ℂ] H) M' ≤ T ∧ T ≤ algebraMap ℝ (H →L[ℂ] H) M) := by
    simp only [← halg]
    exact hsep
  have hT_sp : IsStrictlyPositive T := by
    rcases hsep_alg with ⟨hmT, -, -, -⟩ | ⟨-, -, hM'T, -⟩
    · exact IsStrictlyPositive.of_le (isStrictlyPositive_algebraMap hm) hmT
    · exact IsStrictlyPositive.of_le (isStrictlyPositive_algebraMap hM'_pos) hM'T
  have hS_sp : IsStrictlyPositive S := by
    rcases hsep_alg with ⟨-, -, hM'S, -⟩ | ⟨hmS, -, -, -⟩
    · exact IsStrictlyPositive.of_le (isStrictlyPositive_algebraMap hM'_pos) hM'S
    · exact IsStrictlyPositive.of_le (isStrictlyPositive_algebraMap hm) hmS
  exact ⟨CStarAlgebra.expR_smul_weightedGeomMean_le_weightedArithMean
      hm hmm' hm'M' hM'M hT_sp hS_sp hν hr₁ hsep_alg,
    CStarAlgebra.weightedArithMean_le_expR_smul_weightedGeomMean
      hm hmm' hm'M' hM'M hT_sp hS_sp hν hr₂ hsep_alg⟩

/-! ### Midpoint-Convexity Refinements of Convex Numerical-Radius Inequalities -/

/-- Weighted convex numerical-radius square refinement for a four-operator product subtracting the
unit-sphere midpoint convexity remainder `min ν (1 - ν) * midpointConvexityGapInf ψ ...`. -/
theorem thm_mohmmm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (A B C D : H →L[ℂ] H) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ ((D ∘L C ∘L B ∘L A).numericalRadius ^ 2) ≤
      ‖(1 - ν) • cfc ψ ((B ∘L A).modulus ^ (2 / (1 - ν))) +
          ν • cfc ψ (((D ∘L C)†).modulus ^ (2 / ν))‖ -
        min ν (1 - ν) *
          midpointConvexityGapInf ψ
            ((B ∘L A).modulus ^ (2 / (1 - ν)))
            (((D ∘L C)†).modulus ^ (2 / ν)) := by
  have hX_nn : 0 ≤ (B ∘L A).modulus ^ (2 / (1 - ν)) := CFC.rpow_nonneg
  have hY_nn : 0 ≤ ((D ∘L C)†).modulus ^ (2 / ν) := CFC.rpow_nonneg
  have hw2 := numericalRadius_four_comp_sq_le_norm_weightedAdd A B C D hν
  have hmono_step : ψ ((D ∘L C ∘L B ∘L A).numericalRadius ^ 2) ≤
      ψ ‖(1 - ν) • ((B ∘L A).modulus ^ (2 / (1 - ν))) +
          ν • (((D ∘L C)†).modulus ^ (2 / ν))‖ :=
    hψ_mono (sq_nonneg _) (norm_nonneg _) hw2
  exact hmono_step.trans
    (map_norm_weightedAdd_le_sub_midpointConvexityGapInf hX_nn hY_nn hν hψ_conv hψ_mono hψ_nn)

/-- Polar-factor form of the midpoint-convexity numerical-radius refinement for arbitrary bounded
operators `T` and nonnegative exponents `0 ≤ α`, `0 ≤ β`. -/
theorem cor_maka1_polar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H) {α β ν : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ ((T.polarFactor ∘L (T.modulus ^ β) ∘L T.polarFactor ∘L (T.modulus ^ α)).numericalRadius ^
        2) ≤
      ‖(1 - ν) • cfc ψ (T.modulus ^ (2 * β / (1 - ν))) +
          ν • cfc ψ ((T†).modulus ^ (2 * α / ν))‖ -
        min ν (1 - ν) *
          midpointConvexityGapInf ψ
            (T.modulus ^ (2 * β / (1 - ν)))
            ((T†).modulus ^ (2 * α / ν)) := by
  set M : H →L[ℂ] H := T.polarFactor ∘L (T.modulus ^ β) ∘L T.polarFactor ∘L (T.modulus ^ α)
  set X : H →L[ℂ] H := T.modulus ^ (2 * β / (1 - ν))
  set Y : H →L[ℂ] H := (T†).modulus ^ (2 * α / ν)
  have hX_nn : 0 ≤ X := CFC.rpow_nonneg
  have hY_nn : 0 ≤ Y := CFC.rpow_nonneg
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν.2
  have hM_eq :
      M = T.polarFactor ∘L (((T.modulus ^ β) ∘L ((T†).modulus ^ α)) ∘L T.polarFactor) := by
    have hint := T.polarFactor_comp_rpow_modulus hα
    ext x
    change T.polarFactor ((T.modulus ^ β) ((T.polarFactor ∘L (T.modulus ^ α)) x)) =
      T.polarFactor (((T.modulus ^ β) ∘L ((T†).modulus ^ α)) (T.polarFactor x))
    rw [hint]
    rfl
  have hU_le : ‖T.polarFactor‖ ≤ 1 := T.norm_polarFactor_le_one
  have hM_norm : ‖M‖ ≤ ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ := by
    rw [hM_eq]
    calc ‖T.polarFactor ∘L (((T.modulus ^ β) ∘L ((T†).modulus ^ α)) ∘L T.polarFactor)‖
        ≤ ‖T.polarFactor‖ * ‖((T.modulus ^ β) ∘L ((T†).modulus ^ α)) ∘L T.polarFactor‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T.polarFactor‖ * (‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ * ‖T.polarFactor‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 1 * (‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ * 1) :=
          mul_le_mul hU_le (mul_le_mul_of_nonneg_left hU_le (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖(T.modulus ^ β) ∘L ((T†).modulus ^ α)‖ := by ring
  set p : ℝ := 1 / (1 - ν)
  set q : ℝ := 1 / ν
  have hp_gt : 1 < p := one_lt_one_div h1ν_pos (sub_lt_self 1 hν.1)
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
    dsimp [p, q]
    rw [one_div, one_div, inv_inv, inv_inv, sub_add_cancel]
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hq_pos : 0 < q := one_div_pos.mpr hν.1
  have hX_s : X ^ ((1 / 2 : ℝ) / p) = T.modulus ^ β := by
    dsimp only [X]
    rw [CFC.rpow_rpow_of_exponent_nonneg T.modulus (2 * β / (1 - ν)) ((1 / 2 : ℝ) / p)
        (div_nonneg (mul_nonneg zero_le_two hβ) h1ν_pos.le)
        (div_nonneg (by norm_num) hp_pos.le) T.modulus_nonneg]
    congr 1
    dsimp [p]
    field_simp [h1ν_pos.ne']
  have hY_s : Y ^ ((1 / 2 : ℝ) / q) = (T†).modulus ^ α := by
    dsimp only [Y]
    rw [CFC.rpow_rpow_of_exponent_nonneg (T†).modulus (2 * α / ν) ((1 / 2 : ℝ) / q)
        (div_nonneg (mul_nonneg zero_le_two hα) hν.1.le)
        (div_nonneg (by norm_num) hq_pos.le) (T†).modulus_nonneg]
    congr 1
    dsimp [q]
    field_simp [hν.1.ne']
  have hyoung := CStarAlgebra.norm_rpow_mul_rpow_le_young_rpow hpq
    hX_nn hY_nn (s := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hX_s, hY_s, ContinuousLinearMap.mul_def,
    show 1 / p = 1 - ν by dsimp [p]; rw [one_div_one_div],
    show 1 / q = ν by dsimp [q]; rw [one_div_one_div]] at hyoung
  have hw_le : M.numericalRadius ≤ ‖(1 - ν) • X + ν • Y‖ ^ (1 / 2 : ℝ) :=
    M.numericalRadius_le_opNorm.trans (hM_norm.trans hyoung)
  have hw2_le : M.numericalRadius ^ 2 ≤ ‖(1 - ν) • X + ν • Y‖ := by
    calc M.numericalRadius ^ 2
        ≤ (‖(1 - ν) • X + ν • Y‖ ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ M.numericalRadius_nonneg hw_le 2
      _ = ‖(1 - ν) • X + ν • Y‖ := by
          rw [← Real.rpow_two (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul (norm_nonneg _)]
          norm_num
  exact (hψ_mono (sq_nonneg _) (norm_nonneg _) hw2_le).trans
    (map_norm_weightedAdd_le_sub_midpointConvexityGapInf hX_nn hY_nn hν hψ_conv hψ_mono hψ_nn)

/-- Invertible-operator form of the midpoint-convexity numerical-radius refinement for
`T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1))` with `0 ≤ α` and `0 ≤ β`. -/
private lemma isStrictlyPositive_modulus_of_isUnit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsUnit T) :
    IsStrictlyPositive T.modulus := by
  have hsq : T.modulus * T.modulus = star T * T := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      ← ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint]
  have hu : IsUnit (T.modulus * T.modulus) := hsq ▸ hT.star.mul hT
  obtain ⟨u, hu_eq⟩ := hu
  have hcomm : (u⁻¹ : (H →L[ℂ] H)ˣ) * T.modulus = T.modulus * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
    have h1 : T.modulus * (u : H →L[ℂ] H) = (u : H →L[ℂ] H) * T.modulus := by
      rw [hu_eq, mul_assoc]
    calc (u⁻¹ : (H →L[ℂ] H)ˣ) * T.modulus
        = (u⁻¹ : (H →L[ℂ] H)ˣ) * T.modulus * ((u : H →L[ℂ] H) * (u⁻¹ : (H →L[ℂ] H)ˣ)) := by
          simp
      _ = (u⁻¹ : (H →L[ℂ] H)ˣ) * (T.modulus * (u : H →L[ℂ] H)) * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
          simp only [mul_assoc]
      _ = (u⁻¹ : (H →L[ℂ] H)ˣ) * ((u : H →L[ℂ] H) * T.modulus) * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
          rw [h1]
      _ = T.modulus * (u⁻¹ : (H →L[ℂ] H)ˣ) := by
          simp [← mul_assoc]
  have hmod_unit : IsUnit T.modulus := isUnit_iff_exists.mpr ⟨T.modulus * (u⁻¹ : (H →L[ℂ] H)ˣ),
    by rw [← mul_assoc, ← hu_eq, Units.mul_inv],
    by rw [mul_assoc, hcomm, ← mul_assoc, ← hu_eq, Units.mul_inv]⟩
  exact hmod_unit.isStrictlyPositive T.modulus_nonneg

theorem cor_maka1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H) (hT : IsUnit T) {α β ν : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ ((T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1))).numericalRadius ^ 2) ≤
      ‖(1 - ν) • cfc ψ (T.modulus ^ (2 * β / (1 - ν))) +
          ν • cfc ψ ((T†).modulus ^ (2 * α / ν))‖ -
        min ν (1 - ν) *
          midpointConvexityGapInf ψ
            (T.modulus ^ (2 * β / (1 - ν)))
            ((T†).modulus ^ (2 * α / ν)) := by
  have hsp : IsStrictlyPositive T.modulus := isStrictlyPositive_modulus_of_isUnit hT
  have hM1 : T.modulus ^ (1 : ℝ) = T.modulus := CFC.rpow_one T.modulus T.modulus_nonneg
  have hfactor : ∀ γ : ℝ, T ∘L (T.modulus ^ (γ - 1)) = T.polarFactor ∘L (T.modulus ^ γ) := by
    intro γ
    have hmul : T.modulus ∘L (T.modulus ^ (γ - 1)) = T.modulus ^ γ := by
      calc T.modulus ∘L (T.modulus ^ (γ - 1))
          = (T.modulus ^ (1 : ℝ)) * (T.modulus ^ (γ - 1)) := by
            rw [hM1, ContinuousLinearMap.mul_def]
        _ = T.modulus ^ γ := by
            rw [← CFC.rpow_add (x := 1) (y := γ - 1) hsp.isUnit, add_sub_cancel]
    calc T ∘L (T.modulus ^ (γ - 1))
        = (T.polarFactor ∘L T.modulus) ∘L (T.modulus ^ (γ - 1)) := by
          rw [T.polarFactor_comp_modulus]
      _ = T.polarFactor ∘L (T.modulus ∘L (T.modulus ^ (γ - 1))) := by
          ext x; simp [ContinuousLinearMap.comp_apply]
      _ = T.polarFactor ∘L (T.modulus ^ γ) := by rw [hmul]
  have hcomp : T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1)) =
      T.polarFactor ∘L (T.modulus ^ β) ∘L T.polarFactor ∘L (T.modulus ^ α) := by
    have h1 := hfactor β
    have h2 := hfactor α
    calc T ∘L (T.modulus ^ (β - 1)) ∘L T ∘L (T.modulus ^ (α - 1))
        = (T ∘L (T.modulus ^ (β - 1))) ∘L (T ∘L (T.modulus ^ (α - 1))) := by
          ext x; simp [ContinuousLinearMap.comp_apply]
      _ = (T.polarFactor ∘L (T.modulus ^ β)) ∘L (T.polarFactor ∘L (T.modulus ^ α)) := by
          rw [h1, h2]
      _ = T.polarFactor ∘L (T.modulus ^ β) ∘L T.polarFactor ∘L (T.modulus ^ α) := by
          ext x; simp [ContinuousLinearMap.comp_apply]
  rw [hcomp]
  exact cor_maka1_polar T hα hβ hν hψ_conv hψ_mono hψ_nn

/-- Symmetric modulus-power midpoint-convexity numerical-radius refinement for
`T† ∘L ((T†).modulus ^ (α + β - 2)) ∘L T` when `0 ≤ α`, `0 ≤ β`, and `2 ≤ α + β`. -/
theorem cor_maka2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H) {α β ν : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 2 ≤ α + β) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ ((T† ∘L ((T†).modulus ^ (α + β - 2)) ∘L T).numericalRadius ^ 2) ≤
      ‖(1 - ν) • cfc ψ (T.modulus ^ (2 * β / (1 - ν))) +
          ν • cfc ψ (T.modulus ^ (2 * α / ν))‖ -
        min ν (1 - ν) *
          midpointConvexityGapInf ψ
            (T.modulus ^ (2 * β / (1 - ν)))
            (T.modulus ^ (2 * α / ν)) := by
  set γ : ℝ := α + β - 2
  have hγ : 0 ≤ γ := sub_nonneg.mpr hαβ
  have hadj_pol : T† ∘L T.polarFactor = T.modulus := by
    have h := congrArg ContinuousLinearMap.adjoint T.adjoint_polarFactor_comp
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      T.adjoint_modulus] at h
    exact h
  have hM1 : T.modulus ^ (1 : ℝ) = T.modulus := CFC.rpow_one T.modulus T.modulus_nonneg
  have hlhs_eq : T† ∘L ((T†).modulus ^ γ) ∘L T = T.modulus ^ (α + β) := by
    have hint := (T.polarFactor_comp_rpow_modulus hγ).symm
    have hrhs_pol : ((T†).modulus ^ γ) ∘L T =
        T.polarFactor ∘L (T.modulus ^ γ) ∘L T.modulus := by
      calc ((T†).modulus ^ γ) ∘L T
          = ((T†).modulus ^ γ) ∘L (T.polarFactor ∘L T.modulus) := by
            rw [T.polarFactor_comp_modulus]
        _ = (((T†).modulus ^ γ) ∘L T.polarFactor) ∘L T.modulus := by
            ext x; simp [ContinuousLinearMap.comp_apply]
        _ = (T.polarFactor ∘L (T.modulus ^ γ)) ∘L T.modulus := by rw [hint]
        _ = T.polarFactor ∘L (T.modulus ^ γ) ∘L T.modulus := by
            ext x; simp [ContinuousLinearMap.comp_apply]
    calc T† ∘L ((T†).modulus ^ γ) ∘L T
        = T† ∘L (T.polarFactor ∘L (T.modulus ^ γ) ∘L T.modulus) := by rw [hrhs_pol]
      _ = (T† ∘L T.polarFactor) ∘L (T.modulus ^ γ) ∘L T.modulus := by
          ext x; simp [ContinuousLinearMap.comp_apply]
      _ = T.modulus ∘L (T.modulus ^ γ) ∘L T.modulus := by rw [hadj_pol]
      _ = (T.modulus ^ (1 : ℝ)) ∘L (T.modulus ^ γ) ∘L (T.modulus ^ (1 : ℝ)) := by rw [hM1]
      _ = (T.modulus ^ (1 : ℝ)) ∘L (T.modulus ^ (γ + 1)) := by
          rw [← ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg hγ zero_le_one]
      _ = T.modulus ^ (1 + (γ + 1)) := by
          rw [← ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg zero_le_one
            (add_nonneg hγ zero_le_one)]
      _ = T.modulus ^ (α + β) := by
          congr 1
          dsimp [γ]
          ring
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν.2
  have hβ_nn : 0 ≤ T.modulus ^ β := CFC.rpow_nonneg
  have hα_nn : 0 ≤ T.modulus ^ α := CFC.rpow_nonneg
  have hprod : (1 : H →L[ℂ] H) ∘L (T.modulus ^ α) ∘L (1 : H →L[ℂ] H) ∘L (T.modulus ^ β) =
      T.modulus ^ (α + β) := by
    have hc : (1 : H →L[ℂ] H) ∘L (T.modulus ^ α) ∘L (1 : H →L[ℂ] H) ∘L (T.modulus ^ β) =
        (T.modulus ^ α) ∘L (T.modulus ^ β) := by
      ext x; simp [ContinuousLinearMap.comp_apply]
    rw [hc, ← ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg hα hβ]
  have hmodβ : ((1 : H →L[ℂ] H) ∘L (T.modulus ^ β)).modulus ^ (2 / (1 - ν)) =
      T.modulus ^ (2 * β / (1 - ν)) := by
    have h1 : (1 : H →L[ℂ] H) ∘L (T.modulus ^ β) = T.modulus ^ β := by
      ext x; simp [ContinuousLinearMap.comp_apply]
    rw [h1, (ContinuousLinearMap.nonneg_iff_isPositive.mp hβ_nn).modulus_eq,
      CFC.rpow_rpow_of_exponent_nonneg T.modulus β (2 / (1 - ν)) hβ
        (div_nonneg zero_le_two h1ν_pos.le) T.modulus_nonneg]
    congr 1
    ring
  have hmodα : (((1 : H →L[ℂ] H) ∘L (T.modulus ^ α))†).modulus ^ (2 / ν) =
      T.modulus ^ (2 * α / ν) := by
    have h1 : (1 : H →L[ℂ] H) ∘L (T.modulus ^ α) = T.modulus ^ α := by
      ext x; simp [ContinuousLinearMap.comp_apply]
    have hsa : IsSelfAdjoint (T.modulus ^ α) :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hα_nn).isSelfAdjoint
    rw [h1, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hα_nn).modulus_eq,
      CFC.rpow_rpow_of_exponent_nonneg T.modulus α (2 / ν) hα
        (div_nonneg zero_le_two hν.1.le) T.modulus_nonneg]
    congr 1
    ring
  have hbase := thm_mohmmm (T.modulus ^ β) 1 (T.modulus ^ α) 1 hν hψ_conv hψ_mono hψ_nn
  rwa [hprod, ← hlhs_eq, hmodβ, hmodα] at hbase

/-- Two-sided modulus-power midpoint-convexity numerical-radius refinement for
`(T.modulus ^ α) ∘L (T ^ 2) ∘L (T.modulus ^ β)`. -/
theorem cor_maka3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H) {α β ν : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ)
    (hψ_mono : MonotoneOn ψ (Set.Ici 0)) (hψ_nn : ∀ t ∈ Set.Ici 0, 0 ≤ ψ t) :
    ψ (((T.modulus ^ α) ∘L (T ^ 2) ∘L (T.modulus ^ β)).numericalRadius ^ 2) ≤
      ‖(1 - ν) • cfc ψ (T.modulus ^ ((2 * β + 2) / (1 - ν))) +
          ν • cfc ψ ((T† ∘L (T.modulus ^ α)).modulus ^ (2 / ν))‖ -
        min ν (1 - ν) *
          midpointConvexityGapInf ψ
            (T.modulus ^ ((2 * β + 2) / (1 - ν)))
            ((T† ∘L (T.modulus ^ α)).modulus ^ (2 / ν)) := by
  have h1ν_pos : 0 < 1 - ν := sub_pos.mpr hν.2
  have hprod : (T.modulus ^ α) ∘L T ∘L T ∘L (T.modulus ^ β) =
      (T.modulus ^ α) ∘L (T ^ 2) ∘L (T.modulus ^ β) := by
    rw [sq, ContinuousLinearMap.mul_def]
    ext x; simp [ContinuousLinearMap.comp_apply]
  have hBA_mod : (T ∘L (T.modulus ^ β)).modulus = T.modulus ^ (β + 1) := by
    symm
    have hβ1_nn : 0 ≤ T.modulus ^ (β + 1) := CFC.rpow_nonneg
    have hβ_nn : 0 ≤ T.modulus ^ β := CFC.rpow_nonneg
    rw [ContinuousLinearMap.eq_modulus_iff]
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hβ1_nn, ?_⟩
    rw [← ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg
      (add_nonneg hβ zero_le_one) (add_nonneg hβ zero_le_one)]
    have hβ_sa : (T.modulus ^ β)† = T.modulus ^ β := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hβ_nn).isSelfAdjoint.star_eq
    have hTT : T† ∘L T = T.modulus ^ (2 : ℝ) :=
      (modulus_sq_eq_adjoint_comp_self T).symm.trans (modulus_sq_eq_rpow_two T)
    calc T.modulus ^ ((β + 1) + (β + 1))
        = T.modulus ^ (β + (2 + β)) := by congr 1; ring
      _ = (T.modulus ^ β) ∘L (T.modulus ^ (2 : ℝ)) ∘L (T.modulus ^ β) := by
          rw [ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg hβ
              (add_nonneg zero_le_two hβ),
            ContinuousLinearMap.rpow_add_of_nonneg T.modulus_nonneg zero_le_two hβ]
      _ = (T ∘L (T.modulus ^ β))† ∘L (T ∘L (T.modulus ^ β)) := by
          rw [ContinuousLinearMap.adjoint_comp, hβ_sa, ← hTT]
          ext x; simp [ContinuousLinearMap.comp_apply]
  have hBA_pow : (T ∘L (T.modulus ^ β)).modulus ^ (2 / (1 - ν)) =
      T.modulus ^ ((2 * β + 2) / (1 - ν)) := by
    rw [hBA_mod, CFC.rpow_rpow_of_exponent_nonneg T.modulus (β + 1) (2 / (1 - ν))
        (add_nonneg hβ zero_le_one) (div_nonneg zero_le_two h1ν_pos.le) T.modulus_nonneg]
    congr 1
    ring
  have hα_cont : ContinuousOn (fun t : ℝ ↦ t ^ α) (spectrum ℝ T.modulus) :=
    (Real.continuous_rpow_const hα).continuousOn
  have hα_adj : (T.modulus ^ α)† = T.modulus ^ α := by
    rw [CFC.rpow_eq_cfc_real T.modulus_nonneg, ← ContinuousLinearMap.star_eq_adjoint,
      cfc_apply (fun t : ℝ ↦ t ^ α) T.modulus T.isSelfAdjoint_modulus hα_cont,
      ← map_star]
    congr 1
  have hDC_adj : ((T.modulus ^ α) ∘L T)† = T† ∘L (T.modulus ^ α) := by
    rw [ContinuousLinearMap.adjoint_comp, hα_adj]
  have hbase := thm_mohmmm (T.modulus ^ β) T T (T.modulus ^ α) hν hψ_conv hψ_mono hψ_nn
  rwa [hprod, hBA_pow, hDC_adj] at hbase

/-! ### Superquadratic and Power Numerical-Radius Refinements -/

/-- Superquadratic numerical-radius refinement subtracting the unit-sphere modulus-dispersion
infimum `superquadraticModulusDispersionInf ψ A`. -/
theorem thm_supqad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {ψ : ℝ → ℝ} (hψ : Real.IsSuperquadratic ψ)
    (hψ_nn : ∀ t ≥ 0, 0 ≤ ψ t) :
    ψ A.numericalRadius ≤ ‖cfc ψ A.modulus‖ - superquadraticModulusDispersionInf ψ A := by
  have h := A.map_numericalRadius_add_iInf_le_norm_cfc_modulus hψ hψ_nn
  rw [← superquadraticModulusDispersionInf_eq_iInf ψ A] at h
  exact le_sub_iff_add_le.mpr h

/-- Power-law (`2 ≤ r`) numerical-radius refinement subtracting `rpowModulusDispersionInf r A`. -/
theorem cor_supqad_rpow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {r : ℝ} (hr : 2 ≤ r) :
    A.numericalRadius ^ r ≤ ‖A‖ ^ r - rpowModulusDispersionInf r A := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_two hr
  have hbase := thm_supqad A (Real.isSuperquadratic_rpow hr) (fun t ht ↦ Real.rpow_nonneg ht r)
  have hcfc : ‖cfc (fun t : ℝ ↦ t ^ r) A.modulus‖ = ‖A‖ ^ r := by
    rw [← CFC.rpow_eq_cfc_real A.modulus_nonneg,
      ContinuousLinearMap.norm_rpow_of_pos A.modulus_nonneg hr_pos, A.norm_modulus]
  rwa [hcfc, superquadraticModulusDispersionInf_rpow r A] at hbase

/-- Quadratic (`r = 2`) square-root numerical-radius refinement interpolating between
`A.numericalRadius` and `‖A‖`. -/
theorem cor_supqad_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) :
    A.numericalRadius ≤ √(‖A‖ ^ 2 - rpowModulusDispersionInf 2 A) ∧
      √(‖A‖ ^ 2 - rpowModulusDispersionInf 2 A) ≤ ‖A‖ := by
  refine ⟨?_, ?_⟩
  · have h2 := cor_supqad_rpow A (le_rfl : (2 : ℝ) ≤ 2)
    rw [Real.rpow_two, Real.rpow_two] at h2
    rw [← Real.sqrt_sq A.numericalRadius_nonneg]
    exact Real.sqrt_le_sqrt h2
  · have hnn : 0 ≤ rpowModulusDispersionInf 2 A := rpowModulusDispersionInf_nonneg 2 A
    calc √(‖A‖ ^ 2 - rpowModulusDispersionInf 2 A)
        ≤ √(‖A‖ ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ hnn)
      _ = ‖A‖ := Real.sqrt_sq (norm_nonneg A)

end Papers.arxiv_2307_11135
