module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Bernhard Farquhar,
   Martin Fuchs, "A small remark on Bernstein's theorem", arXiv:2303.09380 (v1),
   https://arxiv.org/abs/2303.09380. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09380.Caccioppoli

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Directional Gradient Decay in Curved Regions

Directional partial-derivative decay in curved coordinate regions and on the entire plane from
Section 1 (lines 239–270) and Section 3 (lines 424–501) of Michael Bildhauer, Bernhard Farquhar,
and Martin Fuchs, *A small remark on Bernstein's theorem* (`arXiv:2303.09380v1`).

## Main declarations
* `curvedRegionM2`, `curvedRegionM1`, `absCoordStrip`, `absCoordStrip_Ico_zero_eq`,
  `isOpen_absCoordStrip_Ico_zero`, `atTopAbsCoord`, `atTopAbsCoord_curvedRegionM2_neBot`,
  `atTopAbsCoord_curvedRegionM1_neBot`, `atTopAbsCoord_univ_neBot`, `exists_rho_mem_Ioo_of_mu_gt`.
* `rectCutoff`, `rectCutoffGradConst`, `rectCutoffGradConst_pos`, `contDiff_rectCutoff`,
  `hasCompactSupport_rectCutoff`, `tsupport_rectCutoff_subset_absCoordStrip`, `rectCutoff_mem_Icc`,
  `rectCutoff_eq_one_of_mem_absCoordStrip`, `support_partialDeriv_rectCutoff_zero_subset`,
  `support_partialDeriv_rectCutoff_one_subset`, `abs_partialDeriv_rectCutoff_zero_le`,
  `abs_partialDeriv_rectCutoff_one_le`, `volume_real_openRect_le`.
* `liminf_partialDeriv_div_rpow_curvedRegionM1_eq_zero`,
  `liminf_partialDeriv_div_rpow_univ_eq_zero`, `intended_domain_witness_directionalDecay`.

## Source correspondence
* `SmallRemarkBernstein.tex`, Section 1 (lines 244–270) and
  Section 3 (lines 424–501): `\label{27}`, `\label{30}` (`exists_rho_mem_Ioo_of_mu_gt`);
  lines 263–269, 429–431 (`curvedRegionM2`, `curvedRegionM1`, `absCoordStrip`, `atTopAbsCoord`);
  `\label{32}`, line 452 (`rectCutoff`, `rectCutoffGradConst`,
  `support_partialDeriv_rectCutoff_zero_subset`, `support_partialDeriv_rectCutoff_one_subset`,
  `abs_partialDeriv_rectCutoff_zero_le`, `abs_partialDeriv_rectCutoff_one_le`,
  `volume_real_openRect_le`); `\label{28}`, `\label{31}`–`\label{43}`
  (`liminf_partialDeriv_div_rpow_curvedRegionM1_eq_zero`,
  `liminf_partialDeriv_div_rpow_univ_eq_zero`, `intended_domain_witness_directionalDecay`).

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_09380

open Filter InnerProductSpace MeasureTheory PaperLib Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Part 1: Curved Directional Regions, Coordinate Strips, and Filters -/

/-- Upper directional curved region `M_{2, ρ} = {x ∈ ℝ² | |x₀| ≤ 2 |x₁|^(1 / (1 + ρ))}`. -/
def curvedRegionM2 (ρ : ℝ) : Set (TauCeti.CoordinateSpace 2) :=
  {x | |x 0| ≤ 2 * |x 1| ^ (1 / (1 + ρ))}
/-- Definitional unfolding of `curvedRegionM2`. -/
theorem curvedRegionM2_def (ρ : ℝ) :
    curvedRegionM2 ρ = {x | |x 0| ≤ 2 * |x 1| ^ (1 / (1 + ρ))} := by rfl
@[simp, grind =] theorem mem_curvedRegionM2_iff {ρ : ℝ} {x : TauCeti.CoordinateSpace 2} :
    x ∈ curvedRegionM2 ρ ↔ |x 0| ≤ 2 * |x 1| ^ (1 / (1 + ρ)) := by rfl
/-- Lower directional curved region `M_{1, ρ} = {x ∈ ℝ² | |x₁| ≤ 2 |x₀|^(1 + ρ)}`. -/
def curvedRegionM1 (ρ : ℝ) : Set (TauCeti.CoordinateSpace 2) := {x | |x 1| ≤ 2 * |x 0| ^ (1 + ρ)}
/-- Definitional unfolding of `curvedRegionM1`. -/
theorem curvedRegionM1_def (ρ : ℝ) : curvedRegionM1 ρ = {x | |x 1| ≤ 2 * |x 0| ^ (1 + ρ)} := by rfl
@[simp, grind =] theorem mem_curvedRegionM1_iff {ρ : ℝ} {x : TauCeti.CoordinateSpace 2} :
    x ∈ curvedRegionM1 ρ ↔ |x 1| ≤ 2 * |x 0| ^ (1 + ρ) := by rfl
/-- Symmetric coordinate strip `S_{I₁; I₂} = {x ∈ ℝ² | |x₀| ∈ I₁ ∧ |x₁| ∈ I₂}`. -/
def absCoordStrip (I₁ I₂ : Set ℝ) : Set (TauCeti.CoordinateSpace 2) := {x | |x 0| ∈ I₁ ∧ |x 1| ∈ I₂}
/-- Definitional unfolding of `absCoordStrip`. -/
theorem absCoordStrip_def (I₁ I₂ : Set ℝ) :
    absCoordStrip I₁ I₂ = {x | |x 0| ∈ I₁ ∧ |x 1| ∈ I₂} := by rfl
@[simp, grind =] theorem mem_absCoordStrip_iff {I₁ I₂ : Set ℝ} {x : TauCeti.CoordinateSpace 2} :
    x ∈ absCoordStrip I₁ I₂ ↔ |x 0| ∈ I₁ ∧ |x 1| ∈ I₂ := by rfl
/-- Description of `absCoordStrip [0, a) [0, b)` as `{x ∈ ℝ² | |x₀| < a ∧ |x₁| < b}`. -/
theorem absCoordStrip_Ico_zero_eq (a b : ℝ) :
    absCoordStrip (Set.Ico 0 a) (Set.Ico 0 b) =
      {x : TauCeti.CoordinateSpace 2 | |x 0| < a ∧ |x 1| < b} := by ext x; simp [abs_nonneg]
/-- Openness of the open rectangle `absCoordStrip [0, a) [0, b)` in `ℝ²`. -/
theorem isOpen_absCoordStrip_Ico_zero (a b : ℝ) :
    IsOpen (absCoordStrip (Set.Ico 0 a) (Set.Ico 0 b)) := by
  rw [absCoordStrip_Ico_zero_eq]
  exact (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs)
    continuous_const).inter
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const)
/-- Filter on `ℝ²` restricted to `S` along which `|x i| → +∞`. -/
def atTopAbsCoord (i : Fin 2) (S : Set (TauCeti.CoordinateSpace 2)) :
    Filter (TauCeti.CoordinateSpace 2) :=
  Filter.comap (fun x : TauCeti.CoordinateSpace 2 ↦ |x i|) Filter.atTop ⊓ Filter.principal S
/-- Definitional unfolding of `atTopAbsCoord`. -/
theorem atTopAbsCoord_def (i : Fin 2) (S : Set (TauCeti.CoordinateSpace 2)) :
    atTopAbsCoord i S = Filter.comap (fun x : TauCeti.CoordinateSpace 2 ↦ |x i|) Filter.atTop ⊓
      Filter.principal S := by rfl
private lemma eventually_atTopAbsCoord_iff {i : Fin 2} {S : Set (TauCeti.CoordinateSpace 2)}
    {P : TauCeti.CoordinateSpace 2 → Prop} :
    (∀ᶠ x in atTopAbsCoord i S, P x) ↔ ∃ M : ℝ, ∀ x ∈ S, M ≤ |x i| → P x := by
  have hb := (atTop_basis.comap fun x : TauCeti.CoordinateSpace 2 ↦ |x i|).inf_principal S
  rw [atTopAbsCoord_def, hb.eventually_iff]
  simp only [true_and, mem_inter_iff, mem_preimage, mem_Ici]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun x hxS hxM ↦ hM ⟨hxM, hxS⟩⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, fun x ⟨hxM, hxS⟩ ↦ hM x hxS hxM⟩⟩
/-- Nontriviality (`NeBot`) of `atTopAbsCoord 1 (curvedRegionM2 ρ)` witnessed along `coordPt 0 R`.
-/
@[scoped instance] theorem atTopAbsCoord_curvedRegionM2_neBot (ρ : ℝ) :
    (atTopAbsCoord 1 (curvedRegionM2 ρ)).NeBot := by
  refine (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atTop_mono (fun R : ℝ ↦ ?_) tendsto_id),
    tendsto_principal.mpr (Eventually.of_forall fun R : ℝ ↦ ?_)⟩).neBot (f := fun R ↦ coordPt 0 R)
  · simp only [Function.comp_apply, coordPt_one, id_eq]; exact le_abs_self R
  · rw [mem_curvedRegionM2_iff, coordPt_zero, coordPt_one, abs_zero]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg R) _)
/-- Nontriviality (`NeBot`) of `atTopAbsCoord 0 (curvedRegionM1 ρ)` witnessed along `coordPt R 0`.
-/
@[scoped instance] theorem atTopAbsCoord_curvedRegionM1_neBot (ρ : ℝ) :
    (atTopAbsCoord 0 (curvedRegionM1 ρ)).NeBot := by
  refine (tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atTop_mono (fun R : ℝ ↦ ?_) tendsto_id),
    tendsto_principal.mpr (Eventually.of_forall fun R : ℝ ↦ ?_)⟩).neBot (f := fun R ↦ coordPt R 0)
  · simp only [Function.comp_apply, coordPt_zero, id_eq]; exact le_abs_self R
  · rw [mem_curvedRegionM1_iff, coordPt_zero, coordPt_one, abs_zero]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg R) _)
/-- Nontriviality (`NeBot`) of `atTopAbsCoord i Set.univ` for each coordinate index `i : Fin 2`. -/
@[scoped instance] theorem atTopAbsCoord_univ_neBot (i : Fin 2) :
    (atTopAbsCoord i Set.univ).NeBot := by
  fin_cases i
  · exact Filter.neBot_of_le (f := atTopAbsCoord 0 (curvedRegionM1 0))
      (inf_le_inf_left _ (principal_mono.mpr (subset_univ _)))
  · exact Filter.neBot_of_le (f := atTopAbsCoord 1 (curvedRegionM2 0))
      (inf_le_inf_left _ (principal_mono.mpr (subset_univ _)))
private lemma rho_pos_of_div_one_sub_lt {κ₂ ρ : ℝ} (hκ₂₀ : 0 ≤ κ₂) (hκ₂₁ : κ₂ < 1)
    (hρ : κ₂ / (1 - κ₂) < ρ) : 0 < ρ :=
  lt_of_le_of_lt (div_nonneg hκ₂₀ (by linarith)) hρ
/-- Existence of a positive curvature parameter `ρ ∈ (κ₂ / (1 - κ₂), κ₁ (μ₁ - 1))` whenever
`0 < κ₁`, `0 ≤ κ₂ < 1`, and `1 + (1 / κ₁) (κ₂ / (1 - κ₂)) < μ₁`. -/
theorem exists_rho_mem_Ioo_of_mu_gt {κ₁ κ₂ μ₁ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂₀ : 0 ≤ κ₂)
    (hκ₂₁ : κ₂ < 1) (hμκ : 1 + 1 / κ₁ * (κ₂ / (1 - κ₂)) < μ₁) :
    ∃ ρ : ℝ, 0 < ρ ∧ κ₂ / (1 - κ₂) < ρ ∧ ρ < κ₁ * (μ₁ - 1) := by
  have hmul := mul_lt_mul_of_pos_left (by linarith : 1 / κ₁ * (κ₂ / (1 - κ₂)) < μ₁ - 1) hκ₁
  rw [← mul_assoc, mul_one_div_cancel hκ₁.ne', one_mul] at hmul
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between hmul
  exact ⟨ρ, rho_pos_of_div_one_sub_lt hκ₂₀ hκ₂₁ hρ₁, hρ₁, hρ₂⟩

/-! ### Part 2: Anisotropic Rectangular Smooth Cutoffs and 2D Volume Bound -/

private def unitIntervalBump : ContDiffBump (0 : ℝ) where
  rIn := 1; rOut := 3 / 2; rIn_pos := zero_lt_one; rIn_lt_rOut := by norm_num
private lemma bddAbove_range_abs_deriv_unitIntervalBump :
    BddAbove (Set.range fun t : ℝ ↦ |deriv (⇑unitIntervalBump) t|) :=
  ((unitIntervalBump.contDiff (n := ⊤)).continuous_deriv
    (by simp)).abs.bddAbove_range_of_hasCompactSupport
    unitIntervalBump.hasCompactSupport.deriv.abs
private lemma unitIntervalBump_eq_zero_of_gt {R t : ℝ} (hR : 0 < R) (ht : (3 / 2) * R < |t|) :
    unitIntervalBump (R⁻¹ * t) = 0 := by
  apply unitIntervalBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hR, unitIntervalBump]
  dsimp; rw [le_inv_mul_iff₀ hR]; linarith
/-- Anisotropic smooth rectangular cutoff on `ℝ²` equal to `1` on `absCoordStrip [0, R₁] [0, R₂]`
and compactly supported in `absCoordStrip [0, 2 R₁) [0, 2 R₂)` for `0 < R₁` and `0 < R₂`. -/
def rectCutoff (R₁ R₂ : ℝ) (x : TauCeti.CoordinateSpace 2) : ℝ :=
  unitIntervalBump (R₁⁻¹ * x 0) * unitIntervalBump (R₂⁻¹ * x 1)
private lemma rectCutoff_def (R₁ R₂ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    rectCutoff R₁ R₂ x = unitIntervalBump (R₁⁻¹ * x 0) * unitIntervalBump (R₂⁻¹ * x 1) := rfl
/-- Universal positive partial-derivative constant for `rectCutoff`. -/
def rectCutoffGradConst : ℝ :=
  sSup (Set.range fun t : ℝ ↦ |deriv (⇑unitIntervalBump) t|) + 1
/-- Strict positivity of `rectCutoffGradConst`. -/
theorem rectCutoffGradConst_pos : 0 < rectCutoffGradConst := by
  rw [rectCutoffGradConst]
  linarith [le_trans (abs_nonneg (deriv (⇑unitIntervalBump) 0))
    (le_csSup bddAbove_range_abs_deriv_unitIntervalBump ⟨0, rfl⟩)]
private lemma abs_deriv_unitIntervalBump_le (t : ℝ) :
    |deriv (⇑unitIntervalBump) t| ≤ rectCutoffGradConst := by
  rw [rectCutoffGradConst]; linarith [le_csSup bddAbove_range_abs_deriv_unitIntervalBump ⟨t, rfl⟩]
/-- Smoothness (`C^∞`) of `rectCutoff R₁ R₂`. -/
theorem contDiff_rectCutoff (R₁ R₂ : ℝ) : ContDiff ℝ ∞ (rectCutoff R₁ R₂) := by
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hb : ContDiff ℝ ∞ (⇑unitIntervalBump) := unitIntervalBump.contDiff (n := ⊤)
  change ContDiff ℝ ∞ (fun x ↦ unitIntervalBump (R₁⁻¹ * π₀ x) * unitIntervalBump (R₂⁻¹ * π₁ x))
  exact (hb.comp (contDiff_const.mul π₀.contDiff)).mul (hb.comp (contDiff_const.mul π₁.contDiff))
private lemma support_rectCutoff_subset_closedStrip {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    Function.support (rectCutoff R₁ R₂) ⊆
      absCoordStrip (Set.Icc 0 ((3 / 2) * R₁)) (Set.Icc 0 ((3 / 2) * R₂)) := by
  intro x hx; rw [Function.mem_support, rectCutoff_def] at hx
  refine ⟨⟨abs_nonneg _, by_contra fun h ↦ left_ne_zero_of_mul hx
      (unitIntervalBump_eq_zero_of_gt hR₁ (not_le.mp h))⟩,
    ⟨abs_nonneg _, by_contra fun h ↦ right_ne_zero_of_mul hx
      (unitIntervalBump_eq_zero_of_gt hR₂ (not_le.mp h))⟩⟩
private lemma isClosed_absCoordStrip_Icc {a b : ℝ} :
    IsClosed (absCoordStrip (Set.Icc 0 a) (Set.Icc 0 b)) :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
/-- Compact support of `rectCutoff R₁ R₂` for `0 < R₁` and `0 < R₂`. -/
theorem hasCompactSupport_rectCutoff {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    HasCompactSupport (rectCutoff R₁ R₂) := by
  let R := (3 / 2) * R₁ + (3 / 2) * R₂
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    ((support_rectCutoff_subset_closedStrip hR₁ hR₂).trans fun x hx ↦ ?_)
  rw [mem_absCoordStrip_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : (x 0) ^ 2 ≤ ((3 / 2) * R₁) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1.2 2
  have h1 : (x 1) ^ 2 ≤ ((3 / 2) * R₂) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2.2 2
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp only [R]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
/-- For `0 < R₁` and `0 < R₂`, `tsupport (rectCutoff R₁ R₂)` lies inside the open rectangle
`absCoordStrip [0, 2 R₁) [0, 2 R₂)`. -/
theorem tsupport_rectCutoff_subset_absCoordStrip {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    tsupport (rectCutoff R₁ R₂) ⊆
      absCoordStrip (Set.Ico 0 (2 * R₁)) (Set.Ico 0 (2 * R₂)) := by
  refine (closure_minimal (support_rectCutoff_subset_closedStrip hR₁ hR₂)
    isClosed_absCoordStrip_Icc).trans fun x hx ↦ ?_
  rw [mem_absCoordStrip_iff] at hx ⊢
  exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
/-- Values of `rectCutoff R₁ R₂` lie in `[0, 1]`. -/
theorem rectCutoff_mem_Icc (R₁ R₂ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    0 ≤ rectCutoff R₁ R₂ x ∧ rectCutoff R₁ R₂ x ≤ 1 := by
  rw [rectCutoff_def]
  exact ⟨mul_nonneg unitIntervalBump.nonneg unitIntervalBump.nonneg,
    (mul_le_of_le_one_right unitIntervalBump.nonneg unitIntervalBump.le_one).trans
      unitIntervalBump.le_one⟩
/-- For `0 < R₁` and `0 < R₂`, `rectCutoff R₁ R₂` equals `1` on `absCoordStrip [0, R₁] [0, R₂]`. -/
theorem rectCutoff_eq_one_of_mem_absCoordStrip {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {x : TauCeti.CoordinateSpace 2} (hx : x ∈ absCoordStrip (Set.Icc 0 R₁) (Set.Icc 0 R₂)) :
    rectCutoff R₁ R₂ x = 1 := by
  rw [mem_absCoordStrip_iff] at hx; rw [rectCutoff_def]
  have hb : ∀ {R t : ℝ}, 0 < R → |t| ≤ R → unitIntervalBump (R⁻¹ * t) = 1 := fun {R t} hR ht ↦ by
    apply unitIntervalBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hR]
    change R⁻¹ * |t| ≤ 1; rwa [inv_mul_le_iff₀ hR, mul_one]
  rw [hb hR₁ hx.1.2, hb hR₂ hx.2.2, mul_one]
private lemma hasFDerivAt_comp_scaled_proj {g : ℝ → ℝ} (c : ℝ) (i : Fin 2)
    (x : TauCeti.CoordinateSpace 2) (hg : DifferentiableAt ℝ g (c * x i)) :
    HasFDerivAt (fun y : TauCeti.CoordinateSpace 2 ↦ g (c * y i))
      ((deriv g (c * x i) * c) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  let π : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (hg.hasDerivAt.comp_hasFDerivAt x (π.hasFDerivAt.const_mul c)).congr_fderiv
    (by ext v; simp [π]; ring)
private lemma hasFDerivAt_rectCutoff (R₁ R₂ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    HasFDerivAt (rectCutoff R₁ R₂)
      ((R₁⁻¹ * deriv (⇑unitIntervalBump) (R₁⁻¹ * x 0) * unitIntervalBump (R₂⁻¹ * x 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (unitIntervalBump (R₁⁻¹ * x 0) * (R₂⁻¹ * deriv (⇑unitIntervalBump) (R₂⁻¹ * x 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hb : Differentiable ℝ (⇑unitIntervalBump) :=
    (unitIntervalBump.contDiff (n := ⊤)).differentiable (by simp)
  have hd0 := hasFDerivAt_comp_scaled_proj (g := ⇑unitIntervalBump) R₁⁻¹ 0 x (hb _)
  have hd1 := hasFDerivAt_comp_scaled_proj (g := ⇑unitIntervalBump) R₂⁻¹ 1 x (hb _)
  exact (hd0.mul hd1).congr_fderiv (by ext v; simp; ring)
private lemma partialDeriv_rectCutoff_zero (R₁ R₂ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 0 (rectCutoff R₁ R₂) x =
      R₁⁻¹ * deriv (⇑unitIntervalBump) (R₁⁻¹ * x 0) * unitIntervalBump (R₂⁻¹ * x 1) := by
  simp [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_rectCutoff R₁ R₂ x).fderiv]
private lemma partialDeriv_rectCutoff_one (R₁ R₂ : ℝ) (x : TauCeti.CoordinateSpace 2) :
    Curvilinear.partialDeriv 1 (rectCutoff R₁ R₂) x =
      unitIntervalBump (R₁⁻¹ * x 0) * (R₂⁻¹ * deriv (⇑unitIntervalBump) (R₂⁻¹ * x 1)) := by
  simp [Curvilinear.partialDeriv_eq_fderiv, (hasFDerivAt_rectCutoff R₁ R₂ x).fderiv]
private lemma deriv_unitIntervalBump_eq_zero_of_notMem_Ioo {t : ℝ}
    (ht : |t| ∉ Set.Ioo (1 : ℝ) 2) : deriv (⇑unitIntervalBump) t = 0 := by
  rcases le_or_gt |t| 1 with hle1 | hgt1
  · have hclosed : IsClosed {s : ℝ | deriv (⇑unitIntervalBump) s = 0} :=
      isClosed_eq ((unitIntervalBump.contDiff (n := ⊤)).continuous_deriv (by simp)) continuous_const
    have hIoo : Set.Ioo (-1 : ℝ) 1 ⊆ {s : ℝ | deriv (⇑unitIntervalBump) s = 0} := fun s hs ↦ by
      have hev : (⇑unitIntervalBump) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun u hu ↦
          unitIntervalBump.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨hu.1.le, hu.2.le⟩)
      rw [Set.mem_ofPred_eq, hev.deriv_eq, deriv_const]
    have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hle1
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hmem
    exact closure_minimal hIoo hclosed hmem
  · have hgt32 : (3 : ℝ) / 2 < |t| := by linarith [not_lt.mp fun hlt2 ↦ ht ⟨hgt1, hlt2⟩]
    have hev : (⇑unitIntervalBump) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt32)
        fun u hu ↦ unitIntervalBump.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, unitIntervalBump]; exact le_of_lt hu)
    rw [hev.deriv_eq, deriv_const]
/-- Support of `∂₀ (rectCutoff R₁ R₂)` lies inside `absCoordStrip (R₁, 2 R₁) [0, 2 R₂)`. -/
theorem support_partialDeriv_rectCutoff_zero_subset {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    Function.support (Curvilinear.partialDeriv 0 (rectCutoff R₁ R₂)) ⊆
      absCoordStrip (Set.Ioo R₁ (2 * R₁)) (Set.Ico 0 (2 * R₂)) := by
  intro x hx; rw [Function.mem_support, partialDeriv_rectCutoff_zero] at hx
  have hd0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hIoo : |R₁⁻¹ * x 0| ∈ Set.Ioo (1 : ℝ) 2 :=
    by_contra fun hnot ↦ hd0 (deriv_unitIntervalBump_eq_zero_of_notMem_Ioo hnot)
  rw [abs_mul, abs_inv, abs_of_pos hR₁, Set.mem_Ioo, lt_inv_mul_iff₀ hR₁, inv_mul_lt_iff₀ hR₁,
    mul_one] at hIoo
  refine ⟨⟨hIoo.1, by linarith [hIoo.2]⟩, abs_nonneg _, by_contra fun h ↦ right_ne_zero_of_mul hx
    (unitIntervalBump_eq_zero_of_gt hR₂ (by linarith [not_lt.mp h]))⟩
/-- Support of `∂₁ (rectCutoff R₁ R₂)` lies inside `absCoordStrip [0, 2 R₁) (R₂, 2 R₂)`. -/
theorem support_partialDeriv_rectCutoff_one_subset {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    Function.support (Curvilinear.partialDeriv 1 (rectCutoff R₁ R₂)) ⊆
      absCoordStrip (Set.Ico 0 (2 * R₁)) (Set.Ioo R₂ (2 * R₂)) := by
  intro x hx; rw [Function.mem_support, partialDeriv_rectCutoff_one] at hx
  have hd1 := right_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have hIoo : |R₂⁻¹ * x 1| ∈ Set.Ioo (1 : ℝ) 2 :=
    by_contra fun hnot ↦ hd1 (deriv_unitIntervalBump_eq_zero_of_notMem_Ioo hnot)
  rw [abs_mul, abs_inv, abs_of_pos hR₂, Set.mem_Ioo, lt_inv_mul_iff₀ hR₂, inv_mul_lt_iff₀ hR₂,
    mul_one] at hIoo
  refine ⟨⟨abs_nonneg _, by_contra fun h ↦ left_ne_zero_of_mul hx
    (unitIntervalBump_eq_zero_of_gt hR₁ (by linarith [not_lt.mp h]))⟩,
    ⟨hIoo.1, by linarith [hIoo.2]⟩⟩
/-- Uniform `O(1 / R₁)` bound on `∂₀ (rectCutoff R₁ R₂)` for `0 < R₁`. -/
theorem abs_partialDeriv_rectCutoff_zero_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (x : TauCeti.CoordinateSpace 2) :
    |Curvilinear.partialDeriv 0 (rectCutoff R₁ R₂) x| ≤ rectCutoffGradConst / R₁ := by
  rw [partialDeriv_rectCutoff_zero, abs_mul, abs_mul, abs_inv, abs_of_pos hR₁,
    abs_of_nonneg unitIntervalBump.nonneg, div_eq_inv_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hR₁.le) (abs_nonneg _))
    unitIntervalBump.le_one).trans (mul_le_mul_of_nonneg_left
      (abs_deriv_unitIntervalBump_le _) (inv_nonneg.mpr hR₁.le))
/-- Uniform `O(1 / R₂)` bound on `∂₁ (rectCutoff R₁ R₂)` for `0 < R₂`. -/
theorem abs_partialDeriv_rectCutoff_one_le {R₁ R₂ : ℝ} (hR₂ : 0 < R₂)
    (x : TauCeti.CoordinateSpace 2) :
    |Curvilinear.partialDeriv 1 (rectCutoff R₁ R₂) x| ≤ rectCutoffGradConst / R₂ := by
  rw [partialDeriv_rectCutoff_one, abs_mul, abs_mul, abs_inv, abs_of_pos hR₂,
    abs_of_nonneg unitIntervalBump.nonneg, div_eq_inv_mul]
  exact (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hR₂.le) (abs_nonneg _))
    unitIntervalBump.le_one).trans (mul_le_mul_of_nonneg_left
      (abs_deriv_unitIntervalBump_le _) (inv_nonneg.mpr hR₂.le))
private lemma volume_openRect_eq (R₁ R₂ : ℝ) :
    volume {x : TauCeti.CoordinateSpace 2 | |x 0| < 2 * R₁ ∧ |x 1| < 2 * R₂} =
      ENNReal.ofReal (4 * R₁) * ENNReal.ofReal (4 * R₂) := by
  let B : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Set.Ioo (-(2 * R₁)) (2 * R₁), Set.Ioo (-(2 * R₂)) (2 * R₂)]
  have hpre : {x : TauCeti.CoordinateSpace 2 | |x 0| < 2 * R₁ ∧ |x 1| < 2 * R₂} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo, abs_lt]
  have hmeas : MeasurableSet B :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, Real.volume_Ioo, Real.volume_Ioo]; ring_nf
/-- Two-dimensional Lebesgue measure bound `volume.real {x | |x₀| < 2 R₁ ∧ |x₁| < 2 R₂} ≤ 16 R₁ R₂`
for `0 ≤ R₁` and `0 ≤ R₂`. -/
theorem volume_real_openRect_le {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    volume.real {x : TauCeti.CoordinateSpace 2 | |x 0| < 2 * R₁ ∧ |x 1| < 2 * R₂} ≤
      16 * R₁ * R₂ := by
  rw [measureReal_def, volume_openRect_eq, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]; linarith

/-! ### Part 3: Directional Partial-Derivative Decay -/

private lemma absCoordStrip_subset_curvedRegionM1 {R₁ ρ : ℝ} (hR₁ : 0 < R₁) (hρ : 0 < 1 + ρ) :
    absCoordStrip (Set.Ioo R₁ (2 * R₁)) (Set.Ico 0 (2 * R₁ ^ (1 + ρ))) ⊆ curvedRegionM1 ρ := by
  intro x hx; rw [mem_absCoordStrip_iff] at hx; rw [mem_curvedRegionM1_iff]
  linarith [hx.2.2, Real.rpow_le_rpow hR₁.le hx.1.1.le hρ.le]
private lemma absCoordStrip_subset_curvedRegionM2 {R₁ ρ : ℝ} (hR₁ : 0 < R₁) (hρ : 0 < 1 + ρ) :
    absCoordStrip (Set.Ico 0 (2 * R₁)) (Set.Ioo (R₁ ^ (1 + ρ)) (2 * R₁ ^ (1 + ρ))) ⊆
      curvedRegionM2 ρ := by
  intro x hx; rw [mem_absCoordStrip_iff] at hx; rw [mem_curvedRegionM2_iff]
  have hrp : (R₁ ^ (1 + ρ)) ^ (1 / (1 + ρ)) ≤ |x 1| ^ (1 / (1 + ρ)) :=
    Real.rpow_le_rpow (Real.rpow_pos_of_pos hR₁ _).le hx.2.1.le (by positivity)
  rw [← Real.rpow_mul hR₁.le, mul_one_div_cancel hρ.ne', Real.rpow_one] at hrp; linarith [hx.1.2]
private lemma exists_caccioppoli_exponent_directionalDecay {μ₁ κ₁ κ₂ ρ : ℝ}
    (hμ₁ : 1 < μ₁) (hκ₂₀ : 0 ≤ κ₂) (hκ₂₁ : κ₂ < 1)
    (hρ₁ : κ₂ / (1 - κ₂) < ρ) (hρ₂ : ρ < κ₁ * (μ₁ - 1)) :
    ∃ α : ℝ, -1 / 2 < α ∧ α + 1 - μ₁ / 2 < 0 ∧ ρ + 2 * κ₁ * (α + 1 - μ₁ / 2) < 0 ∧
      1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1) < 0 := by
  have hρ_pos : 0 < ρ := rho_pos_of_div_one_sub_lt hκ₂₀ hκ₂₁ hρ₁
  have hc1 : Continuous (fun α : ℝ ↦ α + 1 - μ₁ / 2) := by fun_prop
  have hc2 : Continuous (fun α : ℝ ↦ ρ + 2 * κ₁ * (α + 1 - μ₁ / 2)) := by fun_prop
  have hc3 : Continuous (fun α : ℝ ↦ 1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1)) := by fun_prop
  have he1 : ∀ᶠ α in 𝓝 (-1 / 2 : ℝ), α + 1 - μ₁ / 2 < 0 :=
    hc1.continuousAt.eventually (gt_mem_nhds (by linarith))
  have he2 : ∀ᶠ α in 𝓝 (-1 / 2 : ℝ), ρ + 2 * κ₁ * (α + 1 - μ₁ / 2) < 0 :=
    hc2.continuousAt.eventually (gt_mem_nhds (by nlinarith))
  have he3 : ∀ᶠ α in 𝓝 (-1 / 2 : ℝ), 1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1) < 0 :=
    hc3.continuousAt.eventually
      (gt_mem_nhds (by linarith [(div_lt_iff₀ (by linarith : 0 < 1 - κ₂)).mp hρ₁, hρ_pos]))
  have hgt : ∀ᶠ α in 𝓝[>] (-1 / 2 : ℝ), -1 / 2 < α := self_mem_nhdsWithin
  exact (hgt.and ((he1.and (he2.and he3)).filter_mono nhdsWithin_le_nhds)).exists
private lemma rpow_div_sq {R b : ℝ} (hR : 0 < R) : R * (R ^ b / R ^ 2) = R ^ (b - 1) := by
  calc R * (R ^ b / R ^ 2)
      = R ^ (1 : ℝ) * (R ^ b * R ^ (-(2 : ℝ))) := by
        rw [Real.rpow_one, div_eq_mul_inv, Real.rpow_neg hR.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ = R ^ (b - 1) := by rw [← Real.rpow_add hR, ← Real.rpow_add hR]; congr 1; ring
private lemma continuous_hessian_quad {f₁ f₂ : ℝ → ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
    {g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hu : ContDiff ℝ 2 u) (hg : Continuous g) :
    Continuous (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![g x, g x]) := by
  let π₀ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : TauCeti.CoordinateSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hgu := hu.continuous_gradient (by norm_num)
  simp_rw [iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]
  exact (((hf₁ : ContDiff ℝ (1 + 1) f₁).deriv'.continuous_deriv_one.comp
    (π₀.continuous.comp hgu)).mul ((π₀.continuous.comp hg).mul (π₀.continuous.comp hg))).add
    (((hf₂ : ContDiff ℝ (1 + 1) f₂).deriv'.continuous_deriv_one.comp
    (π₁.continuous.comp hgu)).mul ((π₁.continuous.comp hg).mul (π₁.continuous.comp hg)))

section DirectionalDecayHelpers
variable {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ}
  {κ₁ κ₂ ρ k c_hat α M₁ M₂ : ℝ}
private lemma hessian_rectCutoff_pointwise_le (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧ deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧ deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hκ₁ : 0 < κ₁) (hκ₂₀ : 0 ≤ κ₂) (hρ : 0 < ρ) (hk : 0 < k) (hc_hat : 0 < c_hat)
    (hα : -1 / 2 < α) (hαμ₁ : α + 1 - μ₁ / 2 < 0)
    (hlow : ∀ x ∈ curvedRegionM1 ρ, M₁ ≤ |x 0| →
      c_hat * |x 0| ^ κ₁ ≤ |Curvilinear.partialDeriv 0 u x|)
    (hhigh : ∀ x ∈ curvedRegionM2 ρ, M₂ ≤ |x 1| →
      |Curvilinear.partialDeriv 0 u x| ≤ 2 * k * |x 1| ^ κ₂)
    {R₁ : ℝ} (hR₁_one : 1 ≤ R₁) (hM₁ : M₁ ≤ R₁) (hM₂ : M₂ ≤ R₁ ^ (1 + ρ))
    (x : TauCeti.CoordinateSpace 2) :
    iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (rectCutoff R₁ (R₁ ^ (1 + ρ))) x, ∇ (rectCutoff R₁ (R₁ ^ (1 + ρ))) x] *
      rectCutoff R₁ (R₁ ^ (1 + ρ)) x ^ (2 * 1 - 2) * directionalEnergyWeight 0 u x ^ (α + 1) ≤
    C₁ * rectCutoffGradConst ^ 2 * (c_hat ^ 2) ^ (α + 1 - μ₁ / 2) *
        (R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) / R₁ ^ 2) +
      C₂ * rectCutoffGradConst ^ 2 * ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1) *
        ((R₁ ^ (1 + ρ)) ^ (2 * κ₂ * (α + 1)) / (R₁ ^ (1 + ρ)) ^ 2) := by
  let R₂ : ℝ := R₁ ^ (1 + ρ); let η := rectCutoff R₁ R₂
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_one
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hR₂_one : 1 ≤ R₂ := Real.one_le_rpow hR₁_one h1ρ_pos.le
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one hR₂_one
  have hw₀_pos := directionalEnergyWeight_pos 0 u x
  rw [show 2 * 1 - 2 = 0 by rfl, pow_zero, mul_one,
    iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂,
    gradient_apply_eq_partialDeriv u x 0, gradient_apply_eq_partialDeriv u x 1,
    gradient_apply_eq_partialDeriv η x 0, gradient_apply_eq_partialDeriv η x 1, add_mul]
  refine add_le_add ?_ ?_
  · by_cases hx0 : Curvilinear.partialDeriv 0 η x = 0
    · rw [hx0, mul_zero, mul_zero, zero_mul]; positivity
    · have hxS₁ := support_partialDeriv_rectCutoff_zero_subset hR₁_pos hR₂_pos hx0
      have hp_lb : c_hat * R₁ ^ κ₁ ≤ |Curvilinear.partialDeriv 0 u x| :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₁_pos.le hxS₁.1.1.le hκ₁.le)
          hc_hat.le).trans (hlow x (absCoordStrip_subset_curvedRegionM1 hR₁_pos h1ρ_pos hxS₁)
            (hM₁.trans hxS₁.1.1.le))
      have hw_lb : c_hat ^ 2 * R₁ ^ (2 * κ₁) ≤ directionalEnergyWeight 0 u x := by
        have hsq := pow_le_pow_left₀ (by positivity) hp_lb 2
        rw [mul_pow, ← Real.rpow_natCast (R₁ ^ κ₁) 2, ← Real.rpow_mul hR₁_pos.le,
          show κ₁ * ((2 : ℕ) : ℝ) = 2 * κ₁ by push_cast; ring] at hsq
        rw [directionalEnergyWeight_apply]; linarith
      have hf₁_le : deriv (deriv f₁) (Curvilinear.partialDeriv 0 u x) *
          directionalEnergyWeight 0 u x ^ (α + 1) ≤
          C₁ * directionalEnergyWeight 0 u x ^ (α + 1 - μ₁ / 2) := by
        have hd := (hdecay₁ (Curvilinear.partialDeriv 0 u x)).2
        rw [show 1 + (Curvilinear.partialDeriv 0 u x) ^ 2 = directionalEnergyWeight 0 u x by
          rw [directionalEnergyWeight_apply, sq_abs]] at hd
        refine (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hw₀_pos.le _)).trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add hw₀_pos, show -μ₁ / 2 + (α + 1) = α + 1 - μ₁ / 2 by ring]
      have hrp_le : directionalEnergyWeight 0 u x ^ (α + 1 - μ₁ / 2) ≤
          (c_hat ^ 2) ^ (α + 1 - μ₁ / 2) * R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hw_lb hαμ₁.le).trans_eq
          (by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR₁_pos.le])
      have hη0_sq : Curvilinear.partialDeriv 0 η x * Curvilinear.partialDeriv 0 η x ≤
          rectCutoffGradConst ^ 2 / R₁ ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _)
          (abs_partialDeriv_rectCutoff_zero_le (R₂ := R₂) hR₁_pos x) 2
        rwa [sq_abs, sq, div_pow] at hsq
      rw [mul_right_comm]
      exact (mul_le_mul (hf₁_le.trans (mul_le_mul_of_nonneg_left hrp_le hC₁.le)) hη0_sq
        (mul_self_nonneg _) (by positivity)).trans_eq (by ring)
  · by_cases hx1 : Curvilinear.partialDeriv 1 η x = 0
    · rw [hx1, mul_zero, mul_zero, zero_mul]; positivity
    · have hxS₂ := support_partialDeriv_rectCutoff_one_subset hR₁_pos hR₂_pos hx1
      have hp_ub : |Curvilinear.partialDeriv 0 u x| ≤ 2 * k * (2 * R₂) ^ κ₂ :=
        (hhigh x (absCoordStrip_subset_curvedRegionM2 hR₁_pos h1ρ_pos hxS₂)
          (hM₂.trans hxS₂.2.1.le)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hxS₂.2.2.le hκ₂₀)
            (by positivity))
      have hw_ub : directionalEnergyWeight 0 u x ≤
          ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) * R₂ ^ (2 * κ₂) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hp_ub 2
        have h1_le : (1 : ℝ) ≤ (2 * R₂) ^ (2 * κ₂) := Real.one_le_rpow (by linarith) (by positivity)
        have hpow_eq : ((2 * R₂) ^ κ₂) ^ 2 = 2 ^ (2 * κ₂) * R₂ ^ (2 * κ₂) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show κ₂ * ((2 : ℕ) : ℝ) = 2 * κ₂ by push_cast; ring,
            Real.mul_rpow zero_le_two hR₂_pos.le]
        rw [directionalEnergyWeight_apply]
        rw [mul_pow, hpow_eq] at hsq; rw [Real.mul_rpow zero_le_two hR₂_pos.le] at h1_le; nlinarith
      have hrp_ub : directionalEnergyWeight 0 u x ^ (α + 1) ≤
          ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1) * R₂ ^ (2 * κ₂ * (α + 1)) :=
        (Real.rpow_le_rpow hw₀_pos.le hw_ub (by linarith)).trans_eq
          (by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR₂_pos.le])
      have hf₂_ub : deriv (deriv f₂) (Curvilinear.partialDeriv 1 u x) ≤ C₂ := by
        have hrp1 := Real.rpow_le_rpow_of_nonpos zero_lt_one
          (by nlinarith : (1 : ℝ) ≤ 1 + (Curvilinear.partialDeriv 1 u x) ^ 2)
          (by linarith : -μ₂ / 2 ≤ 0)
        rw [Real.one_rpow] at hrp1
        exact ((hdecay₂ (Curvilinear.partialDeriv 1 u x)).2).trans (by nlinarith)
      have hη1_sq : Curvilinear.partialDeriv 1 η x * Curvilinear.partialDeriv 1 η x ≤
          rectCutoffGradConst ^ 2 / R₂ ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _)
          (abs_partialDeriv_rectCutoff_one_le (R₁ := R₁) hR₂_pos x) 2
        rwa [sq_abs, sq, div_pow] at hsq
      exact (mul_le_mul (mul_le_mul hf₂_ub hη1_sq (mul_self_nonneg _) hC₂.le) hrp_ub
        (Real.rpow_nonneg hw₀_pos.le _) (by positivity)).trans_eq (by dsimp only [R₂]; ring)

private lemma setIntegral_ball_hessian_le_caccioppoli_rpow (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧ deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧ deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hκ₁ : 0 < κ₁) (hκ₂₀ : 0 ≤ κ₂) (hρ : 0 < ρ) (hk : 0 < k) (hc_hat : 0 < c_hat)
    (hα : -1 / 2 < α) (hαμ₁ : α + 1 - μ₁ / 2 < 0)
    (hlow : ∀ x ∈ curvedRegionM1 ρ, M₁ ≤ |x 0| →
      c_hat * |x 0| ^ κ₁ ≤ |Curvilinear.partialDeriv 0 u x|)
    (hhigh : ∀ x ∈ curvedRegionM2 ρ, M₂ ≤ |x 1| →
      |Curvilinear.partialDeriv 0 u x| ≤ 2 * k * |x 1| ^ κ₂)
    {r R₁ : ℝ} (hR₁_one : 1 ≤ R₁) (hR₁_r : r ≤ R₁) (hM₁ : M₁ ≤ R₁) (hM₂ : M₂ ≤ R₁ ^ (1 + ρ)) :
    ∫ x in Metric.ball 0 r, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
        ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] *
      directionalEnergyWeight 0 u x ^ α ≤
    caccioppoliConst 1 α *
      (16 * (C₁ * rectCutoffGradConst ^ 2 * (c_hat ^ 2) ^ (α + 1 - μ₁ / 2)) *
          R₁ ^ (ρ + 2 * κ₁ * (α + 1 - μ₁ / 2)) +
        16 * (C₂ * rectCutoffGradConst ^ 2 * ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1)) *
          R₁ ^ (1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1))) := by
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_one
  let R₂ : ℝ := R₁ ^ (1 + ρ); have hR₂_pos : 0 < R₂ := Real.rpow_pos_of_pos hR₁_pos _
  have hR₁_le_R₂ : R₁ ≤ R₂ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR₁_one (by linarith : (1 : ℝ) ≤ 1 + ρ)
  let Ω := absCoordStrip (Set.Ico 0 (2 * R₁)) (Set.Ico 0 (2 * R₂)); let η := rectCutoff R₁ R₂
  have hball_inner : Metric.ball (0 : TauCeti.CoordinateSpace 2) r ⊆
      absCoordStrip (Set.Icc 0 R₁) (Set.Icc 0 R₂) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    exact ⟨⟨abs_nonneg _, by linarith⟩, ⟨abs_nonneg _, by linarith⟩⟩
  have hball_Ω : Metric.ball 0 r ⊆ Ω := hball_inner.trans fun x hx ↦
    ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  have hp_cd : ContDiff ℝ 1 (Curvilinear.partialDeriv 0 u) := by
    rw [show Curvilinear.partialDeriv 0 u = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ (∇ u) from
      funext fun x ↦ (gradient_apply_eq_partialDeriv u x 0).symm]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
      (hu.gradient_right (m := 1) (by norm_num))
  have hc_int : ∀ {g : TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2} (k : ℕ) (β : ℝ),
      Continuous g → HasCompactSupport (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂)
        (∇ u x) ![g x, g x] * η x ^ k * directionalEnergyWeight 0 u x ^ β) →
      IntegrableOn (fun x ↦ iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂)
        (∇ u x) ![g x, g x] * η x ^ k * directionalEnergyWeight 0 u x ^ β) Ω volume :=
    fun k β hg hcpt ↦ ((((continuous_hessian_quad hf₁ hf₂ hu hg).mul
      ((contDiff_rectCutoff R₁ R₂).continuous.pow k)).mul
      ((contDiff_directionalEnergyWeight hu).continuous.rpow_const fun x ↦
        Or.inl (directionalEnergyWeight_pos 0 u x).ne')).integrable_of_hasCompactSupport
      hcpt).integrableOn
  let L_int : TauCeti.CoordinateSpace 2 → ℝ := fun x ↦ iteratedFDeriv ℝ 2
    (splittingDensity f₁ f₂) (∇ u x)
    ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] *
    η x ^ (2 * 1) * directionalEnergyWeight 0 u x ^ α
  have hL_int : IntegrableOn L_int Ω volume := hc_int 2 α (hp_cd.continuous_gradient one_ne_zero)
    ((hasCompactSupport_rectCutoff hR₁_pos hR₂_pos).mono fun x hx h0 ↦ hx (by simp [η, h0]))
  have hlhs_le : ∫ x in Metric.ball 0 r, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x)
      ![∇ (Curvilinear.partialDeriv 0 u) x, ∇ (Curvilinear.partialDeriv 0 u) x] *
      directionalEnergyWeight 0 u x ^ α ≤ ∫ x in Ω, L_int x := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (g := L_int) fun x hx ↦ by
      dsimp only [L_int, η]
      rw [rectCutoff_eq_one_of_mem_absCoordStrip hR₁_pos hR₂_pos (hball_inner hx),
        one_pow, mul_one]]
    exact setIntegral_mono_set hL_int (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg
      (iteratedFDeriv_two_splittingDensity_self_nonneg hf₁ hf₂ (fun t ↦ (hdecay₁ t).1)
        (fun t ↦ (hdecay₂ t).1) (∇ u x) _) (pow_nonneg (rectCutoff_mem_Icc R₁ R₂ x).1 _))
      (Real.rpow_nonneg (directionalEnergyWeight_pos 0 u x).le _)) (Eventually.of_forall hball_Ω)
  have hcacc := caccioppoli_ineq_entire (isOpen_absCoordStrip_Ico_zero (2 * R₁) (2 * R₂))
    hf₁ hf₂ ⟨C₁, hC₁, μ₁, hμ₁, hdecay₁⟩ ⟨C₂, hC₂, μ₂, hμ₂, hdecay₂⟩ hu hsol le_rfl hα 0
    (contDiff_rectCutoff R₁ R₂) (hasCompactSupport_rectCutoff hR₁_pos hR₂_pos)
    (tsupport_rectCutoff_subset_absCoordStrip hR₁_pos hR₂_pos) (rectCutoff_mem_Icc R₁ R₂)
  have hΩ_fin : volume Ω < ⊤ := by
    rw [show Ω = {x : TauCeti.CoordinateSpace 2 | |x 0| < 2 * R₁ ∧ |x 1| < 2 * R₂} from
      absCoordStrip_Ico_zero_eq _ _, volume_openRect_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hJ_int := hc_int 0 (α + 1) ((contDiff_rectCutoff R₁ R₂).continuous_gradient (by simp))
    ((hasCompactSupport_rectCutoff hR₁_pos hR₂_pos).gradient.mono fun x hx h0 ↦ hx (by
      simp [h0, iteratedFDeriv_two_splittingDensity_apply hf₁ hf₂]))
  let B : ℝ := C₁ * rectCutoffGradConst ^ 2 * (c_hat ^ 2) ^ (α + 1 - μ₁ / 2) *
      (R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) / R₁ ^ 2) +
    C₂ * rectCutoffGradConst ^ 2 * ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1) *
      (R₂ ^ (2 * κ₂ * (α + 1)) / R₂ ^ 2)
  have hrhs_int : ∫ x in Ω, iteratedFDeriv ℝ 2 (splittingDensity f₁ f₂) (∇ u x) ![∇ η x, ∇ η x] *
      η x ^ (2 * 1 - 2) * directionalEnergyWeight 0 u x ^ (α + 1) ≤ 16 * R₁ * R₂ * B := by
    have hmono := integral_mono_ae hJ_int (integrableOn_const hΩ_fin.ne)
      (Eventually.of_forall fun x ↦ hessian_rectCutoff_pointwise_le hf₁ hf₂ hC₁ hC₂ hμ₂
        hdecay₁ hdecay₂ hκ₁ hκ₂₀ hρ hk hc_hat hα hαμ₁ hlow hhigh hR₁_one hM₁ hM₂ x)
    rw [setIntegral_const, smul_eq_mul,
      congrArg volume.real (absCoordStrip_Ico_zero_eq _ _)] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right (volume_real_openRect_le hR₁_pos.le hR₂_pos.le)
      (by positivity))
  have ht₁ : R₁ * R₂ * (R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) / R₁ ^ 2) =
      R₁ ^ (ρ + 2 * κ₁ * (α + 1 - μ₁ / 2)) := by
    rw [show R₁ * R₂ * (R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) / R₁ ^ 2) =
      R₂ * (R₁ * (R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) / R₁ ^ 2)) by ring,
      rpow_div_sq hR₁_pos, ← Real.rpow_add hR₁_pos]; congr 1; ring
  have ht₂ : R₁ * R₂ * (R₂ ^ (2 * κ₂ * (α + 1)) / R₂ ^ 2) =
      R₁ ^ (1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1)) := by
    rw [mul_assoc, rpow_div_sq hR₂_pos]; dsimp only [R₂]
    rw [← Real.rpow_mul hR₁_pos.le, Real.rpow_add hR₁_pos 1, Real.rpow_one]
  have halg : 16 * R₁ * R₂ * B =
      16 * (C₁ * rectCutoffGradConst ^ 2 * (c_hat ^ 2) ^ (α + 1 - μ₁ / 2)) *
        R₁ ^ (ρ + 2 * κ₁ * (α + 1 - μ₁ / 2)) +
      16 * (C₂ * rectCutoffGradConst ^ 2 * ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1)) *
        R₁ ^ (1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1)) := by
    rw [show 16 * R₁ * R₂ * B =
        16 * (C₁ * rectCutoffGradConst ^ 2 * (c_hat ^ 2) ^ (α + 1 - μ₁ / 2)) *
          (R₁ * R₂ * (R₁ ^ (2 * κ₁ * (α + 1 - μ₁ / 2)) / R₁ ^ 2)) +
        16 * (C₂ * rectCutoffGradConst ^ 2 * ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1)) *
          (R₁ * R₂ * (R₂ ^ (2 * κ₂ * (α + 1)) / R₂ ^ 2)) by dsimp only [B]; ring, ht₁, ht₂]
  exact hlhs_le.trans (hcacc.trans ((mul_le_mul_of_nonneg_left hrhs_int
    (caccioppoliConst_pos le_rfl hα).le).trans_eq (by rw [halg])))
end DirectionalDecayHelpers

/-- Refined directional partial-derivative decay in curved coordinate regions: for an entire `C²`
solution `u` of the splitting Euler–Lagrange equation under `0 < fᵢ''(t) ≤ Cᵢ (1 + t²)^(-μᵢ / 2)`
with `μᵢ > 1`, if `0 < κ₁`, `0 ≤ κ₂ < 1`, `κ₂ / (1 - κ₂) < ρ < κ₁ (μ₁ - 1)`, and
`limsup_{|x₁| → ∞, x ∈ M_{2, ρ}} |∂₀ u(x)| / |x₁|^κ₂ ≤ k` for some `k > 0`, then
`liminf_{|x₀| → ∞, x ∈ M_{1, ρ}} |∂₀ u(x)| / |x₀|^κ₁ = 0`. -/
theorem liminf_partialDeriv_div_rpow_curvedRegionM1_eq_zero
    {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ} {κ₁ κ₂ ρ k : ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧ deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧ deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hκ₁ : 0 < κ₁) (hκ₂₀ : 0 ≤ κ₂) (hκ₂₁ : κ₂ < 1)
    (hρ₁ : κ₂ / (1 - κ₂) < ρ) (hρ₂ : ρ < κ₁ * (μ₁ - 1)) (hk : 0 < k)
    (hlimsup : Filter.limsup
      (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 1| ^ κ₂ : ℝ) : EReal))
      (atTopAbsCoord 1 (curvedRegionM2 ρ)) ≤ (k : EReal)) :
    Filter.liminf
      (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 0| ^ κ₁ : ℝ) : EReal))
      (atTopAbsCoord 0 (curvedRegionM1 ρ)) = 0 := by
  let q₁ : TauCeti.CoordinateSpace 2 → EReal :=
    fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 0| ^ κ₁ : ℝ) : EReal)
  let q₂ : TauCeti.CoordinateSpace 2 → EReal :=
    fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 1| ^ κ₂ : ℝ) : EReal)
  have hliminf_nn : (0 : EReal) ≤ Filter.liminf q₁ (atTopAbsCoord 0 (curvedRegionM1 ρ)) :=
    Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun x ↦
      EReal.coe_nonneg.mpr (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))
  by_contra hne
  have hliminf_pos : (0 : EReal) < Filter.liminf q₁ (atTopAbsCoord 0 (curvedRegionM1 ρ)) :=
    lt_of_le_of_ne hliminf_nn (Ne.symm hne)
  obtain ⟨c_hat, hc_hat, hc_lt⟩ : ∃ c_hat : ℝ, 0 < c_hat ∧
      (c_hat : EReal) < Filter.liminf q₁ (atTopAbsCoord 0 (curvedRegionM1 ρ)) := by
    generalize hL : Filter.liminf q₁ (atTopAbsCoord 0 (curvedRegionM1 ρ)) = L at hliminf_pos
    induction L using EReal.rec with
    | bot => exact absurd hliminf_pos (by simp)
    | coe r =>
      exact ⟨r / 2, half_pos (EReal.coe_pos.mp hliminf_pos),
        EReal.coe_lt_coe_iff.mpr (half_lt_self (EReal.coe_pos.mp hliminf_pos))⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  obtain ⟨M₁₀, hM₁₀⟩ := eventually_atTopAbsCoord_iff.mp (Filter.eventually_lt_of_lt_liminf hc_lt)
  let M₁ : ℝ := max M₁₀ 1
  have hlow : ∀ x ∈ curvedRegionM1 ρ, M₁ ≤ |x 0| →
      c_hat * |x 0| ^ κ₁ ≤ |Curvilinear.partialDeriv 0 u x| := fun x hx hMx ↦ by
    have hx_pos : 0 < |x 0| := lt_of_lt_of_le zero_lt_one ((le_max_right M₁₀ 1).trans hMx)
    exact ((lt_div_iff₀ (Real.rpow_pos_of_pos hx_pos κ₁)).mp
      (EReal.coe_lt_coe_iff.mp (hM₁₀ x hx ((le_max_left M₁₀ 1).trans hMx)))).le
  have hlimsup_lt : Filter.limsup q₂ (atTopAbsCoord 1 (curvedRegionM2 ρ)) < ((2 * k : ℝ) : EReal) :=
    hlimsup.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨M₂₀, hM₂₀⟩ :=
    eventually_atTopAbsCoord_iff.mp (Filter.eventually_lt_of_limsup_lt hlimsup_lt)
  let M₂ : ℝ := max M₂₀ 1
  have hhigh : ∀ x ∈ curvedRegionM2 ρ, M₂ ≤ |x 1| →
      |Curvilinear.partialDeriv 0 u x| ≤ 2 * k * |x 1| ^ κ₂ := fun x hx hMx ↦ by
    have hx_pos : 0 < |x 1| := lt_of_lt_of_le zero_lt_one ((le_max_right M₂₀ 1).trans hMx)
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos κ₂)).mp
      (EReal.coe_lt_coe_iff.mp (hM₂₀ x hx ((le_max_left M₂₀ 1).trans hMx)))).le
  have hρ_pos : 0 < ρ := rho_pos_of_div_one_sub_lt hκ₂₀ hκ₂₁ hρ₁
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  obtain ⟨α, hα, hαμ₁, he₁, he₂⟩ :=
    exists_caccioppoli_exponent_directionalDecay hμ₁ hκ₂₀ hκ₂₁ hρ₁ hρ₂
  have hu_aff : IsAffineFun u := by
    refine isAffineFun_of_setIntegral_ball_hessian_nonpos (α := α) hf₁ hf₂
      (fun t ↦ (hdecay₁ t).1) (fun t ↦ (hdecay₂ t).1) hu hsol 0 fun r _ ↦ ?_
    let K₁ : ℝ := 16 * (C₁ * rectCutoffGradConst ^ 2 * (c_hat ^ 2) ^ (α + 1 - μ₁ / 2))
    let K₂ : ℝ := 16 * (C₂ * rectCutoffGradConst ^ 2 * ((1 + (2 * k) ^ 2) * 2 ^ (2 * κ₂)) ^ (α + 1))
    have ht₁ : Tendsto (fun R₁ : ℝ ↦ R₁ ^ (ρ + 2 * κ₁ * (α + 1 - μ₁ / 2))) atTop (𝓝 0) := by
      simpa [neg_neg] using tendsto_rpow_neg_atTop (y := -(ρ + 2 * κ₁ * (α + 1 - μ₁ / 2)))
        (by linarith)
    have ht₂ : Tendsto (fun R₁ : ℝ ↦ R₁ ^ (1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1))) atTop (𝓝 0) := by
      simpa [neg_neg] using tendsto_rpow_neg_atTop (y := -(1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1)))
        (by linarith)
    have hg_lim : Tendsto (fun R₁ : ℝ ↦ caccioppoliConst 1 α *
        (K₁ * R₁ ^ (ρ + 2 * κ₁ * (α + 1 - μ₁ / 2)) +
          K₂ * R₁ ^ (1 + (1 + ρ) * (2 * κ₂ * (α + 1) - 1)))) atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using
        ((ht₁.const_mul K₁).add (ht₂.const_mul K₂)).const_mul (caccioppoliConst 1 α)
    refine ge_of_tendsto hg_lim
      ((eventually_ge_atTop (max (max 1 r) (max M₁ (M₂ ^ (1 / (1 + ρ)))))).mono fun R₁ hR₁ ↦ ?_)
    have hM₂_le : M₂ ≤ R₁ ^ (1 + ρ) := by
      have hpow := Real.rpow_le_rpow (by positivity)
        (((le_max_right M₁ _).trans (le_max_right _ _)).trans hR₁) h1ρ_pos.le
      rwa [← Real.rpow_mul (lt_of_lt_of_le zero_lt_one (le_max_right M₂₀ 1)).le,
        one_div_mul_cancel h1ρ_pos.ne', Real.rpow_one] at hpow
    exact setIntegral_ball_hessian_le_caccioppoli_rpow hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂ hdecay₁ hdecay₂
      hu hsol hκ₁ hκ₂₀ hρ_pos hk hc_hat hα hαμ₁ hlow hhigh
      (((le_max_left 1 r).trans (le_max_left _ _)).trans hR₁)
      (((le_max_right 1 r).trans (le_max_left _ _)).trans hR₁)
      (((le_max_left M₁ _).trans (le_max_right _ _)).trans hR₁) hM₂_le
  obtain ⟨a, b, c, hu_eq⟩ := isAffineFun_iff_exists_coords.mp hu_aff
  have hp_const : ∀ x, Curvilinear.partialDeriv 0 u x = a := fun x ↦ by
    rw [show u = bilinearSolution 0 a b c from funext fun y ↦ by rw [hu_eq y]; simp,
      partialDeriv_bilinearSolution_zero]; ring
  have htend := Tendsto.const_mul_atTop hc_hat (tendsto_rpow_atTop hκ₁)
  obtain ⟨R, hRM₁, hRa⟩ :=
    ((eventually_ge_atTop M₁).and (htend.eventually (eventually_ge_atTop (|a| + 1)))).exists
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right M₁₀ 1).trans hRM₁)
  have hmem : coordPt R 0 ∈ curvedRegionM1 ρ := by
    rw [mem_curvedRegionM1_iff, coordPt_zero, coordPt_one, abs_zero]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (abs_nonneg R) _)
  have hle_a := hlow (coordPt R 0) hmem (by simpa [abs_of_pos hR_pos] using hRM₁)
  rw [hp_const, coordPt_zero, abs_of_pos hR_pos] at hle_a; linarith

/-- Global directional partial-derivative decay on `ℝ²`: for an entire `C²` solution `u` of the
splitting Euler–Lagrange equation under `0 < fᵢ''(t) ≤ Cᵢ (1 + t²)^(-μᵢ / 2)` with `μᵢ > 1`, if
`0 < κ₁`, `0 ≤ κ₂ < 1`, `1 + (1 / κ₁) (κ₂ / (1 - κ₂)) < μ₁`, and
`limsup_{|x₁| → ∞} |∂₀ u(x)| / |x₁|^κ₂ ≤ k` for some `k > 0`, then
`liminf_{|x₀| → ∞} |∂₀ u(x)| / |x₀|^κ₁ = 0`. -/
theorem liminf_partialDeriv_div_rpow_univ_eq_zero
    {f₁ f₂ : ℝ → ℝ} {C₁ C₂ μ₁ μ₂ : ℝ} {u : TauCeti.CoordinateSpace 2 → ℝ} {κ₁ κ₂ k : ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hμ₁ : 1 < μ₁) (hμ₂ : 1 < μ₂)
    (hdecay₁ : ∀ t : ℝ, 0 < deriv (deriv f₁) t ∧ deriv (deriv f₁) t ≤ C₁ * (1 + t ^ 2) ^ (-μ₁ / 2))
    (hdecay₂ : ∀ t : ℝ, 0 < deriv (deriv f₂) t ∧ deriv (deriv f₂) t ≤ C₂ * (1 + t ^ 2) ^ (-μ₂ / 2))
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerLagrangeSol (splittingDensity f₁ f₂) u)
    (hκ₁ : 0 < κ₁) (hκ₂₀ : 0 ≤ κ₂) (hκ₂₁ : κ₂ < 1)
    (hμκ : 1 + 1 / κ₁ * (κ₂ / (1 - κ₂)) < μ₁) (hk : 0 < k)
    (hlimsup : Filter.limsup
      (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 1| ^ κ₂ : ℝ) : EReal))
      (atTopAbsCoord 1 Set.univ) ≤ (k : EReal)) :
    Filter.liminf
      (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 0| ^ κ₁ : ℝ) : EReal))
      (atTopAbsCoord 0 Set.univ) = 0 := by
  obtain ⟨ρ, _, hρ₁, hρ₂⟩ := exists_rho_mem_Ioo_of_mu_gt hκ₁ hκ₂₀ hκ₂₁ hμκ
  have hle_M2 : atTopAbsCoord 1 (curvedRegionM2 ρ) ≤ atTopAbsCoord 1 Set.univ :=
    inf_le_inf_left _ (principal_mono.mpr (subset_univ _))
  have hle_M1 : atTopAbsCoord 0 (curvedRegionM1 ρ) ≤ atTopAbsCoord 0 Set.univ :=
    inf_le_inf_left _ (principal_mono.mpr (subset_univ _))
  have href := liminf_partialDeriv_div_rpow_curvedRegionM1_eq_zero hf₁ hf₂ hC₁ hC₂ hμ₁ hμ₂
    hdecay₁ hdecay₂ hu hsol hκ₁ hκ₂₀ hκ₂₁ hρ₁ hρ₂ hk
    ((Filter.limsup_le_limsup_of_le hle_M2).trans hlimsup)
  have hnn : (0 : EReal) ≤
      Filter.liminf (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 0| ^ κ₁ : ℝ) : EReal))
        (atTopAbsCoord 0 Set.univ) :=
    Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun x ↦
      EReal.coe_nonneg.mpr (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)))
  exact le_antisymm ((Filter.liminf_le_liminf_of_le hle_M1).trans_eq href) hnn

/-! ### Part 4: Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint intended-domain witness verifying all hypotheses (and conclusions) of both refined and
global directional partial-derivative decay on `f₁ = f₂ = oneDimAreaDensity` (`C₁ = C₂ = 1`,
`μ₁ = μ₂ = 3`), `u = bilinearSolution 0 2 (-3) 5`, `κ₁ = 1`, `κ₂ = 1 / 2`, `ρ = 3 / 2`, `k = 1`.
-/
theorem intended_domain_witness_directionalDecay :
    let f : ℝ → ℝ := oneDimAreaDensity
    let u : TauCeti.CoordinateSpace 2 → ℝ := bilinearSolution 0 2 (-3) 5
    let κ₁ : ℝ := 1; let κ₂ : ℝ := 1 / 2; let ρ : ℝ := 3 / 2; let k : ℝ := 1
    ContDiff ℝ 2 f ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧
      (∀ t : ℝ, 0 < deriv (deriv f) t ∧ deriv (deriv f) t ≤ 1 * (1 + t ^ 2) ^ (-(3 : ℝ) / 2)) ∧
      ContDiff ℝ 2 u ∧ IsEulerLagrangeSol (splittingDensity f f) u ∧
      0 < κ₁ ∧ 0 ≤ κ₂ ∧ κ₂ < 1 ∧ 1 + 1 / κ₁ * (κ₂ / (1 - κ₂)) < 3 ∧
      κ₂ / (1 - κ₂) < ρ ∧ ρ < κ₁ * (3 - 1) ∧ 0 < k ∧
      Filter.limsup (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 1| ^ κ₂ : ℝ) : EReal))
        (atTopAbsCoord 1 Set.univ) ≤ (k : EReal) ∧
      Filter.limsup (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 1| ^ κ₂ : ℝ) : EReal))
        (atTopAbsCoord 1 (curvedRegionM2 ρ)) ≤ (k : EReal) ∧
      Filter.liminf (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 0| ^ κ₁ : ℝ) : EReal))
        (atTopAbsCoord 0 (curvedRegionM1 ρ)) = 0 ∧
      Filter.liminf (fun x ↦ ((|Curvilinear.partialDeriv 0 u x| / |x 0| ^ κ₁ : ℝ) : EReal))
        (atTopAbsCoord 0 Set.univ) = 0 := by
  dsimp only
  have hf : ContDiff ℝ 2 oneDimAreaDensity := contDiff_oneDimAreaDensity
  have hdec : ∀ t : ℝ, 0 < deriv (deriv oneDimAreaDensity) t ∧
      deriv (deriv oneDimAreaDensity) t ≤ 1 * (1 + t ^ 2) ^ (-(3 : ℝ) / 2) :=
    fun t ↦ ⟨deriv_deriv_oneDimAreaDensity_pos t, deriv_deriv_oneDimAreaDensity_le t⟩
  have hu : ContDiff ℝ 2 (bilinearSolution 0 2 (-3) 5) := contDiff_bilinearSolution 0 2 (-3) 5
  have hsol := isEulerLagrangeSol_bilinearSolution hf hf 0 2 (-3) 5
  have hlimsup_univ :
      Filter.limsup (fun x ↦ ((|Curvilinear.partialDeriv 0 (bilinearSolution 0 2 (-3) 5) x| /
        |x 1| ^ ((1 : ℝ) / 2) : ℝ) : EReal)) (atTopAbsCoord 1 Set.univ) ≤ ((1 : ℝ) : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (eventually_atTopAbsCoord_iff.mpr
      ⟨4, fun x _ hx ↦ EReal.coe_le_coe_iff.mpr ?_⟩)
    rw [partialDeriv_bilinearSolution_zero, zero_mul, zero_add, abs_of_pos zero_lt_two]
    have hrp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
      ← Real.rpow_mul zero_le_two, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one] at hrp
    exact (div_le_one (by linarith)).mpr hrp
  have hlimsup_M2 := (Filter.limsup_le_limsup_of_le (f := atTopAbsCoord 1 (curvedRegionM2 (3 / 2)))
    (inf_le_inf_left _ (principal_mono.mpr (subset_univ _)))).trans hlimsup_univ
  refine ⟨hf, zero_lt_one, by norm_num, hdec, hu, hsol, zero_lt_one, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, zero_lt_one, hlimsup_univ, hlimsup_M2,
    liminf_partialDeriv_div_rpow_curvedRegionM1_eq_zero hf hf zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) hdec hdec hu hsol zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) zero_lt_one hlimsup_M2,
    liminf_partialDeriv_div_rpow_univ_eq_zero hf hf zero_lt_one zero_lt_one
      (by norm_num) (by norm_num) hdec hdec hu hsol zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) zero_lt_one hlimsup_univ⟩

end Papers.arxiv_2303_09380
end
