module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.Defs

import Mathlib.Analysis.Convex.Gauge

/-!
# Homogeneous Approximate Splines and Optimal Recovery Maps

Formalization of Section 2 diameter-radius relations and Proposition 1 (`prop:main`) from
David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable problems on cones*
(`arXiv:2311.15767`), constructing positively homogeneous approximate splines on the positive-gauge
cone, homogeneous recovery maps via fiberwise Cauchy limits on the zero-gauge cone, and the
phase-normalization lift from positive homogeneity to full `𝕂`-homogeneity.

## Main declarations

* `Papers.arxiv_2311_15767.worstCaseErr_comp_eq_recoveryError`,
  `Papers.arxiv_2311_15767.radInfo_eq_iInf_worstCaseErr`: worst-case error and infimal radius
  identities for recovery maps `φ : (Fin n → 𝕂) → 𝒢`.
* `Papers.arxiv_2311_15767.radInfo_le_diamInfo`,
  `Papers.arxiv_2311_15767.diamInfo_le_two_mul_radInfo`: two-sided bounds relating radius and
  diameter of information.
* `Papers.arxiv_2311_15767.rem_spline_unbounded_counterexample`,
  `Papers.arxiv_2311_15767.exists_posHom_approxSpline`: literal counterexample showing
  Remark 5 (`rem:spline`) fails without boundedness of `N` on `F`, together with the sharp
  bounded-`N` repair.
* `Papers.arxiv_2311_15767.prop_main_posHom`, `Papers.arxiv_2311_15767.prop_main_hom`,
  `Papers.arxiv_2311_15767.prop_main`: existence of `(1 + δ)`-optimal positively homogeneous and
  `𝕂`-homogeneous recovery maps for positively homogeneous / `𝕂`-homogeneous information and
  solution operators.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`), Section 2:
  - `eq:diam-err` (`L440-444`): `radInfo_le_diamInfo`, `diamInfo_le_two_mul_radInfo`.
  - `rem:spline` (`L468-489`): `rem_spline_unbounded_counterexample`,
    `exists_posHom_approxSpline`.
  - `prop:main`, `eq:main-bound`, `eq:main-cor` (`L448-464`, proof `L491-624`):
    `prop_main_posHom`, `prop_main_hom`, `prop_main`.

## Formalization notes

* Remark 5 (`rem:spline`, `Krieg_Kritzer_Accepted_Manuscript_2024.tex:468-489`,
  `arXiv:2311.15767`): the existence of a positively homogeneous approximate spline `s` holds under
  the boundedness assumption `∃ C, ∀ f ∈ F, ‖N f‖ ≤ C` (`exists_posHom_approxSpline`), whereas for
  arbitrary positively homogeneous `N` unbounded on `F` an approximate spline need not exist
  (`rem_spline_unbounded_counterexample`). Proposition 1 (`prop_main`) remains unconditionally true
  because the zero-gauge fiber is handled directly in `𝒢` (`exists_zeroFiberMap_core`).
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open Filter Set
open scoped ENNReal Pointwise Topology
open NumericalAnalysis.OptimalRecovery

/-! ### 1. Radius and Diameter of Information -/

section DiamRad

variable {𝕂 ℱ 𝒢 : Type*} [NormedAddCommGroup 𝒢]

/-- Worst-case error of `φ ∘ N` coincides with `recoveryError S N F φ`. -/
theorem worstCaseErr_comp_eq_recoveryError {n : ℕ} (N : ℱ → (Fin n → 𝕂))
    (φ : (Fin n → 𝕂) → 𝒢) (S : ℱ → 𝒢) (F : Set ℱ) :
    worstCaseErr (φ ∘ N) S F = recoveryError S N F φ := by
  simp only [worstCaseErr_def, recoveryError_def, Function.comp_apply, eDist_eq_eNorm_sub]
  rfl

/-- Radius of information equals the infimum of `worstCaseErr (φ ∘ N) S F` over all recovery
maps `φ : (Fin n → 𝕂) → 𝒢`. -/
theorem radInfo_eq_iInf_worstCaseErr {n : ℕ} (N : ℱ → (Fin n → 𝕂))
    (S : ℱ → 𝒢) (F : Set ℱ) :
    radInfo N S F = ⨅ φ : (Fin n → 𝕂) → 𝒢, worstCaseErr (φ ∘ N) S F := by
  rw [radInfo_def, intrinsicRecoveryError_def]
  exact iInf_congr fun φ ↦ (worstCaseErr_comp_eq_recoveryError N φ S F).symm

/-- The radius of information is at most the diameter of information. -/
theorem radInfo_le_diamInfo {n : ℕ} (N : ℱ → (Fin n → 𝕂)) (S : ℱ → 𝒢) (F : Set ℱ) :
    radInfo N S F ≤ diamInfo N S F :=
  intrinsicRecoveryError_le_infoEDiam S N F

/-- The diameter of information is at most twice the radius of information. -/
theorem diamInfo_le_two_mul_radInfo {n : ℕ} (N : ℱ → (Fin n → 𝕂)) (S : ℱ → 𝒢) (F : Set ℱ) :
    diamInfo N S F ≤ 2 * radInfo N S F :=
  infoEDiam_le_two_mul_intrinsicRecoveryError S N F

end DiamRad

/-! ### 2. Minkowski Gauge, Approximate Splines, and Positive Homogeneity -/

section SpanAndSpline

private lemma balanced_real_of_RCLike {𝕂 ℱ : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [Module ℝ ℱ] [IsScalarTower ℝ 𝕂 ℱ] {F : Set ℱ} (hF : Balanced 𝕂 F) :
    Balanced ℝ F := by
  intro a ha x ⟨y, hy, hyx⟩
  have haK : ‖(a : 𝕂)‖ ≤ 1 := by simpa [RCLike.norm_ofReal, Real.norm_eq_abs] using ha
  dsimp only at hyx ⊢
  rw [← hyx, RCLike.real_smul_eq_coe_smul (K := 𝕂)]
  exact hF.smul_mem haK hy

private lemma mem_span_iff_nonneg_smul {ℱ : Type*} [AddCommGroup ℱ] [Module ℝ ℱ]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : Convex ℝ F) (hF_bal : Balanced ℝ F)
    (x : ℱ) :
    x ∈ Submodule.span ℝ F ↔ ∃ r : ℝ, 0 ≤ r ∧ ∃ f ∈ F, r • f = x := by
  let S : Submodule ℝ ℱ :=
    { carrier := { z : ℱ | ∃ r : ℝ, 0 ≤ r ∧ ∃ f ∈ F, r • f = z }
      zero_mem' := let ⟨f₀, hf₀⟩ := hF_ne; ⟨0, le_rfl, f₀, hf₀, zero_smul ℝ f₀⟩
      add_mem' := by
        rintro x₁ x₂ ⟨r₁, hr₁, f₁, hf₁, rfl⟩ ⟨r₂, hr₂, f₂, hf₂, rfl⟩
        rcases eq_or_lt_of_le (add_nonneg hr₁ hr₂) with h0 | hpos
        · have ⟨f₀, hf₀⟩ := hF_ne
          refine ⟨0, le_rfl, f₀, hf₀, ?_⟩
          simp [show r₁ = 0 by linarith, show r₂ = 0 by linarith]
        · let t : ℝ := r₁ + r₂
          refine ⟨t, hpos.le, (r₁ / t) • f₁ + (r₂ / t) • f₂,
            hF_conv hf₁ hf₂ (div_nonneg hr₁ hpos.le) (div_nonneg hr₂ hpos.le)
              (by dsimp only [t]; field_simp [hpos.ne']), ?_⟩
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ r₁ hpos.ne',
            mul_div_cancel₀ r₂ hpos.ne']
      smul_mem' := by
        rintro c x ⟨r, hr, f, hf, rfl⟩
        rcases le_or_gt 0 c with hc | hc
        · exact ⟨c * r, mul_nonneg hc hr, f, hf, mul_smul c r f⟩
        · refine ⟨(-c) * r, mul_nonneg (neg_nonneg.mpr hc.le) hr, -f,
            hF_bal.neg_mem_iff.mpr hf, ?_⟩
          rw [smul_neg, ← mul_smul, neg_mul, neg_smul, neg_neg, mul_smul] }
  constructor
  · exact fun hx ↦ (Submodule.span_le (p := S)).mpr
      (fun f hf ↦ ⟨1, zero_le_one, f, hf, one_smul ℝ f⟩) hx
  · rintro ⟨r, _, f, hf, rfl⟩
    exact Submodule.smul_mem _ r (Submodule.subset_span hf)

private lemma preimage_span_props {ℱ : Type*} [AddCommGroup ℱ] [Module ℝ ℱ]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : Convex ℝ F) (hF_bal : Balanced ℝ F) :
    let ℱ₀ := Submodule.span ℝ F
    let F₀ : Set ℱ₀ := Submodule.subtype ℱ₀ ⁻¹' F
    (0 : ℱ₀) ∈ F₀ ∧ Convex ℝ F₀ ∧ Balanced ℝ F₀ ∧ Absorbent ℝ F₀ := by
  intro ℱ₀ F₀
  have h0 : (0 : ℱ₀) ∈ F₀ := hF_bal.zero_mem hF_ne
  have hconv : Convex ℝ F₀ := hF_conv.linear_preimage (Submodule.subtype ℱ₀)
  have hbal : Balanced ℝ F₀ := fun a ha x ⟨y, hy, hyx⟩ ↦ hyx ▸ hF_bal.smul_mem ha hy
  have habs : Absorbent ℝ F₀ := by
    refine absorbent_of_balanced_of_forall_pos_smul_mem hbal fun x ↦ ?_
    obtain ⟨r, hr, f, hf, hrf⟩ := (mem_span_iff_nonneg_smul hF_ne hF_conv hF_bal x.1).mp x.2
    have hden : 0 < r + 1 := by linarith
    refine ⟨(r + 1)⁻¹, inv_pos.mpr hden, ?_⟩
    change ((r + 1)⁻¹ • x.1) ∈ F
    rw [← hrf, smul_smul]
    have hnorm : ‖(r + 1)⁻¹ * r‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hden.le) hr),
        ← div_eq_inv_mul]
      exact (div_le_one hden).mpr (by linarith)
    exact hF_bal.smul_mem hnorm hf
  exact ⟨h0, hconv, hbal, habs⟩

private noncomputable def fiberGaugeInf {𝕂 ℱ₀ : Type*} {n : ℕ}
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] (F₀ : Set ℱ₀) (N₀ : ℱ₀ → Fin n → 𝕂)
    (y : Fin n → 𝕂) : ℝ :=
  sInf ((fun x : ℱ₀ ↦ gauge F₀ x) '' { x : ℱ₀ | N₀ x = y })

private lemma fiberGaugeInf_nonneg {𝕂 ℱ₀ : Type*} {n : ℕ}
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] (F₀ : Set ℱ₀) (N₀ : ℱ₀ → Fin n → 𝕂)
    (y : Fin n → 𝕂) : 0 ≤ fiberGaugeInf F₀ N₀ y :=
  Real.sInf_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ gauge_nonneg x

private lemma fiberGaugeInf_le_gauge {𝕂 ℱ₀ : Type*} {n : ℕ}
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] (F₀ : Set ℱ₀) {N₀ : ℱ₀ → Fin n → 𝕂}
    {x : ℱ₀} {y : Fin n → 𝕂} (hx : N₀ x = y) :
    fiberGaugeInf F₀ N₀ y ≤ gauge F₀ x :=
  csInf_le ⟨0, fun _ ⟨z, _, hz⟩ ↦ hz ▸ gauge_nonneg z⟩ ⟨x, hx, rfl⟩

private lemma fiberGaugeInf_zero {𝕂 ℱ₀ : Type*} {n : ℕ} [Zero 𝕂]
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] (F₀ : Set ℱ₀) {N₀ : ℱ₀ → Fin n → 𝕂}
    (h0 : N₀ 0 = 0) : fiberGaugeInf F₀ N₀ 0 = 0 :=
  le_antisymm (by simpa [gauge_zero] using fiberGaugeInf_le_gauge F₀ h0)
    (fiberGaugeInf_nonneg F₀ N₀ 0)

private lemma range_smul_iff {𝕂 ℱ₀ : Type*} {n : ℕ} [RCLike 𝕂]
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] {N₀ : ℱ₀ → Fin n → 𝕂}
    (hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x)
    {r : ℝ} (hrpos : 0 < r) (y : Fin n → 𝕂) :
    ((r : 𝕂) • y ∈ Set.range N₀) ↔ (y ∈ Set.range N₀) := by
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨r • x, by rw [hN₀ r hrpos.le x, hx]⟩⟩
  rintro ⟨x, hx⟩
  refine ⟨r⁻¹ • x, ?_⟩
  rw [hN₀ r⁻¹ (inv_nonneg.mpr hrpos.le) x, hx, smul_smul, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ hrpos.ne', RCLike.ofReal_one, one_smul]

private lemma fiberGaugeInf_smul {𝕂 ℱ₀ : Type*} {n : ℕ} [RCLike 𝕂]
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] (F₀ : Set ℱ₀) {N₀ : ℱ₀ → Fin n → 𝕂}
    (hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x)
    (hN₀0 : N₀ 0 = 0) {r : ℝ} (hr : 0 ≤ r) (y : Fin n → 𝕂) :
    fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) = r * fiberGaugeInf F₀ N₀ y := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [fiberGaugeInf_zero F₀ hN₀0]
  have hset : (fun x : ℱ₀ ↦ gauge F₀ x) '' { x : ℱ₀ | N₀ x = (r : 𝕂) • y } =
      r • ((fun x : ℱ₀ ↦ gauge F₀ x) '' { x : ℱ₀ | N₀ x = y }) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨gauge F₀ (r⁻¹ • x), ⟨r⁻¹ • x, ?_, rfl⟩, ?_⟩
      · change N₀ (r⁻¹ • x) = y
        rw [hN₀ r⁻¹ (inv_nonneg.mpr hrpos.le) x, hx, smul_smul, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hrpos.ne', RCLike.ofReal_one, one_smul]
      · dsimp only
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hrpos.le), smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]
    · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨r • z, ?_, ?_⟩
      · change N₀ (r • z) = (r : 𝕂) • y
        rw [hN₀ r hrpos.le z, hz]
      · dsimp only
        rw [gauge_smul_of_nonneg hrpos.le, smul_eq_mul]
  rw [fiberGaugeInf, hset, Real.sInf_smul_of_nonneg hrpos.le, smul_eq_mul, fiberGaugeInf]

private lemma exists_approxSpline_core {𝕂 ℱ₀ : Type*} {n : ℕ} [RCLike 𝕂]
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] (F₀ : Set ℱ₀) {N₀ : ℱ₀ → Fin n → 𝕂}
    (hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x)
    (hN₀0 : N₀ 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : (Fin n → 𝕂) → ℱ₀,
      (∀ r : ℝ, 0 ≤ r → ∀ y : Fin n → 𝕂, s ((r : 𝕂) • y) = r • s y) ∧
      (∀ y ∈ Set.range N₀, 0 < fiberGaugeInf F₀ N₀ y →
        N₀ (s y) = y ∧ gauge F₀ (s y) < (1 + δ) * fiberGaugeInf F₀ N₀ y) ∧
      (∀ y : Fin n → 𝕂, ¬ (y ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ y) → s y = 0) := by
  classical
  have hunit : ∀ u : Fin n → 𝕂, u ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ u = 1 →
      ∃ x : ℱ₀, N₀ x = u ∧ gauge F₀ x < 1 + δ := by
    rintro u ⟨⟨x₀, hx₀⟩, hKu⟩
    have hlt : fiberGaugeInf F₀ N₀ u < 1 + δ := by linarith
    obtain ⟨t, ⟨x, hx, rfl⟩, htx⟩ := exists_lt_of_csInf_lt
      (⟨gauge F₀ x₀, x₀, hx₀, rfl⟩ :
        ((fun x : ℱ₀ ↦ gauge F₀ x) '' { x : ℱ₀ | N₀ x = u }).Nonempty) hlt
    exact ⟨x, hx, htx⟩
  let s₀ (u : Fin n → 𝕂) : ℱ₀ :=
    if hu : u ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ u = 1 then Classical.choose (hunit u hu)
    else 0
  have hs₀_spec : ∀ u, ∀ hu : u ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ u = 1,
      N₀ (s₀ u) = u ∧ gauge F₀ (s₀ u) < 1 + δ := fun u hu ↦ by
    dsimp only [s₀]; split_ifs; exact Classical.choose_spec (hunit u hu)
  let s (y : Fin n → 𝕂) : ℱ₀ :=
    if hy : y ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ y then
      (fiberGaugeInf F₀ N₀ y) • s₀ (((fiberGaugeInf F₀ N₀ y : 𝕂))⁻¹ • y)
    else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro r hr y
    rcases hr.eq_or_lt with rfl | hrpos
    · have h0not : ¬ ((0 : Fin n → 𝕂) ∈ Set.range N₀ ∧
          0 < fiberGaugeInf F₀ N₀ (0 : Fin n → 𝕂)) := by
        simp [fiberGaugeInf_zero F₀ hN₀0]
      simp only [RCLike.ofReal_zero, zero_smul, s, h0not, ↓reduceDIte]
    have hrange := range_smul_iff hN₀ hrpos y
    have hKpos : 0 < fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) ↔ 0 < fiberGaugeInf F₀ N₀ y := by
      rw [fiberGaugeInf_smul F₀ hN₀ hN₀0 hrpos.le y]; exact mul_pos_iff_of_pos_left hrpos
    by_cases hy : y ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ y
    · have hry : (r : 𝕂) • y ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) :=
        ⟨hrange.mpr hy.1, hKpos.mpr hy.2⟩
      have hscale : ((fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) : 𝕂))⁻¹ • ((r : 𝕂) • y) =
          ((fiberGaugeInf F₀ N₀ y : 𝕂))⁻¹ • y := by
        rw [fiberGaugeInf_smul F₀ hN₀ hN₀0 hrpos.le y, RCLike.ofReal_mul, smul_smul]
        congr 1; field_simp [RCLike.ofReal_ne_zero.mpr hrpos.ne']
      dsimp only [s]; split_ifs
      rw [hscale, fiberGaugeInf_smul F₀ hN₀ hN₀0 hrpos.le y, mul_smul]
    · have hry : ¬ ((r : 𝕂) • y ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ ((r : 𝕂) • y)) :=
        fun h ↦ hy ⟨hrange.mp h.1, hKpos.mp h.2⟩
      dsimp only [s]; split_ifs
      rw [smul_zero]
  · intro y hyrange hyK
    have hy : y ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ y := ⟨hyrange, hyK⟩
    let k : ℝ := fiberGaugeInf F₀ N₀ y
    let u : Fin n → 𝕂 := (k : 𝕂)⁻¹ • y
    have hurange : u ∈ Set.range N₀ := by
      simpa only [u, RCLike.ofReal_inv] using (range_smul_iff hN₀ (inv_pos.mpr hyK) y).mpr hyrange
    have huK : fiberGaugeInf F₀ N₀ u = 1 := by
      dsimp only [u]
      rw [← RCLike.ofReal_inv, fiberGaugeInf_smul F₀ hN₀ hN₀0 (inv_nonneg.mpr hyK.le) y]
      exact inv_mul_cancel₀ hyK.ne'
    obtain ⟨hs₀N, hs₀G⟩ := hs₀_spec u ⟨hurange, huK⟩
    have hsy : s y = k • s₀ u := by dsimp only [s]; split_ifs; rfl
    rw [hsy]
    refine ⟨?_, ?_⟩
    · rw [hN₀ k hyK.le (s₀ u), hs₀N]
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hyK.ne'), one_smul]
    · rw [gauge_smul_of_nonneg hyK.le, smul_eq_mul, mul_comm (1 + δ)]
      exact mul_lt_mul_of_pos_left hs₀G hyK
  · intro y hy
    simp only [s, hy, ↓reduceDIte]

private lemma approxSpline_aux {𝕂 ℱ : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [Module ℝ ℱ] [IsScalarTower ℝ 𝕂 ℱ]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {n : ℕ} {N : ℱ → (Fin n → 𝕂)} (hN : IsPosHomogeneous 𝕂 N)
    (hNbdd : ∃ C : ℝ, ∀ f ∈ F, ‖N f‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : (Fin n → 𝕂) → ℱ,
      IsPosHomogeneous 𝕂 s ∧
        (∀ r : ℝ, 0 ≤ r → ∀ f ∈ F, N (s (N ((r : 𝕂) • f))) = N ((r : 𝕂) • f)) ∧
        (∀ r : ℝ, 0 < r → ∀ f : ℱ, (∃ g ∈ F, f = (r : 𝕂) • g) →
          ∃ g' ∈ F, s (N f) = (((1 + δ) * r : ℝ) : 𝕂) • g') := by
  have hF_convR : Convex ℝ F := (isRealConvex_iff_convex F).mp hF_conv
  have hF_balR : Balanced ℝ F := balanced_real_of_RCLike hF_bal
  let ℱ₀ := Submodule.span ℝ F
  let F₀ : Set ℱ₀ := Submodule.subtype ℱ₀ ⁻¹' F
  obtain ⟨hF₀_zero, hF₀_conv, _, hF₀_abs⟩ := preimage_span_props hF_ne hF_convR hF_balR
  let N₀ : ℱ₀ → Fin n → 𝕂 := fun x ↦ N x.1
  have hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x := fun r hr x ↦ by
    change N (r • x.1) = (r : 𝕂) • N x.1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕂)]
    exact hN r hr x.1
  have hN₀0 : N₀ 0 = 0 := hN.map_zero
  obtain ⟨s, hs_hom, hs_pos, hs_neg⟩ := exists_approxSpline_core F₀ hN₀ hN₀0 hδ
  obtain ⟨C, hC⟩ := hNbdd
  have hKpos : ∀ y ∈ Set.range N₀, y ≠ 0 → 0 < fiberGaugeInf F₀ N₀ y := by
    intro y hyrange hyne
    have ⟨f₀, hf₀⟩ := hF_ne
    have hC0 : 0 ≤ C := (norm_nonneg (N f₀)).trans (hC f₀ hf₀)
    rcases hC0.eq_or_lt with rfl | hCpos
    · exfalso
      obtain ⟨x, hx⟩ := hyrange
      obtain ⟨r, hr, f, hf, hrf⟩ := (mem_span_iff_nonneg_smul hF_ne hF_convR hF_balR x.1).mp x.2
      have hNx : N₀ x = 0 := by
        change N x.1 = 0
        rw [← hrf, RCLike.real_smul_eq_coe_smul (K := 𝕂), hN r hr f,
          norm_le_zero_iff.mp (hC f hf), smul_zero]
      exact hyne (hx.symm.trans hNx)
    · have hlb : ‖y‖ / C ≤ fiberGaugeInf F₀ N₀ y := by
        obtain ⟨x₀, hx₀⟩ := hyrange
        refine le_csInf ⟨gauge F₀ x₀, x₀, hx₀, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        refine le_csInf hF₀_abs.gauge_set_nonempty ?_
        rintro r ⟨hr, z, hz, hzx⟩
        dsimp only at hzx
        have hNy : y = (r : 𝕂) • N z.1 := by
          rw [← hx]; change N x.1 = (r : 𝕂) • N z.1; rw [← hzx]
          change N (r • z.1) = (r : 𝕂) • N z.1
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕂), hN r hr.le z.1]
        have hnorm : ‖y‖ ≤ r * C := by
          rw [hNy, norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left (hC z.1 hz) hr.le
        exact (div_le_iff₀ hCpos).mpr hnorm
      exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hyne) hCpos) hlb
  have h0not : ¬ ((0 : Fin n → 𝕂) ∈ Set.range N₀ ∧ 0 < fiberGaugeInf F₀ N₀ (0 : Fin n → 𝕂)) :=
    by simp [fiberGaugeInf_zero F₀ hN₀0]
  refine ⟨fun y ↦ (s y : ℱ), ?_, ?_, ?_⟩
  · intro r hr y
    dsimp only
    rw [hs_hom r hr y, Submodule.coe_smul, RCLike.real_smul_eq_coe_smul (K := 𝕂)]
  · intro r hr f hf
    let x : ℱ₀ := ⟨(r : 𝕂) • f, by
      rw [← RCLike.real_smul_eq_coe_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span hf)⟩
    by_cases h0 : N ((r : 𝕂) • f) = 0
    · dsimp only
      rw [h0, hs_neg 0 h0not, ZeroMemClass.coe_zero, hN.map_zero]
    · exact (hs_pos (N₀ x) ⟨x, rfl⟩ (hKpos (N₀ x) ⟨x, rfl⟩ h0)).1
  · intro r hr f ⟨g, hg, hfg⟩
    let x : ℱ₀ := ⟨f, by
      rw [hfg, ← RCLike.real_smul_eq_coe_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span hg)⟩
    by_cases h0 : N f = 0
    · refine ⟨0, hF_bal.zero_mem hF_ne, ?_⟩
      dsimp only
      rw [h0, hs_neg 0 h0not, ZeroMemClass.coe_zero, smul_zero]
    · have hgx : gauge F₀ x ≤ r := by
        refine gauge_le_of_mem hr.le ⟨⟨g, Submodule.subset_span hg⟩, hg, ?_⟩
        ext; change r • g = f; rw [RCLike.real_smul_eq_coe_smul (K := 𝕂), hfg]
      have hgs : gauge F₀ (s (N f)) < (1 + δ) * r := calc
        gauge F₀ (s (N f)) < (1 + δ) * fiberGaugeInf F₀ N₀ (N₀ x) :=
          (hs_pos (N₀ x) ⟨x, rfl⟩ (hKpos (N₀ x) ⟨x, rfl⟩ h0)).2
        _ ≤ (1 + δ) * gauge F₀ x :=
          mul_le_mul_of_nonneg_left (fiberGaugeInf_le_gauge F₀ rfl) (by linarith)
        _ ≤ (1 + δ) * r := mul_le_mul_of_nonneg_left hgx (by linarith)
      have hden : 0 < (1 + δ) * r := mul_pos (by linarith) hr
      have hlt1 : gauge F₀ (((1 + δ) * r)⁻¹ • s (N f)) < 1 := by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hden.le), smul_eq_mul,
          inv_mul_lt_iff₀ hden, mul_one]
        exact hgs
      refine ⟨(((1 + δ) * r)⁻¹ • s (N f)).1,
        setOfPred_gauge_lt_one_subset_self hF₀_conv hF₀_zero hF₀_abs hlt1, ?_⟩
      change (s (N f)).1 = (((1 + δ) * r : ℝ) : 𝕂) • (((1 + δ) * r)⁻¹ • (s (N f)).1)
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕂), smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hden.ne', RCLike.ofReal_one, one_smul]

/-- Literal counterexample to Remark 5 (`rem:spline`, `TeX:468-489`) when `N` is unbounded on `F`:
on `Fin 2 → ℝ` with `F = Metric.closedBall 0 1`, `n = 1`, and positively homogeneous
`N x _ := if x 1 = 0 then 0 else (x 0) ^ 2 / |x 1|`, for every `δ > 0`, neither a Minkowski-gauge
approximate spline nor a scaled-`F` approximate spline exists. -/
theorem rem_spline_unbounded_counterexample :
    ∃ (n : ℕ) (F : Set (Fin 2 → ℝ)) (N : (Fin 2 → ℝ) → (Fin n → ℝ)),
      F.Nonempty ∧ IsRealConvex ℝ F ∧ Balanced ℝ F ∧ IsPosHomogeneous ℝ N ∧
      ∀ δ : ℝ, 0 < δ →
        (¬ ∃ s : (Fin n → ℝ) → (Fin 2 → ℝ),
          (∀ y ∈ Set.range N, N (s y) = y) ∧
          (∀ f : Fin 2 → ℝ, gauge F (s (N f)) ≤ (1 + δ) * gauge F f)) ∧
        (¬ ∃ s : (Fin n → ℝ) → (Fin 2 → ℝ),
          IsPosHomogeneous ℝ s ∧
          (∀ r : ℝ, 0 ≤ r → ∀ f ∈ F, N (s (N (r • f))) = N (r • f)) ∧
          (∀ r : ℝ, 0 < r → ∀ f : Fin 2 → ℝ, (∃ g ∈ F, f = r • g) →
            ∃ g' ∈ F, s (N f) = ((1 + δ) * r) • g')) := by
  let F : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  let N : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ if x 1 = 0 then 0 else (x 0) ^ 2 / |x 1|
  have hF_ne : F.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hF_conv : IsRealConvex ℝ F := (isRealConvex_iff_convex F).mpr (convex_closedBall 0 1)
  have hF_bal : Balanced ℝ F := by
    intro a ha x ⟨y, hy, hyx⟩
    dsimp only at hyx ⊢
    rw [← hyx, Metric.mem_closedBall, dist_zero_right, norm_smul]
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    nlinarith [norm_nonneg a, norm_nonneg y]
  have hN_hom : IsPosHomogeneous ℝ N := by
    intro r hr x
    ext _
    simp only [N, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
    rcases hr.eq_or_lt with rfl | hrpos
    · simp
    · by_cases hx : x 1 = 0
      · simp [hx]
      · have hrx : r * x 1 ≠ 0 := mul_ne_zero hrpos.ne' hx
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          mul_pow, abs_mul, abs_of_pos hrpos]
        field_simp [abs_ne_zero.mpr hx, hrpos.ne']
  have hN_zero : N 0 = 0 := hN_hom.map_zero
  have hN_fc : ∀ c : ℝ, 0 < c → N ![c, c ^ 2] = fun _ ↦ 1 := fun c hc ↦ by
    ext _
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    simp [N, hc2, abs_of_pos (sq_pos_of_pos hc)]
  have hmem_fc : ∀ c : ℝ, 0 < c → c ≤ 1 → ![c⁻¹ * c, c⁻¹ * c ^ 2] ∈ F := fun c hc hc1 ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · simp [hc.ne']
    · rw [show c⁻¹ * c ^ 2 = c by field_simp [hc.ne']]
      simpa [Real.norm_of_nonneg hc.le] using hc1
  have hnorm_le_gauge : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ gauge F x := fun x ↦ by
    refine le_csInf ?_ ?_
    · refine ⟨‖x‖ + 1, by positivity, ?_⟩
      refine ⟨(‖x‖ + 1)⁻¹ • x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        linarith
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    · rintro r ⟨hr, g, hg, hgx⟩
      dsimp only at hgx
      rw [← hgx, norm_smul, Real.norm_of_nonneg hr.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hg
      exact mul_le_of_le_one_right hr.le hg
  refine ⟨1, F, N, hF_ne, hF_conv, hF_bal, hN_hom, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨s, hsN, hsgauge⟩
    let y : Fin 1 → ℝ := fun _ ↦ 1
    have hN11 : N ![1, 1] = y := by simpa using hN_fc 1 zero_lt_one
    have hy : N (s y) = y := hsN y ⟨![1, 1], hN11⟩
    have hsy_ne : s y ≠ 0 := fun hz ↦ by
      have h0 : (0 : ℝ) = 1 := by simpa [hz, hN_zero, y] using congrFun hy 0
      exact zero_ne_one h0
    let c : ℝ := min 1 (‖s y‖ / (2 * (1 + δ)))
    have hc : 0 < c := lt_min zero_lt_one (div_pos (norm_pos_iff.mpr hsy_ne) (by linarith))
    have hgc : gauge F ![c, c ^ 2] ≤ c := by
      refine gauge_le_of_mem hc.le ⟨![c⁻¹ * c, c⁻¹ * c ^ 2], hmem_fc c hc (min_le_left _ _), ?_⟩
      ext i
      fin_cases i <;> simp [hc.ne']
    have hbd := calc
      ‖s y‖ ≤ gauge F (s y) := hnorm_le_gauge (s y)
      _ = gauge F (s (N ![c, c ^ 2])) := by rw [hN_fc c hc]
      _ ≤ (1 + δ) * gauge F ![c, c ^ 2] := hsgauge ![c, c ^ 2]
      _ ≤ (1 + δ) * c := mul_le_mul_of_nonneg_left hgc (by linarith)
      _ ≤ (1 + δ) * (‖s y‖ / (2 * (1 + δ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ‖s y‖ / 2 := by field_simp [show (1 + δ) ≠ 0 by linarith]
    linarith [norm_pos_iff.mpr hsy_ne]
  · rintro ⟨s, _, hsN, hsg⟩
    let y : Fin 1 → ℝ := fun _ ↦ 1
    have hN11 : N ![1, 1] = y := by simpa using hN_fc 1 zero_lt_one
    have h11_mem : (![1, 1] : Fin 2 → ℝ) ∈ F := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp
    have hy : N (s y) = y := by
      have h1 := hsN 1 zero_le_one ![1, 1] h11_mem
      simpa [hN11] using h1
    have hsy_ne : s y ≠ 0 := fun hz ↦ by
      have h0 : (0 : ℝ) = 1 := by simpa [hz, hN_zero, y] using congrFun hy 0
      exact zero_ne_one h0
    let c : ℝ := min 1 (‖s y‖ / (2 * (1 + δ)))
    have hc : 0 < c := lt_min zero_lt_one (div_pos (norm_pos_iff.mpr hsy_ne) (by linarith))
    have hfc : ∃ g ∈ F, ![c, c ^ 2] = c • g := by
      refine ⟨![c⁻¹ * c, c⁻¹ * c ^ 2], hmem_fc c hc (min_le_left _ _), ?_⟩
      ext i
      fin_cases i <;> simp [hc.ne']
    obtain ⟨g', hg', hsg'⟩ := hsg c hc ![c, c ^ 2] hfc
    rw [Metric.mem_closedBall, dist_zero_right] at hg'
    have hbd := calc
      ‖s y‖ = ‖s (N ![c, c ^ 2])‖ := by rw [hN_fc c hc]
      _ = ‖((1 + δ) * c) • g'‖ := by rw [hsg']
      _ = (1 + δ) * c * ‖g'‖ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) hc.le)]
      _ ≤ (1 + δ) * c := mul_le_of_le_one_right (mul_nonneg (by linarith) hc.le) hg'
      _ ≤ (1 + δ) * (‖s y‖ / (2 * (1 + δ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ‖s y‖ / 2 := by field_simp [show (1 + δ) ≠ 0 by linarith]
    linarith [norm_pos_iff.mpr hsy_ne]

/-- Sharp bounded-`N` repair of Remark 5 (`rem:spline`, `TeX:468-489`): existence of a positively
homogeneous approximate spline `s : (Fin n → 𝕂) → ℱ` when `N` is bounded on `F`. -/
theorem exists_posHom_approxSpline {𝕂 ℱ : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {n : ℕ} {N : ℱ → (Fin n → 𝕂)} (hN : IsPosHomogeneous 𝕂 N)
    (hNbdd : ∃ C : ℝ, ∀ f ∈ F, ‖N f‖ ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : (Fin n → 𝕂) → ℱ,
      IsPosHomogeneous 𝕂 s ∧
        (∀ r : ℝ, 0 ≤ r → ∀ f ∈ F, N (s (N ((r : 𝕂) • f))) = N ((r : 𝕂) • f)) ∧
        (∀ r : ℝ, 0 < r → ∀ f : ℱ, (∃ g ∈ F, f = (r : 𝕂) • g) →
          ∃ g' ∈ F, s (N f) = (((1 + δ) * r : ℝ) : 𝕂) • g') := by
  let : Module ℝ ℱ := Module.restrictScalars ℝ 𝕂 ℱ
  let : IsScalarTower ℝ 𝕂 ℱ := IsScalarTower.restrictScalars ℝ 𝕂 ℱ
  exact approxSpline_aux hF_ne hF_conv hF_bal hN hNbdd hδ

end SpanAndSpline

/-! ### 3. Zero-Gauge Fiber Limits and `prop_main` -/

section PropMain

private lemma dist_tendsto_zero_of_fiber {𝕂 ℱ₀ 𝒢 : Type*} {n : ℕ} [RCLike 𝕂]
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {F₀ : Set ℱ₀} (hF₀_conv : Convex ℝ F₀) (hF₀_zero : (0 : ℱ₀) ∈ F₀) (hF₀_abs : Absorbent ℝ F₀)
    {S₀ : ℱ₀ → 𝒢} (hS₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, S₀ (r • x) = (r : 𝕂) • S₀ x)
    {N₀ : ℱ₀ → Fin n → 𝕂} (hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x)
    {D : ℝ} (hD : 0 ≤ D)
    (hDiam : ∀ x₁ ∈ F₀, ∀ x₂ ∈ F₀, N₀ x₁ = N₀ x₂ → ‖S₀ x₁ - S₀ x₂‖ ≤ D)
    {y : Fin n → 𝕂} {x₁ x₂ : ℕ → ℱ₀}
    (hx₁N : ∀ k, N₀ (x₁ k) = y) (hx₂N : ∀ k, N₀ (x₂ k) = y)
    (hx₁G : Tendsto (fun k ↦ gauge F₀ (x₁ k)) atTop (𝓝 0))
    (hx₂G : Tendsto (fun k ↦ gauge F₀ (x₂ k)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ k ≥ M, dist (S₀ (x₁ m)) (S₀ (x₂ k)) < ε := by
  intro ε hε
  let R : ℝ := (D + 1) / ε
  have hR : 0 < R := div_pos (by linarith) hε
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hx₁G.eventually (gt_mem_nhds (inv_pos.mpr hR)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hx₂G.eventually (gt_mem_nhds (inv_pos.mpr hR)))
  refine ⟨max M₁ M₂, fun m hm k hk ↦ ?_⟩
  have hG1 : gauge F₀ (R • x₁ m) < 1 := by
    rw [gauge_smul_of_nonneg hR.le, smul_eq_mul]
    exact (mul_lt_mul_of_pos_left (hM₁ m (le_trans (le_max_left _ _) hm)) hR).trans_eq
      (mul_inv_cancel₀ hR.ne')
  have hG2 : gauge F₀ (R • x₂ k) < 1 := by
    rw [gauge_smul_of_nonneg hR.le, smul_eq_mul]
    exact (mul_lt_mul_of_pos_left (hM₂ k (le_trans (le_max_right _ _) hk)) hR).trans_eq
      (mul_inv_cancel₀ hR.ne')
  have hbd := hDiam (R • x₁ m)
    (setOfPred_gauge_lt_one_subset_self hF₀_conv hF₀_zero hF₀_abs hG1) (R • x₂ k)
    (setOfPred_gauge_lt_one_subset_self hF₀_conv hF₀_zero hF₀_abs hG2)
    (by rw [hN₀ R hR.le (x₁ m), hN₀ R hR.le (x₂ k), hx₁N m, hx₂N k])
  rw [hS₀ R hR.le (x₁ m), hS₀ R hR.le (x₂ k), ← smul_sub, norm_smul, RCLike.norm_ofReal,
    abs_of_pos hR, ← dist_eq_norm] at hbd
  have hDR : D / R < ε := by
    dsimp only [R]; rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith : 0 < D + 1)]; nlinarith
  exact lt_of_le_of_lt ((le_div_iff₀' hR).mpr hbd) hDR

private lemma exists_zeroFiberMap_core {𝕂 ℱ₀ 𝒢 : Type*} {n : ℕ} [RCLike 𝕂]
    [AddCommGroup ℱ₀] [Module ℝ ℱ₀] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F₀ : Set ℱ₀} (hF₀_conv : Convex ℝ F₀) (hF₀_zero : (0 : ℱ₀) ∈ F₀) (hF₀_abs : Absorbent ℝ F₀)
    {S₀ : ℱ₀ → 𝒢} (hS₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, S₀ (r • x) = (r : 𝕂) • S₀ x)
    (hS₀0 : S₀ 0 = 0)
    {N₀ : ℱ₀ → Fin n → 𝕂} (hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x)
    (hN₀0 : N₀ 0 = 0)
    {D : ℝ} (hD : 0 ≤ D)
    (hDiam : ∀ x₁ ∈ F₀, ∀ x₂ ∈ F₀, N₀ x₁ = N₀ x₂ → ‖S₀ x₁ - S₀ x₂‖ ≤ D) :
    ∃ φ₀ : (Fin n → 𝕂) → 𝒢,
      (∀ r : ℝ, 0 ≤ r → ∀ y ∈ Set.range N₀, fiberGaugeInf F₀ N₀ y = 0 →
        φ₀ ((r : 𝕂) • y) = (r : 𝕂) • φ₀ y) ∧
      (φ₀ 0 = 0) ∧
      (∀ x ∈ F₀, fiberGaugeInf F₀ N₀ (N₀ x) = 0 → ‖S₀ x - φ₀ (N₀ x)‖ ≤ D) := by
  classical
  have hchoose_seq : ∀ y : Fin n → 𝕂, y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0 →
      ∀ k : ℕ, ∃ x : ℱ₀, N₀ x = y ∧ gauge F₀ x < (1 : ℝ) / (k + 1 : ℝ) := by
    rintro y ⟨⟨x₀, hx₀⟩, hKy⟩ k
    have hlt : fiberGaugeInf F₀ N₀ y < (1 : ℝ) / (k + 1 : ℝ) := by rw [hKy]; positivity
    obtain ⟨t, ⟨x, hx, rfl⟩, htx⟩ := exists_lt_of_csInf_lt
      (⟨gauge F₀ x₀, x₀, hx₀, rfl⟩ :
        ((fun x : ℱ₀ ↦ gauge F₀ x) '' { x : ℱ₀ | N₀ x = y }).Nonempty) hlt
    exact ⟨x, hx, htx⟩
  let seq (y : Fin n → 𝕂) (k : ℕ) : ℱ₀ :=
    if hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0 then Classical.choose (hchoose_seq y hy k)
    else 0
  have hseq_N : ∀ y, ∀ hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0, ∀ k,
      N₀ (seq y k) = y := fun y hy k ↦ by
    dsimp only [seq]; split_ifs; exact (Classical.choose_spec (hchoose_seq y hy k)).1
  have hseq_G : ∀ y, ∀ hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0, ∀ k,
      gauge F₀ (seq y k) < (1 : ℝ) / (k + 1 : ℝ) := fun y hy k ↦ by
    dsimp only [seq]; split_ifs; exact (Classical.choose_spec (hchoose_seq y hy k)).2
  have hseq_G0 : ∀ y, ∀ hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0,
      Tendsto (fun k ↦ gauge F₀ (seq y k)) atTop (𝓝 0) := fun y hy ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ gauge_nonneg _)
      fun k ↦ (hseq_G y hy k).le
  have hlim_ex : ∀ y : Fin n → 𝕂, ∀ _ : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0,
      ∃ g : 𝒢, Tendsto (fun k ↦ S₀ (seq y k)) atTop (𝓝 g) := fun y hy ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr <|
      dist_tendsto_zero_of_fiber hF₀_conv hF₀_zero hF₀_abs hS₀ hN₀ hD hDiam
        (hseq_N y hy) (hseq_N y hy) (hseq_G0 y hy) (hseq_G0 y hy)
  let φ₀ (y : Fin n → 𝕂) : 𝒢 :=
    if hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0 then Classical.choose (hlim_ex y hy) else 0
  have hφ₀_lim : ∀ y, ∀ hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0,
      Tendsto (fun k ↦ S₀ (seq y k)) atTop (𝓝 (φ₀ y)) := fun y hy ↦ by
    dsimp only [φ₀]; split_ifs; exact Classical.choose_spec (hlim_ex y hy)
  have huniq : ∀ y (hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0)
      (x : ℕ → ℱ₀) (hxN : ∀ k, N₀ (x k) = y)
      (hxG : Tendsto (fun k ↦ gauge F₀ (x k)) atTop (𝓝 0))
      (g : 𝒢) (hxg : Tendsto (fun k ↦ S₀ (x k)) atTop (𝓝 g)), φ₀ y = g := by
    intro y hy x hxN hxG g hxg
    have hdist0 := (hφ₀_lim y hy).dist hxg
    have hzero : dist (φ₀ y) g = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
      rw [zero_add]
      obtain ⟨M, hM⟩ := dist_tendsto_zero_of_fiber hF₀_conv hF₀_zero hF₀_abs hS₀ hN₀ hD hDiam
        (hseq_N y hy) hxN (hseq_G0 y hy) hxG ε hε
      exact le_of_tendsto hdist0 (eventually_atTop.mpr ⟨M, fun k hk ↦ (hM k hk k hk).le⟩)
    exact dist_eq_zero.mp hzero
  have hφ₀0 : φ₀ 0 = 0 := huniq 0 ⟨⟨0, hN₀0⟩, fiberGaugeInf_zero F₀ hN₀0⟩
    (fun _ ↦ 0) (fun _ ↦ hN₀0) (by simp only [gauge_zero]; exact tendsto_const_nhds) 0
    (by simp only [hS₀0]; exact tendsto_const_nhds)
  refine ⟨φ₀, ?_, hφ₀0, ?_⟩
  · intro r hr y hyrange hyK
    rcases hr.eq_or_lt with rfl | hrpos
    · simp [hφ₀0]
    have hy : y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ y = 0 := ⟨hyrange, hyK⟩
    have hry : (r : 𝕂) • y ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) = 0 :=
      ⟨(range_smul_iff hN₀ hrpos y).mpr hyrange,
        by rw [fiberGaugeInf_smul F₀ hN₀ hN₀0 hrpos.le y, hyK, mul_zero]⟩
    refine huniq ((r : 𝕂) • y) hry (fun k ↦ r • seq y k)
      (fun k ↦ by rw [hN₀ r hrpos.le (seq y k), hseq_N y hy k]) ?_ ((r : 𝕂) • φ₀ y) ?_
    · have hG : (fun k ↦ gauge F₀ (r • seq y k)) = fun k ↦ r * gauge F₀ (seq y k) := by
        ext k; rw [gauge_smul_of_nonneg hrpos.le, smul_eq_mul]
      rw [hG]; simpa [mul_zero] using tendsto_const_nhds.mul (hseq_G0 y hy)
    · have hS : (fun k ↦ S₀ (r • seq y k)) = fun k ↦ (r : 𝕂) • S₀ (seq y k) := by
        ext k; exact hS₀ r hrpos.le (seq y k)
      rw [hS]; exact (hφ₀_lim y hy).const_smul (r : 𝕂)
  · intro x hxF₀ hK0
    have hy : N₀ x ∈ Set.range N₀ ∧ fiberGaugeInf F₀ N₀ (N₀ x) = 0 := ⟨⟨x, rfl⟩, hK0⟩
    have hbd : ∀ k : ℕ, dist (S₀ x) (S₀ (seq (N₀ x) k)) ≤ D := fun k ↦ by
      have hk1 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ k + 1) (by positivity)
      rw [dist_eq_norm]
      exact hDiam x hxF₀ (seq (N₀ x) k)
        (setOfPred_gauge_lt_one_subset_self hF₀_conv hF₀_zero hF₀_abs
          ((hseq_G (N₀ x) hy k).trans_le hk1)) (hseq_N (N₀ x) hy k).symm
    rw [← dist_eq_norm]
    exact le_of_tendsto (tendsto_const_nhds.dist (hφ₀_lim (N₀ x) hy)) (Eventually.of_forall hbd)

private lemma prop_main_posHom_aux {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [Module ℝ ℱ] [IsScalarTower ℝ 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {S : ℱ → 𝒢} (hS : IsPosHomogeneous 𝕂 S) {n : ℕ} {N : ℱ → (Fin n → 𝕂)}
    (hN : IsPosHomogeneous 𝕂 N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : (Fin n → 𝕂) → 𝒢,
      IsPosHomogeneous 𝕂 φ ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (1 + δ) * diamInfo N S F := by
  classical
  by_cases htop : diamInfo N S F = ⊤
  · refine ⟨fun _ ↦ 0, fun r _ _ ↦ (smul_zero (r : 𝕂)).symm, ?_⟩
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']; exact le_top
  let D : ℝ := (diamInfo N S F).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ENNReal.ofReal D = diamInfo N S F := ENNReal.ofReal_toReal htop
  let ℱ₀ := Submodule.span ℝ F
  let F₀ : Set ℱ₀ := Submodule.subtype ℱ₀ ⁻¹' F
  obtain ⟨hF₀_zero, hF₀_conv, _, hF₀_abs⟩ := preimage_span_props hF_ne
    ((isRealConvex_iff_convex F).mp hF_conv) (balanced_real_of_RCLike hF_bal)
  let S₀ : ℱ₀ → 𝒢 := fun x ↦ S x.1
  let N₀ : ℱ₀ → Fin n → 𝕂 := fun x ↦ N x.1
  have hS₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, S₀ (r • x) = (r : 𝕂) • S₀ x := fun r hr x ↦ by
    change S (r • x.1) = (r : 𝕂) • S x.1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕂)]; exact hS r hr x.1
  have hN₀ : ∀ r : ℝ, 0 ≤ r → ∀ x : ℱ₀, N₀ (r • x) = (r : 𝕂) • N₀ x := fun r hr x ↦ by
    change N (r • x.1) = (r : 𝕂) • N x.1
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕂)]; exact hN r hr x.1
  have hS₀0 : S₀ 0 = 0 := hS.map_zero
  have hN₀0 : N₀ 0 = 0 := hN.map_zero
  have hDiam : ∀ x₁ ∈ F₀, ∀ x₂ ∈ F₀, N₀ x₁ = N₀ x₂ → ‖S₀ x₁ - S₀ x₂‖ ≤ D := fun x₁ hx₁ x₂ hx₂ hNx ↦
    by
      have hle : (‖S₀ x₁ - S₀ x₂‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal D := by
        rw [hD_eq, diamInfo_eq_iSup_pairs]
        exact le_iSup₂_of_le x₁.1 hx₁ (le_iSup₂_of_le x₂.1 hx₂ (le_iSup_of_le hNx le_rfl))
      simpa [ENNReal.toReal_ofReal hD] using ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
  obtain ⟨s, hs_hom, hs_pos, _⟩ := exists_approxSpline_core F₀ hN₀ hN₀0 hδ
  obtain ⟨φ₀, hφ₀_hom, hφ₀0, hφ₀_err⟩ :=
    exists_zeroFiberMap_core hF₀_conv hF₀_zero hF₀_abs hS₀ hS₀0 hN₀ hN₀0 hD hDiam
  let φ (y : Fin n → 𝕂) : 𝒢 :=
    if y ∈ Set.range N₀ then (if 0 < fiberGaugeInf F₀ N₀ y then S₀ (s y) else φ₀ y) else 0
  refine ⟨φ, ?_, ?_⟩
  · intro r hr y
    rcases hr.eq_or_lt with rfl | hrpos
    · have h0mem : (0 : Fin n → 𝕂) ∈ Set.range N₀ := ⟨0, hN₀0⟩
      have h0not : ¬ (0 < fiberGaugeInf F₀ N₀ (0 : Fin n → 𝕂)) := by
        simp [fiberGaugeInf_zero F₀ hN₀0]
      simp only [RCLike.ofReal_zero, zero_smul, φ, h0mem, h0not, ↓reduceIte, hφ₀0]
    have hrange := range_smul_iff hN₀ hrpos y
    have hKpos : 0 < fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) ↔ 0 < fiberGaugeInf F₀ N₀ y := by
      rw [fiberGaugeInf_smul F₀ hN₀ hN₀0 hrpos.le y]; exact mul_pos_iff_of_pos_left hrpos
    by_cases hyrange : y ∈ Set.range N₀
    · by_cases hyK : 0 < fiberGaugeInf F₀ N₀ y
      · simp only [φ, hrange.mpr hyrange, hyrange, hKpos.mpr hyK, hyK, ↓reduceIte]
        rw [hs_hom r hrpos.le y, hS₀ r hrpos.le (s y)]
      · have hyK0 : fiberGaugeInf F₀ N₀ y = 0 :=
          le_antisymm (not_lt.mp hyK) (fiberGaugeInf_nonneg F₀ N₀ y)
        have hryK : ¬ 0 < fiberGaugeInf F₀ N₀ ((r : 𝕂) • y) := mt hKpos.mp hyK
        simp only [φ, hrange.mpr hyrange, hyrange, hryK, hyK, ↓reduceIte]
        exact hφ₀_hom r hrpos.le y hyrange hyK0
    · have hry : (r : 𝕂) • y ∉ Set.range N₀ := fun h ↦ hyrange (hrange.mp h)
      simp only [φ, hry, hyrange, ↓reduceIte, smul_zero]
  · rw [worstCaseErr_def, ← hD_eq, ← ENNReal.ofReal_mul (by linarith)]
    refine iSup₂_le fun f hf ↦ ?_
    let x : ℱ₀ := ⟨f, Submodule.subset_span hf⟩
    have hxF₀ : x ∈ F₀ := hf
    have hNrange : N f ∈ Set.range N₀ := ⟨x, rfl⟩
    have herr_real : ‖S f - φ (N f)‖ ≤ (1 + δ) * D := by
      by_cases hyK : 0 < fiberGaugeInf F₀ N₀ (N f)
      · simp only [φ, hNrange, hyK, ↓reduceIte]
        have h1d : 0 < 1 + δ := by linarith
        let c : ℝ := (1 + δ)⁻¹
        have hc : 0 < c := inv_pos.mpr h1d
        let x' : ℱ₀ := c • x
        have hx'G : gauge F₀ x' ≤ c := by
          rw [gauge_smul_of_nonneg hc.le, smul_eq_mul]
          exact mul_le_of_le_one_right hc.le (gauge_le_one_of_mem hxF₀)
        have hNx'pos : 0 < fiberGaugeInf F₀ N₀ (N₀ x') := by
          change 0 < fiberGaugeInf F₀ N₀ (N₀ (c • x))
          rw [hN₀ c hc.le x, fiberGaugeInf_smul F₀ hN₀ hN₀0 hc.le (N₀ x)]; exact mul_pos hc hyK
        obtain ⟨hsN, hsG⟩ := hs_pos (N₀ x') ⟨x', rfl⟩ hNx'pos
        have hsG1 : gauge F₀ (s (N₀ x')) < 1 := calc
          gauge F₀ (s (N₀ x')) < (1 + δ) * fiberGaugeInf F₀ N₀ (N₀ x') := hsG
          _ ≤ (1 + δ) * gauge F₀ x' :=
            mul_le_mul_of_nonneg_left (fiberGaugeInf_le_gauge F₀ rfl) h1d.le
          _ ≤ (1 + δ) * c := mul_le_mul_of_nonneg_left hx'G h1d.le
          _ = 1 := mul_inv_cancel₀ h1d.ne'
        have hbd' := hDiam x' (setOfPred_gauge_lt_one_subset_self hF₀_conv hF₀_zero hF₀_abs
          (hx'G.trans_lt (inv_lt_one_of_one_lt₀ (by linarith)))) (s (N₀ x'))
          (setOfPred_gauge_lt_one_subset_self hF₀_conv hF₀_zero hF₀_abs hsG1) hsN.symm
        have hscale_diff :
            S f - S₀ (s (N f)) = ((1 + δ : ℝ) : 𝕂) • (S₀ x' - S₀ (s (N₀ x'))) := by
          change S₀ x - S₀ (s (N₀ x)) = ((1 + δ : ℝ) : 𝕂) • (S₀ (c • x) - S₀ (s (N₀ (c • x))))
          rw [hN₀ c hc.le x, hs_hom c hc.le (N₀ x), hS₀ c hc.le x, hS₀ c hc.le (s (N₀ x)),
            ← smul_sub, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ h1d.ne',
            RCLike.ofReal_one, one_smul]
        rw [hscale_diff, norm_smul, RCLike.norm_ofReal, abs_of_pos h1d]
        exact mul_le_mul_of_nonneg_left hbd' h1d.le
      · have hK0 : fiberGaugeInf F₀ N₀ (N₀ x) = 0 :=
          le_antisymm (not_lt.mp hyK) (fiberGaugeInf_nonneg F₀ N₀ (N₀ x))
        simp only [φ, hNrange, hyK, ↓reduceIte]
        exact (hφ₀_err x hxF₀ hK0).trans (le_mul_of_one_le_left hD (by linarith))
    simpa [ENNReal.ofReal] using ENNReal.ofReal_le_ofReal herr_real

/-- Existence of a positively homogeneous `(1 + δ)`-optimal recovery map `φ : (Fin n → 𝕂) → 𝒢`
for a positively homogeneous solution operator `S` and positively homogeneous information mapping
`N` on a nonempty, real-convex, `𝕂`-balanced input class `F`. -/
theorem prop_main_posHom {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {S : ℱ → 𝒢} (hS : IsPosHomogeneous 𝕂 S) {n : ℕ} {N : ℱ → (Fin n → 𝕂)}
    (hN : IsPosHomogeneous 𝕂 N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : (Fin n → 𝕂) → 𝒢,
      IsPosHomogeneous 𝕂 φ ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (1 + δ) * diamInfo N S F ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (2 + 2 * δ) * radInfo N S F := by
  let : Module ℝ ℱ := Module.restrictScalars ℝ 𝕂 ℱ
  let : IsScalarTower ℝ 𝕂 ℱ := IsScalarTower.restrictScalars ℝ 𝕂 ℱ
  obtain ⟨φ, hφ_hom, hφ_diam⟩ := prop_main_posHom_aux hF_ne hF_conv hF_bal hS hN hδ
  refine ⟨φ, hφ_hom, hφ_diam, ?_⟩
  calc worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (1 + δ) * diamInfo N S F := hφ_diam
    _ ≤ ENNReal.ofReal (1 + δ) * (2 * radInfo N S F) :=
        mul_le_mul_of_nonneg_left (diamInfo_le_two_mul_radInfo N S F) zero_le
    _ = ENNReal.ofReal (2 + 2 * δ) * radInfo N S F := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by linarith)]
        ring_nf

private noncomputable def unitPhase {𝕂 : Type*} {n : ℕ} [RCLike 𝕂]
    (y : Fin n → 𝕂) : 𝕂 := by
  classical
  exact if hy : y = 0 then 1
  else
    let i₀ := Fin.find (fun i : Fin n ↦ y i ≠ 0) (Function.ne_iff.mp hy)
    y i₀ / ((‖y i₀‖ : ℝ) : 𝕂)

private lemma norm_unitPhase {𝕂 : Type*} {n : ℕ} [RCLike 𝕂] (y : Fin n → 𝕂) :
    ‖unitPhase y‖ = 1 := by
  classical
  by_cases hy : y = 0
  · simp [unitPhase, hy]
  · have hspec := Fin.find_spec (Function.ne_iff.mp hy)
    have hnorm_pos : 0 < ‖y (Fin.find (fun i : Fin n ↦ y i ≠ 0) (Function.ne_iff.mp hy))‖ :=
      norm_pos_iff.mpr hspec
    simp only [unitPhase, hy, ↓reduceDIte, norm_div, RCLike.norm_ofReal, abs_of_pos hnorm_pos]
    exact div_self hnorm_pos.ne'

private lemma unitPhase_ne_zero {𝕂 : Type*} {n : ℕ} [RCLike 𝕂] (y : Fin n → 𝕂) :
    unitPhase y ≠ 0 := fun h0 ↦ by
  have hnorm := norm_unitPhase y
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

private lemma unitPhase_smul {𝕂 : Type*} {n : ℕ} [RCLike 𝕂] {c : 𝕂} (hc : c ≠ 0)
    {y : Fin n → 𝕂} (hy : y ≠ 0) :
    unitPhase (c • y) = (c / ((‖c‖ : ℝ) : 𝕂)) * unitPhase y := by
  classical
  have hcy : c • y ≠ 0 := smul_ne_zero hc hy
  have hfind : Fin.find (fun i : Fin n ↦ (c • y) i ≠ 0) (Function.ne_iff.mp hcy) =
      Fin.find (fun i : Fin n ↦ y i ≠ 0) (Function.ne_iff.mp hy) :=
    Fin.find_congr' fun {i} ↦ by simp [Pi.smul_apply, smul_eq_mul, hc]
  have hc0 : ((‖c‖ : ℝ) : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  have hy0 : ((‖y (Fin.find (fun i : Fin n ↦ y i ≠ 0)
      (Function.ne_iff.mp hy))‖ : ℝ) : 𝕂) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (Fin.find_spec (Function.ne_iff.mp hy)))
  simp only [unitPhase, hcy, hy, ↓reduceDIte]
  rw [hfind]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.ofReal_mul]
  field_simp [hc0, hy0]

/-- Existence of a full `𝕂`-homogeneous `(1 + δ)`-optimal recovery map `φ : (Fin n → 𝕂) → 𝒢`
when both `S` and `N` are `𝕂`-homogeneous. -/
theorem prop_main_hom {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {S : ℱ → 𝒢} (hS : IsHomogeneous 𝕂 S) {n : ℕ} {N : ℱ → (Fin n → 𝕂)}
    (hN : IsHomogeneous 𝕂 N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : (Fin n → 𝕂) → 𝒢,
      IsHomogeneous 𝕂 φ ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (1 + δ) * diamInfo N S F ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (2 + 2 * δ) * radInfo N S F := by
  obtain ⟨φt, hφt_hom, hφt_diam, hφt_rad⟩ :=
    prop_main_posHom hF_ne hF_conv hF_bal hS.isPosHomogeneous hN.isPosHomogeneous hδ
  let φ (y : Fin n → 𝕂) : 𝒢 := unitPhase y • φt ((unitPhase y)⁻¹ • y)
  have hφ_hom : IsHomogeneous 𝕂 φ := by
    intro c y
    rcases eq_or_ne c 0 with rfl | hc
    · simp [φ, hφt_hom.map_zero]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [φ, hφt_hom.map_zero]
    have hphase := unitPhase_smul hc hy
    have hnorm : ((‖c‖ : ℝ) : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have harg : (unitPhase (c • y))⁻¹ • (c • y) = ((‖c‖ : ℝ) : 𝕂) • ((unitPhase y)⁻¹ • y) := by
      rw [smul_smul, smul_smul, hphase]
      congr 1
      field_simp [hc, hnorm, unitPhase_ne_zero y]
    dsimp only [φ]
    rw [harg, hφt_hom ‖c‖ (norm_nonneg c), hphase, smul_smul, smul_smul]
    congr 1
    field_simp [hnorm]
  have herr_le : worstCaseErr (φ ∘ N) S F ≤ worstCaseErr (φt ∘ N) S F := by
    rw [worstCaseErr_def, worstCaseErr_def]
    refine iSup₂_le fun f hf ↦ ?_
    by_cases hNf : N f = 0
    · simp only [Function.comp_apply, hNf, hφ_hom.map_zero, sub_zero]
      exact le_iSup₂_of_le f hf (by simp [hNf, hφt_hom.map_zero])
    · let u : 𝕂 := unitPhase (N f)
      have huinv_norm : ‖u⁻¹‖ ≤ 1 := by rw [norm_inv, norm_unitPhase, inv_one]
      let f' : ℱ := u⁻¹ • f
      have hdiff : S f - φ (N f) = u • (S f' - φt (N f')) := by
        have hSf : S f = u • S f' := by
          dsimp only [f']
          rw [hS u⁻¹ f, smul_smul, mul_inv_cancel₀ (unitPhase_ne_zero (N f)), one_smul]
        have hφNf : φ (N f) = u • φt (N f') := by
          dsimp only [φ, u]
          rw [hN u⁻¹ f]
        rw [hSf, hφNf, smul_sub]
      have hnorm_eq : ‖S f - φ (N f)‖₊ = ‖S f' - φt (N f')‖₊ := by
        apply NNReal.coe_injective
        change ‖S f - φ (N f)‖ = ‖S f' - φt (N f')‖
        rw [hdiff, norm_smul, norm_unitPhase, one_mul]
      simp only [Function.comp_apply]
      rw [hnorm_eq]
      exact le_iSup₂_of_le f' (hF_bal.smul_mem huinv_norm hf) le_rfl
  exact ⟨φ, hφ_hom, herr_le.trans hφt_diam, herr_le.trans hφt_rad⟩

/-- Full statement of the optimal homogeneous recovery theorem: existence of a positively
homogeneous `(1 + δ)`-optimal recovery map, and of a `𝕂`-homogeneous recovery map with the same
bounds whenever `S` and `N` are `𝕂`-homogeneous. -/
theorem prop_main {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {S : ℱ → 𝒢} (hS : IsPosHomogeneous 𝕂 S) {n : ℕ} {N : ℱ → (Fin n → 𝕂)}
    (hN : IsPosHomogeneous 𝕂 N) {δ : ℝ} (hδ : 0 < δ) :
    (∃ φ : (Fin n → 𝕂) → 𝒢,
      IsPosHomogeneous 𝕂 φ ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (1 + δ) * diamInfo N S F ∧
        worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (2 + 2 * δ) * radInfo N S F) ∧
    (IsHomogeneous 𝕂 S → IsHomogeneous 𝕂 N →
      ∃ φ : (Fin n → 𝕂) → 𝒢,
        IsHomogeneous 𝕂 φ ∧
          worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (1 + δ) * diamInfo N S F ∧
          worstCaseErr (φ ∘ N) S F ≤ ENNReal.ofReal (2 + 2 * δ) * radInfo N S F) :=
  ⟨prop_main_posHom hF_ne hF_conv hF_bal hS hN hδ,
    fun hSh hNh ↦ prop_main_hom hF_ne hF_conv hF_bal hSh hNh hδ⟩

end PropMain

end

end Papers.arxiv_2311_15767
