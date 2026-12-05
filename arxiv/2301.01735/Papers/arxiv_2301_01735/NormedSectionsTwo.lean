module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, "Normed spaces using
   intrinsically Lipschitz sections and Extension Theorem for the intrinsically H\"older
   sections", arXiv:2301.01735 (v1), https://arxiv.org/abs/2301.01735. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01735.NormedSections

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Normed Spaces of Intrinsically Lipschitz Sections (Part II)

This module completes the formalization of Section 3 ("Normed space for the intrinsically
Lipschitz sections") of Daniela Di Donato, *Normed spaces using intrinsically Lipschitz sections
and Extension Theorem for the intrinsically H\"older sections* (`arXiv:2301.01735v1`, `Normed.tex`
lines 407–538), verified under standard Lean axioms, building on
`Papers.«arxiv-2301.01735».NormedSections`.

## Main declarations

* `sectionSemi₂` and `sectionNorm₂`: repaired Version 2 seminorm and norm on
  `ScaledSectionSpace K π` (eq. (9), `\label{banachspace.18}`, and Theorem 3.4,
  `\label{24theoremNormed.2}`).
* `ScaledSectionNormed`, `ScaledSectionNorm1`, and `ScaledSectionNorm2`: wrapper types equipping
  `ScaledSectionSpace K π` with genuine `NormedAddCommGroup` and `NormedSpace ℝ` instances for
  both Version 1 (Theorem 3.1) and Version 2 (Theorem 3.4), together with `scaledSectionNorm1Equiv`
  and `scaledSectionNorm2Equiv`.
* `intrinsicLipschitzConeSet`, `intrinsicLipschitzCone`, `toScaledSectionNorm1`,
  `toScaledSectionNorm2`, `intrinsicLipschitzConeInNorm1`, `intrinsicLipschitzConeInNorm2`,
  `intrinsicLipschitzCone_norm1_axioms`, and `intrinsicLipschitzCone_norm2_axioms`: embedding of
  the restricted Lipschitz cone into both normed spaces and proof of all positive cone-norm
  axioms.
* `euclidean_scaledSectionNorm_summary` and `exists_nondegenerate_scaledSectionNorm_witness`:
  specialization to `EuclideanSpace ℝ (Fin κ)` and non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`.

## Source correspondence

* Equation (9) (`\label{banachspace.18}`, `Normed.tex` lines 523–529):
  `sectionSemi₂`, `sectionSemi₂_eq_paper_of_pos_scale`, `sectionNorm₂`,
  `sectionNorm₂_eq_iSup_add`, `sectionNorm₂_nonneg`, `sectionNorm₂_eq_zero_iff`,
  `sectionNorm₂_smul`, and `sectionNorm₂_add_le`.
* Theorem 3.1 (`\label{24theoremNormed.1}`, `Normed.tex` lines 425–427) and Theorem 3.4
  (`\label{24theoremNormed.2}`, `Normed.tex` lines 531–537):
  `ScaledSectionNormed`, `ScaledSectionNorm1`, `ScaledSectionNorm2`, `scaledSectionNormedCore`,
  `instNormedAddCommGroupScaledSectionNormed`, `instNormedSpaceRealScaledSectionNormed`,
  `scaledSectionNorm1Equiv`, `scaledSectionNorm2Equiv`,
  `intrinsicLipschitzConeSet`, `intrinsicLipschitzCone`,
  `toScaledSectionNorm1`, `toScaledSectionNorm2`,
  `intrinsicLipschitzConeInNorm1`, `intrinsicLipschitzConeInNorm2`,
  `intrinsicLipschitzCone_norm1_axioms`, `intrinsicLipschitzCone_norm2_axioms`,
  `euclidean_scaledSectionNorm_summary`, and `exists_nondegenerate_scaledSectionNorm_witness`.
-/

public section

namespace Papers.arxiv_2301_01735

section Version2Norm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

omit [NormedSpace ℝ X] in
private lemma infDist_add_le_infDist_add_infDist₂ {S₁ S₂ S₁₂ : Set X}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hadd : ∀ a₁ ∈ S₁, ∀ a₂ ∈ S₂, a₁ + a₂ ∈ S₁₂) (u₁ u₂ : X) :
    Metric.infDist (u₁ + u₂) S₁₂ ≤ Metric.infDist u₁ S₁ + Metric.infDist u₂ S₂ := by
  have h1 : ∀ a₂ ∈ S₂, Metric.infDist (u₁ + u₂) S₁₂ - dist u₂ a₂ ≤ Metric.infDist u₁ S₁ := by
    intro a₂ ha₂
    refine (Metric.le_infDist hS₁).mpr fun a₁ ha₁ ↦ ?_
    have hle := (Metric.infDist_le_dist_of_mem (hadd a₁ ha₁ a₂ ha₂)).trans
      (dist_add_add_le u₁ u₂ a₁ a₂)
    linarith
  have h2 : Metric.infDist (u₁ + u₂) S₁₂ - Metric.infDist u₁ S₁ ≤ Metric.infDist u₂ S₂ :=
    (Metric.le_infDist hS₂).mpr fun a₂ ha₂ ↦ by linarith [h1 a₂ ha₂]
  linarith

private lemma iSup_const_mul_of_nonneg₂ {ι : Type*} [Nonempty ι] {a : ℝ} (ha : 0 ≤ a)
    {f : ι → ℝ} (hbdd : BddAbove (Set.range f)) :
    (⨆ i : ι, a * f i) = a * ⨆ i : ι, f i := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hbdd' : BddAbove (Set.range fun i : ι ↦ a * f i) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨a * M, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) ha_pos.le
    refine le_antisymm (ciSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd i) ha_pos.le) ?_
    rw [← le_div_iff₀' ha_pos]
    refine ciSup_le fun i ↦ ?_
    rw [le_div_iff₀' ha_pos]
    exact le_ciSup hbdd' i

/-- Second fiber seminorm on `ScaledSectionSpace K π`, given by the supremum over `y : K` of
`Metric.infDist (sectionScale K hK_ne π φ • xHat) (π ⁻¹' {sectionScale K hK_ne π φ • y})`. -/
noncomputable def sectionSemi₂ (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y)
    (xHat : X) (φ : ScaledSectionSpace K π) : ℝ :=
  ⨆ y : K,
    Metric.infDist (sectionScale K hK_ne π φ • xHat)
      (π ⁻¹' {sectionScale K hK_ne π φ • (y : Y)})

/-- Definitional equality for `sectionSemi₂`. -/
theorem sectionSemi₂_def (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (xHat : X) :
    sectionSemi₂ K hK_ne π xHat = fun (φ : ScaledSectionSpace K π) ↦
      ⨆ y : K,
        Metric.infDist (sectionScale K hK_ne π φ • xHat)
          (π ⁻¹' {sectionScale K hK_ne π φ • (y : Y)}) := by rfl

/-- Evaluation rule for `sectionSemi₂`. -/
@[simp, grind =]
theorem sectionSemi₂_apply (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (xHat : X)
    (φ : ScaledSectionSpace K π) :
    sectionSemi₂ K hK_ne π xHat φ =
      ⨆ y : K,
        Metric.infDist (sectionScale K hK_ne π φ • xHat)
          (π ⁻¹' {sectionScale K hK_ne π φ • (y : Y)}) := by rfl

private lemma bddAbove_sectionSemi₂ (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    BddAbove
      (Set.range fun y : K ↦
        Metric.infDist (sectionScale K hK_ne π φ • xHat)
          (π ⁻¹' {sectionScale K hK_ne π φ • (y : Y)})) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨‖sectionScale K hK_ne π φ • xHat‖ + ‖(φ : C(K, X))‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  refine (Metric.infDist_le_dist_of_mem (sectionScale_spec hK_ne π φ y)).trans ?_
  calc dist (sectionScale K hK_ne π φ • xHat) ((φ : C(K, X)) y)
      = ‖sectionScale K hK_ne π φ • xHat - (φ : C(K, X)) y‖ := dist_eq_norm _ _
    _ ≤ ‖sectionScale K hK_ne π φ • xHat‖ + ‖(φ : C(K, X)) y‖ := norm_sub_le _ _
    _ ≤ ‖sectionScale K hK_ne π φ • xHat‖ + ‖(φ : C(K, X))‖ := by
        linarith [ContinuousMap.norm_coe_le_norm (φ : C(K, X)) y]

/-- Nonnegativity of `sectionSemi₂`. -/
theorem sectionSemi₂_nonneg (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    0 ≤ sectionSemi₂ K hK_ne π xHat φ := by
  have ⟨y₀, hy₀, _⟩ := hK_ne
  exact le_ciSup_of_le (bddAbove_sectionSemi₂ K hK hK_ne π xHat φ) ⟨y₀, hy₀⟩ Metric.infDist_nonneg

/-- `sectionSemi₂` vanishes at `0`. -/
theorem sectionSemi₂_zero (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (xHat : X) :
    sectionSemi₂ K hK_ne π xHat 0 = 0 := by
  have ⟨y₀, hy₀, _⟩ := hK_ne; have : Nonempty K := ⟨⟨y₀, hy₀⟩⟩
  rw [sectionSemi₂_apply]
  have hfn :
      (fun y : K ↦
        Metric.infDist (sectionScale K hK_ne π 0 • xHat)
          (π ⁻¹' {sectionScale K hK_ne π 0 • (y : Y)})) = fun _ ↦ 0 := by
    ext y; simp only [map_zero, zero_smul]; exact Metric.infDist_zero_of_mem (by simp)
  rw [hfn, ciSup_const]

/-- Full `ℝ`-homogeneity of `sectionSemi₂`. -/
theorem sectionSemi₂_smul (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (c : ℝ) (φ : ScaledSectionSpace K π) :
    sectionSemi₂ K hK_ne π xHat (c • φ) = |c| * sectionSemi₂ K hK_ne π xHat φ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, sectionSemi₂_zero, abs_zero, zero_mul]
  · have ⟨y₀, hy₀, _⟩ := hK_ne; have : Nonempty K := ⟨⟨y₀, hy₀⟩⟩
    rw [sectionSemi₂_apply, sectionSemi₂_apply]
    have hfn :
        (fun y : K ↦
          Metric.infDist (sectionScale K hK_ne π (c • φ) • xHat)
            (π ⁻¹' {sectionScale K hK_ne π (c • φ) • (y : Y)})) =
        fun y : K ↦
          |c| * Metric.infDist (sectionScale K hK_ne π φ • xHat)
            (π ⁻¹' {sectionScale K hK_ne π φ • (y : Y)}) := by
      ext y; simp only [map_smul, smul_eq_mul, mul_smul]
      exact (abs_mul_infDist_eq_infDist_smul_target π (sectionScale K hK_ne π φ • xHat)
        (sectionScale K hK_ne π φ • (y : Y)) hc).symm
    rw [hfn]
    exact iSup_const_mul_of_nonneg₂ (abs_nonneg c) (bddAbove_sectionSemi₂ K hK hK_ne π xHat φ)

/-- Triangle inequality for `sectionSemi₂`. -/
theorem sectionSemi₂_add_le (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ₁ φ₂ : ScaledSectionSpace K π) :
    sectionSemi₂ K hK_ne π xHat (φ₁ + φ₂) ≤
      sectionSemi₂ K hK_ne π xHat φ₁ + sectionSemi₂ K hK_ne π xHat φ₂ := by
  have ⟨y₀, hy₀, _⟩ := hK_ne; have : Nonempty K := ⟨⟨y₀, hy₀⟩⟩
  rw [sectionSemi₂_apply]; refine ciSup_le fun y ↦ ?_
  have hpt :
      Metric.infDist (sectionScale K hK_ne π (φ₁ + φ₂) • xHat)
          (π ⁻¹' {sectionScale K hK_ne π (φ₁ + φ₂) • (y : Y)}) ≤
        Metric.infDist (sectionScale K hK_ne π φ₁ • xHat)
            (π ⁻¹' {sectionScale K hK_ne π φ₁ • (y : Y)}) +
          Metric.infDist (sectionScale K hK_ne π φ₂ • xHat)
            (π ⁻¹' {sectionScale K hK_ne π φ₂ • (y : Y)}) := by
    simp only [map_add, add_smul]
    refine infDist_add_le_infDist_add_infDist₂
      ⟨_, sectionScale_spec hK_ne π φ₁ y⟩ ⟨_, sectionScale_spec hK_ne π φ₂ y⟩ ?_ _ _
    intro a₁ ha₁ a₂ ha₂
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ha₁ ha₂ ⊢
    rw [π.map_add, ha₁, ha₂]
  have hle1 := le_ciSup (bddAbove_sectionSemi₂ K hK hK_ne π xHat φ₁) y
  have hle2 := le_ciSup (bddAbove_sectionSemi₂ K hK hK_ne π xHat φ₂) y
  rw [← sectionSemi₂_apply] at hle1 hle2; linarith

/-- For elements of `ScaledSectionSpace K π` with positive scale `r > 0`, `sectionSemi₂` equals
`⨆ y : K, Metric.infDist (r • xHat) ((r⁻¹ • π) ⁻¹' {(y : Y)})`. -/
theorem sectionSemi₂_eq_paper_of_pos_scale (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) {φ : ScaledSectionSpace K π} {r : ℝ} (hr : 0 < r)
    (hsec : ∀ y : K, π ((φ : C(K, X)) y) = r • (y : Y)) :
    sectionSemi₂ K hK_ne π xHat φ =
      ⨆ y : K, Metric.infDist (r • xHat) ((r⁻¹ • π) ⁻¹' {(y : Y)}) := by
  rw [sectionSemi₂_apply, sectionScale_eq_of hK_ne π hsec]
  refine iSup_congr fun y ↦ ?_; rw [preimage_inv_smul_linearMap π (y : Y) hr.ne']

/-- Second scaled-section norm on `ScaledSectionSpace K π`, defined as
`‖(φ : C(K, X))‖ + sectionSemi₂ K hK_ne π xHat φ`. -/
noncomputable def sectionNorm₂ (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) : ℝ :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  ‖(φ : C(K, X))‖ + sectionSemi₂ K hK_ne π xHat φ

/-- Definitional equality for `sectionNorm₂`. -/
theorem sectionNorm₂_def (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) :
    sectionNorm₂ K hK hK_ne π xHat = fun (φ : ScaledSectionSpace K π) ↦
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ‖(φ : C(K, X))‖ + sectionSemi₂ K hK_ne π xHat φ := by rfl

/-- Evaluation rule for `sectionNorm₂`. -/
@[simp, grind =]
theorem sectionNorm₂_apply (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    sectionNorm₂ K hK hK_ne π xHat φ =
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ‖(φ : C(K, X))‖ + sectionSemi₂ K hK_ne π xHat φ := by rfl

/-- Supremum-formula characterization of `sectionNorm₂`. -/
theorem sectionNorm₂_eq_iSup_add (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    sectionNorm₂ K hK hK_ne π xHat φ =
      (⨆ y : K, ‖(φ : C(K, X)) y‖) + sectionSemi₂ K hK_ne π xHat φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [sectionNorm₂_apply, ContinuousMap.norm_eq_iSup_norm]

/-- Nonnegativity of `sectionNorm₂`. -/
theorem sectionNorm₂_nonneg (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    0 ≤ sectionNorm₂ K hK hK_ne π xHat φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact add_nonneg (norm_nonneg (φ : C(K, X))) (sectionSemi₂_nonneg K hK hK_ne π xHat φ)

/-- Definiteness of `sectionNorm₂`. -/
theorem sectionNorm₂_eq_zero_iff (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    sectionNorm₂ K hK hK_ne π xHat φ = 0 ↔ φ = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [sectionNorm₂_apply]; dsimp only
  constructor
  · intro h
    have hsemi := sectionSemi₂_nonneg K hK hK_ne π xHat φ
    exact Subtype.ext (norm_eq_zero.mp (by linarith [norm_nonneg (φ : C(K, X))]))
  · rintro rfl
    simp only [Submodule.coe_zero, norm_zero, sectionSemi₂_zero, add_zero]

/-- Full `ℝ`-homogeneity of `sectionNorm₂`. -/
theorem sectionNorm₂_smul (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (c : ℝ) (φ : ScaledSectionSpace K π) :
    sectionNorm₂ K hK hK_ne π xHat (c • φ) = |c| * sectionNorm₂ K hK hK_ne π xHat φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [sectionNorm₂_apply, SetLike.val_smul, norm_smul, Real.norm_eq_abs,
    sectionSemi₂_smul K hK hK_ne π xHat c φ, mul_add]

/-- Triangle inequality for `sectionNorm₂`. -/
theorem sectionNorm₂_add_le (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ₁ φ₂ : ScaledSectionSpace K π) :
    sectionNorm₂ K hK hK_ne π xHat (φ₁ + φ₂) ≤
      sectionNorm₂ K hK hK_ne π xHat φ₁ + sectionNorm₂ K hK hK_ne π xHat φ₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [sectionNorm₂_apply, Submodule.coe_add]
  linarith [norm_add_le (φ₁ : C(K, X)) (φ₂ : C(K, X)),
    sectionSemi₂_add_le K hK hK_ne π xHat φ₁ φ₂]

end Version2Norm

section NormedSectionWrappers

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Wrapper type equipping `ScaledSectionSpace K π` with either `sectionNorm₁` (`variant = false`)
or `sectionNorm₂` (`variant = true`). -/
@[ext]
structure ScaledSectionNormed (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (variant : Bool) where
  /-- Underlying continuous scaled section. -/
  toSection : ScaledSectionSpace K π

/-- Wrapper type equipping `ScaledSectionSpace K π` with `sectionNorm₁` (`NormedAddCommGroup` and
`NormedSpace ℝ`). -/
abbrev ScaledSectionNorm1 (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) :=
  ScaledSectionNormed K hK hK_ne π xHat false

/-- Wrapper type equipping `ScaledSectionSpace K π` with `sectionNorm₂` (`NormedAddCommGroup` and
`NormedSpace ℝ`). -/
abbrev ScaledSectionNorm2 (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) :=
  ScaledSectionNormed K hK hK_ne π xHat true

variable {K : Set Y} {hK : IsCompact K} {hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0}
  {π : X →ₗ[ℝ] Y} {xHat : X} {variant : Bool}

/-- Zero instance on `ScaledSectionNormed`. -/
instance instZeroScaledSectionNormed : Zero (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  ⟨⟨0⟩⟩

/-- Addition instance on `ScaledSectionNormed`. -/
instance instAddScaledSectionNormed : Add (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  ⟨fun φ η ↦ ⟨φ.toSection + η.toSection⟩⟩

/-- Negation instance on `ScaledSectionNormed`. -/
instance instNegScaledSectionNormed : Neg (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  ⟨fun φ ↦ ⟨-φ.toSection⟩⟩

/-- Subtraction instance on `ScaledSectionNormed`. -/
instance instSubScaledSectionNormed : Sub (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  ⟨fun φ η ↦ ⟨φ.toSection - η.toSection⟩⟩

/-- Real scalar multiplication instance on `ScaledSectionNormed`. -/
instance instSMulRealScaledSectionNormed :
    SMul ℝ (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  ⟨fun c φ ↦ ⟨c • φ.toSection⟩⟩

/-- Underlying section of `0` in `ScaledSectionNormed`. -/
@[simp] theorem ScaledSectionNormed.toSection_zero :
    (0 : ScaledSectionNormed K hK hK_ne π xHat variant).toSection = 0 := by rfl

/-- Underlying section of a sum in `ScaledSectionNormed`. -/
@[simp] theorem ScaledSectionNormed.toSection_add
    (φ η : ScaledSectionNormed K hK hK_ne π xHat variant) :
    (φ + η).toSection = φ.toSection + η.toSection := by rfl

/-- Underlying section of a negation in `ScaledSectionNormed`. -/
@[simp] theorem ScaledSectionNormed.toSection_neg
    (φ : ScaledSectionNormed K hK hK_ne π xHat variant) :
    (-φ).toSection = -φ.toSection := by rfl

/-- Underlying section of a difference in `ScaledSectionNormed`. -/
@[simp] theorem ScaledSectionNormed.toSection_sub
    (φ η : ScaledSectionNormed K hK hK_ne π xHat variant) :
    (φ - η).toSection = φ.toSection - η.toSection := by rfl

/-- Underlying section of a scalar multiple in `ScaledSectionNormed`. -/
@[simp] theorem ScaledSectionNormed.toSection_smul (c : ℝ)
    (φ : ScaledSectionNormed K hK hK_ne π xHat variant) :
    (c • φ).toSection = c • φ.toSection := by rfl

/-- Additive commutative group structure on `ScaledSectionNormed`. -/
instance instAddCommGroupScaledSectionNormed :
    AddCommGroup (ScaledSectionNormed K hK hK_ne π xHat variant) where
  add_assoc _ _ _ := by apply ScaledSectionNormed.ext; exact add_assoc _ _ _
  zero_add _ := by apply ScaledSectionNormed.ext; exact zero_add _
  add_zero _ := by apply ScaledSectionNormed.ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by apply ScaledSectionNormed.ext; exact neg_add_cancel _
  add_comm _ _ := by apply ScaledSectionNormed.ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by apply ScaledSectionNormed.ext; exact sub_eq_add_neg _ _

/-- Real module structure on `ScaledSectionNormed`. -/
instance instModuleRealScaledSectionNormed :
    Module ℝ (ScaledSectionNormed K hK hK_ne π xHat variant) where
  one_smul _ := by apply ScaledSectionNormed.ext; exact one_smul _ _
  mul_smul _ _ _ := by apply ScaledSectionNormed.ext; exact mul_smul _ _ _
  smul_zero _ := by apply ScaledSectionNormed.ext; exact smul_zero _
  smul_add _ _ _ := by apply ScaledSectionNormed.ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply ScaledSectionNormed.ext; exact add_smul _ _ _
  zero_smul _ := by apply ScaledSectionNormed.ext; exact zero_smul _ _

/-- Norm instance on `ScaledSectionNormed`, selecting `sectionNorm₁` for `false` and
`sectionNorm₂` for `true`. -/
noncomputable instance instNormScaledSectionNormed :
    Norm (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  ⟨fun φ ↦ match variant with
    | false => sectionNorm₁ K hK hK_ne π xHat φ.toSection
    | true => sectionNorm₂ K hK hK_ne π xHat φ.toSection⟩

/-- Norm evaluation rule on `ScaledSectionNorm1`. -/
theorem ScaledSectionNorm1.norm_eq (φ : ScaledSectionNorm1 K hK hK_ne π xHat) :
    ‖φ‖ = sectionNorm₁ K hK hK_ne π xHat φ.toSection := by rfl

/-- Norm evaluation rule on `ScaledSectionNorm2`. -/
theorem ScaledSectionNorm2.norm_eq (φ : ScaledSectionNorm2 K hK hK_ne π xHat) :
    ‖φ‖ = sectionNorm₂ K hK hK_ne π xHat φ.toSection := by rfl

/-- `NormedSpace.Core` witnessing that `ScaledSectionNormed` (hence both `ScaledSectionNorm1` and
`ScaledSectionNorm2`) is a normed `ℝ`-vector space. -/
theorem scaledSectionNormedCore :
    NormedSpace.Core ℝ (ScaledSectionNormed K hK hK_ne π xHat variant) where
  norm_nonneg φ := by
    cases variant
    · exact sectionNorm₁_nonneg K hK hK_ne π xHat φ.toSection
    · exact sectionNorm₂_nonneg K hK hK_ne π xHat φ.toSection
  norm_smul c φ := by
    cases variant
    · simpa only [ScaledSectionNorm1.norm_eq, ScaledSectionNormed.toSection_smul, Real.norm_eq_abs]
        using sectionNorm₁_smul K hK hK_ne π xHat c φ.toSection
    · simpa only [ScaledSectionNorm2.norm_eq, ScaledSectionNormed.toSection_smul, Real.norm_eq_abs]
        using sectionNorm₂_smul K hK hK_ne π xHat c φ.toSection
  norm_triangle φ₁ φ₂ := by
    cases variant
    · exact sectionNorm₁_add_le K hK hK_ne π xHat φ₁.toSection φ₂.toSection
    · exact sectionNorm₂_add_le K hK hK_ne π xHat φ₁.toSection φ₂.toSection
  norm_eq_zero_iff φ := by
    cases variant
    · rw [ScaledSectionNorm1.norm_eq, sectionNorm₁_eq_zero_iff]
      exact ⟨fun h ↦ ScaledSectionNormed.ext h, fun h ↦ congrArg ScaledSectionNormed.toSection h⟩
    · rw [ScaledSectionNorm2.norm_eq, sectionNorm₂_eq_zero_iff]
      exact ⟨fun h ↦ ScaledSectionNormed.ext h, fun h ↦ congrArg ScaledSectionNormed.toSection h⟩

/-- Normed additive commutative group structure on `ScaledSectionNormed`. -/
noncomputable instance instNormedAddCommGroupScaledSectionNormed :
    NormedAddCommGroup (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  NormedAddCommGroup.ofCore scaledSectionNormedCore

/-- Real normed space structure on `ScaledSectionNormed`. -/
noncomputable instance instNormedSpaceRealScaledSectionNormed :
    NormedSpace ℝ (ScaledSectionNormed K hK hK_ne π xHat variant) :=
  NormedSpace.ofCore scaledSectionNormedCore

/-- Canonical `ℝ`-linear equivalence between `ScaledSectionNorm1 K hK hK_ne π xHat` and
`ScaledSectionSpace K π`. -/
def scaledSectionNorm1Equiv :
    ScaledSectionNorm1 K hK hK_ne π xHat ≃ₗ[ℝ] ScaledSectionSpace K π where
  toFun := ScaledSectionNormed.toSection
  invFun := ScaledSectionNormed.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Canonical `ℝ`-linear equivalence between `ScaledSectionNorm2 K hK hK_ne π xHat` and
`ScaledSectionSpace K π`. -/
def scaledSectionNorm2Equiv :
    ScaledSectionNorm2 K hK hK_ne π xHat ≃ₗ[ℝ] ScaledSectionSpace K π where
  toFun := ScaledSectionNormed.toSection
  invFun := ScaledSectionNormed.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

end NormedSectionWrappers

section RestrictedLipschitzCone

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

omit [TopologicalSpace Y] in
private lemma scaledIntrinsicHolderSet_scale_apply {π : X →ₗ[ℝ] Y} {ψ : Y → X}
    (hψ : IsSection π ψ) {xHat : X} {r : ℝ} (hr : 0 < r)
    {Φ : Y → X} (hΦ : Φ ∈ scaledIntrinsicHolderSet π ψ xHat 1 r) (y : Y) :
    π (Φ y) = r • y := by
  rw [mem_scaledIntrinsicHolderSet_iff] at hΦ; obtain ⟨_, _, hwrt⟩ := hΦ
  have hsec_scaled : IsSection (fun x ↦ r⁻¹ • π x) (fun z ↦ r • ψ z) := by
    rw [isSection_iff]; intro z
    rw [π.map_smul, hψ.apply z, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨hφ_sec, _⟩ := (isIntrinsicHolderWrt_iff_exists_eq hsec_scaled).mp hwrt
  calc π (Φ y) = r • (r⁻¹ • π (Φ y)) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    _ = r • y := by rw [hφ_sec.apply y]

/-- The set of continuous maps `φ : C(K, X)` obtained by restricting elements of the relative
intrinsic Lipschitz cone `intrinsicHolderConeSet π ψ xHat 1` to `K`. -/
def intrinsicLipschitzConeSet (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) :
    Set C(K, X) :=
  {φ : C(K, X) | ∃ Φ ∈ intrinsicHolderConeSet π ψ xHat 1, ∀ y : K, φ y = Φ y}

/-- Definitional equality for `intrinsicLipschitzConeSet`. -/
theorem intrinsicLipschitzConeSet_def (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) :
    intrinsicLipschitzConeSet K π ψ xHat =
      {φ : C(K, X) | ∃ Φ ∈ intrinsicHolderConeSet π ψ xHat 1, ∀ y : K, φ y = Φ y} := by rfl

/-- Membership characterization for `intrinsicLipschitzConeSet`. -/
@[simp, grind =]
theorem mem_intrinsicLipschitzConeSet_iff (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (φ : C(K, X)) :
    φ ∈ intrinsicLipschitzConeSet K π ψ xHat ↔
      ∃ Φ ∈ intrinsicHolderConeSet π ψ xHat 1, ∀ y : K, φ y = Φ y := by rfl

/-- The convex cone `intrinsicLipschitzCone K π ψ xHat` of continuous restrictions to `K` of
elements from `intrinsicHolderCone π ψ xHat 1`. -/
noncomputable def intrinsicLipschitzCone (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) : ConvexCone ℝ C(K, X) where
  carrier := intrinsicLipschitzConeSet K π ψ xHat
  smul_mem' c hc φ hφ := by
    obtain ⟨Φ, hΦ, heq⟩ := (mem_intrinsicLipschitzConeSet_iff K π ψ xHat φ).mp hφ
    let C := intrinsicHolderCone π ψ xHat 1 hψ hxHat
    have hcΦ : c • Φ ∈ intrinsicHolderConeSet π ψ xHat 1 :=
      (mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mp
        (C.smul_mem hc ((mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mpr hΦ))
    exact (mem_intrinsicLipschitzConeSet_iff K π ψ xHat (c • φ)).mpr
      ⟨c • Φ, hcΦ, fun y ↦ by simp [heq y]⟩
  add_mem' φ₁ hφ₁ φ₂ hφ₂ := by
    obtain ⟨Φ₁, hΦ₁, heq₁⟩ := (mem_intrinsicLipschitzConeSet_iff K π ψ xHat φ₁).mp hφ₁
    obtain ⟨Φ₂, hΦ₂, heq₂⟩ := (mem_intrinsicLipschitzConeSet_iff K π ψ xHat φ₂).mp hφ₂
    let C := intrinsicHolderCone π ψ xHat 1 hψ hxHat
    have hadd : Φ₁ + Φ₂ ∈ intrinsicHolderConeSet π ψ xHat 1 :=
      (mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mp
        (C.add_mem ((mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mpr hΦ₁)
          ((mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mpr hΦ₂))
    exact (mem_intrinsicLipschitzConeSet_iff K π ψ xHat (φ₁ + φ₂)).mpr
      ⟨Φ₁ + Φ₂, hadd, fun y ↦ by simp [heq₁ y, heq₂ y]⟩

/-- Carrier of `intrinsicLipschitzCone`. -/
@[simp, norm_cast]
theorem coe_intrinsicLipschitzCone (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    (intrinsicLipschitzCone K π ψ xHat hψ hxHat : Set C(K, X)) =
      intrinsicLipschitzConeSet K π ψ xHat := by rfl

/-- Membership characterization for `intrinsicLipschitzCone`. -/
theorem mem_intrinsicLipschitzCone_iff (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) (φ : C(K, X)) :
    φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat ↔
      ∃ Φ ∈ intrinsicHolderConeSet π ψ xHat 1, ∀ y : K, φ y = Φ y := by rfl

/-- Zero belongs to `intrinsicLipschitzCone`. -/
theorem zero_mem_intrinsicLipschitzCone (K : Set Y) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    (0 : C(K, X)) ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat :=
  ⟨0, (mem_intrinsicHolderConeSet_iff _ _ _ _ _).mpr (Or.inr rfl), fun _ ↦ rfl⟩

/-- Any continuous-on-`K` member of `intrinsicHolderCone π ψ xHat 1` restricts into
`intrinsicLipschitzCone`. -/
theorem restrict_mem_intrinsicLipschitzCone {K : Set Y} {π : X →ₗ[ℝ] Y} {ψ : Y → X} {xHat : X}
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) {Φ : Y → X}
    (hΦ : Φ ∈ intrinsicHolderCone π ψ xHat 1 hψ hxHat)
    (hcont : ContinuousOn Φ K) :
    (⟨K.domRestrict Φ, hcont.domRestrict⟩ : C(K, X)) ∈
      intrinsicLipschitzCone K π ψ xHat hψ hxHat :=
  ⟨Φ, (mem_intrinsicHolderCone_iff _ _ _ _ _ _ _).mp hΦ, fun _ ↦ rfl⟩

/-- Every element of `intrinsicLipschitzCone` belongs to `ScaledSectionSpace K π`. -/
theorem intrinsicLipschitzCone_subset_scaledSectionSpace {K : Set Y} {π : X →ₗ[ℝ] Y}
    {ψ : Y → X} {xHat : X} (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) {φ : C(K, X)}
    (hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat) :
    φ ∈ ScaledSectionSpace K π := by
  obtain ⟨Φ, hΦ, heq⟩ := (mem_intrinsicLipschitzCone_iff K π ψ xHat hψ hxHat φ).mp hφ
  rw [mem_intrinsicHolderConeSet_iff] at hΦ; rw [mem_scaledSectionSpace_iff]
  rcases hΦ with ⟨r, hr, hscaled⟩ | rfl
  · refine ⟨r, fun y ↦ ?_⟩; rw [heq y]; exact scaledIntrinsicHolderSet_scale_apply hψ hr hscaled y.1
  · exact ⟨0, fun y ↦ by simp [heq y]⟩

/-- Canonical element of `ScaledSectionNorm1` induced by `φ ∈ intrinsicLipschitzCone`. -/
def toScaledSectionNorm1 (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
    (φ : C(K, X)) (hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat) :
    ScaledSectionNorm1 K hK hK_ne π xHat :=
  ⟨⟨φ, intrinsicLipschitzCone_subset_scaledSectionSpace hψ hxHat hφ⟩⟩

/-- Underlying continuous map of `toScaledSectionNorm1`. -/
@[simp]
theorem coe_toScaledSectionNorm1 (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
    (φ : C(K, X)) (hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat) :
    ((toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ).toSection : C(K, X)) = φ := by rfl

/-- Canonical element of `ScaledSectionNorm2` induced by `φ ∈ intrinsicLipschitzCone`. -/
def toScaledSectionNorm2 (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
    (φ : C(K, X)) (hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat) :
    ScaledSectionNorm2 K hK hK_ne π xHat :=
  ⟨⟨φ, intrinsicLipschitzCone_subset_scaledSectionSpace hψ hxHat hφ⟩⟩

/-- Underlying continuous map of `toScaledSectionNorm2`. -/
@[simp]
theorem coe_toScaledSectionNorm2 (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
    (φ : C(K, X)) (hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat) :
    ((toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ).toSection : C(K, X)) = φ := by rfl

/-- Injectivity of the embedding `intrinsicLipschitzCone → ScaledSectionNorm1`. -/
theorem toScaledSectionNorm1_injective (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
    {φ₁ φ₂ : C(K, X)} {h₁ : φ₁ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat}
    {h₂ : φ₂ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat}
    (heq : toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁ =
      toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₂ h₂) :
    φ₁ = φ₂ := by
  simpa using congrArg (fun z : ScaledSectionNorm1 K hK hK_ne π xHat ↦ (z.toSection : C(K, X))) heq

/-- Injectivity of the embedding `intrinsicLipschitzCone → ScaledSectionNorm2`. -/
theorem toScaledSectionNorm2_injective (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
    {φ₁ φ₂ : C(K, X)} {h₁ : φ₁ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat}
    {h₂ : φ₂ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat}
    (heq : toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁ =
      toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₂ h₂) :
    φ₁ = φ₂ := by
  simpa using congrArg (fun z : ScaledSectionNorm2 K hK hK_ne π xHat ↦ (z.toSection : C(K, X))) heq

/-- Image of `intrinsicLipschitzCone` inside `ScaledSectionNorm1` as a `ConvexCone ℝ`. -/
noncomputable def intrinsicLipschitzConeInNorm1 (K : Set Y) (hK : IsCompact K)
    (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    ConvexCone ℝ (ScaledSectionNorm1 K hK hK_ne π xHat) :=
  (intrinsicLipschitzCone K π ψ xHat hψ hxHat).comap
    ((ScaledSectionSpace K π).subtype.comp scaledSectionNorm1Equiv.toLinearMap)

/-- Image of `intrinsicLipschitzCone` inside `ScaledSectionNorm2` as a `ConvexCone ℝ`. -/
noncomputable def intrinsicLipschitzConeInNorm2 (K : Set Y) (hK : IsCompact K)
    (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    ConvexCone ℝ (ScaledSectionNorm2 K hK hK_ne π xHat) :=
  (intrinsicLipschitzCone K π ψ xHat hψ hxHat).comap
    ((ScaledSectionSpace K π).subtype.comp scaledSectionNorm2Equiv.toLinearMap)

omit [AddCommGroup Y] [Module ℝ Y] in
private lemma cone_norm_axioms_of_proj {K : Set Y} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : ConvexCone ℝ C(K, X)) (emb : ∀ φ, φ ∈ C → E)
    (proj : E →ₗ[ℝ] C(K, X)) (hproj_emb : ∀ φ hφ, proj (emb φ hφ) = φ)
    (hzero : ∀ h0, emb 0 h0 = 0)
    (hsmul : ∀ c (hc : 0 < c) φ hφ, emb (c • φ) (C.smul_mem hc hφ) = c • emb φ hφ)
    (hadd : ∀ φ₁ φ₂ h₁ h₂, emb (φ₁ + φ₂) (C.add_mem h₁ h₂) = emb φ₁ h₁ + emb φ₂ h₂) :
    (∀ φ, ∀ hφ : φ ∈ C, 0 ≤ ‖emb φ hφ‖) ∧
    (∀ φ, ∀ hφ : φ ∈ C, ‖emb φ hφ‖ = 0 ↔ φ = 0) ∧
    (∀ c : ℝ, ∀ hc : 0 < c, ∀ φ, ∀ hφ : φ ∈ C,
      ‖emb (c • φ) (C.smul_mem hc hφ)‖ = c * ‖emb φ hφ‖) ∧
    (∀ φ₁ φ₂, ∀ h₁ : φ₁ ∈ C, ∀ h₂ : φ₂ ∈ C,
      ‖emb (φ₁ + φ₂) (C.add_mem h₁ h₂)‖ ≤ ‖emb φ₁ h₁‖ + ‖emb φ₂ h₂‖) := by
  refine ⟨fun _ _ ↦ norm_nonneg _, fun φ hφ ↦ ?_, fun c hc φ hφ ↦ ?_, fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩
  · constructor
    · intro h0; simpa [hproj_emb φ hφ] using congrArg proj (norm_eq_zero.mp h0)
    · rintro rfl; rw [hzero hφ, norm_zero]
  · rw [hsmul c hc φ hφ, norm_smul, Real.norm_of_nonneg hc.le]
  · rw [hadd φ₁ φ₂ h₁ h₂]; exact norm_add_le _ _

/-- Positive cone-norm axioms for `ScaledSectionNorm1` on `intrinsicLipschitzCone`:
nonnegativity, definiteness, positive homogeneity, and triangle inequality. -/
theorem intrinsicLipschitzCone_norm1_axioms (K : Set Y) (hK : IsCompact K)
    (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    (∀ φ, ∀ hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      0 ≤ ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖) ∧
    (∀ φ, ∀ hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ = 0 ↔ φ = 0) ∧
    (∀ c : ℝ, ∀ hc : 0 < c, ∀ φ, ∀ hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat (c • φ)
        ((intrinsicLipschitzCone K π ψ xHat hψ hxHat).smul_mem hc hφ)‖ =
        c * ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖) ∧
    (∀ φ₁ φ₂, ∀ h₁ : φ₁ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ∀ h₂ : φ₂ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat (φ₁ + φ₂)
        ((intrinsicLipschitzCone K π ψ xHat hψ hxHat).add_mem h₁ h₂)‖ ≤
        ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ +
          ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₂ h₂‖) :=
  cone_norm_axioms_of_proj (intrinsicLipschitzCone K π ψ xHat hψ hxHat)
    (toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat)
    ((ScaledSectionSpace K π).subtype.comp scaledSectionNorm1Equiv.toLinearMap)
    (fun _ _ ↦ rfl) (fun _ ↦ by ext; simp)
    (fun _ _ _ _ ↦ by ext; simp) (fun _ _ _ _ ↦ by ext; simp)

/-- Positive cone-norm axioms for `ScaledSectionNorm2` on `intrinsicLipschitzCone`:
nonnegativity, definiteness, positive homogeneity, and triangle inequality. -/
theorem intrinsicLipschitzCone_norm2_axioms (K : Set Y) (hK : IsCompact K)
    (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (ψ : Y → X) (xHat : X)
    (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ) :
    (∀ φ, ∀ hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      0 ≤ ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖) ∧
    (∀ φ, ∀ hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ = 0 ↔ φ = 0) ∧
    (∀ c : ℝ, ∀ hc : 0 < c, ∀ φ, ∀ hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat (c • φ)
        ((intrinsicLipschitzCone K π ψ xHat hψ hxHat).smul_mem hc hφ)‖ =
        c * ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖) ∧
    (∀ φ₁ φ₂, ∀ h₁ : φ₁ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ∀ h₂ : φ₂ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat,
      ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat (φ₁ + φ₂)
        ((intrinsicLipschitzCone K π ψ xHat hψ hxHat).add_mem h₁ h₂)‖ ≤
        ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ +
          ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₂ h₂‖) :=
  cone_norm_axioms_of_proj (intrinsicLipschitzCone K π ψ xHat hψ hxHat)
    (toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat)
    ((ScaledSectionSpace K π).subtype.comp scaledSectionNorm2Equiv.toLinearMap)
    (fun _ _ ↦ rfl) (fun _ ↦ by ext; simp)
    (fun _ _ _ _ ↦ by ext; simp) (fun _ _ _ _ ↦ by ext; simp)

end RestrictedLipschitzCone

section EuclideanSpecializationAndWitness

/-- For an open quotient linear map `π : EuclideanSpace ℝ (Fin κ) →ₗ[ℝ] Y`, an intrinsically
`L`-Lipschitz section `ψ` with `1 ≤ L`, `xHat ∈ Set.range ψ`, and a compact set `K ⊆ Y`
containing a nonzero point, the restriction `ψK` of `ψ` to `K` is a nonzero continuous map in
`intrinsicLipschitzCone K π ψ xHat hψ.isSection hxHat` whose images in `ScaledSectionNorm1` and
`ScaledSectionNorm2` both have strictly positive norm. -/
theorem euclidean_scaledSectionNorm_summary {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (κ : ℕ)
    (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : EuclideanSpace ℝ (Fin κ) →ₗ[ℝ] Y) (hπ : IsOpenQuotientMap π)
    {L : ℝ} (hL : 1 ≤ L) (ψ : Y → EuclideanSpace ℝ (Fin κ))
    (hψ : IsIntrinsicLipschitzSection π L ψ)
    (xHat : EuclideanSpace ℝ (Fin κ)) (hxHat : xHat ∈ Set.range ψ) :
    let ψK : C(K, EuclideanSpace ℝ (Fin κ)) :=
      ⟨K.domRestrict ψ, (hψ.continuous hπ (zero_le_one.trans hL)).continuousOn.domRestrict⟩
    ∃ hψK : ψK ∈ intrinsicLipschitzCone K π ψ xHat hψ.isSection hxHat,
      ψK ≠ 0 ∧
      0 < ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ.isSection hxHat ψK hψK‖ ∧
      0 < ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ.isSection hxHat ψK hψK‖ := by
  intro ψK
  have ⟨yHat, hyHat⟩ := hxHat
  have hψ_cone : ψ ∈ intrinsicHolderConeSet π ψ xHat 1 := by
    rw [mem_intrinsicHolderConeSet_iff]
    refine Or.inl ⟨1, zero_lt_one, ?_⟩
    rw [mem_scaledIntrinsicHolderSet_iff]
    refine ⟨1, zero_lt_one, ?_⟩
    have hsec1 : IsSection (fun x ↦ (1 : ℝ)⁻¹ • π x) (fun y ↦ (1 : ℝ) • ψ y) := by
      rw [isSection_iff]; intro y; simp [hψ.isSection.apply y]
    rw [isIntrinsicHolderWrt_iff_exists_eq hsec1]
    refine ⟨fun y ↦ by simp [hψ.isSection.apply y], yHat,
      by simp [hyHat], by simp [hyHat], fun y ↦ ?_⟩
    simp only [one_smul, dist_self, Real.rpow_one, one_mul]
    exact add_nonneg dist_nonneg dist_nonneg
  have hψK : ψK ∈ intrinsicLipschitzCone K π ψ xHat hψ.isSection hxHat :=
    ⟨ψ, hψ_cone, fun _ ↦ rfl⟩
  have hψK_ne : ψK ≠ 0 := by
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := hK_ne
    intro h0
    have hev := congrArg π (ContinuousMap.congr_fun h0 ⟨y₀, hy₀⟩)
    dsimp only [ψK] at hev
    simp only [ContinuousMap.coe_mk, Set.domRestrict_apply, hψ.isSection.apply y₀,
      ContinuousMap.zero_apply, map_zero] at hev
    exact hy₀_ne hev
  have hax1 :=
    (intrinsicLipschitzCone_norm1_axioms K hK hK_ne π ψ xHat hψ.isSection hxHat)
  have hax2 :=
    (intrinsicLipschitzCone_norm2_axioms K hK hK_ne π ψ xHat hψ.isSection hxHat)
  exact ⟨hψK, hψK_ne,
    lt_of_le_of_ne (hax1.1 ψK hψK) (fun h0 ↦ hψK_ne ((hax1.2.1 ψK hψK).mp h0.symm)),
    lt_of_le_of_ne (hax2.1 ψK hψK) (fun h0 ↦ hψK_ne ((hax2.2.1 ψK hψK).mp h0.symm))⟩

private noncomputable def eucProjZero₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)

private noncomputable def eucSectionZero₂ (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma infDist_eucProjZero₂_zero (v : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist v (eucProjZero₂ ⁻¹' {0}) = |v 0| := by
  refine le_antisymm ?_ ?_
  · have hmem : (v - v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ eucProjZero₂ ⁻¹' {0} := by
      simp [eucProjZero₂]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one]
  · refine (Metric.le_infDist ⟨0, by simp [eucProjZero₂]⟩).mpr fun x hx ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hx0 : x 0 = 0 := hx
    calc |v 0| = ‖(v - x) 0‖ := by simp [hx0, Real.norm_eq_abs]
      _ ≤ ‖v - x‖ := PiLp.norm_apply_le _ 0
      _ = dist v x := (dist_eq_norm _ _).symm

private lemma eucWitness_mem_cone
    (hψ : IsSection eucProjZero₂ eucSectionZero₂)
    (hxHat : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range eucSectionZero₂) :
    (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      |y| • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
      intrinsicHolderCone eucProjZero₂ eucSectionZero₂ 0 1 hψ hxHat := by
  rw [mem_intrinsicHolderCone_iff, mem_intrinsicHolderConeSet_iff]
  refine Or.inl ⟨1, zero_lt_one,
    (mem_scaledIntrinsicHolderSet_iff _ _ _ _ _ _).mpr ⟨1, zero_lt_one, ?_⟩⟩
  rw [isIntrinsicHolderWrt_iff_exists_eq (fun y ↦ by simp [eucProjZero₂, eucSectionZero₂])]
  refine ⟨fun y ↦ by simp [eucProjZero₂], 0, by simp, by simp [eucSectionZero₂], fun y ↦ ?_⟩
  have hd1 : dist (y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      |y| • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ((1 : ℝ) • eucSectionZero₂ y) = |y| := by
    rw [one_smul, dist_eq_norm]
    have hsub : y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        |y| • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) - eucSectionZero₂ y =
        |y| • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by simp [eucSectionZero₂]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_abs, PiLp.norm_single, norm_one, mul_one]
  have hd2 : dist ((1 : ℝ) • eucSectionZero₂ 0) ((1 : ℝ) • eucSectionZero₂ y) = |y| := by
    rw [one_smul, one_smul, dist_eq_norm]
    have hsub : eucSectionZero₂ 0 - eucSectionZero₂ y =
        (-y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by simp [eucSectionZero₂, neg_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, PiLp.norm_single, norm_one, mul_one]
  rw [hd1, hd2, Real.rpow_one, one_mul]; linarith [abs_nonneg y]

private lemma prodWitness_mem_cone
    (hψ : IsSection (LinearMap.fst ℝ ℝ ℝ) (fun y : ℝ ↦ (y, (0 : ℝ))))
    (hxHat : ((0 : ℝ), (0 : ℝ)) ∈ Set.range (fun y : ℝ ↦ (y, (0 : ℝ))))
    {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg_lip : ∀ y, |g y| ≤ |y|) :
    (fun y : ℝ ↦ (y, g y)) ∈
      intrinsicHolderCone (LinearMap.fst ℝ ℝ ℝ) (fun y : ℝ ↦ (y, (0 : ℝ))) (0, 0) 1
        hψ hxHat := by
  rw [mem_intrinsicHolderCone_iff, mem_intrinsicHolderConeSet_iff]
  refine Or.inl ⟨1, zero_lt_one,
    (mem_scaledIntrinsicHolderSet_iff _ _ _ _ _ _).mpr ⟨1, zero_lt_one, ?_⟩⟩
  rw [isIntrinsicHolderWrt_iff_exists_eq (fun _ ↦ by simp)]
  refine ⟨fun _ ↦ by simp, 0, by simp [hg0], rfl, fun y ↦ ?_⟩
  simp only [one_smul, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, zero_sub,
    abs_neg, max_eq_right (abs_nonneg (g y)), max_eq_left (abs_nonneg y), Real.rpow_one, one_mul]
  linarith [hg_lip y, abs_nonneg y]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`: exhibits nonlinear Lipschitz
sections on `K = Set.Icc 0 1` in both `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ` whose negatives exit
`intrinsicLipschitzCone` yet remain in `ScaledSectionNorm1` and `ScaledSectionNorm2`, with
strictly positive norms and seminorms and full negative-scalar homogeneity
`‖(-2 : ℝ) • ·‖ = 2 * ‖·‖`. -/
theorem exists_nondegenerate_scaledSectionNorm_witness :
    (∃ (K : Set ℝ) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
      (π : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (ψ : ℝ → EuclideanSpace ℝ (Fin 2))
      (xHat : EuclideanSpace ℝ (Fin 2)) (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
      (φ : C(K, EuclideanSpace ℝ (Fin 2)))
      (hφ : φ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat),
      (-φ) ∉ intrinsicLipschitzCone K π ψ xHat hψ hxHat ∧
      0 < sectionSemi₁ K hK_ne π xHat
        (toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ).toSection ∧
      0 < sectionSemi₂ K hK_ne π xHat
        (toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ).toSection ∧
      0 < ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ ∧
      0 < ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ ∧
      ‖(-2 : ℝ) • toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ =
        2 * ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ ∧
      ‖(-2 : ℝ) • toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖ =
        2 * ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ hφ‖) ∧
    (∃ (K : Set ℝ) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
      (π : ℝ × ℝ →ₗ[ℝ] ℝ) (ψ : ℝ → ℝ × ℝ) (xHat : ℝ × ℝ)
      (hψ : IsSection π ψ) (hxHat : xHat ∈ Set.range ψ)
      (φ₁ φ₂ : C(K, ℝ × ℝ))
      (h₁ : φ₁ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat),
      φ₂ ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat ∧
      φ₁ ≠ φ₂ ∧ (-φ₁) ∉ intrinsicLipschitzCone K π ψ xHat hψ hxHat ∧
      0 < ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ ∧
      0 < ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ ∧
      ‖(-1 : ℝ) • toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ =
        ‖toScaledSectionNorm1 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ ∧
      ‖(-1 : ℝ) • toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ =
        ‖toScaledSectionNorm2 K hK hK_ne π ψ xHat hψ hxHat φ₁ h₁‖ ∧
      (φ₁ + (2 : ℝ) • φ₂) ∈ intrinsicLipschitzCone K π ψ xHat hψ hxHat) := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc
  have hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0 := ⟨1, ⟨zero_le_one, le_rfl⟩, one_ne_zero⟩
  constructor
  · let ψ : ℝ → EuclideanSpace ℝ (Fin 2) := eucSectionZero₂
    have hψ : IsSection eucProjZero₂ ψ := fun y ↦ by simp [eucProjZero₂, ψ, eucSectionZero₂]
    have hxHat : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range ψ :=
      ⟨0, by simp [ψ, eucSectionZero₂]⟩
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦
      y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        |y| • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hΦ_cont : Continuous Φ := by fun_prop
    let φ : C(K, EuclideanSpace ℝ (Fin 2)) := ⟨K.domRestrict Φ, hΦ_cont.continuousOn.domRestrict⟩
    have hφ : φ ∈ intrinsicLipschitzCone K eucProjZero₂ ψ 0 hψ hxHat :=
      restrict_mem_intrinsicLipschitzCone hψ hxHat (eucWitness_mem_cone hψ hxHat)
        hΦ_cont.continuousOn
    refine ⟨K, hK, hK_ne, eucProjZero₂, ψ, 0, hψ, hxHat, φ, hφ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨Φ', hΦ', heq⟩
      have h1 := heq ⟨1, zero_le_one, le_rfl⟩
      rw [mem_intrinsicHolderConeSet_iff] at hΦ'
      rcases hΦ' with ⟨r, hr, hsc⟩ | rfl
      · have hpi := scaledIntrinsicHolderSet_scale_apply hψ hr hsc 1
        have hneg : eucProjZero₂ ((-φ) ⟨1, zero_le_one, le_rfl⟩) = -1 := by
          simp [φ, Φ, eucProjZero₂]
        rw [← h1, hneg] at hpi; simp only [smul_eq_mul, mul_one] at hpi; linarith
      · have h0 := congrArg eucProjZero₂ h1; simp [φ, Φ, eucProjZero₂] at h0
    · let z1 := toScaledSectionNorm1 K hK hK_ne eucProjZero₂ ψ 0 hψ hxHat φ hφ
      have hz1 : z1.toSection = ⟨φ, intrinsicLipschitzCone_subset_scaledSectionSpace hψ hxHat hφ⟩ :=
        rfl
      have hscale : sectionScale K hK_ne eucProjZero₂ z1.toSection = 1 :=
        sectionScale_eq_of hK_ne eucProjZero₂ fun y ↦ by rw [hz1]; simp [φ, Φ, eucProjZero₂]
      rw [sectionSemi₁_apply, hscale, one_smul, map_zero]
      have hy1 : (1 : ℝ) ∈ K := ⟨zero_le_one, le_rfl⟩
      have hbdd : BddAbove (Set.range fun y : K ↦
          Metric.infDist ((z1.toSection : C(K, EuclideanSpace ℝ (Fin 2))) y)
            (eucProjZero₂ ⁻¹' {0})) := by
        refine ⟨‖φ‖, ?_⟩
        rintro _ ⟨y, rfl⟩
        rw [hz1]
        exact (Metric.infDist_le_dist_of_mem (y := (0 : EuclideanSpace ℝ (Fin 2)))
          (by simp [eucProjZero₂])).trans
          (by simpa [dist_zero_right] using ContinuousMap.norm_coe_le_norm φ y)
      have hle := le_ciSup hbdd ⟨1, hy1⟩
      have hval :
          Metric.infDist ((z1.toSection : C(K, EuclideanSpace ℝ (Fin 2))) ⟨1, hy1⟩)
            (eucProjZero₂ ⁻¹' {0}) = 1 := by
        rw [infDist_eucProjZero₂_zero, hz1]; simp [φ, Φ]
      rw [hval] at hle; linarith
    · let z2 := toScaledSectionNorm2 K hK hK_ne eucProjZero₂ ψ 0 hψ hxHat φ hφ
      have hz2 : z2.toSection = ⟨φ, intrinsicLipschitzCone_subset_scaledSectionSpace hψ hxHat hφ⟩ :=
        rfl
      have hscale : sectionScale K hK_ne eucProjZero₂ z2.toSection = 1 :=
        sectionScale_eq_of hK_ne eucProjZero₂ fun y ↦ by rw [hz2]; simp [φ, Φ, eucProjZero₂]
      rw [sectionSemi₂_apply, hscale, one_smul]; simp only [smul_eq_mul, one_mul]
      have hy1 : (1 : ℝ) ∈ K := ⟨zero_le_one, le_rfl⟩
      have hle := le_ciSup (bddAbove_sectionSemi₂ K hK hK_ne eucProjZero₂ 0 z2.toSection) ⟨1, hy1⟩
      have hval : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) (eucProjZero₂ ⁻¹' {1}) = 1 := by
        refine le_antisymm ?_ ?_
        · exact (Metric.infDist_le_dist_of_mem (by simp [eucSectionZero₂, eucProjZero₂] :
            eucSectionZero₂ 1 ∈ eucProjZero₂ ⁻¹' {1})).trans_eq
            (by rw [dist_zero_left]; simp [eucSectionZero₂, PiLp.norm_single])
        · refine (Metric.le_infDist
            ⟨eucSectionZero₂ 1, by simp [eucProjZero₂, eucSectionZero₂]⟩).mpr fun x hx ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
          calc (1 : ℝ) = ‖(0 - x) 0‖ := by simp [eucProjZero₂] at hx; simp [hx]
            _ ≤ ‖0 - x‖ := PiLp.norm_apply_le _ 0
            _ = dist 0 x := (dist_eq_norm _ _).symm
      rw [hscale, one_smul] at hle; simp only [smul_eq_mul, one_mul, hval] at hle; linarith
    · refine norm_pos_iff.mpr fun h ↦ ?_
      have h1 := congrArg (fun u : ScaledSectionNorm1 K hK hK_ne eucProjZero₂ 0 ↦
        eucProjZero₂ ((u.toSection : C(K, EuclideanSpace ℝ (Fin 2))) ⟨1, zero_le_one, le_rfl⟩)) h
      change eucProjZero₂ (φ ⟨1, zero_le_one, le_rfl⟩) = 0 at h1; simp [φ, Φ, eucProjZero₂] at h1
    · refine norm_pos_iff.mpr fun h ↦ ?_
      have h1 := congrArg (fun u : ScaledSectionNorm2 K hK hK_ne eucProjZero₂ 0 ↦
        eucProjZero₂ ((u.toSection : C(K, EuclideanSpace ℝ (Fin 2))) ⟨1, zero_le_one, le_rfl⟩)) h
      change eucProjZero₂ (φ ⟨1, zero_le_one, le_rfl⟩) = 0 at h1; simp [φ, Φ, eucProjZero₂] at h1
    · rw [norm_smul, Real.norm_eq_abs]; norm_num
    · rw [norm_smul, Real.norm_eq_abs]; norm_num
  · let π : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    let ψ : ℝ → ℝ × ℝ := fun y ↦ (y, 0)
    have hψ : IsSection π ψ := fun _ ↦ rfl
    have hxHat : (0, 0) ∈ Set.range ψ := ⟨0, rfl⟩
    let Φ₁ : ℝ → ℝ × ℝ := fun y ↦ (y, |y|)
    let Φ₂ : ℝ → ℝ × ℝ := fun y ↦ (y, Real.sin y)
    have hΦ₁_cont : Continuous Φ₁ := by fun_prop
    have hΦ₂_cont : Continuous Φ₂ := by fun_prop
    let φ₁ : C(K, ℝ × ℝ) := ⟨K.domRestrict Φ₁, hΦ₁_cont.continuousOn.domRestrict⟩
    let φ₂ : C(K, ℝ × ℝ) := ⟨K.domRestrict Φ₂, hΦ₂_cont.continuousOn.domRestrict⟩
    have h₁ : φ₁ ∈ intrinsicLipschitzCone K π ψ (0, 0) hψ hxHat :=
      restrict_mem_intrinsicLipschitzCone hψ hxHat
        (prodWitness_mem_cone hψ hxHat abs_zero fun y ↦ (abs_abs y).le)
        hΦ₁_cont.continuousOn
    have h₂ : φ₂ ∈ intrinsicLipschitzCone K π ψ (0, 0) hψ hxHat :=
      restrict_mem_intrinsicLipschitzCone hψ hxHat
        (prodWitness_mem_cone hψ hxHat Real.sin_zero
          fun y ↦ Real.abs_sin_le_abs (x := y))
        hΦ₂_cont.continuousOn
    refine ⟨K, hK, hK_ne, π, ψ, (0, 0), hψ, hxHat, φ₁, φ₂, h₁, h₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun f : C(K, ℝ × ℝ) ↦ (f ⟨1, zero_le_one, le_rfl⟩).2) h
      simp only [φ₁, φ₂, ContinuousMap.coe_mk, Set.domRestrict_apply, Φ₁, Φ₂, abs_one] at h1
      linarith [Real.sin_lt (by norm_num : (0 : ℝ) < 1)]
    · rintro ⟨Φ', hΦ', heq⟩
      have h1 := heq ⟨1, zero_le_one, le_rfl⟩
      rw [mem_intrinsicHolderConeSet_iff] at hΦ'
      rcases hΦ' with ⟨r, hr, hsc⟩ | rfl
      · have hpi := scaledIntrinsicHolderSet_scale_apply hψ hr hsc 1
        have hneg : π ((-φ₁) ⟨1, zero_le_one, le_rfl⟩) = -1 := by simp [φ₁, Φ₁, π]
        rw [← h1, hneg] at hpi; simp only [smul_eq_mul, mul_one] at hpi; linarith
      · have h0 := congrArg π h1; simp [φ₁, Φ₁, π] at h0
    · refine norm_pos_iff.mpr fun h ↦ ?_
      have hev := congrArg (fun u : ScaledSectionNorm1 K hK hK_ne π (0, 0) ↦
        π ((u.toSection : C(K, ℝ × ℝ)) ⟨1, zero_le_one, le_rfl⟩)) h
      change π (φ₁ ⟨1, zero_le_one, le_rfl⟩) = 0 at hev; simp [φ₁, Φ₁, π] at hev
    · refine norm_pos_iff.mpr fun h ↦ ?_
      have hev := congrArg (fun u : ScaledSectionNorm2 K hK hK_ne π (0, 0) ↦
        π ((u.toSection : C(K, ℝ × ℝ)) ⟨1, zero_le_one, le_rfl⟩)) h
      change π (φ₁ ⟨1, zero_le_one, le_rfl⟩) = 0 at hev; simp [φ₁, Φ₁, π] at hev
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
    · exact (intrinsicLipschitzCone K π ψ (0, 0) hψ hxHat).add_mem h₁
        ((intrinsicLipschitzCone K π ψ (0, 0) hψ hxHat).smul_mem zero_lt_two h₂)

end EuclideanSpecializationAndWitness

end Papers.arxiv_2301_01735
