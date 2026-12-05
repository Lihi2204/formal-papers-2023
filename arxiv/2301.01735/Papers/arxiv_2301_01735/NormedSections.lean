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

public import Papers.arxiv_2301_01735.IntrinsicHolder
public import Papers.arxiv_2301_01735.HolderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.Order.Compact

/-!
# Normed Spaces of Intrinsically Lipschitz Sections (Part I)

This module formalizes the first part of Section 3 ("Normed space for the intrinsically Lipschitz
sections") of Daniela Di Donato, *Normed spaces using intrinsically Lipschitz sections and Extension
Theorem for the intrinsically H\"older sections* (`arXiv:2301.01735v1`, `Normed.tex` lines
407–520), verified under standard Lean axioms, together with counterexamples and the repaired
Version 1 norm (Theorem 3.1, `\label{24theoremNormed.1}`). Version 2 (Theorem 3.4,
`\label{24theoremNormed.2}`), the `NormedAddCommGroup` / `NormedSpace ℝ` wrapper spaces, restricted
cone-norm axioms, and Euclidean/product witnesses are formalized in
`Papers.«arxiv-2301.01735».NormedSectionsTwo`.

## Main declarations

* `abs_mul_infDist_eq_infDist_smul` and `abs_mul_infDist_eq_infDist_smul_target`: Lemma 3.2
  scaling identity for point-to-fiber distances under linear projections.
* `tendsto_infDist_smul_sub_div_right`, `tendsto_infDist_smul_sub_div_left`, and their subset
  variants `tendsto_infDist_smul_sub_div_right_within` /
  `tendsto_infDist_smul_sub_div_left_within`: Remark 3.3 first-order fiber-distance limits.
* `infDist_sub_infDist_le_dist` and `exists_counterexample_infDist_asymmetry`: eq. (8) left-hand
  fiber difference bound and counterexample for the asymmetric right-hand fiber difference.
* `paperLiteralNorm1`, `exists_counterexample_norm1_not_homogeneous`,
  `exists_counterexample_norm_not_vector_space`, and
  `exists_counterexample_zero_singleton_K_not_definite`: Erratum #4 counterexamples showing why the
  literal eq. (5) formula, the positive-scale cone, and the compact singleton `K = {0}` fail to
  form a normed vector space.
* `ScaledSectionSpace` and `sectionScale`: linear space of continuous `ℝ`-scaled sections on a
  compact set `K` containing a nonzero point, together with the unique scaling linear functional.
* `sectionSemi₁` and `sectionNorm₁`: repaired Version 1 seminorm and norm on
  `ScaledSectionSpace K π`.

## Source correspondence

* Equation (5) (`\label{banachspace}`, `Normed.tex` lines 413–419) and Theorem 3.1
  (`\label{24theoremNormed.1}`, `Normed.tex` lines 425–427): `paperLiteralNorm1`,
  `ScaledSectionSpace`, `ScaledSectionSpace.existsUnique_scale`, `sectionScale`,
  `sectionSemi₁`, `sectionSemi₁_eq_paper_of_pos_scale`, `sectionNorm₁`,
  `sectionNorm₁_eq_iSup_add`, `sectionNorm₁_nonneg`, `sectionNorm₁_eq_zero_iff`,
  `sectionNorm₁_smul`, `sectionNorm₁_add_le`,
  `exists_counterexample_norm1_not_homogeneous`, `exists_counterexample_norm_not_vector_space`, and
  `exists_counterexample_zero_singleton_K_not_definite`.
* Lemma 3.2 (`\label{lem22a}`, eq. (6) `\label{equ22may.1}`, `Normed.tex` lines 430–435):
  `preimage_inv_smul_linearMap`, `abs_mul_infDist_eq_infDist_smul_target`, and
  `abs_mul_infDist_eq_infDist_smul`.
* Remark 3.3 (`\begin{rem}`, `Normed.tex` lines 437–450):
  `tendsto_infDist_smul_sub_div_right_within`, `tendsto_infDist_smul_sub_div_left_within`,
  `tendsto_infDist_smul_sub_div_right`, and `tendsto_infDist_smul_sub_div_left`.
* Equation (8) (`\label{equationDIFFERENZA.22}`, `Normed.tex` lines 494–520):
  `infDist_sub_infDist_le_dist` and `exists_counterexample_infDist_asymmetry`.

## Statement adjustments

* **Theorems 3.1 and 3.2**: The literal eq. (5) formula for `‖·‖_{ILS}` inserts an
  extra factor `λ` on `φ(y)`, making `‖2 • ψ‖_lit = 6 ≠ 4 = 2 * ‖ψ‖_lit`; the positive-ray cone
  `LL` with `λ > 0` is not closed under negation (`-ψ ∉ LL`); and the nonempty compact singleton
  `K = {0}` destroys definiteness on `Y → X` (`ψ ≠ 0` has `paperLiteralNorm1 {0} π 0 1 ψ = 0`) and
  uniqueness of the scale `λ` on `C({0}, X)`. Removing the spurious `λ` on `φ(y)`, requiring `K` to
  be compact with `∃ y₀ ∈ K, y₀ ≠ 0`, and extending to `ScaledSectionSpace K π` resolves all three
  obstructions.
* **Asymmetry example (`Normed.tex`, lines 511–520)**: The paper's three-segment sketch sets
  `f((7,0)) = (8,7)` and `f((6,0)) = (8,6)`, which fails `π ∘ f = id`. Our
  `exists_counterexample_infDist_asymmetry` supplies a genuine continuous section of an open
  quotient map witnessing the strict asymmetry inequality in eq. (8).
-/

public section

namespace Papers.arxiv_2301_01735

open scoped Topology

section ScalingInfDist

/-- For `r ≠ 0` and an `ℝ`-linear map `π`, the fiber of `r⁻¹ • π` at `y₂` equals the fiber of
`π` at `r • y₂`. -/
theorem preimage_inv_smul_linearMap {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) (y₂ : Y) {r : ℝ} (hr : r ≠ 0) :
    (r⁻¹ • π) ⁻¹' {y₂} = π ⁻¹' {r • y₂} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, LinearMap.smul_apply]
  constructor
  · intro h; calc π x = r • (r⁻¹ • π x) := by rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
      _ = r • y₂ := by rw [h]
  · intro h; rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- For an `ℝ`-linear map `π : X →ₗ[ℝ] Y` and `r ≠ 0`, scaling both `x₁` and the target fiber
point `y₂` by `r` multiplies the point-to-fiber distance by `|r|`. -/
theorem abs_mul_infDist_eq_infDist_smul_target {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (π : X →ₗ[ℝ] Y) (x₁ : X) (y₂ : Y) {r : ℝ} (hr : r ≠ 0) :
    |r| * Metric.infDist x₁ (π ⁻¹' {y₂}) = Metric.infDist (r • x₁) (π ⁻¹' {r • y₂}) := by
  by_cases hne : (π ⁻¹' {y₂}).Nonempty
  · have hne' : (π ⁻¹' {r • y₂}).Nonempty := by
      obtain ⟨a, ha⟩ := hne; rw [Set.mem_preimage, Set.mem_singleton_iff] at ha
      exact ⟨r • a, by simp [π.map_smul, ha]⟩
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hne').mpr fun b hb ↦ ?_
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
      have ha : r⁻¹ • b ∈ π ⁻¹' {y₂} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff, π.map_smul, hb, smul_smul,
          inv_mul_cancel₀ hr, one_smul]
      have hdist : |r| * dist x₁ (r⁻¹ • b) = dist (r • x₁) b := by
        calc |r| * dist x₁ (r⁻¹ • b)
            = ‖r‖ * ‖x₁ - r⁻¹ • b‖ := by rw [dist_eq_norm, Real.norm_eq_abs]
          _ = ‖r • (x₁ - r⁻¹ • b)‖ := (norm_smul r _).symm
          _ = ‖r • x₁ - b‖ := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hr, one_smul]
          _ = dist (r • x₁) b := (dist_eq_norm _ _).symm
      exact (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem ha) (abs_nonneg r)).trans_eq
        hdist
    · rw [← div_le_iff₀' (abs_pos.mpr hr)]
      refine (Metric.le_infDist hne).mpr fun a ha ↦ ?_
      rw [div_le_iff₀' (abs_pos.mpr hr)]
      have hmem : r • a ∈ π ⁻¹' {r • y₂} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at ha ⊢; rw [π.map_smul, ha]
      have hdist : dist (r • x₁) (r • a) = |r| * dist x₁ a := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq hdist
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hne' : π ⁻¹' {r • y₂} = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]; rintro ⟨b, hb⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hb
      have ha : r⁻¹ • b ∈ π ⁻¹' {y₂} := by
        rw [Set.mem_preimage, Set.mem_singleton_iff, π.map_smul, hb, smul_smul,
          inv_mul_cancel₀ hr, one_smul]
      rw [hne] at ha; exact ha
    rw [hne, hne', Metric.infDist_empty, Metric.infDist_empty, mul_zero]

/-- For an `ℝ`-linear map `π : X →ₗ[ℝ] Y` and `r ≠ 0`,
`|r| * Metric.infDist x₁ (π ⁻¹' {y₂}) = Metric.infDist (r • x₁) ((r⁻¹ • π) ⁻¹' {y₂})`. -/
theorem abs_mul_infDist_eq_infDist_smul {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (π : X →ₗ[ℝ] Y) (x₁ : X) (y₂ : Y) {r : ℝ} (hr : r ≠ 0) :
    |r| * Metric.infDist x₁ (π ⁻¹' {y₂}) = Metric.infDist (r • x₁) ((r⁻¹ • π) ⁻¹' {y₂}) := by
  rw [preimage_inv_smul_linearMap π y₂ hr, abs_mul_infDist_eq_infDist_smul_target π x₁ y₂ hr]

/-- If `φ : ℝ → X` satisfies `π (φ y) = y` on `Y ⊆ ℝ` and is continuous within `Y` at `t ∈ Y`,
then `Metric.infDist (h • φ (t + h)) ((h⁻¹ • π) ⁻¹' {t}) / h` tends to `0` along
`𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[Y] t)`. -/
theorem tendsto_infDist_smul_sub_div_right_within {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (π : X →ₗ[ℝ] ℝ) {Y : Set ℝ} {φ : ℝ → X}
    (hsec : ∀ y ∈ Y, π (φ y) = y) {t : ℝ} (ht : t ∈ Y) (hcont : ContinuousWithinAt φ Y t) :
    Filter.Tendsto
      (fun h : ℝ ↦ Metric.infDist (h • φ (t + h)) ((h⁻¹ • π) ⁻¹' {t}) / h)
      (𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[Y] t)) (𝓝 0) := by
  let F := 𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[Y] t)
  have hadd : Filter.Tendsto (fun h : ℝ ↦ t + h) F (𝓝[Y] t) :=
    Filter.tendsto_comap.mono_left inf_le_right
  have hlim : Filter.Tendsto (fun h : ℝ ↦ dist (φ (t + h)) (φ t)) F (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hadd)
  have hpos : ∀ᶠ h in F, (0 : ℝ) < h :=
    Filter.Eventually.filter_mono inf_le_left self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hpos] with h hh; exact div_nonneg Metric.infDist_nonneg hh.le
  · filter_upwards [hpos] with h hh
    rw [← abs_mul_infDist_eq_infDist_smul π (φ (t + h)) t hh.ne', abs_of_pos hh,
      mul_div_cancel_left₀ _ hh.ne']
    exact Metric.infDist_le_dist_of_mem (Set.mem_preimage.mpr (hsec t ht))

/-- If `φ : ℝ → X` satisfies `π (φ y) = y` on `Y ⊆ ℝ` and is continuous within `Y` at `t`, then
`Metric.infDist (h • φ t) ((h⁻¹ • π) ⁻¹' {t + h}) / h` tends to `0` along
`𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[Y] t)`. -/
theorem tendsto_infDist_smul_sub_div_left_within {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (π : X →ₗ[ℝ] ℝ) {Y : Set ℝ} {φ : ℝ → X}
    (hsec : ∀ y ∈ Y, π (φ y) = y) {t : ℝ} (hcont : ContinuousWithinAt φ Y t) :
    Filter.Tendsto
      (fun h : ℝ ↦ Metric.infDist (h • φ t) ((h⁻¹ • π) ⁻¹' {t + h}) / h)
      (𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[Y] t)) (𝓝 0) := by
  let F := 𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[Y] t)
  have hadd : Filter.Tendsto (fun h : ℝ ↦ t + h) F (𝓝[Y] t) :=
    Filter.tendsto_comap.mono_left inf_le_right
  have hlim : Filter.Tendsto (fun h : ℝ ↦ dist (φ t) (φ (t + h))) F (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.mp (hcont.tendsto.comp hadd)).congr fun h ↦ dist_comm _ _
  have hpos : ∀ᶠ h in F, (0 : ℝ) < h :=
    Filter.Eventually.filter_mono inf_le_left self_mem_nhdsWithin
  have hmem : ∀ᶠ h in F, t + h ∈ Y := hadd self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hpos] with h hh; exact div_nonneg Metric.infDist_nonneg hh.le
  · filter_upwards [hpos, hmem] with h hh hth
    rw [← abs_mul_infDist_eq_infDist_smul π (φ t) (t + h) hh.ne', abs_of_pos hh,
      mul_div_cancel_left₀ _ hh.ne']
    exact Metric.infDist_le_dist_of_mem (Set.mem_preimage.mpr (hsec (t + h) hth))

private lemma nhdsGT_zero_inf_comap_add_univ (t : ℝ) :
    𝓝[>] (0 : ℝ) ⊓ Filter.comap (fun h : ℝ ↦ t + h) (𝓝[(Set.univ : Set ℝ)] t) = 𝓝[>] 0 := by
  rw [nhdsWithin_univ, inf_eq_left, ← Filter.tendsto_iff_comap]
  have hcont : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
  simpa using hcont.continuousWithinAt.tendsto

/-- If `φ : ℝ → X` is a section of `π : X →ₗ[ℝ] ℝ` continuous at `t`, then
`Metric.infDist (h • φ (t + h)) ((h⁻¹ • π) ⁻¹' {t}) / h` tends to `0` as `h → 0⁺`. -/
theorem tendsto_infDist_smul_sub_div_right {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (π : X →ₗ[ℝ] ℝ) {φ : ℝ → X}
    (hφ : IsSection π φ) (t : ℝ) (hcont : ContinuousAt φ t) :
    Filter.Tendsto
      (fun h : ℝ ↦ Metric.infDist (h • φ (t + h)) ((h⁻¹ • π) ⁻¹' {t}) / h)
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_infDist_smul_sub_div_right_within π (Y := Set.univ)
    (fun y _ ↦ hφ.apply y) (Set.mem_univ t) hcont.continuousWithinAt
  rwa [nhdsGT_zero_inf_comap_add_univ t] at h

/-- If `φ : ℝ → X` is a section of `π : X →ₗ[ℝ] ℝ` continuous at `t`, then
`Metric.infDist (h • φ t) ((h⁻¹ • π) ⁻¹' {t + h}) / h` tends to `0` as `h → 0⁺`. -/
theorem tendsto_infDist_smul_sub_div_left {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (π : X →ₗ[ℝ] ℝ) {φ : ℝ → X}
    (hφ : IsSection π φ) (t : ℝ) (hcont : ContinuousAt φ t) :
    Filter.Tendsto
      (fun h : ℝ ↦ Metric.infDist (h • φ t) ((h⁻¹ • π) ⁻¹' {t + h}) / h)
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_infDist_smul_sub_div_left_within π (Y := Set.univ)
    (fun y _ ↦ hφ.apply y) (t := t) hcont.continuousWithinAt
  rwa [nhdsGT_zero_inf_comap_add_univ t] at h

end ScalingInfDist

section InfDistAsymmetry

/-- Difference of point-to-fiber distances to a fixed fiber `π ⁻¹' {x}` is bounded above by
`dist (f y) (f z)`. -/
theorem infDist_sub_infDist_le_dist {X Y : Type*} [PseudoMetricSpace X]
    (π : X → Y) (f : Y → X) (x y z : Y) :
    Metric.infDist (f y) (π ⁻¹' {x}) - Metric.infDist (f z) (π ⁻¹' {x}) ≤ dist (f y) (f z) := by
  linarith [Metric.infDist_le_infDist_add_dist (x := f y) (y := f z) (s := π ⁻¹' {x})]

/-- There exist an open quotient map `π : X → Y` between metric spaces and a continuous section
`f : Y → X` such that
`dist (f y) (f z) < Metric.infDist (f x) (π ⁻¹' {y}) - Metric.infDist (f x) (π ⁻¹' {z})`
for some `x, y, z : Y`. -/
theorem exists_counterexample_infDist_asymmetry :
    ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (π : X → Y) (f : Y → X),
      IsOpenQuotientMap π ∧ IsSection π f ∧ Continuous f ∧
        ∃ x y z : Y,
          dist (f y) (f z) <
            Metric.infDist (f x) (π ⁻¹' {y}) - Metric.infDist (f x) (π ⁻¹' {z}) := by
  let X : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 = 10 * max 0 (min 1 p.1) ∨ (p.1 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) ∧ p.2 = 0)}
  let π : X → ℝ := fun p ↦ p.1.1
  let f : ℝ → X := fun t ↦ ⟨(t, 10 * max 0 (min 1 t)), Or.inl rfl⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (Continuous.prodMk continuous_id ?_) _; fun_prop
  have hsec : IsSection π f := fun _ ↦ rfl
  have hopen : IsOpenMap π := by
    intro U hU; rw [isOpen_iff_forall_mem_open]; rintro t ⟨p, hpU, rfl⟩
    rcases p.2 with hp1 | ⟨hpIoo, hp2⟩
    · refine ⟨f ⁻¹' U, fun s hs ↦ ⟨f s, hs, rfl⟩, hU.preimage hf_cont, ?_⟩
      have hfp : f p.1.1 = p := Subtype.ext (Prod.ext rfl hp1.symm)
      change f p.1.1 ∈ U; rwa [hfp]
    · let g : Set.Ioo (1 / 2 : ℝ) (3 / 2) → X := fun s ↦ ⟨(s.1, 0), Or.inr ⟨s.2, rfl⟩⟩
      have hg_cont : Continuous g :=
        Continuous.subtype_mk (Continuous.prodMk continuous_subtype_val continuous_const) _
      refine ⟨Subtype.val '' (g ⁻¹' U), ?_,
        isOpen_Ioo.isOpenMap_subtype_val _ (hU.preimage hg_cont), ?_⟩
      · rintro s ⟨⟨s', hs'⟩, hsU, rfl⟩; exact ⟨g ⟨s', hs'⟩, hsU, rfl⟩
      · refine ⟨⟨p.1.1, hpIoo⟩, ?_, rfl⟩
        have hgp : g ⟨p.1.1, hpIoo⟩ = p := Subtype.ext (Prod.ext rfl hp2.symm)
        change g ⟨p.1.1, hpIoo⟩ ∈ U; rwa [hgp]
  have hquot : IsOpenQuotientMap π :=
    ⟨fun t ↦ ⟨f t, rfl⟩, continuous_fst.comp continuous_subtype_val, hopen⟩
  refine ⟨X, ℝ, inferInstance, inferInstance, π, f, hquot, hsec, hf_cont, 0, 2, 1, ?_⟩
  have hf0 : (f 0).1 = (0, 0) := by simp [f]
  have hf1 : (f 1).1 = (1, 10) := by simp [f]
  have hf2 : (f 2).1 = (2, 10) := by simp only [f]; ext <;> norm_num
  have hdist_fz : dist (f 2) (f 1) = 1 := by
    rw [Subtype.dist_eq, hf2, hf1, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have hinf2 : 10 ≤ Metric.infDist (f 0) (π ⁻¹' {2}) := by
    refine (Metric.le_infDist ⟨f 2, rfl⟩).mpr fun p hp ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp; change p.1.1 = 2 at hp
    have hp2 : p.1.2 = 10 := by
      rcases p.2 with h | ⟨hIoo, _⟩
      · rw [h, hp]; norm_num
      · exfalso; rw [hp] at hIoo; linarith [hIoo.2]
    rw [Subtype.dist_eq, hf0, Prod.dist_eq, Real.dist_eq]
    refine le_trans ?_ (le_max_right _ _); rw [hp2]; norm_num
  have hmem1 : (⟨(1, 0), Or.inr ⟨⟨by norm_num, by norm_num⟩, rfl⟩⟩ : X) ∈ π ⁻¹' {1} := rfl
  have hinf1 : Metric.infDist (f 0) (π ⁻¹' {1}) ≤ 1 := by
    refine (Metric.infDist_le_dist_of_mem hmem1).trans_eq ?_
    rw [Subtype.dist_eq, hf0, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  linarith

end InfDistAsymmetry

section ErratumCounterexamples

/-- Unadjusted two-term supremum functional on `Y → X` at scale parameter `r : ℝ`, adding
`⨆ y : K, ‖φ y‖` and `⨆ y : K, Metric.infDist (r • φ y) ((r⁻¹ • π) ⁻¹' {π xHat})`. -/
noncomputable def paperLiteralNorm1 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (K : Set Y) (π : X →ₗ[ℝ] Y) (xHat : X) (r : ℝ) (φ : Y → X) : ℝ :=
  (⨆ y : K, ‖φ y‖) + ⨆ y : K, Metric.infDist (r • φ y) ((r⁻¹ • π) ⁻¹' {π xHat})

/-- Definitional equality for `paperLiteralNorm1`. -/
theorem paperLiteralNorm1_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (K : Set Y) (π : X →ₗ[ℝ] Y) (xHat : X) (r : ℝ) :
    paperLiteralNorm1 K π xHat r = fun φ ↦
      (⨆ y : K, ‖φ y‖) + ⨆ y : K, Metric.infDist (r • φ y) ((r⁻¹ • π) ⁻¹' {π xHat}) := by rfl

/-- Evaluation rule for `paperLiteralNorm1`. -/
@[simp, grind =]
theorem paperLiteralNorm1_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    (K : Set Y) (π : X →ₗ[ℝ] Y) (xHat : X) (r : ℝ) (φ : Y → X) :
    paperLiteralNorm1 K π xHat r φ =
      (⨆ y : K, ‖φ y‖) + ⨆ y : K, Metric.infDist (r • φ y) ((r⁻¹ • π) ⁻¹' {π xHat}) := by rfl

private noncomputable def eucProjZero : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)

private noncomputable def eucSectionZero (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  y • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma eucProjZero_eucSectionZero (y : ℝ) : eucProjZero (eucSectionZero y) = y := by
  simp [eucProjZero, eucSectionZero]

private lemma isOpenQuotientMap_eucProjZero : IsOpenQuotientMap eucProjZero where
  surjective y := ⟨eucSectionZero y, eucProjZero_eucSectionZero y⟩
  continuous := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  isOpenMap U hU := by
    rw [Metric.isOpen_iff] at hU ⊢; rintro y ⟨x, hxU, rfl⟩
    obtain ⟨ε, hε, hball⟩ := hU x hxU; refine ⟨ε, hε, fun y' hy' ↦ ?_⟩
    let x' : EuclideanSpace ℝ (Fin 2) :=
      x + (y' - eucProjZero x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hdist : dist x' x < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single, norm_one, mul_one]
      simpa [Real.dist_eq] using hy'
    exact ⟨x', hball hdist, by simp [x', eucProjZero]⟩

private lemma norm_eucSectionZero (y : ℝ) : ‖eucSectionZero y‖ = |y| := by
  simp [eucSectionZero, norm_smul, Real.norm_eq_abs, PiLp.norm_single]

private lemma infDist_eucProjZero_zero (v : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist v (eucProjZero ⁻¹' {0}) = |v 0| := by
  refine le_antisymm ?_ ?_
  · have hmem : (v - v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ eucProjZero ⁻¹' {0} := by
      simp [eucProjZero]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      PiLp.norm_single, norm_one, mul_one]
  · refine (Metric.le_infDist ⟨0, by simp [eucProjZero]⟩).mpr fun x hx ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hx0 : x 0 = 0 := hx
    calc |v 0| = ‖(v - x) 0‖ := by simp [hx0, Real.norm_eq_abs]
      _ ≤ ‖v - x‖ := PiLp.norm_apply_le _ 0
      _ = dist v x := (dist_eq_norm _ _).symm

private lemma isIntrinsicLipschitz_eucSectionZero :
    IsIntrinsicLipschitzSection eucProjZero 1 eucSectionZero := by
  rw [isIntrinsicLipschitzSection_iff]
  refine ⟨eucProjZero_eucSectionZero, fun y₁ y₂ ↦ ?_⟩
  have hsub : eucSectionZero y₁ - eucSectionZero y₂ = eucSectionZero (y₁ - y₂) := by
    simp [eucSectionZero, sub_smul]
  rw [one_mul, dist_eq_norm, hsub, norm_eucSectionZero]
  refine (Metric.le_infDist ⟨eucSectionZero y₂, by simp [eucProjZero_eucSectionZero]⟩).mpr ?_
  intro x hx; rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  have hx0 : x 0 = y₂ := hx
  calc |y₁ - y₂| = ‖(eucSectionZero y₁ - x) 0‖ := by simp [eucSectionZero, hx0, Real.norm_eq_abs]
    _ ≤ ‖eucSectionZero y₁ - x‖ := PiLp.norm_apply_le _ 0
    _ = dist (eucSectionZero y₁) x := (dist_eq_norm _ _).symm

private lemma eucSectionZero_mem_scaled {r : ℝ} (hr : 0 < r) :
    (r • eucSectionZero) ∈ scaledIntrinsicHolderSet eucProjZero eucSectionZero 0 1 r := by
  rw [mem_scaledIntrinsicHolderSet_iff]; refine ⟨1, zero_lt_one, ?_⟩
  rw [isIntrinsicHolderWrt_iff_exists_eq (fun y ↦ by simp [eucProjZero_eucSectionZero, hr.ne'])]
  refine ⟨fun y ↦ by simp [eucProjZero_eucSectionZero, hr.ne'], 0, by simp [eucSectionZero],
    by simp [eucSectionZero], fun y ↦ ?_⟩
  simp only [Pi.smul_apply, dist_self, Real.rpow_one, one_mul]
  exact add_nonneg dist_nonneg dist_nonneg

private lemma eucSectionZero_mem_cone :
    eucSectionZero ∈ intrinsicHolderConeSet eucProjZero eucSectionZero 0 1 :=
  (mem_intrinsicHolderConeSet_iff _ _ _ _ _).mpr
    (Or.inl ⟨1, zero_lt_one, by simpa using eucSectionZero_mem_scaled zero_lt_one⟩)

private lemma iSup_Icc_zero_one_mul (c : ℝ) (hc : 0 ≤ c) :
    (⨆ y : Set.Icc (0 : ℝ) 1, c * (y : ℝ)) = c := by
  refine le_antisymm (ciSup_le fun y ↦ by nlinarith [y.2.2]) ?_
  have hbdd : BddAbove (Set.range fun y : Set.Icc (0 : ℝ) 1 ↦ c * (y : ℝ)) :=
    ⟨c, by rintro _ ⟨y, rfl⟩; nlinarith [y.2.2]⟩
  exact (le_ciSup hbdd ⟨1, zero_le_one, le_rfl⟩).trans_eq' (by ring)

/-- On `X = EuclideanSpace ℝ (Fin 2)` and `Y = ℝ` with `π = EuclideanSpace.projₗ 0`,
`K = Set.Icc 0 1`, `ψ y = (y, 0)`, and `xHat = 0`, `paperLiteralNorm1 K π xHat` evaluates to `2`
at `(1, ψ)` and `6` at `(2, 2 • ψ)`, violating positive scalar homogeneity. -/
theorem exists_counterexample_norm1_not_homogeneous :
    ∃ (K : Set ℝ) (π : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (xHat : EuclideanSpace ℝ (Fin 2)),
      IsOpenQuotientMap π ∧ IsIntrinsicLipschitzSection π 1 ψ ∧ IsCompact K ∧
        xHat ∈ Set.range ψ ∧
        ψ ∈ scaledIntrinsicHolderSet π ψ xHat 1 1 ∧
        ((2 : ℝ) • ψ) ∈ scaledIntrinsicHolderSet π ψ xHat 1 2 ∧
        paperLiteralNorm1 K π xHat 1 ψ = 2 ∧
        paperLiteralNorm1 K π xHat 2 ((2 : ℝ) • ψ) = 6 ∧
        paperLiteralNorm1 K π xHat 2 ((2 : ℝ) • ψ) ≠
          |(2 : ℝ)| * paperLiteralNorm1 K π xHat 1 ψ := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  have hval1 : paperLiteralNorm1 K eucProjZero 0 1 eucSectionZero = 2 := by
    rw [paperLiteralNorm1_apply]
    have h1 : (⨆ y : K, ‖eucSectionZero y.1‖) = 1 := by
      have hfn : (fun y : K ↦ ‖eucSectionZero y.1‖) = fun y : K ↦ 1 * (y : ℝ) := by
        ext y; rw [norm_eucSectionZero, abs_of_nonneg y.2.1, one_mul]
      rw [hfn, iSup_Icc_zero_one_mul 1 zero_le_one]
    have h2 :
        (⨆ y : K, Metric.infDist ((1 : ℝ) • eucSectionZero y.1)
          (((1 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0})) = 1 := by
      have hfn :
          (fun y : K ↦ Metric.infDist ((1 : ℝ) • eucSectionZero y.1)
            (((1 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0})) = fun y : K ↦ 1 * (y : ℝ) := by
        ext y; rw [one_smul, inv_one, one_smul, map_zero, infDist_eucProjZero_zero]
        simp [eucSectionZero, abs_of_nonneg y.2.1]
      rw [hfn, iSup_Icc_zero_one_mul 1 zero_le_one]
    rw [h1, h2]; norm_num
  have hval2 : paperLiteralNorm1 K eucProjZero 0 2 ((2 : ℝ) • eucSectionZero) = 6 := by
    rw [paperLiteralNorm1_apply]
    have h1 : (⨆ y : K, ‖((2 : ℝ) • eucSectionZero) y.1‖) = 2 := by
      have hfn : (fun y : K ↦ ‖((2 : ℝ) • eucSectionZero) y.1‖) = fun y : K ↦ 2 * (y : ℝ) := by
        ext y; simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg zero_le_two,
          norm_eucSectionZero, abs_of_nonneg y.2.1]
      rw [hfn, iSup_Icc_zero_one_mul 2 zero_le_two]
    have h2 :
        (⨆ y : K, Metric.infDist ((2 : ℝ) • ((2 : ℝ) • eucSectionZero) y.1)
          (((2 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0})) = 4 := by
      have hpre : ((2 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0} = eucProjZero ⁻¹' {0} := by
        rw [map_zero, preimage_inv_smul_linearMap _ _ two_ne_zero, smul_zero]
      have hfn :
          (fun y : K ↦ Metric.infDist ((2 : ℝ) • ((2 : ℝ) • eucSectionZero) y.1)
            (((2 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0})) = fun y : K ↦ 4 * (y : ℝ) := by
        ext y; rw [hpre, infDist_eucProjZero_zero]; simp [eucSectionZero, abs_of_nonneg y.2.1]; ring
      rw [hfn, iSup_Icc_zero_one_mul 4 (by norm_num)]
    rw [h1, h2]; norm_num
  refine ⟨K, eucProjZero, eucSectionZero, 0, isOpenQuotientMap_eucProjZero,
    isIntrinsicLipschitz_eucSectionZero, isCompact_Icc, ⟨0, by simp [eucSectionZero]⟩,
    by simpa using eucSectionZero_mem_scaled zero_lt_one, eucSectionZero_mem_scaled zero_lt_two,
    hval1, hval2, ?_⟩
  rw [hval1, hval2]; norm_num

/-- On `X = EuclideanSpace ℝ (Fin 2)` and `Y = ℝ` with `K = Set.Icc 0 1`,
`π = EuclideanSpace.projₗ 0`, `ψ y = (y, 0)`, and `xHat = 0`, `ψ` belongs to
`intrinsicHolderConeSet π ψ xHat 1`, whereas `-ψ` neither belongs to
`intrinsicHolderConeSet π ψ xHat 1` nor agrees on `K` with any element of
`intrinsicHolderConeSet π ψ xHat 1`. -/
theorem exists_counterexample_norm_not_vector_space :
    ∃ (K : Set ℝ) (π : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (xHat : EuclideanSpace ℝ (Fin 2)),
      IsOpenQuotientMap π ∧ IsIntrinsicLipschitzSection π 1 ψ ∧ IsCompact K ∧
        ψ ∈ intrinsicHolderConeSet π ψ xHat 1 ∧
        (-ψ) ∉ intrinsicHolderConeSet π ψ xHat 1 ∧
        ¬ ∃ Φ ∈ intrinsicHolderConeSet π ψ xHat 1, ∀ y ∈ K, (-ψ) y = Φ y := by
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  refine ⟨K, eucProjZero, eucSectionZero, 0, isOpenQuotientMap_eucProjZero,
    isIntrinsicLipschitz_eucSectionZero, isCompact_Icc, eucSectionZero_mem_cone, ?_, ?_⟩
  · rw [mem_intrinsicHolderConeSet_iff]
    rintro (⟨r, hr, hmem⟩ | hzero)
    · rw [mem_scaledIntrinsicHolderSet_iff] at hmem; obtain ⟨_, _, hwrt⟩ := hmem
      have hsec := hwrt.isSection.apply (1 : ℝ)
      have hcalc : r⁻¹ • eucProjZero ((-eucSectionZero) 1) = -(r⁻¹) := by
        simp [eucProjZero, eucSectionZero]
      rw [hcalc] at hsec; linarith [inv_pos.mpr hr]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hzero 1)
      simp [eucSectionZero] at h0
  · rintro ⟨Φ, hΦ, heq⟩
    have h1 := heq 1 ⟨zero_le_one, le_rfl⟩
    rw [mem_intrinsicHolderConeSet_iff] at hΦ
    rcases hΦ with ⟨r, hr, hmem⟩ | rfl
    · rw [mem_scaledIntrinsicHolderSet_iff] at hmem; obtain ⟨_, _, hwrt⟩ := hmem
      have hsec := hwrt.isSection.apply (1 : ℝ)
      have hcalc : eucProjZero (Φ 1) = r := by
        simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne'] using congrArg (r * ·) hsec
      have hneg : eucProjZero ((-eucSectionZero) 1) = -1 := by simp [eucProjZero, eucSectionZero]
      rw [← h1, hneg] at hcalc; linarith
    · have h0 := congrArg eucProjZero h1; simp [eucProjZero, eucSectionZero] at h0

/-- On `X = EuclideanSpace ℝ (Fin 2)` and `Y = ℝ` with `π = EuclideanSpace.projₗ 0` and the
nonempty compact singleton `K = {0}`, the nonzero section `ψ y = (y, 0)` vanishes on `K` and
satisfies `paperLiteralNorm1 {0} π 0 1 ψ = 0`, while the nonzero continuous map
`φ : C({0}, EuclideanSpace ℝ (Fin 2))` with constant value `(0, 1)` satisfies `π (φ y) = r • y`
for every `r : ℝ` (so the scaling factor `r` is not unique on `C({0}, X)`). -/
theorem exists_counterexample_zero_singleton_K_not_definite :
    ∃ (π : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (ψ : ℝ → EuclideanSpace ℝ (Fin 2)) (xHat : EuclideanSpace ℝ (Fin 2))
      (φ : C(({0} : Set ℝ), EuclideanSpace ℝ (Fin 2))),
      IsOpenQuotientMap π ∧ IsIntrinsicLipschitzSection π 1 ψ ∧
        ψ ∈ intrinsicHolderConeSet π ψ xHat 1 ∧ ψ ≠ 0 ∧
        paperLiteralNorm1 ({0} : Set ℝ) π xHat 1 ψ = 0 ∧
        φ ≠ 0 ∧ ∀ r : ℝ, ∀ y : ({0} : Set ℝ), π (φ y) = r • (y : ℝ) := by
  let φ : C(({0} : Set ℝ), EuclideanSpace ℝ (Fin 2)) :=
    ContinuousMap.const _ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  refine ⟨eucProjZero, eucSectionZero, 0, φ, isOpenQuotientMap_eucProjZero,
    isIntrinsicLipschitz_eucSectionZero, eucSectionZero_mem_cone, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun h 1)
    simp [eucSectionZero] at h1
  · rw [paperLiteralNorm1_apply]
    have h1 : (⨆ y : ({0} : Set ℝ), ‖eucSectionZero y.1‖) = 0 := by
      have hfn : (fun y : ({0} : Set ℝ) ↦ ‖eucSectionZero y.1‖) = 0 := by
        ext ⟨y, hy⟩; rw [Set.mem_singleton_iff] at hy; simp [hy, eucSectionZero]
      rw [hfn]; simp
    have h2 :
        (⨆ y : ({0} : Set ℝ), Metric.infDist ((1 : ℝ) • eucSectionZero y.1)
          (((1 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0})) = 0 := by
      have hfn :
          (fun y : ({0} : Set ℝ) ↦ Metric.infDist ((1 : ℝ) • eucSectionZero y.1)
            (((1 : ℝ)⁻¹ • eucProjZero) ⁻¹' {eucProjZero 0})) = 0 := by
        ext ⟨y, hy⟩; rw [Set.mem_singleton_iff] at hy; subst hy
        simp [eucSectionZero, infDist_eucProjZero_zero]
      rw [hfn]; simp
    rw [h1, h2, add_zero]
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (ContinuousMap.congr_fun h ⟨0, Set.mem_singleton 0⟩)
    simp [φ] at h1
  · rintro r ⟨y, hy⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    simp [φ, eucProjZero]

end ErratumCounterexamples

section ScaledSectionSubmodule

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The `ℝ`-submodule of continuous maps `φ : C(K, X)` that lift `π` up to a scalar factor
`r : ℝ`, i.e. `∃ r : ℝ, ∀ y : K, π (φ y) = r • (y : Y)`. -/
def ScaledSectionSpace (K : Set Y) (π : X →ₗ[ℝ] Y) : Submodule ℝ C(K, X) where
  carrier := {φ : C(K, X) | ∃ r : ℝ, ∀ y : K, π (φ y) = r • (y : Y)}
  zero_mem' := ⟨0, fun y ↦ by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    obtain ⟨r₁, hr₁⟩ := h₁; obtain ⟨r₂, hr₂⟩ := h₂
    exact ⟨r₁ + r₂, fun y ↦ by simp [π.map_add, hr₁ y, hr₂ y, add_smul]⟩
  smul_mem' c {φ} h := by
    obtain ⟨r, hr⟩ := h; exact ⟨c * r, fun y ↦ by simp [π.map_smul, hr y, smul_smul]⟩

/-- Membership characterization for `ScaledSectionSpace`. -/
@[simp, grind =]
theorem mem_scaledSectionSpace_iff (K : Set Y) (π : X →ₗ[ℝ] Y) (φ : C(K, X)) :
    φ ∈ ScaledSectionSpace K π ↔ ∃ r : ℝ, ∀ y : K, π (φ y) = r • (y : Y) := by rfl

/-- Uniqueness of the scaling factor for elements of `ScaledSectionSpace K π` whenever `K`
contains a nonzero element `y₀`. -/
theorem ScaledSectionSpace.existsUnique_scale {K : Set Y} (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (φ : ScaledSectionSpace K π) :
    ∃! r : ℝ, ∀ y : K, π ((φ : C(K, X)) y) = r • (y : Y) := by
  obtain ⟨r, hr⟩ := (mem_scaledSectionSpace_iff K π φ.1).mp φ.2
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  obtain ⟨y₀, hy₀, hy₀_ne⟩ := hK_ne
  have h1 : r' • y₀ = r • y₀ := by rw [← hr' ⟨y₀, hy₀⟩, ← hr ⟨y₀, hy₀⟩]
  have hsub : (r' - r) • y₀ = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp hsub with hdiff | hy0
  · exact sub_eq_zero.mp hdiff
  · exact absurd hy0 hy₀_ne

private noncomputable def sectionScaleFun {K : Set Y} (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (φ : ScaledSectionSpace K π) : ℝ :=
  Classical.choose (ScaledSectionSpace.existsUnique_scale hK_ne π φ).exists

private lemma sectionScaleFun_spec {K : Set Y} (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (φ : ScaledSectionSpace K π) (y : K) :
    π ((φ : C(K, X)) y) = sectionScaleFun hK_ne π φ • (y : Y) :=
  Classical.choose_spec (ScaledSectionSpace.existsUnique_scale hK_ne π φ).exists y

private lemma sectionScaleFun_eq_of {K : Set Y} (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (φ : ScaledSectionSpace K π) {r : ℝ}
    (hr : ∀ y : K, π ((φ : C(K, X)) y) = r • (y : Y)) :
    sectionScaleFun hK_ne π φ = r :=
  (ScaledSectionSpace.existsUnique_scale hK_ne π φ).unique
    (sectionScaleFun_spec hK_ne π φ) hr

/-- The canonical scaling linear functional `sectionScale : ScaledSectionSpace K π →ₗ[ℝ] ℝ`
assigning to `φ` its unique scale `λ` satisfying `∀ y : K, π (φ y) = λ • y`. -/
noncomputable def sectionScale (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) : ScaledSectionSpace K π →ₗ[ℝ] ℝ where
  toFun := sectionScaleFun hK_ne π
  map_add' φ₁ φ₂ := by
    refine sectionScaleFun_eq_of hK_ne π (φ₁ + φ₂) fun y ↦ ?_
    simp only [Submodule.coe_add, ContinuousMap.add_apply, π.map_add,
      sectionScaleFun_spec hK_ne π φ₁ y, sectionScaleFun_spec hK_ne π φ₂ y, add_smul]
  map_smul' c φ := by
    refine sectionScaleFun_eq_of hK_ne π (c • φ) fun y ↦ ?_
    simp only [SetLike.val_smul, ContinuousMap.smul_apply, π.map_smul,
      sectionScaleFun_spec hK_ne π φ y, RingHom.id_apply, smul_eq_mul, mul_smul]

/-- Defining property of `sectionScale`. -/
theorem sectionScale_spec {K : Set Y} (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y)
    (φ : ScaledSectionSpace K π) (y : K) :
    π ((φ : C(K, X)) y) = sectionScale K hK_ne π φ • (y : Y) :=
  sectionScaleFun_spec hK_ne π φ y

/-- Uniqueness characterization of `sectionScale`. -/
theorem sectionScale_eq_of {K : Set Y} (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y)
    {φ : ScaledSectionSpace K π} {r : ℝ}
    (hr : ∀ y : K, π ((φ : C(K, X)) y) = r • (y : Y)) :
    sectionScale K hK_ne π φ = r :=
  sectionScaleFun_eq_of hK_ne π φ hr

end ScaledSectionSubmodule

section Version1Norm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

omit [NormedSpace ℝ X] in
private lemma infDist_add_le_infDist_add_infDist {S₁ S₂ S₁₂ : Set X}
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

private lemma iSup_const_mul_of_nonneg {ι : Type*} [Nonempty ι] {a : ℝ} (ha : 0 ≤ a)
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

/-- First fiber seminorm on `ScaledSectionSpace K π`, given by
`⨆ y : K, Metric.infDist ((φ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ • π xHat})`. -/
noncomputable def sectionSemi₁ (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y)
    (xHat : X) (φ : ScaledSectionSpace K π) : ℝ :=
  ⨆ y : K, Metric.infDist ((φ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ • π xHat})

/-- Definitional equality for `sectionSemi₁`. -/
theorem sectionSemi₁_def (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (xHat : X) :
    sectionSemi₁ K hK_ne π xHat = fun (φ : ScaledSectionSpace K π) ↦
      ⨆ y : K, Metric.infDist ((φ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ • π xHat}) := by
  rfl

/-- Evaluation rule for `sectionSemi₁`. -/
@[simp, grind =]
theorem sectionSemi₁_apply (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (xHat : X)
    (φ : ScaledSectionSpace K π) :
    sectionSemi₁ K hK_ne π xHat φ =
      ⨆ y : K,
        Metric.infDist ((φ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ • π xHat}) := by rfl

private lemma bddAbove_sectionSemi₁ (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    BddAbove
      (Set.range fun y : K ↦
        Metric.infDist ((φ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ • π xHat})) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨‖(φ : C(K, X))‖ + ‖sectionScale K hK_ne π φ • xHat‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hmem : sectionScale K hK_ne π φ • xHat ∈
      π ⁻¹' {sectionScale K hK_ne π φ • π xHat} := by simp [π.map_smul]
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  calc dist ((φ : C(K, X)) y) (sectionScale K hK_ne π φ • xHat)
      = ‖(φ : C(K, X)) y - sectionScale K hK_ne π φ • xHat‖ := dist_eq_norm _ _
    _ ≤ ‖(φ : C(K, X)) y‖ + ‖sectionScale K hK_ne π φ • xHat‖ := norm_sub_le _ _
    _ ≤ ‖(φ : C(K, X))‖ + ‖sectionScale K hK_ne π φ • xHat‖ := by
        linarith [ContinuousMap.norm_coe_le_norm (φ : C(K, X)) y]

/-- Nonnegativity of `sectionSemi₁`. -/
theorem sectionSemi₁_nonneg (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    0 ≤ sectionSemi₁ K hK_ne π xHat φ := by
  have ⟨y₀, hy₀, _⟩ := hK_ne
  exact le_ciSup_of_le (bddAbove_sectionSemi₁ K hK hK_ne π xHat φ) ⟨y₀, hy₀⟩ Metric.infDist_nonneg

/-- `sectionSemi₁` vanishes at `0`. -/
theorem sectionSemi₁_zero (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0) (π : X →ₗ[ℝ] Y) (xHat : X) :
    sectionSemi₁ K hK_ne π xHat 0 = 0 := by
  have ⟨y₀, hy₀, _⟩ := hK_ne; have : Nonempty K := ⟨⟨y₀, hy₀⟩⟩
  rw [sectionSemi₁_apply]
  have hfn :
      (fun y : K ↦
        Metric.infDist (((0 : ScaledSectionSpace K π) : C(K, X)) y)
          (π ⁻¹' {sectionScale K hK_ne π 0 • π xHat})) = fun _ ↦ 0 := by
    ext y; simp only [Submodule.coe_zero, ContinuousMap.zero_apply, map_zero, zero_smul]
    exact Metric.infDist_zero_of_mem (by simp)
  rw [hfn, ciSup_const]

/-- Full `ℝ`-homogeneity of `sectionSemi₁`. -/
theorem sectionSemi₁_smul (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (c : ℝ) (φ : ScaledSectionSpace K π) :
    sectionSemi₁ K hK_ne π xHat (c • φ) = |c| * sectionSemi₁ K hK_ne π xHat φ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, sectionSemi₁_zero, abs_zero, zero_mul]
  · have ⟨y₀, hy₀, _⟩ := hK_ne; have : Nonempty K := ⟨⟨y₀, hy₀⟩⟩
    rw [sectionSemi₁_apply, sectionSemi₁_apply]
    have hfn :
        (fun y : K ↦
          Metric.infDist (((c • φ : ScaledSectionSpace K π) : C(K, X)) y)
            (π ⁻¹' {sectionScale K hK_ne π (c • φ) • π xHat})) =
        fun y : K ↦
          |c| * Metric.infDist ((φ : C(K, X)) y)
            (π ⁻¹' {sectionScale K hK_ne π φ • π xHat}) := by
      ext y; simp only [SetLike.val_smul, ContinuousMap.smul_apply, map_smul, smul_eq_mul, mul_smul]
      exact (abs_mul_infDist_eq_infDist_smul_target π ((φ : C(K, X)) y)
        (sectionScale K hK_ne π φ • π xHat) hc).symm
    rw [hfn]
    exact iSup_const_mul_of_nonneg (abs_nonneg c) (bddAbove_sectionSemi₁ K hK hK_ne π xHat φ)

/-- Triangle inequality for `sectionSemi₁`. -/
theorem sectionSemi₁_add_le (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ₁ φ₂ : ScaledSectionSpace K π) :
    sectionSemi₁ K hK_ne π xHat (φ₁ + φ₂) ≤
      sectionSemi₁ K hK_ne π xHat φ₁ + sectionSemi₁ K hK_ne π xHat φ₂ := by
  have ⟨y₀, hy₀, _⟩ := hK_ne; have : Nonempty K := ⟨⟨y₀, hy₀⟩⟩
  rw [sectionSemi₁_apply]; refine ciSup_le fun y ↦ ?_
  have h1 : (sectionScale K hK_ne π φ₁ • xHat) ∈
      π ⁻¹' {sectionScale K hK_ne π φ₁ • π xHat} := by simp [π.map_smul]
  have h2 : (sectionScale K hK_ne π φ₂ • xHat) ∈
      π ⁻¹' {sectionScale K hK_ne π φ₂ • π xHat} := by simp [π.map_smul]
  have hpt :
      Metric.infDist (((φ₁ + φ₂ : ScaledSectionSpace K π) : C(K, X)) y)
          (π ⁻¹' {sectionScale K hK_ne π (φ₁ + φ₂) • π xHat}) ≤
        Metric.infDist ((φ₁ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ₁ • π xHat}) +
          Metric.infDist ((φ₂ : C(K, X)) y) (π ⁻¹' {sectionScale K hK_ne π φ₂ • π xHat}) := by
    simp only [Submodule.coe_add, ContinuousMap.add_apply, map_add, add_smul]
    refine infDist_add_le_infDist_add_infDist ⟨_, h1⟩ ⟨_, h2⟩ ?_ _ _
    intro a₁ ha₁ a₂ ha₂
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ha₁ ha₂ ⊢
    rw [π.map_add, ha₁, ha₂]
  have hle1 := le_ciSup (bddAbove_sectionSemi₁ K hK hK_ne π xHat φ₁) y
  have hle2 := le_ciSup (bddAbove_sectionSemi₁ K hK hK_ne π xHat φ₂) y
  rw [← sectionSemi₁_apply] at hle1 hle2; linarith

/-- For elements of `ScaledSectionSpace K π` with positive scale `r > 0`, `sectionSemi₁` equals
`⨆ y : K, Metric.infDist ((φ : C(K, X)) y) ((r⁻¹ • π) ⁻¹' {π xHat})`. -/
theorem sectionSemi₁_eq_paper_of_pos_scale (K : Set Y) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) {φ : ScaledSectionSpace K π} {r : ℝ} (hr : 0 < r)
    (hsec : ∀ y : K, π ((φ : C(K, X)) y) = r • (y : Y)) :
    sectionSemi₁ K hK_ne π xHat φ =
      ⨆ y : K, Metric.infDist ((φ : C(K, X)) y) ((r⁻¹ • π) ⁻¹' {π xHat}) := by
  rw [sectionSemi₁_apply, sectionScale_eq_of hK_ne π hsec,
    preimage_inv_smul_linearMap π (π xHat) hr.ne']

/-- First scaled-section norm on `ScaledSectionSpace K π`, defined as
`‖(φ : C(K, X))‖ + sectionSemi₁ K hK_ne π xHat φ`. -/
noncomputable def sectionNorm₁ (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) : ℝ :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  ‖(φ : C(K, X))‖ + sectionSemi₁ K hK_ne π xHat φ

/-- Definitional equality for `sectionNorm₁`. -/
theorem sectionNorm₁_def (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) :
    sectionNorm₁ K hK hK_ne π xHat = fun (φ : ScaledSectionSpace K π) ↦
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ‖(φ : C(K, X))‖ + sectionSemi₁ K hK_ne π xHat φ := by rfl

/-- Evaluation rule for `sectionNorm₁`. -/
@[simp, grind =]
theorem sectionNorm₁_apply (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    sectionNorm₁ K hK hK_ne π xHat φ =
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ‖(φ : C(K, X))‖ + sectionSemi₁ K hK_ne π xHat φ := by rfl

/-- Supremum-formula characterization of `sectionNorm₁`. -/
theorem sectionNorm₁_eq_iSup_add (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    sectionNorm₁ K hK hK_ne π xHat φ =
      (⨆ y : K, ‖(φ : C(K, X)) y‖) + sectionSemi₁ K hK_ne π xHat φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [sectionNorm₁_apply, ContinuousMap.norm_eq_iSup_norm]

/-- Nonnegativity of `sectionNorm₁`. -/
theorem sectionNorm₁_nonneg (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    0 ≤ sectionNorm₁ K hK hK_ne π xHat φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact add_nonneg (norm_nonneg (φ : C(K, X))) (sectionSemi₁_nonneg K hK hK_ne π xHat φ)

/-- Definiteness of `sectionNorm₁`. -/
theorem sectionNorm₁_eq_zero_iff (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ : ScaledSectionSpace K π) :
    sectionNorm₁ K hK hK_ne π xHat φ = 0 ↔ φ = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [sectionNorm₁_apply]; dsimp only
  constructor
  · intro h
    have hsemi := sectionSemi₁_nonneg K hK hK_ne π xHat φ
    exact Subtype.ext (norm_eq_zero.mp (by linarith [norm_nonneg (φ : C(K, X))]))
  · rintro rfl
    simp only [Submodule.coe_zero, norm_zero, sectionSemi₁_zero, add_zero]

/-- Full `ℝ`-homogeneity of `sectionNorm₁`. -/
theorem sectionNorm₁_smul (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (c : ℝ) (φ : ScaledSectionSpace K π) :
    sectionNorm₁ K hK hK_ne π xHat (c • φ) = |c| * sectionNorm₁ K hK hK_ne π xHat φ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [sectionNorm₁_apply, SetLike.val_smul, norm_smul, Real.norm_eq_abs,
    sectionSemi₁_smul K hK hK_ne π xHat c φ, mul_add]

/-- Triangle inequality for `sectionNorm₁`. -/
theorem sectionNorm₁_add_le (K : Set Y) (hK : IsCompact K) (hK_ne : ∃ y₀ ∈ K, y₀ ≠ 0)
    (π : X →ₗ[ℝ] Y) (xHat : X) (φ₁ φ₂ : ScaledSectionSpace K π) :
    sectionNorm₁ K hK hK_ne π xHat (φ₁ + φ₂) ≤
      sectionNorm₁ K hK hK_ne π xHat φ₁ + sectionNorm₁ K hK hK_ne π xHat φ₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [sectionNorm₁_apply, Submodule.coe_add]
  linarith [norm_add_le (φ₁ : C(K, X)) (φ₂ : C(K, X)),
    sectionSemi₁_add_le K hK hK_ne π xHat φ₁ φ₂]

end Version1Norm

end Papers.arxiv_2301_01735
