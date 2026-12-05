module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikhrov A. Anton, "Density of generic
   metric spaces in the Gromov--Hausdorff class", arXiv:2302.12865,
   https://arxiv.org/abs/2302.12865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12865.MainTheorems

/-!
# Source Discrepancy Counterexamples for `arXiv:2302.12865`

This module provides Lean-verified counterexamples on genuine carriers for the statement
discrepancies recorded in `README.md#formalization-notes` for Vikhrov A. Anton's preprint
*Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865`):

1. The metric-convexity equivalence in Subsection 2.3 (`comm_metr_space_dense_eng.tex`, lines
   282–288, Proposition 13) omits the non-constancy hypothesis from the definition of metrically
   convex functions: the constant zero function is non-decreasing, vanishes at `0`, and is
   subadditive on `(0, ∞)`, yet is not metrically convex and fails to induce a metric on any
   nontrivial space.
2. The quantitative approximation theorem in Section 3 (`comm_metr_space_dense_eng.tex`, lines
   347–349, Theorem 19) assumes only `δ, c ≥ 0`:
   - At `δ = 0, c = 0`, neither `[0, 1]` nor `Simplex 2` admits a generic metric space at
     Gromov–Hausdorff distance `0`.
   - At `δ = 0, c = 1 / 8`, any nonempty metric space `U` with `d_GH(Simplex 2, U) ≤ 1 / 8` and
     `t(U) ≥ 1 / 4` has `e(U) = 0` and is therefore not generic.
   - At `δ > 0, c = 0`, neither the unshifted three-point space `ThreePointGeneric δ 0` nor the
     unshifted subdivided ladder `RigidSubdiv X ε` is generic: both contain collinear triples
     forcing `t(U) = 0`, which is why the proof's additive shift `+ 2c` requires `c > 0`.

## Main declarations

- `Papers.arxiv_2302_12865.erratum_metricallyConvex_const_zero`: constant-zero counterexample
  to the stated metric-convexity equivalence in Subsection 2.3.
- `Papers.arxiv_2302_12865.erratum_base_theorem_delta_zero_c_zero_Icc`,
  `Papers.arxiv_2302_12865.erratum_base_theorem_delta_zero_c_zero_simplexTwo`:
  counterexamples to the quantitative approximation theorem at `δ = 0, c = 0`.
- `Papers.arxiv_2302_12865.erratum_base_theorem_delta_zero_c_pos_simplexTwo`,
  `Papers.arxiv_2302_12865.not_exists_generic_near_simplexTwo_delta_zero`:
  counterexample to the quantitative approximation theorem at `δ = 0, c = 1 / 8`.
- `Papers.arxiv_2302_12865.erratum_threePointGeneric_c_zero`,
  `Papers.arxiv_2302_12865.erratum_rigidSubdiv_c_zero`:
  collinear-triple counterexamples showing that both unshifted constructions at `c = 0` have
  `t(U) = 0` and are not generic.

## Source correspondence

- `comm_metr_space_dense_eng.tex`, lines 282–288 (Proposition 13):
  `erratum_metricallyConvex_const_zero`.
- `comm_metr_space_dense_eng.tex`, lines 347–349 and 351–471 (Theorem 19):
  `erratum_base_theorem_delta_zero_c_zero_Icc`,
  `erratum_base_theorem_delta_zero_c_zero_simplexTwo`,
  `erratum_base_theorem_delta_zero_c_pos_simplexTwo`,
  `not_exists_generic_near_simplexTwo_delta_zero`,
  `erratum_threePointGeneric_c_zero`,
  `erratum_rigidSubdiv_c_zero`.
-/

public section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2302_12865

section MetricallyConvexErratum

/-- Counterexample to the metric-convexity equivalence in Subsection 2.3: the constant zero
function `f₀ ≡ 0` is non-decreasing, satisfies `f₀ 0 = 0`, and satisfies
`f₀ (b + c) ≤ f₀ b + f₀ c` for all `b, c > 0`, yet `f₀` is not metrically convex and
`fun x y ↦ f₀ (nndist x y)` fails to separate distinct points of `Simplex 2`. -/
theorem erratum_metricallyConvex_const_zero :
    let f₀ : ℝ≥0 → ℝ≥0 := fun _ ↦ 0
    Monotone f₀ ∧ f₀ 0 = 0 ∧
      (∀ b c : ℝ≥0, 0 < b → 0 < c → f₀ (b + c) ≤ f₀ b + f₀ c) ∧
      ¬ Metric.IsMetricallyConvex f₀ ∧
      ¬ (∀ x y : Simplex 2, f₀ (nndist x y) = 0 → x = y) := by
  intro f₀
  refine ⟨fun _ _ _ ↦ le_rfl, rfl, fun _ _ _ _ ↦ by simp [f₀], ?_, ?_⟩
  · intro hf
    exact hf.nonconst ⟨0, rfl⟩
  · intro hsep
    have h01 : (⟨0⟩ : Simplex 2) = ⟨1⟩ := hsep ⟨0⟩ ⟨1⟩ rfl
    exact absurd (congrArg Simplex.val h01) (by decide)

end MetricallyConvexErratum

section BaseTheoremErrata

private lemma exists_correspondence_edistortion_lt {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hdist : Metric.correspondenceEGHDist X Y ≤ B) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R : Set (X × Y), Metric.IsCorrespondence R ∧ Metric.edistortion R < 2 * B + η := by
  have h2B : 2 * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB
  have hle : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) ≤
      2 * B := by
    rw [Metric.correspondenceEGHDist_def] at hdist
    rw [mul_comm 2 B]
    exact (ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp hdist
  have hlt : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) <
      2 * B + η :=
    hle.trans_lt (ENNReal.lt_add_right h2B hη.ne')
  rw [iInf_lt_iff] at hlt
  obtain ⟨R, hR⟩ := hlt
  rw [iInf_lt_iff] at hR
  exact ⟨R, hR.1, hR.2⟩

private lemma abs_dist_sub_lt_of_edistortion_lt {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Set (X × Y)} {t : ℝ} (ht : 0 < t)
    (hR : Metric.edistortion R < ENNReal.ofReal t) {x₁ x₂ : X} {y₁ y₂ : Y}
    (h₁ : (x₁, y₁) ∈ R) (h₂ : (x₂, y₂) ∈ R) :
    |dist x₁ x₂ - dist y₁ y₂| < t := by
  have hed : ENNReal.ofReal |dist x₁ x₂ - dist y₁ y₂| < ENNReal.ofReal t := by
    rw [← Real.dist_eq, ← edist_dist]
    exact (Metric.edist_dist_le_edistortion h₁ h₂).trans_lt hR
  exact (ENNReal.ofReal_lt_ofReal_iff ht).mp hed

/-- Counterexample to the quantitative approximation theorem at `δ = 0, c = 0` on `[0, 1]`: no
generic metric space lies at Gromov–Hausdorff distance `0` from `Set.Icc (0 : ℝ) 1`. -/
theorem erratum_base_theorem_delta_zero_c_zero_Icc :
    ¬ ∃ (U : Type u) (_ : MetricSpace U) (_ : Nonempty U),
      Metric.IsGeneric U ∧ Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) 1) U ≤ 0 := by
  rintro ⟨U, _, _, ⟨hs, _, _⟩, hdist⟩
  let s : ℝ≥0∞ := min (Metric.sepRadius U) 1
  have hs_pos : 0 < s := lt_min hs zero_lt_one
  have hs_top : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let r : ℝ≥0 := s.toNNReal
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hs_pos.ne' hs_top
  have hr_coe_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
  have hr_le_sep : (r : ℝ≥0∞) ≤ Metric.sepRadius U := by
    rw [ENNReal.coe_toNNReal hs_top]
    exact min_le_left _ _
  have hr_le_one : (r : ℝ) ≤ 1 := by
    have h1 : (r : ℝ≥0∞) ≤ 1 := by
      rw [ENNReal.coe_toNNReal hs_top]
      exact min_le_right _ _
    exact_mod_cast h1
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨(r : ℝ) / 2, ⟨by positivity, by linarith⟩⟩
  obtain ⟨R, hR, hed⟩ := exists_correspondence_edistortion_lt ENNReal.zero_ne_top hdist
    (η := ENNReal.ofReal ((r : ℝ) / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  rw [mul_zero, zero_add] at hed
  obtain ⟨u₀, hu₀⟩ := hR.1 x₀
  obtain ⟨u₁, hu₁⟩ := hR.1 x₁
  have habs := abs_dist_sub_lt_of_edistortion_lt (by positivity : (0 : ℝ) < (r : ℝ) / 4)
    hed hu₀ hu₁
  have hdx : dist x₀ x₁ = (r : ℝ) / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [hdx] at habs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp habs
  have hne : u₀ ≠ u₁ := by
    intro heq
    subst heq
    rw [dist_self] at hhigh
    linarith
  have hed_lt : edist u₀ u₁ < (r : ℝ≥0∞) := by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_coe_pos).mpr (by linarith)
  exact not_lt_of_ge ((Metric.sepRadius_le_edist hne).trans' le_rfl |>.trans' le_rfl)
    (hed_lt.trans_le hr_le_sep)

/-- Counterexample to the quantitative approximation theorem at `δ = 0, c = 0` on `Simplex 2`: no
generic metric space lies at Gromov–Hausdorff distance `0` from `Simplex 2`. -/
theorem erratum_base_theorem_delta_zero_c_zero_simplexTwo :
    ¬ ∃ (U : Type u) (_ : MetricSpace U) (_ : Nonempty U),
      Metric.IsGeneric U ∧ Metric.correspondenceEGHDist (Simplex 2) U ≤ 0 := by
  rintro ⟨U, _, _, ⟨hs, _, he⟩, hdist⟩
  let s : ℝ≥0∞ := min (Metric.sepRadius U) (1 / 2)
  have hs_pos : 0 < s := lt_min hs (by norm_num)
  have hs_top : s ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) (min_le_right _ _)
  let r : ℝ≥0 := s.toNNReal
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hs_pos.ne' hs_top
  have hr_coe_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr_pos
  have hr_le_sep : (r : ℝ≥0∞) ≤ Metric.sepRadius U := by
    rw [ENNReal.coe_toNNReal hs_top]
    exact min_le_left _ _
  have hr_le_half : (r : ℝ) ≤ 1 / 2 := by
    have h1 : (r : ℝ≥0∞) ≤ 1 / 2 := by
      rw [ENNReal.coe_toNNReal hs_top]
      exact min_le_right _ _
    have h1' : (r : ℝ≥0∞) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      simpa using h1
    exact_mod_cast ENNReal.coe_le_coe.mp h1'
  obtain ⟨R, hR, hed⟩ := exists_correspondence_edistortion_lt ENNReal.zero_ne_top hdist
    (η := ENNReal.ofReal (r : ℝ)) (ENNReal.ofReal_pos.mpr hr_coe_pos)
  rw [mul_zero, zero_add] at hed
  obtain ⟨u₀, hu₀⟩ := hR.1 ⟨0⟩
  obtain ⟨u₁, hu₁⟩ := hR.1 ⟨1⟩
  have hu_ne : u₀ ≠ u₁ := by
    intro heq
    subst heq
    have habs := abs_dist_sub_lt_of_edistortion_lt hr_coe_pos hed hu₀ hu₁
    have h01 : dist (⟨0⟩ : Simplex 2) ⟨1⟩ = 1 :=
      dist_simplex_of_ne (fun h ↦ absurd (congrArg Simplex.val h) (by decide))
    rw [h01, dist_self, sub_zero, abs_one] at habs
    linarith
  have hcard : ∀ u : U, u = u₀ ∨ u = u₁ := by
    intro u
    obtain ⟨⟨i⟩, hui⟩ := hR.2 u
    fin_cases i
    · left
      by_contra hne
      have habs := abs_dist_sub_lt_of_edistortion_lt hr_coe_pos hed hu₀ hui
      simp only [Fin.zero_eta, Fin.isValue] at habs
      rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
      have hlt : edist u₀ u < Metric.sepRadius U := by
        rw [edist_dist]
        exact ((ENNReal.ofReal_lt_ofReal_iff hr_coe_pos).mpr habs).trans_le
          (by rw [ENNReal.ofReal_coe_nnreal]; exact hr_le_sep)
      exact not_lt_of_ge (Metric.sepRadius_le_edist (Ne.symm hne)) hlt
    · right
      by_contra hne
      have habs := abs_dist_sub_lt_of_edistortion_lt hr_coe_pos hed hu₁ hui
      simp only [Fin.mk_one, Fin.isValue] at habs
      rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
      have hlt : edist u₁ u < Metric.sepRadius U := by
        rw [edist_dist]
        exact ((ENNReal.ofReal_lt_ofReal_iff hr_coe_pos).mpr habs).trans_le
          (by rw [ENNReal.ofReal_coe_nnreal]; exact hr_le_sep)
      exact not_lt_of_ge (Metric.sepRadius_le_edist (Ne.symm hne)) hlt
  have htwo : ∀ x y z : U, x = y ∨ y = z ∨ x = z := by
    intro x y z
    rcases hcard x with rfl | rfl <;> rcases hcard y with rfl | rfl <;>
      rcases hcard z with rfl | rfl <;> simp
  have htd : Metric.triangleDefect U = ⊤ := Metric.triangleDefect_of_card_le_two htwo
  have haut : Metric.autDistortion U = 0 :=
    Metric.autDistortion_eq_zero_of_edist_le_triangleDefect hu_ne (htd ▸ le_top)
  exact he.ne' haut

private lemma simplexTwo_partition_props {U : Type u} [MetricSpace U]
    {R : Set (Simplex 2 × U)} (hR : Metric.IsCorrespondence R) {t : ℝ} (ht0 : 0 < t)
    (hed : Metric.edistortion R < ENNReal.ofReal t) :
    let U₀ : Set U := {u | (⟨0⟩, u) ∈ R}
    let U₁ : Set U := {u | (⟨1⟩, u) ∈ R}
    U₀.Nonempty ∧ U₁.Nonempty ∧ (∀ u : U, u ∈ U₀ ∨ u ∈ U₁) ∧
      (∀ u ∈ U₀, ∀ v ∈ U₀, dist u v < t) ∧
      (∀ u ∈ U₁, ∀ v ∈ U₁, dist u v < t) ∧
      (∀ u ∈ U₀, ∀ v ∈ U₁, 1 - t < dist u v) := by
  intro U₀ U₁
  have h01 : dist (⟨0⟩ : Simplex 2) ⟨1⟩ = 1 :=
    dist_simplex_of_ne (fun h ↦ absurd (congrArg Simplex.val h) (by decide))
  refine ⟨hR.1 ⟨0⟩, hR.1 ⟨1⟩, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨⟨i⟩, hi⟩ := hR.2 u
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · intro u hu v hv
    have habs := abs_dist_sub_lt_of_edistortion_lt ht0 hed hu hv
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
    exact habs
  · intro u hu v hv
    have habs := abs_dist_sub_lt_of_edistortion_lt ht0 hed hu hv
    rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at habs
    exact habs
  · intro u hu v hv
    have habs := abs_dist_sub_lt_of_edistortion_lt ht0 hed hu hv
    rw [h01] at habs
    linarith [(abs_lt.mp habs).2]

/-- Counterexample to the quantitative approximation theorem at `δ = 0, c = 1 / 8 > 0`: any
metric space `U` with `d_GH(Simplex 2, U) ≤ 1 / 8` and `t(U) ≥ 1 / 4` has `e(U) = 0`, hence is
not generic. -/
theorem erratum_base_theorem_delta_zero_c_pos_simplexTwo (U : Type u) [MetricSpace U]
    (hdist : Metric.correspondenceEGHDist (Simplex 2) U ≤ ((1 / 8 : ℝ≥0) : ℝ≥0∞))
    (htri : ENNReal.ofReal (2 * ((1 / 8 : ℝ≥0) : ℝ)) ≤ Metric.triangleDefect U) :
    Metric.autDistortion U = 0 ∧ ¬ Metric.IsGeneric U := by
  have hc_ne : ((1 / 8 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  obtain ⟨R₀, hR₀, hed₀⟩ := exists_correspondence_edistortion_lt hc_ne hdist
    (η := ENNReal.ofReal (1 / 8)) (ENNReal.ofReal_pos.mpr (by norm_num))
  have hed₀' : Metric.edistortion R₀ < ENNReal.ofReal (3 / 8) := by
    refine hed₀.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    norm_num
  obtain ⟨hU₀_ne, hU₁_ne, hcov, hU₀_diam, hU₁_diam, hcross⟩ :=
    simplexTwo_partition_props hR₀ (by norm_num : (0 : ℝ) < 3 / 8) hed₀'
  let U₀ : Set U := {u | (⟨0⟩, u) ∈ R₀}
  let U₁ : Set U := {u | (⟨1⟩, u) ∈ R₀}
  have hle_quarter : ∀ (S : Set U), (S = U₀ ∨ S = U₁) →
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1 / 4 := by
    intro S hS x hx y hy
    have hxy_lt : dist x y < 1 / 2 := by
      rcases hS with rfl | rfl
      · exact (hU₀_diam x hx y hy).trans (by norm_num)
      · exact (hU₁_diam x hx y hy).trans (by norm_num)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let η : ℝ := min ε (1 / 8)
    have hη_pos : 0 < η := lt_min hε (by norm_num)
    have hη_le : η ≤ ε := min_le_left _ _
    have hη_le_eighth : η ≤ 1 / 8 := min_le_right _ _
    obtain ⟨R, hR, hed⟩ := exists_correspondence_edistortion_lt hc_ne hdist
      (η := ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
    have hed' : Metric.edistortion R < ENNReal.ofReal (1 / 4 + η) := by
      refine hed.trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) hη_pos.le]
      congr 1
      norm_num
    obtain ⟨_, _, hcovR, hA₀_diam, hA₁_diam, hcrossR⟩ :=
      simplexTwo_partition_props hR (by positivity : 0 < 1 / 4 + η) hed'
    have hdx_lt : dist x y < 1 / 4 + η := by
      rcases hcovR x with hx0 | hx1 <;> rcases hcovR y with hy0 | hy1
      · exact hA₀_diam x hx0 y hy0
      · exfalso
        have hgt := hcrossR x hx0 y hy1
        linarith
      · exfalso
        have hgt := hcrossR y hy0 x hx1
        rw [dist_comm] at hgt
        linarith
      · exact hA₁_diam x hx1 y hy1
    linarith
  have haut : Metric.autDistortion U = 0 := by
    by_cases hpair₀ : ∃ x ∈ U₀, ∃ y ∈ U₀, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hpair₀
      have hle : edist x y ≤ Metric.triangleDefect U := by
        rw [edist_dist]
        refine (ENNReal.ofReal_le_ofReal (hle_quarter U₀ (Or.inl rfl) x hx y hy)).trans ?_
        refine le_trans (le_of_eq ?_) htri
        norm_num
      exact Metric.autDistortion_eq_zero_of_edist_le_triangleDefect hxy hle
    · by_cases hpair₁ : ∃ x ∈ U₁, ∃ y ∈ U₁, x ≠ y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hpair₁
        have hle : edist x y ≤ Metric.triangleDefect U := by
          rw [edist_dist]
          refine (ENNReal.ofReal_le_ofReal (hle_quarter U₁ (Or.inr rfl) x hx y hy)).trans ?_
          refine le_trans (le_of_eq ?_) htri
          norm_num
        exact Metric.autDistortion_eq_zero_of_edist_le_triangleDefect hxy hle
      · push Not at hpair₀ hpair₁
        obtain ⟨a, ha⟩ := hU₀_ne
        obtain ⟨b, hb⟩ := hU₁_ne
        have hab : a ≠ b := by
          intro heq
          subst heq
          have hgt := hcross a ha a hb
          rw [dist_self] at hgt
          linarith
        have hcard : ∀ u : U, u = a ∨ u = b := by
          intro u
          rcases hcov u with hu₀ | hu₁
          · exact Or.inl (hpair₀ u hu₀ a ha)
          · exact Or.inr (hpair₁ u hu₁ b hb)
        have htwo : ∀ x y z : U, x = y ∨ y = z ∨ x = z := by
          intro x y z
          rcases hcard x with rfl | rfl <;> rcases hcard y with rfl | rfl <;>
            rcases hcard z with rfl | rfl <;> simp
        have htd : Metric.triangleDefect U = ⊤ := Metric.triangleDefect_of_card_le_two htwo
        exact Metric.autDistortion_eq_zero_of_edist_le_triangleDefect hab (htd ▸ le_top)
  exact ⟨haut, fun ⟨_, _, he⟩ ↦ he.ne' haut⟩

/-- Combined negation of the quantitative approximation theorem at `X = Simplex 2`, `δ = 0`,
`c = 1 / 8`. -/
theorem not_exists_generic_near_simplexTwo_delta_zero :
    ¬ ∃ (U : Type u) (_ : MetricSpace U) (_ : Nonempty U),
      Metric.IsGeneric U ∧
      Metric.correspondenceEGHDist (Simplex 2) U ≤ (0 : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞) ∧
      ENNReal.ofReal ((0 : ℝ) / 3 + 2 * ((1 / 8 : ℝ≥0) : ℝ)) ≤ Metric.sepRadius U ∧
      ENNReal.ofReal (2 * ((1 / 8 : ℝ≥0) : ℝ)) ≤ Metric.triangleDefect U ∧
      ENNReal.ofReal ((0 : ℝ) / 3) ≤ Metric.autDistortion U := by
  rintro ⟨U, _, _, hgen, hdist, _, htri, _⟩
  rw [zero_add] at hdist
  exact (erratum_base_theorem_delta_zero_c_pos_simplexTwo U hdist htri).2 hgen

/-- Metric space structure on the unshifted three-point space `ThreePointGeneric δ 0` when `δ > 0`
(`c = 0`), with collinear pairwise distances `δ / 3`, `2δ / 3`, and `δ`. -/
@[instance_reducible]
noncomputable def metricSpaceThreePointGenericZero (δ : ℝ≥0) [NeZero δ] :
    MetricSpace (ThreePointGeneric δ 0) where
  dist x y := threePointDist δ 0 x.val y.val
  dist_self := by rintro ⟨i⟩; simp [threePointDist_def]
  dist_comm := by
    rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> simp [threePointDist_def]
  dist_triangle := by
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [threePointDist_def] <;> linarith
  eq_of_dist_eq_zero := by
    rintro ⟨i⟩ ⟨j⟩ h
    fin_cases i <;> fin_cases j <;> simp [threePointDist_def, NeZero.ne δ] at h ⊢

attribute [local instance] metricSpaceThreePointGenericZero in
/-- Necessity of `c > 0` in the one-point construction: when `δ > 0` and `c = 0`, the unshifted
three-point space `ThreePointGeneric δ 0` has collinear distances `δ / 3`, `2δ / 3`, and `δ`, so
its triangle defect vanishes and it is not generic. -/
theorem erratum_threePointGeneric_c_zero (δ : ℝ≥0) [NeZero δ] :
    @Metric.triangleDefect (ThreePointGeneric δ 0)
        (metricSpaceThreePointGenericZero δ).toPseudoMetricSpace = 0 ∧
      ¬ @Metric.IsGeneric (ThreePointGeneric δ 0)
        (metricSpaceThreePointGenericZero δ).toPseudoMetricSpace := by
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  have h01 : (⟨0⟩ : ThreePointGeneric δ 0) ≠ ⟨1⟩ :=
    fun h ↦ absurd (ThreePointGeneric.mk.inj h) (by decide)
  have h12 : (⟨1⟩ : ThreePointGeneric δ 0) ≠ ⟨2⟩ :=
    fun h ↦ absurd (ThreePointGeneric.mk.inj h) (by decide)
  have h02 : (⟨0⟩ : ThreePointGeneric δ 0) ≠ ⟨2⟩ :=
    fun h ↦ absurd (ThreePointGeneric.mk.inj h) (by decide)
  have htd_le : Metric.triangleDefect (ThreePointGeneric δ 0) ≤ 0 := by
    refine (Metric.triangleDefect_le h01 h12 h02).trans_eq ?_
    have hd01 : edist (⟨0⟩ : ThreePointGeneric δ 0) ⟨1⟩ = ENNReal.ofReal ((δ : ℝ) / 3) := by
      rw [edist_dist]
      change ENNReal.ofReal (threePointDist δ 0 0 1) = _
      simp [threePointDist_def]
    have hd12 : edist (⟨1⟩ : ThreePointGeneric δ 0) ⟨2⟩ = ENNReal.ofReal (2 * (δ : ℝ) / 3) := by
      rw [edist_dist]
      change ENNReal.ofReal (threePointDist δ 0 1 2) = _
      simp [threePointDist_def]
    have hd02 : edist (⟨0⟩ : ThreePointGeneric δ 0) ⟨2⟩ = ENNReal.ofReal (δ : ℝ) := by
      rw [edist_dist]
      change ENNReal.ofReal (threePointDist δ 0 0 2) = _
      simp [threePointDist_def]
    rw [hd01, hd12, hd02, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (δ : ℝ) / 3 + 2 * (δ : ℝ) / 3 = (δ : ℝ) := by ring
    rw [hsum, tsub_self]
  have htd : Metric.triangleDefect (ThreePointGeneric δ 0) = 0 := nonpos_iff_eq_zero.mp htd_le
  exact ⟨htd, fun ⟨_, ht, _⟩ ↦ ht.ne' htd⟩

/-- Necessity of `c > 0` in the nontrivial construction: for every nontrivial metric space `X` and
`ε > 0`, the unshifted subdivided ladder `RigidSubdiv X ε` has collinear triples
`(old u, new e, old v)` with `d(old u, new e) + d(new e, old v) = d(old u, old v)`, so its
triangle defect vanishes and it is not generic. -/
theorem erratum_rigidSubdiv_c_zero (X : Type u) [MetricSpace X] [Nonempty X] [Nontrivial X]
    (ε : ℝ≥0) [NeZero ε] :
    Metric.triangleDefect (RigidSubdiv X ε) = 0 ∧ ¬ Metric.IsGeneric (RigidSubdiv X ε) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let u₀ : Metric.MetricallyConvexSpace (Metric.ladder ε) X := ⟨x⟩
  let v₀ : Metric.MetricallyConvexSpace (Metric.ladder ε) X := ⟨y⟩
  have huv₀ : u₀ ≠ v₀ := fun h ↦ hxy (congrArg Metric.MetricallyConvexSpace.val h)
  let e : OffDiagPair (Metric.MetricallyConvexSpace (Metric.ladder ε) X) :=
    OffDiagPair.mk u₀ v₀ huv₀
  let u := RigidSubdiv.leftPt e
  let v := RigidSubdiv.rightPt e
  have huv : u ≠ v := leftZ'_ne_rightZ' e
  have h12 : RigidSubdiv.old u ≠ RigidSubdiv.new e := RigidSubdiv.old_ne_new u e
  have h23 : RigidSubdiv.new e ≠ RigidSubdiv.old v := (RigidSubdiv.old_ne_new v e).symm
  have h13 : RigidSubdiv.old u ≠ RigidSubdiv.old v := fun h ↦ huv (RigidSubdiv.old_injective h)
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (NeZero.pos ε)
  obtain ⟨k, hk, hdist_uv⟩ := exists_pos_nat_dist_ladder ε huv
  have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hd_ge : (ε : ℝ) ≤ dist u v := by
    rw [hdist_uv]
    nlinarith
  have htd_le : Metric.triangleDefect (RigidSubdiv X ε) ≤ 0 := by
    refine (Metric.triangleDefect_le h12 h23 h13).trans_eq ?_
    rw [edist_dist, edist_dist, edist_dist, dist_comm (RigidSubdiv.old u) (RigidSubdiv.new e),
      RigidSubdiv.dist_new_leftPt, RigidSubdiv.dist_new_rightPt, RigidSubdiv.dist_old_old,
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    have hsum : (dist u v - (ε : ℝ) / 4) + (ε : ℝ) / 4 = dist u v := sub_add_cancel _ _
    rw [hsum, tsub_self]
  have htd : Metric.triangleDefect (RigidSubdiv X ε) = 0 := nonpos_iff_eq_zero.mp htd_le
  exact ⟨htd, fun ⟨_, ht, _⟩ ↦ ht.ne' htd⟩

end BaseTheoremErrata

end Papers.arxiv_2302_12865
