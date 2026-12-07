module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braulio Mora, Alexander Von Moll, Isaac
   Weintraub, David W. Casbeer, and Animesh Chakravarthy, "Escape from an Orbiting Pursuer with a
   Nonzero Capture Radius", arXiv:2310.01203 (v1), https://arxiv.org/abs/2310.01203v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2310_01203.CaptureTypes
public import Papers.arxiv_2310_01203.WorstCaseCapture

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Evader Escape Reachability and Multi-Pursuer Team Analysis

Evader heading reachability sets, topological regularity, guaranteed viable escape arcs against any
single slower pursuer, multi-pursuer team reachability, consecutive versus evenly located
two-pursuer clockwise formations, horizontal-axis reflection symmetry for opposite-direction teams,
and shortest-arc favorable-direction selection for `arXiv:2310.01203v1`, proved in Lean with
standard axioms on `EuclideanSpace ℝ (Fin 2)`:

* **Single-pursuer capture and escape heading sets**: `captureHeadingSet` and `escapeHeadingSet`
  partitioning `ℝ`, `2π`-periodicity in `ψE` and `θP0`, speed-normalization invariance,
  monotonicity in `ρ`, openness of `escapeHeadingSet`, and closedness of `captureHeadingSet`.
* **Guaranteed viable escape arc against a single slower pursuer**: explicit escape aim angle
  `guaranteedEscapeAimAngle` and heading `guaranteedEscapeHeading` avoiding capture whenever
  `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP < vE`, and `a ^ 2 = 1`, yielding a nonempty open interval of
  viable escape headings, worst-case range escape criteria, and a single-pursuer benchmark.
* **Multi-pursuer team reachability and clockwise two-pursuer formations**: `teamCaptureHeadingSet`
  and `teamEscapeHeadingSet`, finite-team closedness/openness, consecutive (`twoPursuerCWAngles`)
  and symmetric (`evenSymmetricAngles`) clockwise two-pursuer teams strictly extending
  single-pursuer capture while preserving open escape intervals for closely spaced pursuers.
* **Horizontal-axis reflection symmetry and opposite-direction teams**: exact reflection invariance
  `capturesBeforeEscape_neg_evaderAxisInit_iff` and induced symmetry for `oppositeDirs` on
  `evenSymmetricAngles`.
* **Shortest-arc favorable-direction selection**: `signedAngularDiff`, `favorableDir`,
  `favorableCaptureHeadingSet`, and `favorableEscapeHeadingSet`, proving shortest-arc optimality,
  equivalence with optimal direction choice when `4 * vP ≤ π * vE` and
  `π / 2 ≤ |signedAngularDiff|`, terminal exit-window capture criteria, horizontal-axis symmetry,
  and strict capture-set enlargement over fixed-direction teams.

## Main declarations

* `Papers.arxiv_2310_01203.captureHeadingSet`, `Papers.arxiv_2310_01203.escapeHeadingSet`,
  `Papers.arxiv_2310_01203.isClosed_captureHeadingSet`,
  `Papers.arxiv_2310_01203.isOpen_escapeHeadingSet`.
* `Papers.arxiv_2310_01203.guaranteedEscapeAimAngle`,
  `Papers.arxiv_2310_01203.guaranteedEscapeHeading`,
  `Papers.arxiv_2310_01203.exitPoint_guaranteedEscapeHeading`,
  `Papers.arxiv_2310_01203.guaranteedEscapeHeading_mem_escapeHeadingSet`,
  `Papers.arxiv_2310_01203.exists_open_interval_subset_escapeHeadingSet`,
  `Papers.arxiv_2310_01203.mem_escapeHeadingSet_of_range_gt_worstCaseRange`,
  `Papers.arxiv_2310_01203.benchmark_single_pursuer_reachability`.
* `Papers.arxiv_2310_01203.teamCaptureHeadingSet`,
  `Papers.arxiv_2310_01203.teamEscapeHeadingSet`,
  `Papers.arxiv_2310_01203.isClosed_teamCaptureHeadingSet`,
  `Papers.arxiv_2310_01203.isOpen_teamEscapeHeadingSet`,
  `Papers.arxiv_2310_01203.cwDirs`, `Papers.arxiv_2310_01203.twoPursuerCWAngles`,
  `Papers.arxiv_2310_01203.evenSymmetricAngles`,
  `Papers.arxiv_2310_01203.exists_open_interval_teamEscape_consecutive`,
  `Papers.arxiv_2310_01203.exists_strict_superset_twoPursuer_cw`,
  `Papers.arxiv_2310_01203.exists_strict_superset_twoPursuer_cw_even`.
* `Papers.arxiv_2310_01203.capturesBeforeEscape_neg_evaderAxisInit_iff`,
  `Papers.arxiv_2310_01203.oppositeDirs`,
  `Papers.arxiv_2310_01203.neg_mem_teamCaptureHeadingSet_evenOpposite_iff`,
  `Papers.arxiv_2310_01203.neg_mem_teamEscapeHeadingSet_evenOpposite_iff`.
* `Papers.arxiv_2310_01203.signedAngularDiff`, `Papers.arxiv_2310_01203.favorableDir`,
  `Papers.arxiv_2310_01203.neg_favorableDir_mul_signedAngularDiff`,
  `Papers.arxiv_2310_01203.favorableCaptureHeadingSet`,
  `Papers.arxiv_2310_01203.favorableEscapeHeadingSet`,
  `Papers.arxiv_2310_01203.capturesBeforeEscape_favorableDir_iff_exists_dir_of_pi_div_two_le`,
  `Papers.arxiv_2310_01203.mem_captureHeadingSet_of_abs_sub_pcRange_le`,
  `Papers.arxiv_2310_01203.neg_mem_favorableCaptureHeadingSet_even_iff`,
  `Papers.arxiv_2310_01203.exists_heading_favorable_strict_gain`.

## Source correspondence

* `ContainmentRingMoraACC24.tex`:
  - Section I (line 104) and Section VI (line 464):
    `guaranteedEscapeAimAngle`, `guaranteedEscapeHeading`,
    `guaranteedEscapeHeading_mem_escapeHeadingSet`, `exists_open_interval_subset_escapeHeadingSet`,
    `captureHeadingSet_subset_teamCaptureHeadingSet`, `exists_strict_superset_single_to_twoPursuer`.
  - Section V (lines 435–441):
    `captureHeadingSet`, `escapeHeadingSet`, `isClosed_captureHeadingSet`,
    `isOpen_escapeHeadingSet`, `mem_escapeHeadingSet_of_range_gt_worstCaseRange`,
    `benchmark_single_pursuer_reachability`.
  - Section V (lines 443–449):
    `teamCaptureHeadingSet`, `teamEscapeHeadingSet`, `cwDirs`, `twoPursuerCWAngles`,
    `evenSymmetricAngles`, `twoPursuer_teamCapture_eq_union`, `twoPursuer_teamEscape_eq_inter`,
    `exists_open_interval_teamEscape_consecutive`, `exists_strict_superset_twoPursuer_cw`,
    `exists_strict_superset_twoPursuer_cw_even`.
  - Section V (lines 451–458):
    `capturesBeforeEscape_neg_evaderAxisInit_iff`,
    `oppositeDirs`, `neg_mem_teamCaptureHeadingSet_evenOpposite_iff`,
    `neg_mem_teamEscapeHeadingSet_evenOpposite_iff`, `signedAngularDiff`, `favorableDir`,
    `favorableCaptureHeadingSet`, `favorableEscapeHeadingSet`,
    `capturesBeforeEscape_favorableDir_iff_exists_dir_of_pi_div_two_le`,
    `neg_mem_favorableCaptureHeadingSet_even_iff`, `exists_heading_favorable_strict_gain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01203

open Filter Metric Set
open scoped EuclideanGeometry InnerProductSpace Real Topology

/-! ### Private Planar, Trigonometric, and Polar Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]; simp; ring

private lemma abs_coord_le_losDist (pP pE : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |pE i - pP i| ≤ losDist pP pE := by
  rw [losDist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  fin_cases i <;> dsimp <;>
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (pE 0 - pP 0), sq_nonneg (pE 1 - pP 1)])

private lemma continuous_unitDir : Continuous EuclideanGeometry.unitDir := by
  rw [show EuclideanGeometry.unitDir =
    (fun q : ℝ × ℝ ↦ EuclideanGeometry.planarPoint q.1 q.2) ∘
      fun θ : ℝ ↦ (Real.cos θ, Real.sin θ) from funext EuclideanGeometry.unitDir_def]
  exact EuclideanGeometry.continuous_planarPoint.comp
    (Real.continuous_cos.prodMk Real.continuous_sin)

private lemma pi_gt_three_and_lt_sixteen_fifths : (3 : ℝ) < Real.pi ∧ Real.pi < 16 / 5 := by
  have hgt : (3 : ℝ) < Real.pi := by
    have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.sin_pi_div_six] at h; linarith
  refine ⟨hgt, ?_⟩
  have hcube : (1 / 2 : ℝ) < Real.sin (8 / 15) := by
    linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 8 / 15 by norm_num)]
  rw [← Real.sin_pi_div_six] at hcube
  by_contra hge; push Not at hge
  linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
    (show (8 / 15 : ℝ) ≤ Real.pi / 6 by linarith)]

private lemma cos_neg_of_mem_Ioo {ω : ℝ} (hlo : Real.pi / 2 < ω) (hhi : ω < 3 * Real.pi / 2) :
    Real.cos ω < 0 := by
  have hpos : 0 < Real.cos (ω - Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have heq : Real.cos ω = -Real.cos (ω - Real.pi) := by
    conv_lhs => rw [show ω = (ω - Real.pi) + Real.pi by ring, Real.cos_add_pi]
  linarith

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq (x / 2)
  linarith [Real.sin_sq_le_sq (x := x / 2)]

private lemma arctan2_neg_left {y x : ℝ} (h : y ≠ 0 ∨ 0 ≤ x) :
    Real.arctan2 (-y) x = -Real.arctan2 y x := by
  by_cases hzero : x = 0 ∧ y = 0
  · simp [hzero.1, hzero.2]
  · have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle; push Not at hle
      exact hzero ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
    set r := Real.sqrt (x ^ 2 + y ^ 2); set θ := Real.arctan2 y x
    have hθ_ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc y x
    have hθ_ne_pi : θ ≠ Real.pi := fun hpi ↦ by
      rcases Real.arctan2_eq_pi_iff.mp hpi with ⟨hx_neg, hy0⟩
      rcases h with hy_ne | hx_nn
      · exact hy_ne hy0
      · linarith
    have hneg_ioc : -θ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [lt_of_le_of_ne hθ_ioc.2 hθ_ne_pi], by linarith [hθ_ioc.1]⟩
    have hx_eq : x = r * Real.cos (-θ) := by
      rw [Real.cos_neg]; exact (Real.norm_mul_cos_arctan2 y x).symm
    have hy_eq : -y = r * Real.sin (-θ) := by
      rw [Real.sin_neg, mul_neg, neg_inj]; exact (Real.norm_mul_sin_arctan2 y x).symm
    rw [hx_eq, hy_eq, Real.arctan2_mul_sin_cos hr_pos hneg_ioc]

private lemma pursuerPos_eq_of_unitDir_eq {R vP a θ₁ θ₂ t : ℝ}
    (h : EuclideanGeometry.unitDir θ₁ = EuclideanGeometry.unitDir θ₂) :
    pursuerPos R vP a θ₁ t = pursuerPos R vP a θ₂ t := by
  rw [pursuerPos_def, pursuerPos_def, pursuerAngle_def, pursuerAngle_def,
    add_comm θ₁, add_comm θ₂, EuclideanGeometry.unitDir_add, EuclideanGeometry.unitDir_add, h]

private lemma capturesBeforeEscape_congr_init {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θ₁ θ₂ : ℝ}
    (h : EuclideanGeometry.unitDir θ₁ = EuclideanGeometry.unitDir θ₂) :
    CapturesBeforeEscape pE0 R ρ vP vE a ψE θ₁ ↔
      CapturesBeforeEscape pE0 R ρ vP vE a ψE θ₂ := by
  simp only [capturesBeforeEscape_iff, capturesAt_iff, pursuerPos_eq_of_unitDir_eq h]

private lemma not_capturesBeforeEscape_of_inner_nonpos {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (hnp : ∀ t ∈ Set.Icc 0 (exitTime pE0 R vE ψE),
      ⟪exitPoint pE0 R ψE, pursuerPos R vP a θP0 t⟫_ℝ ≤ 0) :
    ¬ CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 := by
  have hR : 0 < R := by linarith [norm_nonneg pE0]
  rw [capturesBeforeEscape_iff]; rintro ⟨t, ht_cap⟩; rw [capturesAt_iff] at ht_cap
  linarith [inner_exitPoint_pos_of_capture h_init hρ hvE ht_cap.1
    (pursuerPos_mem_containmentRing hR.le vP a θP0 t) ht_cap.2, hnp t ht_cap.1]

private lemma chord_sin_half_le_iff {R ρ φ : ℝ} (hR : 0 < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R)
    (hφ : |φ| ≤ Real.pi) :
    2 * R * |Real.sin (φ / 2)| ≤ ρ ↔ |φ| ≤ excOffsetAngle R ρ := by
  have h2R : 0 < 2 * R := by positivity
  have habs_two : |(2 : ℝ)| = 2 := by norm_num
  have hhalf_pi : |φ / 2| ≤ Real.pi := by rw [abs_div, habs_two]; linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hhalf_pi, abs_div, habs_two]
  have hexc0 : 0 ≤ excOffsetAngle R ρ := by
    rw [excOffsetAngle_def]; exact chordOffsetAngle_nonneg hR hρ0 hρ2
  have hexc_pi : excOffsetAngle R ρ ≤ Real.pi := by
    rw [excOffsetAngle_def]; exact chordOffsetAngle_le_pi hR hρ0 hρ2
  have hsin_exc : 2 * R * Real.sin (excOffsetAngle R ρ / 2) = ρ := by
    rw [excOffsetAngle_def, chordOffsetAngle_def, show 2 * Real.arcsin (ρ / (2 * R)) / 2 =
      Real.arcsin (ρ / (2 * R)) by ring,
      Real.sin_arcsin (by linarith [div_nonneg hρ0 h2R.le]) ((div_le_one h2R).mpr hρ2)]
    field_simp [hR.ne']
  constructor
  · intro hle; rw [← hsin_exc] at hle
    have hsin_le := le_of_mul_le_mul_left hle h2R
    by_contra hgt; push Not at hgt
    linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (div_lt_div_of_pos_right hgt zero_lt_two)]
  · intro hle; rw [← hsin_exc]
    exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg φ, Real.pi_pos]) (by linarith)
      (div_le_div_of_nonneg_right hle zero_lt_two.le)) h2R.le

/-! ### Section 1: Single-Pursuer Capture and Escape Heading Regions -/

/-- Set of constant evader headings $\psi_E \in \mathbb{R}$ for which an orbiting pursuer starting
at angle `θP0` in direction `a` captures the evader before it exits `containmentRegion R`. -/
def captureHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a θP0 : ℝ) : Set ℝ :=
  {ψE : ℝ | CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0}
/-- Definitional unfolding of `captureHeadingSet`. -/
theorem captureHeadingSet_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a θP0 : ℝ) :
    captureHeadingSet pE0 R ρ vP vE a θP0 =
      {ψE : ℝ | CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0} := by rw [captureHeadingSet]
/-- Membership characterization for `captureHeadingSet`. -/
@[simp, grind =] theorem mem_captureHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 ψE : ℝ} :
    ψE ∈ captureHeadingSet pE0 R ρ vP vE a θP0 ↔
      CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 := by rw [captureHeadingSet_def]; rfl

/-- Set of viable constant evader escape headings $\psi_E \in \mathbb{R}$ against an orbiting
pursuer starting at angle `θP0` in direction `a`. -/
def escapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a θP0 : ℝ) : Set ℝ :=
  {ψE : ℝ | ¬ CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0}
/-- Definitional unfolding of `escapeHeadingSet`. -/
theorem escapeHeadingSet_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a θP0 : ℝ) :
    escapeHeadingSet pE0 R ρ vP vE a θP0 =
      {ψE : ℝ | ¬ CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0} := by rw [escapeHeadingSet]
/-- Membership characterization for `escapeHeadingSet`. -/
@[simp, grind =] theorem mem_escapeHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 ψE : ℝ} :
    ψE ∈ escapeHeadingSet pE0 R ρ vP vE a θP0 ↔
      ¬ CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 := by rw [escapeHeadingSet_def]; rfl

/-- `escapeHeadingSet` is the exact set-theoretic complement of `captureHeadingSet`. -/
theorem escapeHeadingSet_eq_compl (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a θP0 : ℝ) :
    escapeHeadingSet pE0 R ρ vP vE a θP0 = (captureHeadingSet pE0 R ρ vP vE a θP0)ᶜ := by
  rw [escapeHeadingSet_def, captureHeadingSet_def]; rfl
/-- `captureHeadingSet` is the exact set-theoretic complement of `escapeHeadingSet`. -/
theorem captureHeadingSet_eq_compl (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE a θP0 : ℝ) :
    captureHeadingSet pE0 R ρ vP vE a θP0 = (escapeHeadingSet pE0 R ρ vP vE a θP0)ᶜ := by
  ext ψE; simp
/-- Disjointness of `captureHeadingSet` and `escapeHeadingSet`. -/
theorem disjoint_captureHeadingSet_escapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a θP0 : ℝ) :
    Disjoint (captureHeadingSet pE0 R ρ vP vE a θP0) (escapeHeadingSet pE0 R ρ vP vE a θP0) :=
  disjoint_compl_right
/-- `captureHeadingSet` and `escapeHeadingSet` cover all headings `ℝ`. -/
theorem captureHeadingSet_union_escapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a θP0 : ℝ) :
    captureHeadingSet pE0 R ρ vP vE a θP0 ∪ escapeHeadingSet pE0 R ρ vP vE a θP0 = Set.univ :=
  Set.union_compl_self _

private lemma exitTime_add_two_pi (pE0 : EuclideanSpace ℝ (Fin 2)) (R vE ψE : ℝ) :
    exitTime pE0 R vE (ψE + 2 * Real.pi) = exitTime pE0 R vE ψE := by
  rw [exitTime_def, exitTime_def, exitDist_def, exitDist_def, EuclideanGeometry.unitDir_add_two_pi]
/-- `2 * π`-periodicity of `captureHeadingSet` with respect to the evader heading `ψE`. -/
@[grind =] theorem add_two_pi_mem_captureHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 ψE : ℝ} :
    ψE + 2 * Real.pi ∈ captureHeadingSet pE0 R ρ vP vE a θP0 ↔
      ψE ∈ captureHeadingSet pE0 R ρ vP vE a θP0 := by
  simp only [mem_captureHeadingSet_iff, capturesBeforeEscape_iff, capturesAt_iff,
    exitTime_add_two_pi, evaderPos_periodic_heading]
/-- `2 * π`-periodicity of `escapeHeadingSet` with respect to the evader heading `ψE`. -/
@[grind =] theorem add_two_pi_mem_escapeHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 ψE : ℝ} :
    ψE + 2 * Real.pi ∈ escapeHeadingSet pE0 R ρ vP vE a θP0 ↔
      ψE ∈ escapeHeadingSet pE0 R ρ vP vE a θP0 := by
  simp only [mem_escapeHeadingSet_iff, ← mem_captureHeadingSet_iff,
    add_two_pi_mem_captureHeadingSet_iff]
/-- `2 * π`-periodicity of `captureHeadingSet` in the initial pursuer angle `θP0`. -/
theorem captureHeadingSet_add_two_pi_init (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a θP0 : ℝ) :
    captureHeadingSet pE0 R ρ vP vE a (θP0 + 2 * Real.pi) =
      captureHeadingSet pE0 R ρ vP vE a θP0 := by
  ext ψE; simp only [mem_captureHeadingSet_iff, capturesBeforeEscape_iff, capturesAt_iff,
    pursuerPos_periodic_angle]
/-- `2 * π`-periodicity of `escapeHeadingSet` in the initial pursuer angle `θP0`. -/
theorem escapeHeadingSet_add_two_pi_init (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a θP0 : ℝ) :
    escapeHeadingSet pE0 R ρ vP vE a (θP0 + 2 * Real.pi) =
      escapeHeadingSet pE0 R ρ vP vE a θP0 := by
  rw [escapeHeadingSet_eq_compl, escapeHeadingSet_eq_compl, captureHeadingSet_add_two_pi_init]

/-- Speed-normalization invariance of `captureHeadingSet` when `R ≠ 0` and `0 < vE`. -/
theorem captureHeadingSet_normalized {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a θP0 : ℝ}
    (hR : R ≠ 0) (hvE : 0 < vE) :
    captureHeadingSet pE0 R ρ vP vE a θP0 =
      captureHeadingSet pE0 R ρ (speedRatio vP vE) 1 a θP0 := by
  ext ψE; exact capturesBeforeEscape_iff_normalized hR hvE
/-- Speed-normalization invariance of `escapeHeadingSet` when `R ≠ 0` and `0 < vE`. -/
theorem escapeHeadingSet_normalized {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a θP0 : ℝ}
    (hR : R ≠ 0) (hvE : 0 < vE) :
    escapeHeadingSet pE0 R ρ vP vE a θP0 =
      escapeHeadingSet pE0 R ρ (speedRatio vP vE) 1 a θP0 := by
  rw [escapeHeadingSet_eq_compl, escapeHeadingSet_eq_compl, captureHeadingSet_normalized hR hvE]
/-- Monotonicity of `captureHeadingSet` in the capture radius `ρ`. -/
theorem captureHeadingSet_mono_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ₁ ρ₂ vP vE a θP0 : ℝ}
    (hρ : ρ₁ ≤ ρ₂) :
    captureHeadingSet pE0 R ρ₁ vP vE a θP0 ⊆ captureHeadingSet pE0 R ρ₂ vP vE a θP0 := by
  intro _ h; rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff] at h ⊢
  obtain ⟨t, ht⟩ := h; rw [capturesAt_iff] at ht
  exact ⟨t, by rw [capturesAt_iff]; exact ⟨ht.1, ht.2.trans hρ⟩⟩
/-- Antitonicity of `escapeHeadingSet` in the capture radius `ρ`. -/
theorem escapeHeadingSet_anti_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ₁ ρ₂ vP vE a θP0 : ℝ}
    (hρ : ρ₁ ≤ ρ₂) :
    escapeHeadingSet pE0 R ρ₂ vP vE a θP0 ⊆ escapeHeadingSet pE0 R ρ₁ vP vE a θP0 :=
  Set.compl_subset_compl.mpr (captureHeadingSet_mono_rho hρ)

private lemma mem_escapeHeadingSet_iff_rescaled {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 ψE : ℝ} (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    ψE ∈ escapeHeadingSet pE0 R ρ vP vE a θP0 ↔
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ρ < losDist (pursuerPos R vP a θP0 (τ * exitTime pE0 R vE ψE))
          (evaderPos pE0 vE ψE (τ * exitTime pE0 R vE ψE)) := by
  have hT : 0 < exitTime pE0 R vE ψE := exitTime_pos hp hvE ψE
  rw [mem_escapeHeadingSet_iff, capturesBeforeEscape_iff]; push Not
  constructor
  · intro h τ hτ
    have hnot := h (τ * exitTime pE0 R vE ψE); rw [capturesAt_iff] at hnot; push Not at hnot
    exact hnot ⟨mul_nonneg hτ.1 hT.le, mul_le_of_le_one_left hT.le hτ.2⟩
  · intro h t; rw [capturesAt_iff]; push Not; intro ht
    have hlt := h (t / exitTime pE0 R vE ψE) ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
    rwa [div_mul_cancel₀ t hT.ne'] at hlt

/-- **Openness of the viable escape heading set**: for `‖pE0‖ < R` and `0 < vE`,
`escapeHeadingSet pE0 R ρ vP vE a θP0` is an open subset of `ℝ`. -/
theorem isOpen_escapeHeadingSet {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a θP0 : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    IsOpen (escapeHeadingSet pE0 R ρ vP vE a θP0) := by
  let F : ℝ × ℝ → ℝ := fun q ↦
    losDist (pursuerPos R vP a θP0 (q.2 * exitTime pE0 R vE q.1))
      (evaderPos pE0 vE q.1 (q.2 * exitTime pE0 R vE q.1))
  have htime_cont : Continuous (fun q : ℝ × ℝ ↦ q.2 * exitTime pE0 R vE q.1) :=
    continuous_snd.mul ((continuous_exitTime hp hvE).comp continuous_fst)
  have hP_cont : Continuous (fun q : ℝ × ℝ ↦
      pursuerPos R vP a θP0 (q.2 * exitTime pE0 R vE q.1)) := by
    rw [show (fun q : ℝ × ℝ ↦ pursuerPos R vP a θP0 (q.2 * exitTime pE0 R vE q.1)) =
      fun q : ℝ × ℝ ↦ R • EuclideanGeometry.unitDir
        (θP0 + a * (vP / R) * (q.2 * exitTime pE0 R vE q.1))
      from funext fun _ ↦ by rw [pursuerPos_def, pursuerAngle_def]]
    exact (continuous_unitDir.comp
      (continuous_const.add (continuous_const.mul htime_cont))).const_smul R
  have hE_cont : Continuous (fun q : ℝ × ℝ ↦
      evaderPos pE0 vE q.1 (q.2 * exitTime pE0 R vE q.1)) := by
    rw [show (fun q : ℝ × ℝ ↦ evaderPos pE0 vE q.1 (q.2 * exitTime pE0 R vE q.1)) =
      fun q : ℝ × ℝ ↦ pE0 + (vE * (q.2 * exitTime pE0 R vE q.1)) • EuclideanGeometry.unitDir q.1
      from funext fun _ ↦ evaderPos_def _ _ _ _]
    exact continuous_const.add
      ((continuous_const.mul htime_cont).smul (continuous_unitDir.comp continuous_fst))
  have hF_cont : Continuous F := by
    rw [show F = fun q : ℝ × ℝ ↦ dist (evaderPos pE0 vE q.1 (q.2 * exitTime pE0 R vE q.1))
      (pursuerPos R vP a θP0 (q.2 * exitTime pE0 R vE q.1)) from funext fun _ ↦ losDist_def _ _]
    exact hE_cont.dist hP_cont
  rw [Metric.isOpen_iff]; intro ψ₀ hψ₀
  have hall := (mem_escapeHeadingSet_iff_rescaled hp hvE).mp hψ₀
  obtain ⟨τ₀, hτ₀_mem, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Set.Icc (ψ₀ - 1) (ψ₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) hF_cont.continuousOn)
    ((F (ψ₀, τ₀) - ρ) / 2) (half_pos (sub_pos.mpr (hall τ₀ hτ₀_mem)))
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun ψ hψ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hψ
  have habs1 : |ψ - ψ₀| < 1 := hψ.trans_le (min_le_left 1 δ₁)
  have habsδ : |ψ - ψ₀| < δ₁ := hψ.trans_le (min_le_right 1 δ₁)
  rw [mem_escapeHeadingSet_iff_rescaled hp hvE]; intro τ hτ
  have hψ_mem : ψ ∈ Set.Icc (ψ₀ - 1) (ψ₀ + 1) :=
    ⟨by linarith [(abs_lt.mp habs1).1], by linarith [(abs_lt.mp habs1).2]⟩
  have hdist_prod : dist (ψ, τ) (ψ₀, τ) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact habsδ
  have hclose := hδ₁ (ψ, τ) ⟨hψ_mem, hτ⟩ (ψ₀, τ) ⟨⟨by linarith, by linarith⟩, hτ⟩ hdist_prod
  rw [Real.dist_eq] at hclose; change ρ < F (ψ, τ)
  linarith [(abs_lt.mp hclose).1, show F (ψ₀, τ₀) ≤ F (ψ₀, τ) from hmin hτ,
    show ρ < F (ψ₀, τ₀) from hall τ₀ hτ₀_mem]

/-- **Closedness of the capture heading set**: for `‖pE0‖ < R` and `0 < vE`,
`captureHeadingSet pE0 R ρ vP vE a θP0` is a closed subset of `ℝ`. -/
theorem isClosed_captureHeadingSet {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a θP0 : ℝ}
    (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    IsClosed (captureHeadingSet pE0 R ρ vP vE a θP0) := by
  rw [captureHeadingSet_eq_compl]; exact (isOpen_escapeHeadingSet hp hvE).isClosed_compl

/-! ### Section 2: Guaranteed Viable Escape Arc and Single-Pursuer Reachability -/

/-- Explicit boundary aim angle $\theta_F = \theta_{P0} - a (\pi - 1)$ shifted `π - 1` radians
against the pursuer's orbit direction from `θP0`. -/
noncomputable def guaranteedEscapeAimAngle (a θP0 : ℝ) : ℝ := θP0 - a * (Real.pi - 1)

/-- Definitional unfolding of `guaranteedEscapeAimAngle`. -/
theorem guaranteedEscapeAimAngle_def (a θP0 : ℝ) :
    guaranteedEscapeAimAngle a θP0 = θP0 - a * (Real.pi - 1) := by rw [guaranteedEscapeAimAngle]

/-- Explicit constant evader heading pointing from `pE0` directly toward
`R • unitDir (guaranteedEscapeAimAngle a θP0)` on `containmentRing R`. -/
noncomputable def guaranteedEscapeHeading (pE0 : EuclideanSpace ℝ (Fin 2)) (R a θP0 : ℝ) : ℝ :=
  Real.arctan2 (R * Real.sin (guaranteedEscapeAimAngle a θP0) - pE0 1)
    (R * Real.cos (guaranteedEscapeAimAngle a θP0) - pE0 0)

/-- Definitional unfolding of `guaranteedEscapeHeading`. -/
theorem guaranteedEscapeHeading_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R a θP0 : ℝ) :
    guaranteedEscapeHeading pE0 R a θP0 =
      Real.arctan2 (R * Real.sin (guaranteedEscapeAimAngle a θP0) - pE0 1)
        (R * Real.cos (guaranteedEscapeAimAngle a θP0) - pE0 0) := by
  rw [guaranteedEscapeHeading]

private lemma exitPoint_arctan2_target {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (θF : ℝ) :
    exitPoint pE0 R (Real.arctan2 (R * Real.sin θF - pE0 1) (R * Real.cos θF - pE0 0)) =
      R • EuclideanGeometry.unitDir θF := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  let q : EuclideanSpace ℝ (Fin 2) := R • EuclideanGeometry.unitDir θF
  let v : EuclideanSpace ℝ (Fin 2) := q - pE0
  have hq_norm : ‖q‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, EuclideanGeometry.norm_unitDir, mul_one]
  have hv_pos : 0 < ‖v‖ := by
    have htri : R ≤ ‖pE0‖ + ‖v‖ := by
      calc R = ‖pE0 + v‖ := by dsimp only [v]; rw [add_sub_cancel, hq_norm]
        _ ≤ ‖pE0‖ + ‖v‖ := norm_add_le _ _
    linarith
  set ψ := Real.arctan2 (R * Real.sin θF - pE0 1) (R * Real.cos θF - pE0 0)
  have hsqrt : Real.sqrt ((R * Real.cos θF - pE0 0) ^ 2 + (R * Real.sin θF - pE0 1) ^ 2) = ‖v‖ := by
    rw [show R * Real.cos θF - pE0 0 = v 0 by simp [v, q],
      show R * Real.sin θF - pE0 1 = v 1 by simp [v, q], ← norm_sq_fin2,
      Real.sqrt_sq (norm_nonneg v)]
  have hev : evaderPos pE0 1 ψ ‖v‖ = q := by
    apply planar_ext
    · rw [evaderPos_apply_zero, one_mul, ← hsqrt, Real.norm_mul_cos_arctan2]; simp [q]
    · rw [evaderPos_apply_one, one_mul, ← hsqrt, Real.norm_mul_sin_arctan2]; simp [q]
  have hring : evaderPos pE0 1 ψ ‖v‖ ∈ containmentRing R := by
    rw [hev, mem_containmentRing_iff, hq_norm]
  have htime := (evaderPos_mem_containmentRing_iff hp zero_lt_one hv_pos.le).mp hring
  rw [exitTime_def, div_one] at htime
  change exitPoint pE0 R ψ = q; rw [← hev, evaderPos_def, one_mul, htime, ← exitPoint_def]

/-- For `‖pE0‖ < R`, the evader moving with `guaranteedEscapeHeading pE0 R a θP0` exits
`containmentRing R` at `R • unitDir (guaranteedEscapeAimAngle a θP0)`. -/
theorem exitPoint_guaranteedEscapeHeading {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (a θP0 : ℝ) :
    exitPoint pE0 R (guaranteedEscapeHeading pE0 R a θP0) =
      R • EuclideanGeometry.unitDir (guaranteedEscapeAimAngle a θP0) :=
  exitPoint_arctan2_target hp (guaranteedEscapeAimAngle a θP0)

/-- **Half-circle safe-aim escape criterion**: if `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`, `vP < vE`,
`a ^ 2 = 1`, and `exitPoint pE0 R ψE = R • unitDir (θP0 - a * α)` for `π / 2 < α` and
`α + 2 ≤ 3 * π / 2`, then `ψE ∈ escapeHeadingSet pE0 R ρ vP vE a θP0`. -/
theorem mem_escapeHeadingSet_of_aim_offset {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 ψE α : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hexit : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir (θP0 - a * α))
    (hα_lo : Real.pi / 2 < α) (hα_hi : α + 2 ≤ 3 * Real.pi / 2) :
    ψE ∈ escapeHeadingSet pE0 R ρ vP vE a θP0 := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  refine not_capturesBeforeEscape_of_inner_nonpos h_init hρ hvE fun t ht ↦ ?_
  have hstep_nn : 0 ≤ (vP / R) * t := mul_nonneg (div_nonneg hvP0 hR.le) ht.1
  have hstep_lt : (vP / R) * t < 2 := by
    have hle1 := mul_le_mul_of_nonneg_left ht.2 (div_nonneg hvP0 hR.le)
    have hrew : (vP / R) * exitTime pE0 R vE ψE = (vP / vE) * (exitDist pE0 R ψE / R) := by
      rw [exitTime_def]; ring
    have hd_lt : exitDist pE0 R ψE / R < 2 :=
      (div_lt_iff₀ hR).mpr (by linarith [exitDist_le_add_norm hp ψE])
    have hprod_le := mul_le_of_le_one_left (div_nonneg (exitDist_pos hp ψE).le hR.le)
      ((div_le_one hvE).mpr hvP.le)
    linarith
  let ω := α + (vP / R) * t
  have hcos_neg : Real.cos ω < 0 :=
    cos_neg_of_mem_Ioo (by dsimp only [ω]; linarith) (by dsimp only [ω]; linarith)
  have hinner_eq : ⟪exitPoint pE0 R ψE, pursuerPos R vP a θP0 t⟫_ℝ = R * (R * Real.cos ω) := by
    rw [hexit, pursuerPos_def, inner_smul_left, inner_smul_right,
      EuclideanGeometry.inner_unitDir_unitDir, pursuerAngle_def]
    simp only [conj_trivial]; congr 2
    rcases sq_eq_one_iff.mp ha with rfl | rfl
    · rw [show θP0 - 1 * α - (θP0 + 1 * (vP / R) * t) = -ω by dsimp only [ω]; ring, Real.cos_neg]
    · rw [show θP0 - -1 * α - (θP0 + -1 * (vP / R) * t) = ω by dsimp only [ω]; ring]
  rw [hinner_eq]; nlinarith [mul_pos hR hR]

/-- **Guaranteed single-pursuer escape heading**: whenever `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`,
`vP < vE`, and `a ^ 2 = 1`, `guaranteedEscapeHeading pE0 R a θP0` belongs to `escapeHeadingSet`. -/
theorem guaranteedEscapeHeading_mem_escapeHeadingSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1) :
    guaranteedEscapeHeading pE0 R a θP0 ∈ escapeHeadingSet pE0 R ρ vP vE a θP0 := by
  obtain ⟨hpi_gt, _⟩ := pi_gt_three_and_lt_sixteen_fifths
  exact mem_escapeHeadingSet_of_aim_offset h_init hρ hvP0 hvP ha
    (exitPoint_guaranteedEscapeHeading (by linarith) a θP0) (by linarith) (by linarith)

/-- Nonemptiness of `escapeHeadingSet` against any single slower pursuer when `‖pE0‖ + ρ < R`,
`0 ≤ ρ`, `0 ≤ vP`, `vP < vE`, and `a ^ 2 = 1`. -/
theorem escapeHeadingSet_nonempty {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a θP0 : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP) (hvP : vP < vE) (ha : a ^ 2 = 1) :
    (escapeHeadingSet pE0 R ρ vP vE a θP0).Nonempty :=
  ⟨guaranteedEscapeHeading pE0 R a θP0,
    guaranteedEscapeHeading_mem_escapeHeadingSet h_init hρ hvP0 hvP ha⟩

/-- **Guaranteed open interval of viable escape headings**: against any single slower pursuer with
`‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`, `vP < vE`, and `a ^ 2 = 1`, there exists `δ > 0` such that
`Set.Ioo (guaranteedEscapeHeading - δ) (guaranteedEscapeHeading + δ) ⊆ escapeHeadingSet`. -/
theorem exists_open_interval_subset_escapeHeadingSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a θP0 : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1) :
    ∃ δ > 0, Set.Ioo (guaranteedEscapeHeading pE0 R a θP0 - δ)
        (guaranteedEscapeHeading pE0 R a θP0 + δ) ⊆
      escapeHeadingSet pE0 R ρ vP vE a θP0 := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_escapeHeadingSet (by linarith) (lt_of_le_of_lt hvP0 hvP))
    (guaranteedEscapeHeading pE0 R a θP0)
    (guaranteedEscapeHeading_mem_escapeHeadingSet h_init hρ hvP0 hvP ha)
  exact ⟨δ, hδ_pos, by rwa [Real.ball_eq_Ioo] at hball⟩

/-- At `worstCaseInitialAngle pE0 R ρ vP vE a ψE`, heading `ψE` belongs to `captureHeadingSet`. -/
theorem mem_captureHeadingSet_worstCaseInitialAngle {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    ψE ∈ captureHeadingSet pE0 R ρ vP vE a (worstCaseInitialAngle pE0 R ρ vP vE a ψE) :=
  capturesBeforeEscape_worstCaseInitialAngle h_init hρ hvE ha

/-- At `excInitialAngle pE0 R ρ vP vE a ψE`, heading `ψE` belongs to `captureHeadingSet` whenever
`‖pE0‖ < R`, `0 ≤ ρ ≤ 2 * R`, `0 < vE`, and `a ^ 2 = 1`. -/
theorem mem_captureHeadingSet_excInitialAngle {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (hp : ‖pE0‖ < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R) (hvE : 0 < vE)
    (ha : a ^ 2 = 1) :
    ψE ∈ captureHeadingSet pE0 R ρ vP vE a (excInitialAngle pE0 R ρ vP vE a ψE) :=
  capturesBeforeEscape_excInitialAngle vP ψE hp hρ0 hρ2 hvE ha

/-- **Worst-case angular-range escape characterization**: for `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`,
`0 < vE`, and `a ^ 2 = 1`, any backtracked angular separation `δ ∈ (worstCaseRange, 3 * π / 2)`
from `aimAngle pE0 R ψE` places `ψE` in `escapeHeadingSet`. -/
theorem mem_escapeHeadingSet_of_range_gt_worstCaseRange {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE δ : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) (hgt : worstCaseRange pE0 R ρ vP vE a ψE < δ)
    (hδ : δ < 3 * Real.pi / 2) :
    ψE ∈ escapeHeadingSet pE0 R ρ vP vE a (aimAngle pE0 R ψE - a * δ) := by
  rw [mem_escapeHeadingSet_iff, aimAngle_def]
  exact not_capturesBeforeEscape_of_range_gt_worstCaseRange h_init hρ hvP0 hvE ha hgt hδ

/-- **Single-pursuer reachability benchmark**: on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `vP = 1 / 2`,
`vE = 1`, `a = -1` and fixed `θP0 = excInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1
(-1) 0`, single-pursuer reachability partitions headings into a nonempty closed capture set
(containing `0`) and a nonempty open escape set containing an open interval around
`guaranteedEscapeHeading`. -/
theorem benchmark_single_pursuer_reachability :
    let pE0 := evaderAxisInit (2 / 5)
    let θP0 := excInitialAngle pE0 1 (1 / 2) (1 / 2) 1 (-1) 0
    (0 : ℝ) ∈ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) θP0 ∧
      IsClosed (captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) θP0) ∧
      IsOpen (escapeHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) θP0) ∧
      ∃ δ > 0, Set.Ioo (guaranteedEscapeHeading pE0 1 (-1) θP0 - δ)
          (guaranteedEscapeHeading pE0 1 (-1) θP0 + δ) ⊆
        escapeHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) θP0 := by
  have h_init : ‖evaderAxisInit (2 / 5)‖ + (1 / 2 : ℝ) < 1 := by
    rw [norm_evaderAxisInit]; norm_num
  have hp : ‖evaderAxisInit (2 / 5)‖ < 1 := by linarith
  exact ⟨mem_captureHeadingSet_excInitialAngle hp (by norm_num) (by norm_num) zero_lt_one
      (by norm_num),
    isClosed_captureHeadingSet hp zero_lt_one, isOpen_escapeHeadingSet hp zero_lt_one,
    exists_open_interval_subset_escapeHeadingSet h_init (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-! ### Section 3: Multi-Pursuer Team Reachability and Clockwise Two-Pursuer Configurations -/

variable {ι : Type*}

/-- Set of constant evader headings captured before escape by at least one member of an `ι`-indexed
pursuer team with orbit directions `a : ι → ℝ` and initial angles `θP0 : ι → ℝ`. -/
def teamCaptureHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) :
    Set ℝ := ⋃ i, captureHeadingSet pE0 R ρ vP vE (a i) (θP0 i)

/-- Definitional unfolding of `teamCaptureHeadingSet`. -/
theorem teamCaptureHeadingSet_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ)
    (a θP0 : ι → ℝ) :
    teamCaptureHeadingSet pE0 R ρ vP vE a θP0 =
      ⋃ i, captureHeadingSet pE0 R ρ vP vE (a i) (θP0 i) := by rw [teamCaptureHeadingSet]

/-- Membership characterization for `teamCaptureHeadingSet`. -/
@[grind =] theorem mem_teamCaptureHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE : ℝ} {a θP0 : ι → ℝ} {ψE : ℝ} :
    ψE ∈ teamCaptureHeadingSet pE0 R ρ vP vE a θP0 ↔
      ∃ i, CapturesBeforeEscape pE0 R ρ vP vE (a i) ψE (θP0 i) := by
  simp [teamCaptureHeadingSet_def]
/-- Set of constant evader headings escaping every member of an `ι`-indexed pursuer team. -/
def teamEscapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) :
    Set ℝ := ⋂ i, escapeHeadingSet pE0 R ρ vP vE (a i) (θP0 i)

/-- Definitional unfolding of `teamEscapeHeadingSet`. -/
theorem teamEscapeHeadingSet_def (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) :
    teamEscapeHeadingSet pE0 R ρ vP vE a θP0 =
      ⋂ i, escapeHeadingSet pE0 R ρ vP vE (a i) (θP0 i) := by rw [teamEscapeHeadingSet]

/-- Membership characterization for `teamEscapeHeadingSet`. -/
@[grind =] theorem mem_teamEscapeHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE : ℝ} {a θP0 : ι → ℝ} {ψE : ℝ} :
    ψE ∈ teamEscapeHeadingSet pE0 R ρ vP vE a θP0 ↔
      ∀ i, ¬ CapturesBeforeEscape pE0 R ρ vP vE (a i) ψE (θP0 i) := by
  simp [teamEscapeHeadingSet_def]
/-- De Morgan complement identity between `teamEscapeHeadingSet` and `teamCaptureHeadingSet`. -/
theorem teamEscapeHeadingSet_eq_compl (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ)
    (a θP0 : ι → ℝ) :
    teamEscapeHeadingSet pE0 R ρ vP vE a θP0 = (teamCaptureHeadingSet pE0 R ρ vP vE a θP0)ᶜ := by
  ext ψE; simp [mem_teamEscapeHeadingSet_iff, mem_teamCaptureHeadingSet_iff]
/-- Disjointness of `teamCaptureHeadingSet` and `teamEscapeHeadingSet`. -/
theorem disjoint_teamCaptureHeadingSet_teamEscapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) :
    Disjoint (teamCaptureHeadingSet pE0 R ρ vP vE a θP0)
      (teamEscapeHeadingSet pE0 R ρ vP vE a θP0) := by
  rw [teamEscapeHeadingSet_eq_compl]; exact disjoint_compl_right

/-- Partition identity `teamCaptureHeadingSet ∪ teamEscapeHeadingSet = Set.univ`. -/
theorem teamCaptureHeadingSet_union_teamEscapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) :
    teamCaptureHeadingSet pE0 R ρ vP vE a θP0 ∪ teamEscapeHeadingSet pE0 R ρ vP vE a θP0 =
      Set.univ := by rw [teamEscapeHeadingSet_eq_compl]; exact Set.union_compl_self _

/-- Every individual pursuer's capture set is contained in `teamCaptureHeadingSet`. -/
theorem captureHeadingSet_subset_teamCaptureHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) (i : ι) :
    captureHeadingSet pE0 R ρ vP vE (a i) (θP0 i) ⊆ teamCaptureHeadingSet pE0 R ρ vP vE a θP0 :=
  Set.subset_iUnion (fun j ↦ captureHeadingSet pE0 R ρ vP vE (a j) (θP0 j)) i

/-- `teamEscapeHeadingSet` is contained in every individual pursuer's escape set. -/
theorem teamEscapeHeadingSet_subset_escapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE : ℝ) (a θP0 : ι → ℝ) (i : ι) :
    teamEscapeHeadingSet pE0 R ρ vP vE a θP0 ⊆ escapeHeadingSet pE0 R ρ vP vE (a i) (θP0 i) :=
  Set.iInter_subset (fun j ↦ escapeHeadingSet pE0 R ρ vP vE (a j) (θP0 j)) i

/-- Speed-normalization invariance of `teamCaptureHeadingSet` when `R ≠ 0` and `0 < vE`. -/
theorem teamCaptureHeadingSet_normalized {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE : ℝ}
    {a θP0 : ι → ℝ} (hR : R ≠ 0) (hvE : 0 < vE) :
    teamCaptureHeadingSet pE0 R ρ vP vE a θP0 =
      teamCaptureHeadingSet pE0 R ρ (speedRatio vP vE) 1 a θP0 := by
  simp_rw [teamCaptureHeadingSet_def, captureHeadingSet_normalized hR hvE]

/-- Speed-normalization invariance of `teamEscapeHeadingSet` when `R ≠ 0` and `0 < vE`. -/
theorem teamEscapeHeadingSet_normalized {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE : ℝ}
    {a θP0 : ι → ℝ} (hR : R ≠ 0) (hvE : 0 < vE) :
    teamEscapeHeadingSet pE0 R ρ vP vE a θP0 =
      teamEscapeHeadingSet pE0 R ρ (speedRatio vP vE) 1 a θP0 := by
  simp_rw [teamEscapeHeadingSet_def, escapeHeadingSet_normalized hR hvE]

/-- Monotonicity of `teamCaptureHeadingSet` with respect to capture radius `ρ`. -/
theorem teamCaptureHeadingSet_mono_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ₁ ρ₂ vP vE : ℝ}
    {a θP0 : ι → ℝ} (hρ : ρ₁ ≤ ρ₂) :
    teamCaptureHeadingSet pE0 R ρ₁ vP vE a θP0 ⊆ teamCaptureHeadingSet pE0 R ρ₂ vP vE a θP0 :=
  Set.iUnion_mono fun _ ↦ captureHeadingSet_mono_rho hρ

/-- Antitonicity of `teamEscapeHeadingSet` with respect to capture radius `ρ`. -/
theorem teamEscapeHeadingSet_anti_rho {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ₁ ρ₂ vP vE : ℝ}
    {a θP0 : ι → ℝ} (hρ : ρ₁ ≤ ρ₂) :
    teamEscapeHeadingSet pE0 R ρ₂ vP vE a θP0 ⊆ teamEscapeHeadingSet pE0 R ρ₁ vP vE a θP0 :=
  Set.iInter_mono fun _ ↦ escapeHeadingSet_anti_rho hρ

/-- For any finite pursuer team `[Finite ι]` (`‖pE0‖ < R`, `0 < vE`), `teamCaptureHeadingSet` is
closed in `ℝ`. -/
theorem isClosed_teamCaptureHeadingSet [Finite ι] {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE : ℝ} {a θP0 : ι → ℝ} (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    IsClosed (teamCaptureHeadingSet pE0 R ρ vP vE a θP0) :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_captureHeadingSet hp hvE

/-- For any finite pursuer team `[Finite ι]` (`‖pE0‖ < R`, `0 < vE`), `teamEscapeHeadingSet` is
open in `ℝ`. -/
theorem isOpen_teamEscapeHeadingSet [Finite ι] {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE : ℝ} {a θP0 : ι → ℝ} (hp : ‖pE0‖ < R) (hvE : 0 < vE) :
    IsOpen (teamEscapeHeadingSet pE0 R ρ vP vE a θP0) :=
  isOpen_iInter_of_finite fun _ ↦ isOpen_escapeHeadingSet hp hvE

/-- Pair of clockwise orbit directions `![-1, -1]` for a two-pursuer clockwise team. -/
def cwDirs : Fin 2 → ℝ := ![-1, -1]
/-- Definitional unfolding of `cwDirs`. -/
theorem cwDirs_def : cwDirs = ![-1, -1] := by rw [cwDirs]
/-- First clockwise team direction `cwDirs 0 = -1`. -/
@[simp, grind =] theorem cwDirs_zero : cwDirs 0 = -1 := by rw [cwDirs_def]; rfl
/-- Second clockwise team direction `cwDirs 1 = -1`. -/
@[simp, grind =] theorem cwDirs_one : cwDirs 1 = -1 := by rw [cwDirs_def]; rfl
/-- Every component of `cwDirs` satisfies `cwDirs i ^ 2 = 1`. -/
theorem cwDirs_sq_eq_one (i : Fin 2) : cwDirs i ^ 2 = 1 := by fin_cases i <;> norm_num
/-- Initial angle pair `![θ₁, θ₂]` for a two-pursuer configuration along `containmentRing R`. -/
def twoPursuerCWAngles (θ₁ θ₂ : ℝ) : Fin 2 → ℝ := ![θ₁, θ₂]
/-- Definitional unfolding of `twoPursuerCWAngles`. -/
theorem twoPursuerCWAngles_def (θ₁ θ₂ : ℝ) :
    twoPursuerCWAngles θ₁ θ₂ = ![θ₁, θ₂] := by rw [twoPursuerCWAngles]
/-- First initial angle `twoPursuerCWAngles θ₁ θ₂ 0 = θ₁`. -/
@[simp, grind =] theorem twoPursuerCWAngles_zero (θ₁ θ₂ : ℝ) :
    twoPursuerCWAngles θ₁ θ₂ 0 = θ₁ := by rw [twoPursuerCWAngles_def]; rfl
/-- Second initial angle `twoPursuerCWAngles θ₁ θ₂ 1 = θ₂`. -/
@[simp, grind =] theorem twoPursuerCWAngles_one (θ₁ θ₂ : ℝ) :
    twoPursuerCWAngles θ₁ θ₂ 1 = θ₂ := by rw [twoPursuerCWAngles_def]; rfl

/-- Symmetric initial angle pair `![α, -α]` evenly located with respect to `0` rad. -/
def evenSymmetricAngles (α : ℝ) : Fin 2 → ℝ := ![α, -α]
/-- Definitional unfolding of `evenSymmetricAngles`. -/
theorem evenSymmetricAngles_def (α : ℝ) :
    evenSymmetricAngles α = ![α, -α] := by rw [evenSymmetricAngles]
/-- First symmetric initial angle `evenSymmetricAngles α 0 = α`. -/
@[simp, grind =] theorem evenSymmetricAngles_zero (α : ℝ) :
    evenSymmetricAngles α 0 = α := by rw [evenSymmetricAngles_def]; rfl
/-- Second symmetric initial angle `evenSymmetricAngles α 1 = -α`. -/
@[simp, grind =] theorem evenSymmetricAngles_one (α : ℝ) :
    evenSymmetricAngles α 1 = -α := by rw [evenSymmetricAngles_def]; rfl
/-- Expressing `evenSymmetricAngles α` as `twoPursuerCWAngles α (-α)`. -/
theorem evenSymmetricAngles_eq_twoPursuerCWAngles (α : ℝ) :
    evenSymmetricAngles α = twoPursuerCWAngles α (-α) := by
  rw [evenSymmetricAngles_def, twoPursuerCWAngles_def]
/-- Binary union expansion of `teamCaptureHeadingSet` for a two-pursuer team indexed by `Fin 2`. -/
theorem twoPursuer_teamCapture_eq_union (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ)
    (a θP0 : Fin 2 → ℝ) :
    teamCaptureHeadingSet pE0 R ρ vP vE a θP0 =
      captureHeadingSet pE0 R ρ vP vE (a 0) (θP0 0) ∪
        captureHeadingSet pE0 R ρ vP vE (a 1) (θP0 1) := by
  ext ψE; simp [mem_teamCaptureHeadingSet_iff, Fin.exists_fin_two]

/-- Binary intersection expansion of `teamEscapeHeadingSet` for a two-pursuer team indexed by
`Fin 2`. -/
theorem twoPursuer_teamEscape_eq_inter (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ)
    (a θP0 : Fin 2 → ℝ) :
    teamEscapeHeadingSet pE0 R ρ vP vE a θP0 =
      escapeHeadingSet pE0 R ρ vP vE (a 0) (θP0 0) ∩
        escapeHeadingSet pE0 R ρ vP vE (a 1) (θP0 1) := by
  ext ψE; simp [mem_teamEscapeHeadingSet_iff, Fin.forall_fin_two]

/-- **General team-extension theorem**: for any single slower pursuer (`‖pE0‖ + ρ < R`, `0 ≤ ρ`,
`0 ≤ vP`, `vP < vE`, `a ^ 2 = 1`) at initial angle `θ₁`, placing a second same-direction pursuer at
`excInitialAngle pE0 R ρ vP vE a (guaranteedEscapeHeading pE0 R a θ₁)` strictly enlarges the capture
heading set. -/
theorem exists_strict_superset_single_to_twoPursuer {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a : ℝ} (θ₁ : ℝ) (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1) :
    ∃ θ₂ : ℝ,
      captureHeadingSet pE0 R ρ vP vE a θ₁ ⊂
        teamCaptureHeadingSet pE0 R ρ vP vE ![a, a] (twoPursuerCWAngles θ₁ θ₂) := by
  let ψ₂ := guaranteedEscapeHeading pE0 R a θ₁
  let θ₂ := excInitialAngle pE0 R ρ vP vE a ψ₂
  refine ⟨θ₂, captureHeadingSet_subset_teamCaptureHeadingSet pE0 R ρ vP vE ![a, a]
    (twoPursuerCWAngles θ₁ θ₂) 0, fun hsub ↦ ?_⟩
  have hmem2 : ψ₂ ∈ teamCaptureHeadingSet pE0 R ρ vP vE ![a, a] (twoPursuerCWAngles θ₁ θ₂) := by
    rw [twoPursuer_teamCapture_eq_union]
    exact Or.inr (mem_captureHeadingSet_excInitialAngle (by linarith) hρ
      (by linarith [norm_nonneg pE0]) (lt_of_le_of_lt hvP0 hvP) ha)
  exact guaranteedEscapeHeading_mem_escapeHeadingSet h_init hρ hvP0 hvP ha (hsub hmem2)

/-- **Viable open escape arc against closely spaced consecutive clockwise pursuers**: whenever
`‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`, `vP < vE`, and two clockwise pursuers are consecutively placed
at `θ₀` and `θ₀ + δ` with `|δ| < π / 2 - 1`, `guaranteedEscapeHeading pE0 R (-1) θ₀` escapes both
pursuers simultaneously, yielding a nonempty open interval of viable team-escape headings. -/
theorem exists_open_interval_teamEscape_consecutive {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE θ₀ δ : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (hδ : |δ| < Real.pi / 2 - 1) :
    guaranteedEscapeHeading pE0 R (-1) θ₀ ∈
        teamEscapeHeadingSet pE0 R ρ vP vE cwDirs (twoPursuerCWAngles θ₀ (θ₀ + δ)) ∧
      ∃ ε > 0, Set.Ioo (guaranteedEscapeHeading pE0 R (-1) θ₀ - ε)
          (guaranteedEscapeHeading pE0 R (-1) θ₀ + ε) ⊆
        teamEscapeHeadingSet pE0 R ρ vP vE cwDirs (twoPursuerCWAngles θ₀ (θ₀ + δ)) := by
  have hp : ‖pE0‖ < R := by linarith
  have hmem : guaranteedEscapeHeading pE0 R (-1) θ₀ ∈
      teamEscapeHeadingSet pE0 R ρ vP vE cwDirs (twoPursuerCWAngles θ₀ (θ₀ + δ)) := by
    rw [twoPursuer_teamEscape_eq_inter]
    refine ⟨guaranteedEscapeHeading_mem_escapeHeadingSet h_init hρ hvP0 hvP (by norm_num), ?_⟩
    simp only [cwDirs_one, twoPursuerCWAngles_one]
    have hexit : exitPoint pE0 R (guaranteedEscapeHeading pE0 R (-1) θ₀) =
        R • EuclideanGeometry.unitDir ((θ₀ + δ) - (-1) * (Real.pi - 1 - δ)) := by
      rw [exitPoint_guaranteedEscapeHeading hp (-1) θ₀, guaranteedEscapeAimAngle_def]
      congr 2; ring
    have hb := abs_lt.mp hδ
    exact mem_escapeHeadingSet_of_aim_offset h_init hρ hvP0 hvP (by norm_num) hexit
      (by linarith [hb.2]) (by linarith [hb.1])
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_teamEscapeHeadingSet hp (lt_of_le_of_lt hvP0 hvP))
    (guaranteedEscapeHeading pE0 R (-1) θ₀) hmem
  exact ⟨hmem, ε, hε_pos, by rwa [Real.ball_eq_Ioo] at hball⟩

private lemma unit_ring_capture_of_terminal_angle {pE0 : EuclideanSpace ℝ (Fin 2)}
    {ρ vP a θP0 ψE θF : ℝ} (hp : ‖pE0‖ < 1)
    (hF : exitPoint pE0 1 ψE = (1 : ℝ) • EuclideanGeometry.unitDir θF)
    (hclose : |pursuerAngle 1 vP a θP0 (exitDist pE0 1 ψE) - θF| ≤ ρ) :
    ψE ∈ captureHeadingSet pE0 1 ρ vP 1 a θP0 := by
  rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff]
  refine ⟨exitTime pE0 1 1 ψE, ?_⟩; rw [capturesAt_iff]
  refine ⟨⟨(exitTime_pos hp zero_lt_one ψE).le, le_rfl⟩, ?_⟩
  rw [losDist_def, evaderPos_exitTime pE0 1 one_ne_zero ψE, hF, pursuerPos_def, dist_comm,
    dist_smul_unitDir zero_le_one, exitTime_def, div_one]
  have habs_two : |(2 : ℝ)| = 2 := by norm_num
  have hsin := Real.abs_sin_le_abs
    (x := (pursuerAngle 1 vP a θP0 (exitDist pE0 1 ψE) - θF) / 2)
  rw [abs_div, habs_two] at hsin; linarith

/-- **Consecutive clockwise two-pursuer benchmark**: on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`,
`vP = 1 / 2`, `vE = 1`, two consecutive clockwise pursuers at `twoPursuerCWAngles (-(3 / 5))
(-(1 / 5))` (spacing `2 / 5` rad) strictly enlarge the first pursuer's capture heading set
(capturing `ψE = 0`) while still leaving a nonempty open interval of viable escape headings. -/
theorem exists_strict_superset_twoPursuer_cw :
    let pE0 := evaderAxisInit (2 / 5)
    captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(3 / 5)) ⊂
        teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs
          (twoPursuerCWAngles (-(3 / 5)) (-(1 / 5))) ∧
      ∃ ψ_esc ε : ℝ, 0 < ε ∧
        Set.Ioo (ψ_esc - ε) (ψ_esc + ε) ⊆
          teamEscapeHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs
            (twoPursuerCWAngles (-(3 / 5)) (-(1 / 5))) := by
  let pE0 := evaderAxisInit (2 / 5)
  obtain ⟨hpi_gt, _⟩ := pi_gt_three_and_lt_sixteen_fifths
  have h_init : ‖pE0‖ + (1 / 2 : ℝ) < 1 := by
    dsimp only [pE0]; rw [norm_evaderAxisInit]; norm_num
  have hexit_dist : exitDist pE0 1 0 = 3 / 5 := by
    dsimp only [pE0]; rw [exitDist_evaderAxisInit]; norm_num
  have hexit_time : exitTime pE0 1 1 0 = 3 / 5 := by rw [exitTime_def, hexit_dist, div_one]
  have hF0 : exitPoint pE0 1 0 = (1 : ℝ) • EuclideanGeometry.unitDir 0 := by
    apply planar_ext <;> simp [pE0, hexit_dist]; norm_num
  have hcap1 : (0 : ℝ) ∈ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(1 / 5)) := by
    refine unit_ring_capture_of_terminal_angle (by linarith) hF0 ?_
    rw [hexit_dist, pursuerAngle_def]; norm_num
  have hnot0 : (0 : ℝ) ∉ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(3 / 5)) := by
    rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff]
    rintro ⟨t, ht_cap⟩; rw [capturesAt_iff, hexit_time] at ht_cap; rcases ht_cap with ⟨ht, hlos⟩
    have hsin_gt : (1 / 2 : ℝ) < Real.sin (3 / 5 + t / 2) := by
      have hcube : (1 / 2 : ℝ) < Real.sin (3 / 5) := by
        linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 5 by norm_num)]
      linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
        (show (3 / 5 : ℝ) ≤ 3 / 5 + t / 2 by linarith [ht.1])]
    have hy : evaderPos pE0 1 0 t 1 - pursuerPos 1 (1 / 2) (-1) (-(3 / 5)) t 1 =
        Real.sin (3 / 5 + t / 2) := by
      simp only [pE0, evaderPos_apply_one, evaderAxisInit_apply_one, Real.sin_zero, mul_zero,
        add_zero, zero_sub, pursuerPos_apply_one, one_mul, pursuerAngle_def]
      rw [show -(3 / 5 : ℝ) + -1 * (1 / 2 / 1) * t = -(3 / 5 + t / 2) by ring,
        Real.sin_neg, neg_neg]
    linarith [abs_coord_le_losDist (pursuerPos 1 (1 / 2) (-1) (-(3 / 5)) t) (evaderPos pE0 1 0 t) 1,
      le_abs_self (evaderPos pE0 1 0 t 1 - pursuerPos 1 (1 / 2) (-1) (-(3 / 5)) t 1)]
  refine ⟨⟨captureHeadingSet_subset_teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs
      (twoPursuerCWAngles (-(3 / 5)) (-(1 / 5))) 0, fun hsub ↦ hnot0 (hsub ?_)⟩, ?_⟩
  · rw [twoPursuer_teamCapture_eq_union]; exact Or.inr hcap1
  · rw [show twoPursuerCWAngles (-(3 / 5)) (-(1 / 5)) =
      twoPursuerCWAngles (-(3 / 5)) (-(3 / 5) + 2 / 5) by congr 1; norm_num]
    have hδ : |(2 / 5 : ℝ)| < Real.pi / 2 - 1 := by rw [abs_of_pos (by norm_num)]; linarith
    obtain ⟨_, ε, hε_pos, hsub⟩ := exists_open_interval_teamEscape_consecutive (vP := 1 / 2)
      (vE := 1) (θ₀ := -(3 / 5)) h_init (by norm_num) (by norm_num) (by norm_num) hδ
    exact ⟨guaranteedEscapeHeading pE0 1 (-1) (-(3 / 5)), ε, hε_pos, hsub⟩

/-- **Evenly located clockwise two-pursuer benchmark**: on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`,
`vP = 1 / 2`, `vE = 1`, two clockwise pursuers evenly located at `evenSymmetricAngles (6 / 5) =
![6 / 5, -(6 / 5)]` with respect to `0` rad strictly extend **both** individual single-pursuer
capture heading sets. -/
theorem exists_strict_superset_twoPursuer_cw_even :
    let pE0 := evaderAxisInit (2 / 5)
    captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (6 / 5) ⊂
        teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs (evenSymmetricAngles (6 / 5)) ∧
      captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(6 / 5)) ⊂
        teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs (evenSymmetricAngles (6 / 5)) := by
  let pE0 := evaderAxisInit (2 / 5)
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_gt_three_and_lt_sixteen_fifths
  have h_init : ‖pE0‖ + (1 / 2 : ℝ) < 1 := by
    dsimp only [pE0]; rw [norm_evaderAxisInit]; norm_num
  have hp : ‖pE0‖ < 1 := by linarith
  let ψ₁ := aimHeading 1 (2 / 5) (-(17 / 10))
  let ψ₀ := aimHeading 1 (2 / 5) (7 / 10)
  have hexit_bounds : ∀ ψ : ℝ, 3 / 5 ≤ exitDist pE0 1 ψ ∧ exitDist pE0 1 ψ ≤ 7 / 5 := fun ψ ↦ by
    have hn : ‖pE0‖ = 2 / 5 := by dsimp only [pE0]; rw [norm_evaderAxisInit]; norm_num
    exact ⟨by linarith [sub_norm_le_exitDist hp ψ], by linarith [exitDist_le_add_norm hp ψ]⟩
  have hcap_ψ₁ : ψ₁ ∈ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(6 / 5)) := by
    refine unit_ring_capture_of_terminal_angle hp
      (exitPoint_evaderAxisInit_aimHeading (by norm_num) (by norm_num) (-(17 / 10))) ?_
    rcases hexit_bounds ψ₁ with ⟨hd_lo, hd_hi⟩
    rw [pursuerAngle_def]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnot_ψ₁ : ψ₁ ∉ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (6 / 5) := by
    refine not_capturesBeforeEscape_of_inner_nonpos h_init (by norm_num) zero_lt_one fun t ht ↦ ?_
    have ht_hi : t ≤ 7 / 5 := by
      have h := ht.2; rw [exitTime_def, div_one] at h; linarith [(hexit_bounds ψ₁).2]
    rw [exitPoint_evaderAxisInit_aimHeading (by norm_num) (by norm_num), pursuerPos_def,
      inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir, pursuerAngle_def,
      conj_trivial, one_mul, one_mul,
      show -(17 / 10 : ℝ) - (6 / 5 + -1 * (1 / 2 / 1) * t) = -(29 / 10 - t / 2) by ring,
      Real.cos_neg]
    exact (cos_neg_of_mem_Ioo (by linarith) (by linarith [ht.1])).le
  have hcap_ψ₀ : ψ₀ ∈ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (6 / 5) := by
    refine unit_ring_capture_of_terminal_angle hp
      (exitPoint_evaderAxisInit_aimHeading (by norm_num) (by norm_num) (7 / 10)) ?_
    rcases hexit_bounds ψ₀ with ⟨hd_lo, hd_hi⟩
    rw [pursuerAngle_def]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnot_ψ₀ : ψ₀ ∉ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(6 / 5)) := by
    refine not_capturesBeforeEscape_of_inner_nonpos h_init (by norm_num) zero_lt_one fun t ht ↦ ?_
    have ht_hi : t ≤ 7 / 5 := by
      have h := ht.2; rw [exitTime_def, div_one] at h; linarith [(hexit_bounds ψ₀).2]
    rw [exitPoint_evaderAxisInit_aimHeading (by norm_num) (by norm_num), pursuerPos_def,
      inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir, pursuerAngle_def,
      conj_trivial, one_mul, one_mul,
      show 7 / 10 - (-(6 / 5 : ℝ) + -1 * (1 / 2 / 1) * t) = 19 / 10 + t / 2 by ring]
    exact (cos_neg_of_mem_Ioo (by linarith [ht.1]) (by linarith)).le
  refine ⟨⟨captureHeadingSet_subset_teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs
      (evenSymmetricAngles (6 / 5)) 0, fun hsub ↦ hnot_ψ₁ (hsub ?_)⟩,
    ⟨captureHeadingSet_subset_teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs
      (evenSymmetricAngles (6 / 5)) 1, fun hsub ↦ hnot_ψ₀ (hsub ?_)⟩⟩
  · rw [twoPursuer_teamCapture_eq_union]; exact Or.inr hcap_ψ₁
  · rw [twoPursuer_teamCapture_eq_union]; exact Or.inl hcap_ψ₀

/-! ### Section 4: Horizontal-Axis Reflection Symmetry and Opposite-Direction Pursuer Teams -/

/-- Reflection invariance of `exitDist` across the horizontal axis from `evaderAxisInit r`. -/
theorem exitDist_evaderAxisInit_neg (r R ψE : ℝ) :
    exitDist (evaderAxisInit r) R (-ψE) = exitDist (evaderAxisInit r) R ψE := by
  rw [exitDist_evaderAxisInit, exitDist_evaderAxisInit, Real.cos_neg, Real.sin_neg, neg_sq]

/-- Reflection invariance of `exitTime` across the horizontal axis from `evaderAxisInit r`. -/
theorem exitTime_evaderAxisInit_neg (r R vE ψE : ℝ) :
    exitTime (evaderAxisInit r) R vE (-ψE) = exitTime (evaderAxisInit r) R vE ψE := by
  rw [exitTime_def, exitTime_def, exitDist_evaderAxisInit_neg]

/-- Euclidean isometry of horizontal-axis reflection `(a, ψE, θP0) ↦ (-a, -ψE, -θP0)` on
`losDist` along trajectories starting from `evaderAxisInit r`. -/
theorem losDist_pursuerPos_evaderAxisInit_neg (r R vP vE a ψE θP0 t : ℝ) :
    losDist (pursuerPos R vP (-a) (-θP0) t) (evaderPos (evaderAxisInit r) vE (-ψE) t) =
      losDist (pursuerPos R vP a θP0 t) (evaderPos (evaderAxisInit r) vE ψE t) := by
  have hang : pursuerAngle R vP (-a) (-θP0) t = -pursuerAngle R vP a θP0 t := by
    rw [pursuerAngle_def, pursuerAngle_def]; ring
  rw [losDist_eq_sqrt, losDist_eq_sqrt]; congr 1
  simp only [evaderPos_apply_zero, evaderPos_apply_one, evaderAxisInit_apply_zero,
    evaderAxisInit_apply_one, pursuerPos_apply_zero, pursuerPos_apply_one, hang, Real.cos_neg,
    Real.sin_neg]; ring

/-- **Horizontal-axis reflection equivalence for `CapturesAt`**. -/
theorem capturesAt_neg_evaderAxisInit_iff (r R ρ vP vE a ψE θP0 t : ℝ) :
    CapturesAt (evaderAxisInit r) R ρ vP vE (-a) (-ψE) (-θP0) t ↔
      CapturesAt (evaderAxisInit r) R ρ vP vE a ψE θP0 t := by
  rw [capturesAt_iff, capturesAt_iff, exitTime_evaderAxisInit_neg,
    losDist_pursuerPos_evaderAxisInit_neg]

/-- **Horizontal-axis reflection equivalence for `CapturesBeforeEscape`**: for `evaderAxisInit r`,
capture before escape under `(-a, -ψE, -θP0)` is equivalent to capture before escape under
`(a, ψE, θP0)`. -/
theorem capturesBeforeEscape_neg_evaderAxisInit_iff (r R ρ vP vE a ψE θP0 : ℝ) :
    CapturesBeforeEscape (evaderAxisInit r) R ρ vP vE (-a) (-ψE) (-θP0) ↔
      CapturesBeforeEscape (evaderAxisInit r) R ρ vP vE a ψE θP0 := by
  simp only [capturesBeforeEscape_iff, capturesAt_neg_evaderAxisInit_iff]

/-- Reflection law for `captureHeadingSet` along `evaderAxisInit r`. -/
theorem neg_mem_captureHeadingSet_evaderAxisInit_iff {r R ρ vP vE a θP0 ψE : ℝ} :
    -ψE ∈ captureHeadingSet (evaderAxisInit r) R ρ vP vE (-a) (-θP0) ↔
      ψE ∈ captureHeadingSet (evaderAxisInit r) R ρ vP vE a θP0 :=
  capturesBeforeEscape_neg_evaderAxisInit_iff r R ρ vP vE a ψE θP0

/-- Reflection law for `escapeHeadingSet` along `evaderAxisInit r`. -/
theorem neg_mem_escapeHeadingSet_evaderAxisInit_iff {r R ρ vP vE a θP0 ψE : ℝ} :
    -ψE ∈ escapeHeadingSet (evaderAxisInit r) R ρ vP vE (-a) (-θP0) ↔
      ψE ∈ escapeHeadingSet (evaderAxisInit r) R ρ vP vE a θP0 :=
  not_congr (capturesBeforeEscape_neg_evaderAxisInit_iff r R ρ vP vE a ψE θP0)

/-- Opposite-direction orbit pair `![-1, 1]` (first clockwise, second counter-clockwise). -/
def oppositeDirs : Fin 2 → ℝ := ![-1, 1]
/-- Definitional unfolding of `oppositeDirs`. -/
theorem oppositeDirs_def : oppositeDirs = ![-1, 1] := by rw [oppositeDirs]
/-- First opposite-team direction `oppositeDirs 0 = -1`. -/
@[simp, grind =] theorem oppositeDirs_zero : oppositeDirs 0 = -1 := by rw [oppositeDirs_def]; rfl
/-- Second opposite-team direction `oppositeDirs 1 = 1`. -/
@[simp, grind =] theorem oppositeDirs_one : oppositeDirs 1 = 1 := by rw [oppositeDirs_def]; rfl
/-- Every component of `oppositeDirs` satisfies `oppositeDirs i ^ 2 = 1`. -/
theorem oppositeDirs_sq_eq_one (i : Fin 2) : oppositeDirs i ^ 2 = 1 := by fin_cases i <;> norm_num
/-- **Reflection symmetry of `teamCaptureHeadingSet` for evenly located opposite-direction
pursuers**: when two pursuers are evenly located at `evenSymmetricAngles α = ![α, -α]` and move in
`oppositeDirs = ![-1, 1]`, the team capture set from `evaderAxisInit r` is invariant under
`ψE ↦ -ψE`. -/
theorem neg_mem_teamCaptureHeadingSet_evenOpposite_iff {r R ρ vP vE α ψE : ℝ} :
    -ψE ∈ teamCaptureHeadingSet (evaderAxisInit r) R ρ vP vE oppositeDirs
        (evenSymmetricAngles α) ↔
      ψE ∈ teamCaptureHeadingSet (evaderAxisInit r) R ρ vP vE oppositeDirs
        (evenSymmetricAngles α) := by
  rw [twoPursuer_teamCapture_eq_union]
  simp only [oppositeDirs_zero, oppositeDirs_one, evenSymmetricAngles_zero,
    evenSymmetricAngles_one, Set.mem_union]
  have h0 : -ψE ∈ captureHeadingSet (evaderAxisInit r) R ρ vP vE (-1) α ↔
      ψE ∈ captureHeadingSet (evaderAxisInit r) R ρ vP vE 1 (-α) := by
    simpa using neg_mem_captureHeadingSet_evaderAxisInit_iff (r := r) (R := R) (ρ := ρ)
      (vP := vP) (vE := vE) (a := 1) (θP0 := -α) (ψE := ψE)
  have h1 : -ψE ∈ captureHeadingSet (evaderAxisInit r) R ρ vP vE 1 (-α) ↔
      ψE ∈ captureHeadingSet (evaderAxisInit r) R ρ vP vE (-1) α := by
    simpa using neg_mem_captureHeadingSet_evaderAxisInit_iff (r := r) (R := R) (ρ := ρ)
      (vP := vP) (vE := vE) (a := -1) (θP0 := α) (ψE := ψE)
  rw [h0, h1, or_comm]

/-- **Reflection symmetry of `teamEscapeHeadingSet` for evenly located opposite-direction
pursuers**. -/
theorem neg_mem_teamEscapeHeadingSet_evenOpposite_iff {r R ρ vP vE α ψE : ℝ} :
    -ψE ∈ teamEscapeHeadingSet (evaderAxisInit r) R ρ vP vE oppositeDirs
        (evenSymmetricAngles α) ↔
      ψE ∈ teamEscapeHeadingSet (evaderAxisInit r) R ρ vP vE oppositeDirs
        (evenSymmetricAngles α) := by
  rw [teamEscapeHeadingSet_eq_compl, Set.mem_compl_iff, Set.mem_compl_iff,
    neg_mem_teamCaptureHeadingSet_evenOpposite_iff]

/-! ### Section 5: Shortest-Arc Favorable-Direction Selection -/

/-- Wrapped signed angular difference $\mathrm{arctan2}(\sin(\theta_1 - \theta_2),
\cos(\theta_1 - \theta_2)) \in (-\pi, \pi]$ representing the shortest signed angular displacement
from `θ₂` to `θ₁` on the circle. -/
noncomputable def signedAngularDiff (θ₁ θ₂ : ℝ) : ℝ :=
  Real.arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
/-- Definitional unfolding of `signedAngularDiff`. -/
theorem signedAngularDiff_def (θ₁ θ₂ : ℝ) :
    signedAngularDiff θ₁ θ₂ =
      Real.arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂)) := by rw [signedAngularDiff]
/-- Zero angular difference `signedAngularDiff θ θ = 0`. -/
@[simp, grind =] theorem signedAngularDiff_self (θ : ℝ) : signedAngularDiff θ θ = 0 := by
  rw [signedAngularDiff_def, sub_self, Real.sin_zero, Real.cos_zero]
  exact Real.arctan2_eq_zero_iff.mpr ⟨zero_le_one, rfl⟩
/-- Values of `signedAngularDiff θ₁ θ₂` lie in `(-π, π]`. -/
theorem signedAngularDiff_mem_Ioc (θ₁ θ₂ : ℝ) :
    signedAngularDiff θ₁ θ₂ ∈ Set.Ioc (-Real.pi) Real.pi := Real.arctan2_mem_Ioc _ _
/-- Absolute value bound `|signedAngularDiff θ₁ θ₂| ≤ π`. -/
theorem abs_signedAngularDiff_le_pi (θ₁ θ₂ : ℝ) : |signedAngularDiff θ₁ θ₂| ≤ Real.pi :=
  abs_le.mpr ⟨(signedAngularDiff_mem_Ioc θ₁ θ₂).1.le, (signedAngularDiff_mem_Ioc θ₁ θ₂).2⟩
/-- Exact identity `signedAngularDiff θ₁ θ₂ = θ₁ - θ₂` whenever `θ₁ - θ₂ ∈ (-π, π]`. -/
theorem signedAngularDiff_eq_sub_of_mem_Ioc {θ₁ θ₂ : ℝ}
    (h : θ₁ - θ₂ ∈ Set.Ioc (-Real.pi) Real.pi) : signedAngularDiff θ₁ θ₂ = θ₁ - θ₂ := by
  rw [signedAngularDiff_def, Real.arctan2_sin_cos h]
/-- Sign characterization `0 ≤ signedAngularDiff θ₁ θ₂ ↔ 0 ≤ sin (θ₁ - θ₂)`. -/
theorem signedAngularDiff_nonneg_iff {θ₁ θ₂ : ℝ} :
    0 ≤ signedAngularDiff θ₁ θ₂ ↔ 0 ≤ Real.sin (θ₁ - θ₂) := by
  rw [signedAngularDiff_def, Real.arctan2_nonneg_iff]
/-- Cosine recovery `cos (signedAngularDiff θ₁ θ₂) = cos (θ₁ - θ₂)`. -/
@[simp, grind =] theorem cos_signedAngularDiff (θ₁ θ₂ : ℝ) :
    Real.cos (signedAngularDiff θ₁ θ₂) = Real.cos (θ₁ - θ₂) := by
  have h := Real.norm_mul_cos_arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  rwa [Real.cos_sq_add_sin_sq, Real.sqrt_one, one_mul, ← signedAngularDiff_def] at h
/-- Sine recovery `sin (signedAngularDiff θ₁ θ₂) = sin (θ₁ - θ₂)`. -/
@[simp, grind =] theorem sin_signedAngularDiff (θ₁ θ₂ : ℝ) :
    Real.sin (signedAngularDiff θ₁ θ₂) = Real.sin (θ₁ - θ₂) := by
  have h := Real.norm_mul_sin_arctan2 (Real.sin (θ₁ - θ₂)) (Real.cos (θ₁ - θ₂))
  rwa [Real.cos_sq_add_sin_sq, Real.sqrt_one, one_mul, ← signedAngularDiff_def] at h
/-- Adding `signedAngularDiff θ₁ θ₂` to `θ₂` recovers the unit direction vector of `θ₁`. -/
theorem unitDir_add_signedAngularDiff (θ₁ θ₂ : ℝ) :
    EuclideanGeometry.unitDir (θ₂ + signedAngularDiff θ₁ θ₂) =
      EuclideanGeometry.unitDir θ₁ := by
  apply planar_ext
  · rw [EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_zero, Real.cos_add,
      cos_signedAngularDiff, sin_signedAngularDiff, ← Real.cos_add, add_sub_cancel]
  · rw [EuclideanGeometry.unitDir_apply_one, EuclideanGeometry.unitDir_apply_one, Real.sin_add,
      cos_signedAngularDiff, sin_signedAngularDiff, ← Real.sin_add, add_sub_cancel]
/-- `2 * π`-periodicity of `signedAngularDiff` in its first argument. -/
theorem signedAngularDiff_add_two_pi_left (θ₁ θ₂ : ℝ) :
    signedAngularDiff (θ₁ + 2 * Real.pi) θ₂ = signedAngularDiff θ₁ θ₂ := by
  rw [signedAngularDiff_def, signedAngularDiff_def,
    show θ₁ + 2 * Real.pi - θ₂ = (θ₁ - θ₂) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
/-- `2 * π`-periodicity of `signedAngularDiff` in its second argument. -/
theorem signedAngularDiff_add_two_pi_right (θ₁ θ₂ : ℝ) :
    signedAngularDiff θ₁ (θ₂ + 2 * Real.pi) = signedAngularDiff θ₁ θ₂ := by
  rw [signedAngularDiff_def, signedAngularDiff_def,
    show θ₁ - (θ₂ + 2 * Real.pi) = (θ₁ - θ₂) - 2 * Real.pi by ring,
    Real.sin_sub_two_pi, Real.cos_sub_two_pi]

/-- Exact characterization of terminal capture at `exitTime` via `signedAngularDiff`: for
`‖pE0‖ < R`, `0 ≤ ρ ≤ 2 * R`, and `0 < vE`, capture occurs at `exitTime pE0 R vE ψE` if and only if
`|signedAngularDiff θP0 (pcInitialAngle pE0 R vP vE a ψE)| ≤ excOffsetAngle R ρ`. -/
theorem capturesAt_exitTime_iff_abs_signedAngularDiff_le {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE θP0 : ℝ} (hp : ‖pE0‖ < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R)
    (hvE : 0 < vE) :
    CapturesAt pE0 R ρ vP vE a ψE θP0 (exitTime pE0 R vE ψE) ↔
      |signedAngularDiff θP0 (pcInitialAngle pE0 R vP vE a ψE)| ≤ excOffsetAngle R ρ := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set pc := pcInitialAngle pE0 R vP vE a ψE; set Δ := signedAngularDiff θP0 pc
  have hpos_eq : pursuerPos R vP a θP0 (exitTime pE0 R vE ψE) =
      R • EuclideanGeometry.unitDir (aimAngle pE0 R ψE + Δ) := by
    rw [pursuerPos_eq_of_unitDir_eq (unitDir_add_signedAngularDiff θP0 pc).symm, pursuerPos_def,
      pursuerAngle_add_init, pursuerAngle_pcInitialAngle_exitTime pE0 vP a ψE hR hvE]
  rw [capturesAt_iff]
  have ht_mem : exitTime pE0 R vE ψE ∈ Set.Icc 0 (exitTime pE0 R vE ψE) :=
    ⟨(exitTime_pos hp hvE ψE).le, le_rfl⟩
  simp only [ht_mem, true_and]
  rw [hpos_eq, evaderPos_exitTime pE0 R hvE.ne' ψE, exitPoint_eq_smul_unitDir_aimAngle hp,
    losDist_def, dist_comm, dist_smul_unitDir hR.le,
    show (aimAngle pE0 R ψE + Δ - aimAngle pE0 R ψE) / 2 = Δ / 2 by ring]
  exact chord_sin_half_le_iff hR hρ0 hρ2 (abs_signedAngularDiff_le_pi θP0 pc)

/-- **Favorable orbit-direction selector**: chooses clockwise motion (`-1`) when
`0 ≤ signedAngularDiff θP0 θF`, and counter-clockwise motion (`1`) when
`signedAngularDiff θP0 θF < 0`. -/
noncomputable def favorableDir (θP0 θF : ℝ) : ℝ :=
  if 0 ≤ signedAngularDiff θP0 θF then -1 else 1

/-- Definitional unfolding of `favorableDir`. -/
theorem favorableDir_def (θP0 θF : ℝ) :
    favorableDir θP0 θF = if 0 ≤ signedAngularDiff θP0 θF then -1 else 1 := by rw [favorableDir]

/-- `favorableDir θP0 θF` always has unit square `1`. -/
@[simp, grind =] theorem favorableDir_sq_eq_one (θP0 θF : ℝ) : favorableDir θP0 θF ^ 2 = 1 := by
  rw [favorableDir_def]; split_ifs <;> norm_num
/-- `favorableDir` selects `-1` (clockwise) if and only if `0 ≤ signedAngularDiff θP0 θF`. -/
theorem favorableDir_eq_neg_one_iff {θP0 θF : ℝ} :
    favorableDir θP0 θF = -1 ↔ 0 ≤ signedAngularDiff θP0 θF := by
  rw [favorableDir_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun hle ↦ (h hle).elim⟩

/-- `favorableDir` selects `1` (counter-clockwise) if and only if `signedAngularDiff θP0 θF < 0`. -/
theorem favorableDir_eq_one_iff {θP0 θF : ℝ} :
    favorableDir θP0 θF = 1 ↔ signedAngularDiff θP0 θF < 0 := by
  rw [favorableDir_def]; split_ifs with h
  · exact ⟨fun h1 ↦ by norm_num at h1, fun hlt ↦ (not_le.mpr hlt h).elim⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- **Exact shortest-arc identity**: `-favorableDir θP0 θF * signedAngularDiff θP0 θF =
|signedAngularDiff θP0 θF|`. -/
theorem neg_favorableDir_mul_signedAngularDiff (θP0 θF : ℝ) :
    -favorableDir θP0 θF * signedAngularDiff θP0 θF = |signedAngularDiff θP0 θF| := by
  rw [favorableDir_def]; split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

/-- **Shortest-arc optimality on `containmentRing R`**: for `0 ≤ R`, the circular arc length
`R * |signedAngularDiff θP0 θF|` traversed under `favorableDir θP0 θF` never exceeds the
complementary opposite-direction arc length `R * (2 * π - |signedAngularDiff θP0 θF|)`. -/
theorem arc_favorableDir_le_opposite_arc {R : ℝ} (hR : 0 ≤ R) (θP0 θF : ℝ) :
    R * |signedAngularDiff θP0 θF| ≤ R * (2 * Real.pi - |signedAngularDiff θP0 θF|) :=
  mul_le_mul_of_nonneg_left (by linarith [abs_signedAngularDiff_le_pi θP0 θF]) hR

/-- Strict shortest-arc optimality whenever `0 < R` and `|signedAngularDiff θP0 θF| < π`. -/
theorem arc_favorableDir_lt_opposite_arc {R θP0 θF : ℝ} (hR : 0 < R)
    (hlt : |signedAngularDiff θP0 θF| < Real.pi) :
    R * |signedAngularDiff θP0 θF| < R * (2 * Real.pi - |signedAngularDiff θP0 θF|) :=
  mul_lt_mul_of_pos_left (by linarith) hR

/-- Set of constant evader headings captured before escape when each pursuer `i` moves in its
aim-angle-favorable direction `favorableDir (θP0 i) (aimAngle pE0 R ψE)`. -/
def favorableCaptureHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (θP0 : ι → ℝ) :
    Set ℝ := ⋃ i, {ψE : ℝ |
      CapturesBeforeEscape pE0 R ρ vP vE (favorableDir (θP0 i) (aimAngle pE0 R ψE)) ψE (θP0 i)}
/-- Definitional unfolding of `favorableCaptureHeadingSet`. -/
theorem favorableCaptureHeadingSet_def
    (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (θP0 : ι → ℝ) :
    favorableCaptureHeadingSet pE0 R ρ vP vE θP0 =
      ⋃ i, {ψE : ℝ | CapturesBeforeEscape pE0 R ρ vP vE
        (favorableDir (θP0 i) (aimAngle pE0 R ψE)) ψE (θP0 i)} := by
  rw [favorableCaptureHeadingSet]
/-- Membership characterization for `favorableCaptureHeadingSet`. -/
@[grind =] theorem mem_favorableCaptureHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE : ℝ} {θP0 : ι → ℝ} {ψE : ℝ} :
    ψE ∈ favorableCaptureHeadingSet pE0 R ρ vP vE θP0 ↔
      ∃ i, CapturesBeforeEscape pE0 R ρ vP vE
        (favorableDir (θP0 i) (aimAngle pE0 R ψE)) ψE (θP0 i) := by
  simp [favorableCaptureHeadingSet_def]
/-- Set of constant evader headings escaping every pursuer `i` under `favorableDir`. -/
def favorableEscapeHeadingSet (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (θP0 : ι → ℝ) :
    Set ℝ := ⋂ i, {ψE : ℝ |
      ¬ CapturesBeforeEscape pE0 R ρ vP vE (favorableDir (θP0 i) (aimAngle pE0 R ψE)) ψE (θP0 i)}
/-- Definitional unfolding of `favorableEscapeHeadingSet`. -/
theorem favorableEscapeHeadingSet_def
    (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ) (θP0 : ι → ℝ) :
    favorableEscapeHeadingSet pE0 R ρ vP vE θP0 =
      ⋂ i, {ψE : ℝ | ¬ CapturesBeforeEscape pE0 R ρ vP vE
        (favorableDir (θP0 i) (aimAngle pE0 R ψE)) ψE (θP0 i)} := by
  rw [favorableEscapeHeadingSet]
/-- Membership characterization for `favorableEscapeHeadingSet`. -/
@[grind =] theorem mem_favorableEscapeHeadingSet_iff {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE : ℝ} {θP0 : ι → ℝ} {ψE : ℝ} :
    ψE ∈ favorableEscapeHeadingSet pE0 R ρ vP vE θP0 ↔
      ∀ i, ¬ CapturesBeforeEscape pE0 R ρ vP vE
        (favorableDir (θP0 i) (aimAngle pE0 R ψE)) ψE (θP0 i) := by
  simp [favorableEscapeHeadingSet_def]
/-- Complement relation between `favorableEscapeHeadingSet` and `favorableCaptureHeadingSet`. -/
theorem favorableEscapeHeadingSet_eq_compl (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE : ℝ)
    (θP0 : ι → ℝ) :
    favorableEscapeHeadingSet pE0 R ρ vP vE θP0 =
      (favorableCaptureHeadingSet pE0 R ρ vP vE θP0)ᶜ := by
  ext ψE; simp [mem_favorableEscapeHeadingSet_iff, mem_favorableCaptureHeadingSet_iff]

private lemma step_le_pi_div_two {pE0 : EuclideanSpace ℝ (Fin 2)} {R vP vE ψE t : ℝ}
    (hp : ‖pE0‖ < R) (hvP0 : 0 ≤ vP) (hvE : 0 < vE) (hγ : 4 * vP ≤ Real.pi * vE)
    (ht : t ≤ exitTime pE0 R vE ψE) : (vP / R) * t ≤ Real.pi / 2 := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have h1 := mul_le_mul_of_nonneg_left ht (div_nonneg hvP0 hR.le)
  have h2 : (vP / R) * exitTime pE0 R vE ψE = (vP / vE) * (exitDist pE0 R ψE / R) := by
    rw [exitTime_def]; ring
  have h3 : exitDist pE0 R ψE / R ≤ 2 :=
    (div_le_iff₀ hR).mpr (by linarith [exitDist_le_add_norm hp ψE])
  have hratio : vP / vE ≤ Real.pi / 4 := (div_le_iff₀ hvE).mpr (by linarith)
  linarith [mul_le_mul hratio h3 (div_nonneg (exitDist_pos hp ψE).le hR.le)
    (by linarith [Real.pi_pos])]

/-- Half-circle bound `worstCaseRange < π` whenever `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`, `0 < vE`,
`4 * vP ≤ π * vE`, and `a ^ 2 = 1` (including `γ = 1 / 2`). -/
theorem worstCaseRange_lt_pi_of_four_mul_le {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP)
    (hvE : 0 < vE) (hγ : 4 * vP ≤ Real.pi * vE) (ha : a ^ 2 = 1) :
    worstCaseRange pE0 R ρ vP vE a ψE < Real.pi := by
  obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ
    hvE ha
  have hq' := mem_captureConfigSet_iff.mp hq
  rw [← hmax, captureConfigObjective_def]
  linarith [(snd_mem_Ioo_of_mem_captureConfigSet h_init hρ hvE ha hq).2,
    step_le_pi_div_two (by linarith) hvP0 hvE hγ hq'.1.2]

/-- **Equivalence of `favorableDir` with optimal direction choice outside the near-aim
half-circle**: when `‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 ≤ vP`, `0 < vE`, `4 * vP ≤ π * vE`, and
`π / 2 ≤ |signedAngularDiff θP0 (aimAngle pE0 R ψE)|`, the unfavorable longer-arc direction can
never capture the evader before escape, so `favorableDir` captures if and only if some direction
`a` with `a ^ 2 = 1` captures. -/
theorem capturesBeforeEscape_favorableDir_iff_exists_dir_of_pi_div_two_le
    {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE ψE θP0 : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvP0 : 0 ≤ vP) (hvE : 0 < vE)
    (hγ : 4 * vP ≤ Real.pi * vE)
    (hsep : Real.pi / 2 ≤ |signedAngularDiff θP0 (aimAngle pE0 R ψE)|) :
    CapturesBeforeEscape pE0 R ρ vP vE (favorableDir θP0 (aimAngle pE0 R ψE)) ψE θP0 ↔
      ∃ a : ℝ, a ^ 2 = 1 ∧ CapturesBeforeEscape pE0 R ρ vP vE a ψE θP0 := by
  set θF := aimAngle pE0 R ψE; set Δ := signedAngularDiff θP0 θF
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  refine ⟨fun hcap ↦ ⟨favorableDir θP0 θF, favorableDir_sq_eq_one θP0 θF, hcap⟩, ?_⟩
  rintro ⟨a, ha, hcap⟩
  by_cases hfav : a = favorableDir θP0 θF
  · rwa [← hfav]
  · exfalso
    have ha_abs : a * |Δ| = Δ := by
      rcases le_or_gt 0 Δ with hnn | hneg
      · have ha1 : a = 1 := (sq_eq_one_iff.mp ha).resolve_right
          (by rw [← favorableDir_eq_neg_one_iff.mpr hnn]; exact hfav)
        rw [ha1, abs_of_nonneg hnn, one_mul]
      · have ha1 : a = -1 := (sq_eq_one_iff.mp ha).resolve_left
          (by rw [← favorableDir_eq_one_iff.mpr hneg]; exact hfav)
        rw [ha1, abs_of_neg hneg]; ring
    have hcap_shift :=
      (capturesBeforeEscape_congr_init (unitDir_add_signedAngularDiff θP0 θF).symm).mp hcap
    change CapturesBeforeEscape pE0 R ρ vP vE a ψE (θF + Δ) at hcap_shift
    rw [← ha_abs] at hcap_shift
    have hΔ_le : |Δ| ≤ Real.pi := abs_signedAngularDiff_le_pi θP0 θF
    rcases eq_or_lt_of_le hsep with h_eq | h_gt
    · refine not_capturesBeforeEscape_of_inner_nonpos h_init hρ hvE (fun t ht ↦ ?_) hcap_shift
      have hs0 : 0 ≤ (vP / R) * t := mul_nonneg (div_nonneg hvP0 hR.le) ht.1
      have hs_hi := step_le_pi_div_two hp hvP0 hvE hγ ht.2
      rw [exitPoint_eq_smul_unitDir_aimAngle hp, pursuerPos_def, inner_smul_left,
        inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir, pursuerAngle_def, conj_trivial]
      have hcos_np : Real.cos (θF - (θF + a * |Δ| + a * (vP / R) * t)) ≤ 0 := by
        rw [← h_eq]
        rcases sq_eq_one_iff.mp ha with rfl | rfl
        · rw [show θF - (θF + 1 * (Real.pi / 2) + 1 * (vP / R) * t) =
            -(Real.pi / 2 + (vP / R) * t) by ring, Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        · rw [show θF - (θF + -1 * (Real.pi / 2) + -1 * (vP / R) * t) =
            Real.pi / 2 + (vP / R) * t by ring]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      exact mul_nonpos_of_nonneg_of_nonpos hR.le (mul_nonpos_of_nonneg_of_nonpos hR.le hcos_np)
    · have hwc := worstCaseRange_lt_pi_of_four_mul_le (pE0 := pE0) (R := R) (ρ := ρ)
        (vP := vP) (vE := vE) (a := a) (ψE := ψE) h_init hρ hvP0 hvE hγ ha
      have hunit : EuclideanGeometry.unitDir (θF + a * |Δ|) =
          EuclideanGeometry.unitDir (θF - a * (2 * Real.pi - |Δ|)) := by
        rcases sq_eq_one_iff.mp ha with rfl | rfl
        · have hsub := EuclideanGeometry.unitDir_add_two_pi ((θF + 1 * |Δ|) - 2 * Real.pi)
          rw [sub_add_cancel] at hsub
          rw [show θF - 1 * (2 * Real.pi - |Δ|) = (θF + 1 * |Δ|) - 2 * Real.pi by ring, hsub]
        · rw [show θF - -1 * (2 * Real.pi - |Δ|) = (θF + -1 * |Δ|) + 2 * Real.pi by ring,
            EuclideanGeometry.unitDir_add_two_pi]
      exact mem_escapeHeadingSet_of_range_gt_worstCaseRange h_init hρ hvP0 hvE ha
        (hwc.trans_le (by linarith)) (by linarith)
        ((capturesBeforeEscape_congr_init hunit).mp hcap_shift)

/-- **Exit-window capture criterion**: whenever `‖pE0‖ < R`, `0 ≤ ρ ≤ 2 * R`, `0 < vE`, and
`|(|signedAngularDiff θP0 (aimAngle pE0 R ψE)| - pcRange pE0 R vP vE ψE)| ≤ excOffsetAngle R ρ`,
moving in `favorableDir θP0 (aimAngle pE0 R ψE)` captures the evader at `exitTime`. -/
theorem mem_captureHeadingSet_of_abs_sub_pcRange_le {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE ψE θP0 : ℝ} (hp : ‖pE0‖ < R) (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2 * R) (hvE : 0 < vE)
    (hwin : |(|signedAngularDiff θP0 (aimAngle pE0 R ψE)| - pcRange pE0 R vP vE ψE)| ≤
      excOffsetAngle R ρ) :
    ψE ∈ captureHeadingSet pE0 R ρ vP vE (favorableDir θP0 (aimAngle pE0 R ψE)) θP0 := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  set θF := aimAngle pE0 R ψE; set Δ := signedAngularDiff θP0 θF
  set a := favorableDir θP0 θF
  rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff]
  refine ⟨exitTime pE0 R vE ψE, ?_⟩; rw [capturesAt_iff]
  refine ⟨⟨(exitTime_pos hp hvE ψE).le, le_rfl⟩, ?_⟩
  have hshift : θF + Δ = pcInitialAngle pE0 R vP vE a ψE + (Δ + a * pcRange pE0 R vP vE ψE) := by
    rw [pcInitialAngle_eq_sub_mul_pcRange]; ring
  have hpos_eq : pursuerPos R vP a θP0 (exitTime pE0 R vE ψE) =
      R • EuclideanGeometry.unitDir (θF + (Δ + a * pcRange pE0 R vP vE ψE)) := by
    rw [pursuerPos_eq_of_unitDir_eq (unitDir_add_signedAngularDiff θP0 θF).symm, hshift,
      pursuerPos_def, pursuerAngle_add_init,
      pursuerAngle_pcInitialAngle_exitTime pE0 vP a ψE hR hvE]
  rw [hpos_eq, evaderPos_exitTime pE0 R hvE.ne' ψE, exitPoint_eq_smul_unitDir_aimAngle hp,
    losDist_def, dist_comm, dist_smul_unitDir hR.le,
    show (θF + (Δ + a * pcRange pE0 R vP vE ψE) - θF) / 2 =
      (Δ + a * pcRange pE0 R vP vE ψE) / 2 by ring]
  have habs_eq : |Δ + a * pcRange pE0 R vP vE ψE| = |(|Δ| - pcRange pE0 R vP vE ψE)| := by
    dsimp only [a]; rw [favorableDir_def]; split_ifs with h
    · rw [abs_of_nonneg h]; congr 1; ring
    · rw [abs_of_neg (not_le.mp h), ← abs_neg (Δ + 1 * pcRange pE0 R vP vE ψE)]; congr 1; ring
  have hexc_pi : excOffsetAngle R ρ ≤ Real.pi := by
    rw [excOffsetAngle_def]; exact chordOffsetAngle_le_pi hR hρ0 hρ2
  exact (chord_sin_half_le_iff hR hρ0 hρ2 (by rw [habs_eq]; linarith)).mpr (by rwa [habs_eq])

/-- **Horizontal-axis reflection symmetry of `favorableCaptureHeadingSet`** for
`evenSymmetricAngles α = ![α, -α]` away from horizontal branch-cut ties (`sin ψE ≠ 0` and nonzero
angular separation sines). -/
theorem neg_mem_favorableCaptureHeadingSet_even_iff {r R ρ vP vE α ψE : ℝ}
    (hp : |r| < R) (hsin : Real.sin ψE ≠ 0)
    (h0 : Real.sin (α - aimAngle (evaderAxisInit r) R ψE) ≠ 0)
    (h1 : Real.sin (α + aimAngle (evaderAxisInit r) R ψE) ≠ 0) :
    -ψE ∈ favorableCaptureHeadingSet (evaderAxisInit r) R ρ vP vE (evenSymmetricAngles α) ↔
      ψE ∈ favorableCaptureHeadingSet (evaderAxisInit r) R ρ vP vE (evenSymmetricAngles α) := by
  have hp_norm : ‖evaderAxisInit r‖ < R := by rwa [norm_evaderAxisInit]
  have hy_ne : exitPoint (evaderAxisInit r) R ψE 1 ≠ 0 := by
    rw [exitPoint_apply_one, evaderAxisInit_apply_one, zero_add]
    exact mul_ne_zero (exitDist_pos hp_norm ψE).ne' hsin
  have hx_eq : exitPoint (evaderAxisInit r) R (-ψE) 0 = exitPoint (evaderAxisInit r) R ψE 0 := by
    rw [exitPoint_apply_zero, exitPoint_apply_zero, exitDist_evaderAxisInit_neg, Real.cos_neg]
  have hy_eq : exitPoint (evaderAxisInit r) R (-ψE) 1 = -exitPoint (evaderAxisInit r) R ψE 1 := by
    rw [exitPoint_apply_one, exitPoint_apply_one, evaderAxisInit_apply_one,
      exitDist_evaderAxisInit_neg, Real.sin_neg]; ring
  have haim_neg : aimAngle (evaderAxisInit r) R (-ψE) = -aimAngle (evaderAxisInit r) R ψE := by
    rw [aimAngle_def, aimAngle_def, hx_eq, hy_eq, arctan2_neg_left (Or.inl hy_ne)]
  have hfav_neg : ∀ θ θF : ℝ, Real.sin (θ - θF) ≠ 0 →
      favorableDir (-θ) (-θF) = -favorableDir θ θF := fun θ θF hs ↦ by
    rw [favorableDir_def, favorableDir_def]
    split_ifs with ha hb hb'
    · rw [signedAngularDiff_nonneg_iff, show -θ - -θF = -(θ - θF) by ring, Real.sin_neg] at ha
      rw [signedAngularDiff_nonneg_iff] at hb; exact (hs (by linarith)).elim
    · norm_num
    · norm_num
    · rw [signedAngularDiff_nonneg_iff, show -θ - -θF = -(θ - θF) by ring, Real.sin_neg] at ha
      rw [signedAngularDiff_nonneg_iff] at hb'; linarith
  simp only [mem_favorableCaptureHeadingSet_iff, Fin.exists_fin_two, evenSymmetricAngles_zero,
    evenSymmetricAngles_one, haim_neg]
  have hf0 : favorableDir α (-aimAngle (evaderAxisInit r) R ψE) =
      -favorableDir (-α) (aimAngle (evaderAxisInit r) R ψE) := by
    have h := hfav_neg (-α) (aimAngle (evaderAxisInit r) R ψE)
      (by rw [show -α - aimAngle (evaderAxisInit r) R ψE =
        -(α + aimAngle (evaderAxisInit r) R ψE) by ring, Real.sin_neg]; exact neg_ne_zero.mpr h1)
    rwa [neg_neg] at h
  have hf1 : favorableDir (-α) (-aimAngle (evaderAxisInit r) R ψE) =
      -favorableDir α (aimAngle (evaderAxisInit r) R ψE) := hfav_neg α _ h0
  rw [hf0, hf1]
  have hc0 := capturesBeforeEscape_neg_evaderAxisInit_iff r R ρ vP vE
    (favorableDir (-α) (aimAngle (evaderAxisInit r) R ψE)) ψE (-α)
  have hc1 := capturesBeforeEscape_neg_evaderAxisInit_iff r R ρ vP vE
    (favorableDir α (aimAngle (evaderAxisInit r) R ψE)) ψE α
  simp only [neg_neg] at hc0 hc1; rw [hc0, hc1, or_comm]

/-- **Horizontal-axis reflection symmetry of `favorableEscapeHeadingSet`** for
`evenSymmetricAngles α = ![α, -α]` away from horizontal branch-cut ties. -/
theorem neg_mem_favorableEscapeHeadingSet_even_iff {r R ρ vP vE α ψE : ℝ}
    (hp : |r| < R) (hsin : Real.sin ψE ≠ 0)
    (h0 : Real.sin (α - aimAngle (evaderAxisInit r) R ψE) ≠ 0)
    (h1 : Real.sin (α + aimAngle (evaderAxisInit r) R ψE) ≠ 0) :
    -ψE ∈ favorableEscapeHeadingSet (evaderAxisInit r) R ρ vP vE (evenSymmetricAngles α) ↔
      ψE ∈ favorableEscapeHeadingSet (evaderAxisInit r) R ρ vP vE (evenSymmetricAngles α) := by
  rw [favorableEscapeHeadingSet_eq_compl, Set.mem_compl_iff, Set.mem_compl_iff,
    neg_mem_favorableCaptureHeadingSet_even_iff hp hsin h0 h1]

/-- **Strict capture gain of favorable-direction selection**: on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`,
`vP = 1 / 2`, `vE = 1` with `evenSymmetricAngles (3 / 10) = ![3 / 10, -(3 / 10)]`,
favorable-direction selection captures both vertical escape headings `π / 2` and `-(π / 2)`,
whereas the fixed opposite-direction team `oppositeDirs = ![-1, 1]` and fixed clockwise team
`cwDirs = ![-1, -1]` both fail to capture `π / 2`. -/
theorem exists_heading_favorable_strict_gain :
    let pE0 := evaderAxisInit (2 / 5)
    let θP0 := evenSymmetricAngles (3 / 10)
    Real.pi / 2 ∈ favorableCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 θP0 ∧
      -(Real.pi / 2) ∈ favorableCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 θP0 ∧
      Real.pi / 2 ∉ teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 oppositeDirs θP0 ∧
      Real.pi / 2 ∉ teamCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 cwDirs θP0 := by
  let pE0 := evaderAxisInit (2 / 5); let θP0 := evenSymmetricAngles (3 / 10)
  obtain ⟨hpi_gt, hpi_lt⟩ := pi_gt_three_and_lt_sixteen_fifths
  have hp : ‖pE0‖ < 1 := by dsimp only [pE0]; rw [norm_evaderAxisInit]; norm_num
  set d := Real.sqrt (21 / 25)
  have hd_lo : (9 / 10 : ℝ) < d := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hd_hi : d < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexit_dist : exitDist pE0 1 (Real.pi / 2) = d := by
    dsimp only [pE0, d]; rw [exitDist_evaderAxisInit, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hexit_time : exitTime pE0 1 1 (Real.pi / 2) = d := by rw [exitTime_def, hexit_dist, div_one]
  set θF := aimAngle pE0 1 (Real.pi / 2)
  have hF_unit := exitPoint_eq_smul_unitDir_aimAngle hp (Real.pi / 2)
  have hF0 : exitPoint pE0 1 (Real.pi / 2) 0 = 2 / 5 := by
    simp [pE0, exitPoint_apply_zero, Real.cos_pi_div_two]
  have hF1 : exitPoint pE0 1 (Real.pi / 2) 1 = d := by
    simp [pE0, exitPoint_apply_one, hexit_dist, Real.sin_pi_div_two]
  have hcos_θF : Real.cos θF = 2 / 5 := by
    simpa [hF0] using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hF_unit).symm
  have hsin_θF : Real.sin θF = d := by
    simpa [hF1] using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hF_unit).symm
  have hθF_pos_hi : 0 < θF ∧ θF < Real.pi / 2 := by
    have hatan : θF = Real.arctan (d / (2 / 5)) := by
      dsimp only [θF]; rw [aimAngle_def, hF1, hF0, Real.arctan2_of_pos (by norm_num)]
    rw [hatan]; exact ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two _⟩
  have hθF_lo : (9 / 10 : ℝ) < θF := by
    by_contra hle; push Not at hle
    linarith [Real.sin_le (show (0 : ℝ) ≤ 9 / 10 by norm_num),
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hle, hsin_θF]
  have hθF_hi : θF < 5 / 4 := by
    have hcos54 : Real.cos (5 / 4) < 2 / 5 := by
      rw [← Real.sin_pi_div_two_sub]; exact (Real.sin_le (by linarith)).trans_lt (by linarith)
    by_contra hge; push Not at hge
    linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (hθF_pos_hi.2.le.trans (by linarith)) hge, hcos_θF]
  have hcap_fav : Real.pi / 2 ∈ favorableCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 θP0 := by
    rw [mem_favorableCaptureHeadingSet_iff]; refine ⟨0, ?_⟩
    simp only [θP0, evenSymmetricAngles_zero]
    have hfav : favorableDir (3 / 10) θF = 1 := by
      rw [favorableDir_eq_one_iff,
        signedAngularDiff_eq_sub_of_mem_Ioc ⟨by linarith, by linarith⟩]; linarith
    rw [show aimAngle pE0 1 (Real.pi / 2) = θF from rfl, hfav]
    refine unit_ring_capture_of_terminal_angle hp hF_unit ?_
    rw [hexit_dist, pursuerAngle_def]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcap_fav_neg : -(Real.pi / 2) ∈
      favorableCaptureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 θP0 := by
    refine (neg_mem_favorableCaptureHeadingSet_even_iff (by norm_num) ?_ ?_ ?_).mpr hcap_fav
    · rw [Real.sin_pi_div_two]; exact one_ne_zero
    · intro h0
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := θF - 3 / 10) (by linarith) (by linarith)
      rw [show 3 / 10 - aimAngle (evaderAxisInit (2 / 5)) 1 (Real.pi / 2) = -(θF - 3 / 10)
        by dsimp only [θF, pE0]; ring, Real.sin_neg, neg_eq_zero] at h0; linarith
    · intro h1
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := 3 / 10 + θF) (by linarith) (by linarith)
      dsimp only [θF, pE0] at hpos h1; linarith
  have hgap_x : ∀ a₀ θ₀ t : ℝ, |pursuerAngle 1 (1 / 2) a₀ θ₀ t| ≤ 17 / 40 →
      (1 / 2 : ℝ) < losDist (pursuerPos 1 (1 / 2) a₀ θ₀ t) (evaderPos pE0 1 (Real.pi / 2) t) := by
    intro a₀ θ₀ t hφ
    have hsq_le : pursuerAngle 1 (1 / 2) a₀ θ₀ t ^ 2 ≤ (17 / 40) ^ 2 := by
      rw [← sq_abs (pursuerAngle 1 (1 / 2) a₀ θ₀ t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hφ 2
    have hx : pursuerPos 1 (1 / 2) a₀ θ₀ t 0 - evaderPos pE0 1 (Real.pi / 2) t 0 ≥ 1631 / 3200 := by
      simp only [pE0, pursuerPos_apply_zero, one_mul, evaderPos_apply_zero,
        evaderAxisInit_apply_zero, Real.cos_pi_div_two, mul_zero, add_zero]
      linarith [one_sub_sq_div_two_le_cos (pursuerAngle 1 (1 / 2) a₀ θ₀ t)]
    linarith [abs_coord_le_losDist (pursuerPos 1 (1 / 2) a₀ θ₀ t)
      (evaderPos pE0 1 (Real.pi / 2) t) 0,
      neg_le_abs (evaderPos pE0 1 (Real.pi / 2) t 0 - pursuerPos 1 (1 / 2) a₀ θ₀ t 0)]
  have hnot_cw0 : Real.pi / 2 ∉ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (3 / 10) := by
    rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff]
    rintro ⟨t, ht_cap⟩; rw [capturesAt_iff, hexit_time] at ht_cap
    linarith [ht_cap.2, hgap_x (-1) (3 / 10) t (by
      rw [pursuerAngle_def]; exact abs_le.mpr ⟨by linarith [ht_cap.1.2], by linarith [ht_cap.1.1]⟩)]
  have hnot_ccw1 : Real.pi / 2 ∉ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 1 (-(3 / 10)) := by
    rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff]
    rintro ⟨t, ht_cap⟩; rw [capturesAt_iff, hexit_time] at ht_cap
    linarith [ht_cap.2, hgap_x 1 (-(3 / 10)) t (by
      rw [pursuerAngle_def]; exact abs_le.mpr ⟨by linarith [ht_cap.1.1], by linarith [ht_cap.1.2]⟩)]
  have hnot_cw1 : Real.pi / 2 ∉ captureHeadingSet pE0 1 (1 / 2) (1 / 2) 1 (-1) (-(3 / 10)) := by
    rw [mem_captureHeadingSet_iff, capturesBeforeEscape_iff]
    rintro ⟨t, ht_cap⟩; rw [capturesAt_iff, hexit_time] at ht_cap; rcases ht_cap with ⟨ht, hlos⟩
    rcases le_or_gt t (1 / 4) with ht_small | ht_large
    · linarith [hgap_x (-1) (-(3 / 10)) t (by
        rw [pursuerAngle_def]; exact abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩)]
    · have hsin_gt : (1 / 4 : ℝ) < Real.sin (3 / 10 + t / 2) := by
        have hcube : (1 / 4 : ℝ) < Real.sin (3 / 10) := by
          linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 3 / 10 by norm_num)]
        linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ht.2])
          (show (3 / 10 : ℝ) ≤ 3 / 10 + t / 2 by linarith [ht.1])]
      have hang_eq : pursuerAngle 1 (1 / 2) (-1) (-(3 / 10)) t = -(3 / 10 + t / 2) := by
        rw [pursuerAngle_def]; ring
      have hy : (1 / 2 : ℝ) < evaderPos pE0 1 (Real.pi / 2) t 1 -
          pursuerPos 1 (1 / 2) (-1) (-(3 / 10)) t 1 := by
        simp only [pE0, evaderPos_apply_one, evaderAxisInit_apply_one, zero_add, one_mul,
          Real.sin_pi_div_two, mul_one, pursuerPos_apply_one, hang_eq, Real.sin_neg]; linarith
      linarith [abs_coord_le_losDist (pursuerPos 1 (1 / 2) (-1) (-(3 / 10)) t)
        (evaderPos pE0 1 (Real.pi / 2) t) 1,
        le_abs_self (evaderPos pE0 1 (Real.pi / 2) t 1 - pursuerPos 1 (1 / 2) (-1) (-(3 / 10)) t 1)]
  refine ⟨hcap_fav, hcap_fav_neg, ?_, ?_⟩
  · rw [twoPursuer_teamCapture_eq_union]; simp only [oppositeDirs_zero, oppositeDirs_one,
      evenSymmetricAngles_zero, evenSymmetricAngles_one, Set.mem_union, not_or]
    exact ⟨hnot_cw0, hnot_ccw1⟩
  · rw [twoPursuer_teamCapture_eq_union]; simp only [cwDirs_zero, cwDirs_one,
      evenSymmetricAngles_zero, evenSymmetricAngles_one, Set.mem_union, not_or]
    exact ⟨hnot_cw0, hnot_cw1⟩

end Papers.arxiv_2310_01203
